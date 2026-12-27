import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72022507954179) (leaf 72022507970563)) (.fork (leaf 638797008801739530532833755139) (leaf 4210947))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251))))) (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4374787) (leaf 4399639)))) (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 37933755179011) (.fork (leaf 37934560485379) (leaf 37935634227203)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 18] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 18, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4243717)) (.fork (leaf 4276485) (.fork (leaf 8246941245443) (leaf 12644987756547)))) (.fork (.fork (leaf 39033266823171) (leaf 39034206347267)) (.fork (leaf 13745036271623) (.fork (leaf 40133315338247) (leaf 40133852209159))))) (.fork (.fork (.fork (leaf 13745036271621) (leaf 40133315338245)) (.fork (leaf 40133852209157) (.fork (leaf 40133852274697) (leaf 653673446877058986332691415044)))) (.fork (.fork (leaf 18143619719177) (leaf 44535120011273)) (.fork (leaf 4227337) (.fork (leaf 14844279480323) (leaf 14844413698051)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 12, 20, 36, 68] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 36, 40] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 24740152582149) (leaf 24740957921293))) (.fork (.fork (leaf 42334217707533) (leaf 42334217674757)) (.fork (leaf 42334217805837) (.fork (leaf 25839664226311) (leaf 43431850270727))))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 43432789811215)) (.fork (leaf 43433863553039) (.fork (leaf 668530540958600925356459376646) (leaf 44535522664463)))) (.fork (.fork (leaf 61028197326863) (leaf 4260111)) (.fork (leaf 79716807745545) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)) (.fork (leaf 673482905652376172523805573128) (.fork (leaf 673482904471784551806394269704) (leaf 4227345)))) (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4374801))))) (.fork (.fork (.fork (leaf 29138736029701) (leaf 46732801155093)) (.fork (leaf 683387635040142857783157604356) (.fork (leaf 683387635040034771392100712452) (leaf 683387633859443150674689409028)))) (.fork (.fork (leaf 4227349) (leaf 4243733)) (.fork (leaf 4276501) (.fork (leaf 688339998553290462583100424198) (leaf 4210967)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 2, 26, 42, 74] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 26, 74] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 2 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4260119) (leaf 4276503)) (.fork (leaf 18143619768341) (leaf 84114854322197))) (.fork (.fork (leaf 84118612418581) (leaf 84114854322185)) (.fork (leaf 84118612484121) (.fork (leaf 35737953378329) (leaf 698225385127853240133640929290))))) (.fork (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043)))) (.fork (.fork (leaf 4374811) (leaf 51129505521691)) (.fork (leaf 703197093815532109814848192524) (.fork (leaf 4243741) (leaf 4325661)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 76] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 44, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 44, 76] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18144022454295) (leaf 34636831121435)) (.fork (leaf 34636696870935) (.fork (leaf 34636696870927) (leaf 52231030431771)))) (.fork (.fork (leaf 35736342749209) (leaf 35736342749201)) (.fork (leaf 35736342732825) (.fork (leaf 35736342732817) (leaf 35736342700049))))) (.fork (.fork (.fork (leaf 53330676293649) (leaf 713101823203087120943374598160)) (.fork (leaf 4227361) (.fork (leaf 4292897) (leaf 4342049)))) (.fork (.fork (leaf 54428308889603) (leaf 54428711542787)) (.fork (leaf 54429248413699) (.fork (leaf 29140078338053) (leaf 55528894341157)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 55528357404677) (leaf 723006552590849304252500951044)) (.fork (leaf 4243749) (.fork (leaf 4358437) (leaf 4374821)))) (.fork (.fork (leaf 32438747504683) (leaf 737863646672391243276268879882)) (.fork (leaf 4358443) (.fork (leaf 95111849812011) (leaf 95111044505637))))) (.fork (.fork (.fork (leaf 95111849844781) (leaf 95111044505613)) (.fork (leaf 95115071070253) (.fork (leaf 95111849812005) (leaf 95111849811981)))) (.fork (.fork (leaf 95115071168557) (leaf 95115071037453)) (.fork (leaf 742796666782183246296282071052) (.fork (leaf 4292909) (leaf 4309293)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 2, 50] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 18 [17, 20, 26, 2, 50, 82] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 17 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 17 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 17 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358445) (leaf 34637770743823)) (.fork (leaf 747768376060085868192602603534) (.fork (leaf 747768374289135386171611070478) (leaf 4210991)))) (.fork (.fork (leaf 4358447) (leaf 35737416622125)) (.fork (leaf 26941189365777) (.fork (leaf 35737416605713) (leaf 757673105447744466510940487698))))) (.fork (.fork (.fork (leaf 4210995) (leaf 4276531)) (.fork (leaf 4358451) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141573763470884896788)))) (.fork (.fork (leaf 762625470141591779518863261716) (leaf 762625470141591779518863261732)) (.fork (leaf 762606125262424593148619816980) (.fork (leaf 4243765) (leaf 65425170161715)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 100613300412471) (leaf 66528439902263)) (.fork (leaf 35737953558581) (leaf 66524279136309))) (.fork (.fork (leaf 66524816023607) (leaf 66524279136281)) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 66524279119897))))) (.fork (.fork (.fork (leaf 66524816023577) (leaf 70926620696633)) (.fork (leaf 34638576115739) (.fork (leaf 34638576050203) (leaf 67624193450011)))) (.fork (.fork (leaf 67623924949019) (leaf 67623924883483)) (.fork (leaf 35738222026797) (.fork (leaf 35738221977645) (leaf 35738221912093)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 59, 91] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 59, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [28, 32, 60, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 25, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 21, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68723839311917) (leaf 68723570810925)) (.fork (leaf 68723570745373) (.fork (leaf 35738356244535) (leaf 35738356244527)))) (.fork (.fork (leaf 35738356211759) (leaf 35738356146207)) (.fork (leaf 787387293610796814962434359326) (.fork (leaf 4292927) (leaf 4358463))))) (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)) (.fork (leaf 792339658304644129070137081888) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)))) (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358465) (leaf 4399639)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))) (.fork (.fork (leaf 54431396159491) (leaf 46734412161093)) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55530236715013))))) (.fork (.fork (.fork (leaf 802244386511814691661852196868) (leaf 44535388905541)) (.fork (leaf 51132995575877) (.fork (leaf 4309317) (leaf 47834058006599)))) (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 44535523123271)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 48934106505287) (leaf 52232641437767)) (.fork (leaf 48933166964805) (.fork (leaf 48933166948361) (leaf 57729259970569)))) (.fork (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)) (.fork (leaf 812149115899509316028228730888) (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208))))) (.fork (.fork (.fork (leaf 812149115899509319876720771140) (leaf 66527500640329)) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553)))) (.fork (.fork (leaf 4309321) (leaf 4342089)) (.fork (leaf 4391241) (.fork (leaf 50033081294923) (leaf 58829174317131)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 39, 43, 47] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 52, 4] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 817101480593356630685620125706) (leaf 44535523156043)) (.fork (leaf 4211019) (leaf 4292939))) (.fork (.fork (leaf 51132458688581) (leaf 822053845287203943693542785036)) (.fork (leaf 822053845287203942044074016780) (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828))))) (.fork (.fork (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244)) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4292941)))) (.fork (.fork (leaf 4309325) (leaf 4342093)) (.fork (leaf 4391245) (.fork (leaf 43435743043599) (leaf 827006209981051255051862458382)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 827006209981051255601953816590) (leaf 827006209390692394298373619726)) (.fork (leaf 827006209981051255601953849414) (.fork (leaf 4211023) (leaf 44535523156041)))) (.fork (.fork (leaf 44535523155985) (leaf 44535523123217)) (.fork (leaf 44535388905489) (.fork (leaf 50033618231379) (leaf 836910939368709853920291733522))))) (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 4211027)) (.fork (leaf 4325715) (.fork (leaf 4391251) (leaf 841863304062557166928214392852)))) (.fork (.fork (leaf 841863304062539150880236142612) (leaf 841863303177095435342177665044)) (.fork (leaf 841863304062557166928214507588) (.fork (leaf 68727329235029) (leaf 4342101)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 45] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 46, 58, 62] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 846815668756404478286534066198) (leaf 846815668756404478836625424406)) (.fork (leaf 846815668756377456688769843222) (.fork (leaf 846815668756404478836625522710) (leaf 846815667870933741150711365654)))) (.fork (.fork (leaf 846815668756404478836625522758) (leaf 66528440164439)) (.fork (leaf 4211031) (.fork (leaf 48934106603593) (leaf 66526426882133))))) (.fork (.fork (.fork (leaf 66526426882121) (leaf 48934106505241)) (.fork (leaf 66526426882073) (.fork (leaf 66526426865737) (leaf 48933972287513)))) (.fork (.fork (leaf 66526426865689) (leaf 66526426767385)) (.fork (leaf 851768032564776548909739212824) (.fork (leaf 4260185) (leaf 4391257)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 67626206978075) (leaf 67626341195803)) (.fork (leaf 67626072694811) (.fork (leaf 67626072629275) (leaf 51133398294605)))) (.fork (.fork (leaf 68725718605909) (leaf 68725718605901)) (.fork (leaf 68725987057749) (.fork (leaf 68725987057741) (leaf 68725718556749))))) (.fork (.fork (.fork (leaf 68725718491165) (leaf 866625127531766708720460546078)) (.fork (leaf 4211039) (.fork (leaf 53332555800609) (leaf 4366867)))) (.fork (.fork (leaf 124801751228515) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 38, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 63, 15, 111] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 16] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 4391267)) (.fork (leaf 57731139264549) (leaf 881482221023039860632889884708))) (.fork (.fork (leaf 4391269) (leaf 61029942616163)) (.fork (leaf 57731273482311) (.fork (leaf 66527500755017) (leaf 66527500738633))))) (.fork (.fork (.fork (leaf 891386950115555052973120356392) (leaf 4358505)) (.fork (leaf 67627146567755) (.fork (leaf 59930564993069) (leaf 68726792429613)))) (.fork (.fork (leaf 59930162339885) (leaf 68726792233005)) (.fork (leaf 4334095) (.fork (leaf 65428794531939) (leaf 67627952005219)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 18] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 36, 20, 116] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 65428660183123) (leaf 67627683438675)) (.fork (leaf 67627683438643) (.fork (leaf 68727597867123) (leaf 68727597867109)))) (.fork (.fork (leaf 68727597867093) (leaf 68727597867061)) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329169461))))) (.fork (.fork (.fork (leaf 70926889590901) (leaf 66528440377431)) (.fork (leaf 66528440377399) (.fork (leaf 66528440279127) (leaf 66528440279095)))) (.fork (.fork (leaf 66528440148023) (leaf 926053502972486242928262037558)) (.fork (leaf 4260215) (.fork (leaf 4358519) (leaf 66528440393785)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [58, 60, 62, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 51, 43, 27, 123] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 28] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66528306077753) (leaf 66528305946681)) (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664))) (.fork (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032)) (.fork (leaf 931005867666333557036501762104) (.fork (leaf 931005867666333557036501762136) (leaf 4227449))))) (.fork (.fork (.fork (leaf 4276601) (leaf 4301323)) (.fork (leaf 4358521) (.fork (leaf 137997233135739) (leaf 68727732068443)))) (.fork (.fork (leaf 68727732068411) (leaf 137997098901619)) (.fork (leaf 68727732002907) (.fork (leaf 68727732002875) (leaf 137997098901611)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 28] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 44, 28] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 137997098901595) (leaf 137997098901563)) (.fork (leaf 68727732084829) (.fork (leaf 940910596906454227163330347068) (leaf 4227453)))) (.fork (.fork (leaf 4243837) (leaf 4268551)) (.fork (leaf 4292989) (.fork (leaf 4325757) (leaf 4358525))))) (.fork (.fork (.fork (leaf 69827243728959) (leaf 4235779)) (.fork (leaf 70926889590849) (.fork (leaf 70926620958785) (leaf 74225961426947)))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4473219)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4505987) (leaf 4538755)) (.fork (leaf 4563499) (leaf 4571523))) (.fork (.fork (leaf 108311895646339) (leaf 960700713901814876047806603268)) (.fork (leaf 4473221) (.fork (leaf 4571525) (leaf 78624276406403))))) (.fork (.fork (.fork (leaf 83022322917507) (leaf 91818415939715)) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315)))) (.fork (.fork (leaf 91819355463811) (leaf 109411541508227)) (.fork (leaf 109412615250051) (.fork (leaf 84122371432583) (leaf 92918464454791)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 110510650499207) (leaf 92919001325703)) (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 84122371432581)))) (.fork (.fork (leaf 92918464454789) (leaf 110510650499205)) (.fork (leaf 92919001325701) (.fork (leaf 110511187370117) (leaf 110512261111941))))) (.fork (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261177481) (.fork (leaf 110512261243017) (leaf 88520954880137)))) (.fork (.fork (leaf 101716168220809) (leaf 128106594902153)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 84, 92] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 111610833232003) (leaf 95117487743109)) (.fork (leaf 95118293082253) (.fork (leaf 87420906365063) (leaf 96216999387271)))) (.fork (.fork (leaf 113809185431687) (leaf 96217938927759)) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062))))) (.fork (.fork (.fork (leaf 985462536780692576485103419406) (leaf 985452865374135659451705769998)) (.fork (leaf 114912857825423) (.fork (leaf 4407695) (leaf 4456847)))) (.fork (.fork (leaf 4489615) (leaf 88520417943569)) (.fork (leaf 990414902064898750246514917392) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)) (.fork (leaf 990405230067978467210733617168) (.fork (leaf 990414902064898750246649168008) (leaf 123709085196433)))) (.fork (.fork (leaf 4424081) (leaf 4456849)) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4538769))))) (.fork (.fork (.fork (leaf 4571537) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643)))) (.fork (.fork (leaf 86321931657349) (leaf 99516339658901)) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 117110136316053) (leaf 117110136348821)) (.fork (leaf 117110136283269) (leaf 101716973527189))) (.fork (.fork (leaf 119311307055253) (leaf 134704470073493)) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))))) (.fork (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 101717107744919) (.fork (leaf 119311441272983) (leaf 88520954929301)))) (.fork (.fork (leaf 88520954929289) (leaf 88520954814489)) (.fork (leaf 119307280392217) (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 90, 92] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 106, 108] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 91, 92] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [80, 68, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [68, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240)) (.fork (leaf 1010224359954776731096469012504) (.fork (leaf 1010214688548219814063071363096) (leaf 1010224360840251973481320841352)))) (.fork (.fork (leaf 123709622067353) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393))))) (.fork (.fork (.fork (leaf 4538777) (leaf 4571545)) (.fork (leaf 87421711769627) (.fork (leaf 102814874558491) (leaf 120407060602907)))) (.fork (.fork (leaf 120407194820635) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 108] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4571547) (.fork (leaf 121506572230805) (leaf 1020129090227928585098253926428)))) (.fork (.fork (leaf 4440477) (leaf 88521357615247)) (.fork (leaf 87421577519247) (.fork (leaf 105014032031887) (leaf 122606218076303))))) (.fork (.fork (.fork (leaf 122608365592731) (leaf 106113677910169)) (.fork (leaf 123705863954585) (.fork (leaf 123705863954577) (leaf 123708011454623)))) (.fork (.fork (leaf 106113677893785) (leaf 123705863938201)) (.fork (leaf 123705863938193) (.fork (leaf 123708011454621) (leaf 106113677861009)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123705863905425) (leaf 123708011454617)) (.fork (leaf 123708011454609) (.fork (leaf 141302345244833) (leaf 124805644050563)))) (.fork (.fork (leaf 124805778268291) (leaf 124806583574659)) (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437))))) (.fork (.fork (.fork (leaf 99517413499013) (leaf 100617059377319)) (.fork (leaf 96218610196615) (.fork (leaf 100616656707719) (leaf 127005875314855)))) (.fork (.fork (leaf 127004935774343) (leaf 127005875364007)) (.fork (leaf 1044890912811712427400822308902) (.fork (leaf 101717107876007) (leaf 105015642808487)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 67, 115, 19] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4456871) (leaf 128105521160359)) (.fork (leaf 128104447402121) (leaf 128105521160329))) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792)) (.fork (leaf 1049843277800703140339202981928) (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168))))) (.fork (.fork (.fork (leaf 1049828770395719859609753681960) (leaf 4424105)) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))) (.fork (.fork (leaf 4555177) (leaf 4571561)) (.fork (leaf 102816082665643) (.fork (leaf 129204361732267) (leaf 1054795642494563965795006758954)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 92, 116] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4489643) (leaf 97318390292525)) (.fork (leaf 95119232770093) (.fork (leaf 103915460059181) (leaf 95119232573485)))) (.fork (.fork (leaf 130303739125805) (leaf 97318390243373)) (.fork (leaf 103915728511021) (.fork (leaf 97318390046765) (leaf 130304007577645))))) (.fork (.fork (.fork (leaf 103915460010029) (leaf 95118829920301)) (.fork (leaf 130303739076653) (.fork (leaf 103915459813421) (leaf 130304812884013)))) (.fork (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172)) (.fork (leaf 4571565) (.fork (leaf 131403384938639) (leaf 1064700371882245078263190896686)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)) (.fork (leaf 1064700371365736244199323451438) (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)))) (.fork (.fork (leaf 1064700371882249584611865968782) (leaf 4407727)) (.fork (leaf 4489647) (.fork (leaf 97318524526761) (leaf 106114751783085))))) (.fork (.fork (.fork (leaf 97318524526737) (leaf 132503030849709)) (.fork (leaf 106114751766697) (.fork (leaf 97318390276241) (leaf 132503030833321)))) (.fork (.fork (leaf 106114751766673) (leaf 132504104607917)) (.fork (leaf 132503030833297) (.fork (leaf 102816619602099) (leaf 133602945179827)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 133603213631667) (leaf 133602945163315)) (.fork (leaf 101717107974323) (.fork (leaf 99517816021045) (leaf 1079557465668652625654730358836)))) (.fork (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)) (.fork (leaf 1079557465668652625655670014004) (.fork (leaf 1079540540559590555808458506292) (leaf 4424117))))) (.fork (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4522421) (.fork (leaf 100617327796375) (leaf 105015642742935)))) (.fork (.fork (leaf 135801968320663) (leaf 100616522358839)) (.fork (leaf 1084509830362486425114991837238) (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830141125496230477217846)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 121] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [91, 121, 25] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 83, 75] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [83, 75, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [83, 75, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 1084509830362490931464203714614)) (.fork (leaf 1084509830362490931464203714710) (leaf 106115691389111))) (.fork (.fork (leaf 4407735) (leaf 4456887)) (.fork (leaf 4522423) (.fork (leaf 4555191) (leaf 106115288719541))))) (.fork (.fork (.fork (leaf 101717107974313) (leaf 101717107974297)) (.fork (leaf 106115288719529) (.fork (leaf 106115288719513) (leaf 101717107875993)))) (.fork (.fork (leaf 106115288703145) (leaf 106115288703129)) (.fork (leaf 101716973658265) (.fork (leaf 106115288604825) (leaf 106115557187757)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 123] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 76] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 103916399665325) (leaf 106115557138605)) (.fork (leaf 106115557073053) (.fork (leaf 103915996946589) (leaf 139100905971885)))) (.fork (.fork (leaf 140200686117051) (leaf 140200686117047)) (.fork (leaf 140200686117039) (.fork (leaf 140200551866543) (leaf 140200551833775))))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 1109271653573446052925511303232)) (.fork (leaf 1109271653573455060124766044224) (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688)))) (.fork (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264)) (.fork (leaf 4424129) (.fork (leaf 4489665) (leaf 4571585)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 87, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124807926014083) (leaf 124808194449539))) (.fork (.fork (leaf 124808731320451) (leaf 125908377215173)) (.fork (leaf 117111478853765) (.fork (leaf 125908377182341) (leaf 1119166712108040132263515553860))))) (.fork (.fork (.fork (leaf 1119166711812874212685653246020) (leaf 1119166712108040133912984830020)) (.fork (leaf 4473285) (.fork (leaf 4587973) (leaf 113812943986823)))) (.fork (.fork (leaf 1124119076801887445271303995462) (leaf 1124119076801860423673539772486)) (.fork (leaf 1124119076506712518494186946630) (.fork (leaf 114912858284231) (leaf 4407751)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [106, 114, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 114, 34] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4506055) (leaf 4587975)) (.fork (leaf 1129071441495734758279226654792) (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 132506789224649)) (.fork (leaf 4424137) (.fork (leaf 4473289) (leaf 4538825))))) (.fork (.fork (.fork (leaf 4587977) (leaf 1134023806189555049689116655690)) (.fork (leaf 4587979) (.fork (leaf 131406606491847) (leaf 1143928535577249675704961974350)))) (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 1143928535577249675705230868558)) (.fork (leaf 123709085573321) (.fork (leaf 132505178595529) (leaf 114912858284177)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 119] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132506252353743) (leaf 123709085573265)) (.fork (leaf 132505178595473) (leaf 132506252353737))) (.fork (.fork (leaf 123709085524113) (leaf 132505178546321)) (.fork (leaf 132506252353681) (.fork (leaf 141303419248849) (leaf 1153833264669805403740172337234))))) (.fork (.fork (.fork (leaf 4473299) (leaf 4522451)) (.fork (leaf 4587987) (.fork (leaf 134704470204565) (leaf 1158785629363652716748094996564)))) (.fork (.fork (leaf 1158785629216065251710269030484) (leaf 1158785629363652716749034520660)) (.fork (leaf 1158778375661147563935220793428) (.fork (leaf 1158785629363652716749034913876) (leaf 123709890961621)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [104, 112, 120, 128] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [98, 122, 74] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1163737994057491022556762914902) (leaf 1163737994057491022557568221270)) (.fork (leaf 123710025179351) (.fork (leaf 4407767) (leaf 123709622509781)))) (.fork (.fork (leaf 119311441764505) (leaf 123709622509769)) (.fork (leaf 123709622509721) (.fork (leaf 123709622493385) (leaf 123709622493337))))) (.fork (.fork (.fork (leaf 119311307448473) (leaf 123709622395033)) (.fork (leaf 136904298930329) (.fork (leaf 122610379350171) (leaf 123709890978005)))) (.fork (.fork (leaf 123709890928797) (leaf 1178595087880760525202285363292)) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4522461)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123710025195727) (leaf 140202833862875)) (.fork (leaf 140202833862871) (.fork (leaf 140202833862863) (leaf 140202833862815)))) (.fork (.fork (leaf 141304358772959) (leaf 123710025113761)) (.fork (leaf 123709890896033) (.fork (leaf 141302345474209) (leaf 141302345375905))))) (.fork (.fork (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952)) (.fork (leaf 1188499817268455153417153937504) (.fork (leaf 1188499817268455153417690808416) (leaf 1188490447982663666200514658400)))) (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 4424161)) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [111, 112, 127, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 104, 80] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 104, 80] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 128, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [104, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4563499) (leaf 4588001)) (.fork (leaf 127008828317795) (.fork (leaf 127008828055651) (leaf 1193447346517305449837751713954)))) (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235))))) (.fork (.fork (.fork (leaf 4588003) (leaf 134705812644067)) (.fork (leaf 128108474425541) (.fork (leaf 134705544192197) (leaf 1198399711211152762293703704676)))) (.fork (.fork (leaf 4424165) (leaf 131407277777123)) (.fork (leaf 127008828350631) (.fork (leaf 132506789404873) (leaf 132506789404841)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 128108608430249) (leaf 132506789388489)) (.fork (leaf 132506789388457) (leaf 128108474212521))) (.fork (.fork (leaf 132506789159081) (leaf 1208304440340565946931072008296)) (.fork (leaf 1208304440598833875863278780520) (.fork (leaf 4424169) (leaf 4473321))))) (.fork (.fork (.fork (leaf 132507057873069) (leaf 132507057823917)) (.fork (leaf 139104396091565) (.fork (leaf 140203907735787) (leaf 132507192090831)))) (.fork (.fork (leaf 132507192090799) (leaf 140203907735783)) (.fork (leaf 132507192058063) (.fork (leaf 132507192058031) (leaf 140203907735759)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140203907735727) (leaf 132507191861423)) (.fork (leaf 140203773485263) (.fork (leaf 140203773485231) (leaf 140203773452495)))) (.fork (.fork (leaf 140203773255855) (leaf 141304358904047)) (.fork (leaf 132507192107241) (.fork (leaf 132507192074449) (leaf 1228113899115946189564484649072))))) (.fork (.fork (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)) (.fork (leaf 1228109365533442170262822191216) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)))) (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4530727)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 127, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 127, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 103] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [119, 120, 127, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4555249) (leaf 4588017)) (.fork (leaf 135806129692899) (.fork (leaf 138005152948451) (leaf 134706483716275)))) (.fork (.fork (leaf 138005287166179) (leaf 134706483601589)) (.fork (leaf 134705544077493) (.fork (leaf 1238016210762704572061983342708) (leaf 1238016210762704572061983604852))))) (.fork (.fork (.fork (leaf 4424181) (leaf 4588021)) (.fork (leaf 140204310421687) (.fork (leaf 135805995245751) (leaf 140204310323415)))) (.fork (.fork (leaf 140204310323383) (leaf 140204310192311)) (.fork (leaf 4497955) (.fork (leaf 140204578857179) (leaf 140204578857147)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 89] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 90, 58] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 107, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 107] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 93] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140204578857083) (leaf 140204578791643)) (.fork (leaf 140204578791611) (.fork (leaf 140204578791547) (leaf 140204578660475)))) (.fork (.fork (leaf 140204578398331) (leaf 4465183)) (.fork (leaf 141304358756543) (.fork (leaf 140204578889967) (leaf 140204578824415))))) (.fork (.fork (.fork (leaf 140204578824383) (leaf 140204310388959)) (.fork (leaf 140203773386943) (.fork (leaf 1262776220732490710621275799678) (leaf 4407807)))) (.fork (.fork (leaf 4432411) (leaf 4489727)) (.fork (leaf 4522495) (.fork (leaf 141304358904033) (leaf 141304358904001)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [128, 111, 95] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 119, 111] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [119, 111, 95] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 141304358772929) (leaf 141304224686305)) (.fork (leaf 141303419248833) (leaf 1089541))) (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1155085) (.fork (leaf 1171471) (leaf 1220629))))) (.fork (.fork (.fork (leaf 1237015) (leaf 1286173)) (.fork (leaf 1318945) (.fork (leaf 1351717) (leaf 1368103)))) (.fork (.fork (leaf 1400875) (leaf 1450033)) (.fork (leaf 1515577) (.fork (leaf 1531963) (leaf 1548349)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 5 (by decide)),⟨(Wedge.Fifth.gone h fit 6 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 13 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 15 (by decide)),⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 20 (by decide)),(Wedge.Fifth.gone h fit 23 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 27 (by decide)),⟨(Wedge.Fifth.gone h fit 28 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1564735) (leaf 1581121)) (.fork (leaf 1597507) (.fork (leaf 1613893) (leaf 1630279)))) (.fork (.fork (leaf 1646665) (leaf 1663051)) (.fork (leaf 1679437) (.fork (leaf 1695823) (leaf 1712209))))) (.fork (.fork (.fork (leaf 1728595) (leaf 1777753)) (.fork (leaf 1810525) (.fork (leaf 1826911) (leaf 1843297)))) (.fork (.fork (leaf 1876069) (leaf 1908841)) (.fork (leaf 1941613) (.fork (leaf 1957999) (leaf 1990771)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 31 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 32 (by decide)),⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 35 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 37 (by decide)),⟨(Wedge.Fifth.gone h fit 38 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 40 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 45 (by decide)),⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 47 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 53 (by decide)),⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 56 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2039929) (.fork (leaf 2072701) (leaf 2089087)))) (.fork (.fork (leaf 2105473) (leaf 84122370514961)) (.fork (leaf 137998441078801) (.fork (leaf 98416558759961) (leaf 99517546799151))))) (.fork (.fork (.fork (leaf 138000454344751) (leaf 138000722780211)) (.fork (leaf 138000856997941) (.fork (leaf 138000991215671) (leaf 138003004481621)))) (.fork (.fork (leaf 138003138699351) (leaf 9663807499)) (.fork (leaf 9664815120) (.fork (leaf 1204235) (leaf 11274616843)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 59 (by decide)),⟨(Wedge.Fifth.gone h fit 61 (by decide)),(Wedge.Fifth.gone h fit 62 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 7 11 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 11 24 (by decide)),(uniqueC h sub rfl (by decide) 22 25 (by decide))⟩⟩⟩⟩,⟨⟨⟨(uniqueC h sub rfl (by decide) 22 60 (by decide)),(uniqueC h sub rfl (by decide) 24 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 25 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 26 60 (by decide)),(uniqueC h sub rfl (by decide) 41 60 (by decide))⟩⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 42 60 (by decide)),(jointC h 4 0 7 0 (by decide))⟩,⟨(jointC h 4 1 7 0 (by decide)),⟨(jointC h 4 0 8 1 (by decide)),(jointC h 4 0 19 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 11275427880) (leaf 11678081070)) (.fork (leaf 12080021515) (.fork (leaf 12885426187) (leaf 12886040640)))) (.fork (.fork (leaf 13422362635) (leaf 13422911560)) (.fork (leaf 13825064971) (.fork (leaf 13825564750) (leaf 14227767307))))) (.fork (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 9866182672) (.fork (leaf 9663963152) (leaf 10939924496)))) (.fork (.fork (leaf 92368640737296) (leaf 95667175669776)) (.fork (leaf 98965710602256) (.fork (leaf 105562780467216) (leaf 9664225296)))))) :=
  ⟨⟨⟨⟨(jointC h 4 1 19 0 (by decide)),(jointC h 4 1 22 0 (by decide))⟩,⟨(jointC h 4 0 25 0 (by decide)),⟨(jointC h 4 0 31 0 (by decide)),(jointC h 4 1 31 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 35 0 (by decide)),(jointC h 4 1 35 0 (by decide))⟩,⟨(jointC h 4 0 38 0 (by decide)),⟨(jointC h 4 1 38 0 (by decide)),(jointC h 4 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 0 55 0 (by decide)),(jointC h 4 1 55 0 (by decide))⟩,⟨(jointC h 7 0 8 1 (by decide)),⟨(jointC h 7 0 16 0 (by decide)),(jointC h 7 0 16 1 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 19 0 (by decide)),(jointC h 7 0 22 0 (by decide))⟩,⟨(jointC h 7 0 25 0 (by decide)),⟨(jointC h 7 0 31 0 (by decide)),(jointC h 7 0 32 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13087408144) (leaf 109960827043856)) (.fork (leaf 113259361976336) (leaf 116557896908816))) (.fork (.fork (leaf 117657408552976) (leaf 131951059927056)) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11275493416))))) (.fork (.fork (.fork (leaf 11678146606) (leaf 12080799796)) (.fork (leaf 12886106176) (.fork (leaf 1204291) (leaf 1597587)))) (.fork (.fork (leaf 13422977096) (leaf 13825630286)) (.fork (leaf 14228283476) (.fork (leaf 14362501206) (leaf 16107331696)))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 32 1 (by decide)),(jointC h 7 0 35 0 (by decide))⟩,⟨(jointC h 7 0 38 0 (by decide)),(jointC h 7 0 41 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 42 0 (by decide)),(jointC h 7 0 55 0 (by decide))⟩,⟨(jointC h 8 1 16 0 (by decide)),⟨(jointC h 8 1 16 1 (by decide)),(jointC h 8 1 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 8 1 22 0 (by decide)),(jointC h 8 1 25 0 (by decide))⟩,⟨(jointC h 8 1 31 0 (by decide)),⟨(jointC h 8 1 32 0 (by decide)),(jointC h 8 1 32 1 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 35 0 (by decide)),(jointC h 8 1 38 0 (by decide))⟩,⟨(jointC h 8 1 41 0 (by decide)),⟨(jointC h 8 1 42 0 (by decide)),(jointC h 8 1 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 11274616867) (leaf 11275624488)) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868)))) (.fork (.fork (leaf 12885426211) (leaf 12886237248)) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168))))) (.fork (.fork (.fork (leaf 13825064995) (leaf 13825761358)) (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 16107044899)))) (.fork (.fork (leaf 16107462768) (leaf 95668786282536)) (.fork (leaf 98967321215016) (.fork (leaf 105564391079976) (leaf 11274838056)))))) :=
  ⟨⟨⟨⟨(jointC h 16 0 19 0 (by decide)),(jointC h 16 1 19 0 (by decide))⟩,⟨(jointC h 16 1 22 0 (by decide)),⟨(jointC h 16 0 25 0 (by decide)),(jointC h 16 1 25 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 0 31 0 (by decide)),(jointC h 16 1 31 0 (by decide))⟩,⟨(jointC h 16 1 32 0 (by decide)),⟨(jointC h 16 0 35 0 (by decide)),(jointC h 16 1 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 16 0 38 0 (by decide)),(jointC h 16 1 38 0 (by decide))⟩,⟨(jointC h 16 0 41 0 (by decide)),⟨(jointC h 16 1 41 0 (by decide)),(jointC h 16 0 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 1 55 0 (by decide)),(jointC h 19 0 22 0 (by decide))⟩,⟨(jointC h 19 0 25 0 (by decide)),⟨(jointC h 19 0 31 0 (by decide)),(jointC h 19 0 32 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13087604776) (leaf 109962437656616)) (.fork (leaf 113260972589096) (.fork (leaf 116559507521576) (leaf 117659019165736)))) (.fork (.fork (leaf 131952670539816) (leaf 98967723868206)) (.fork (leaf 105564793733166) (.fork (leaf 11677491246) (leaf 13087653934))))) (.fork (.fork (.fork (leaf 109962840309806) (leaf 113261375242286)) (.fork (leaf 116559910174766) (.fork (leaf 131953073193006) (leaf 105565196386356)))) (.fork (.fork (leaf 12080144436) (leaf 13087703092)) (.fork (leaf 109963242962996) (.fork (leaf 113261777895476) (leaf 116560312827956)))))) :=
  ⟨⟨⟨⟨(jointC h 19 0 32 1 (by decide)),(jointC h 19 0 35 0 (by decide))⟩,⟨(jointC h 19 0 38 0 (by decide)),⟨(jointC h 19 0 41 0 (by decide)),(jointC h 19 0 42 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 19 0 55 0 (by decide)),(jointC h 22 0 25 0 (by decide))⟩,⟨(jointC h 22 0 31 0 (by decide)),⟨(jointC h 22 0 32 0 (by decide)),(jointC h 22 0 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 22 0 35 0 (by decide)),(jointC h 22 0 38 0 (by decide))⟩,⟨(jointC h 22 0 41 0 (by decide)),⟨(jointC h 22 0 55 0 (by decide)),(jointC h 25 0 31 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 25 0 32 0 (by decide)),(jointC h 25 0 32 1 (by decide))⟩,⟨(jointC h 25 0 35 0 (by decide)),⟨(jointC h 25 0 38 0 (by decide)),(jointC h 25 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 117659824472116) (leaf 131953475846196)) (.fork (leaf 12885450816) (.fork (leaf 13087801408) (leaf 109964048269376)))) (.fork (.fork (leaf 113262583201856) (leaf 116561118134336)) (.fork (leaf 117660629778496) (.fork (leaf 131954281152576) (leaf 13422362691))))) (.fork (.fork (.fork (leaf 13423370312) (leaf 13825065027)) (.fork (leaf 13826023502) (.fork (leaf 14227767363) (leaf 14228676692)))) (.fork (.fork (leaf 14362001475) (leaf 14362894422)) (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 113263120072776)))))) :=
  ⟨⟨⟨⟨(jointC h 25 0 42 0 (by decide)),(jointC h 25 0 55 0 (by decide))⟩,⟨(jointC h 31 0 32 0 (by decide)),⟨(jointC h 31 0 32 1 (by decide)),(jointC h 31 0 35 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 31 0 38 0 (by decide)),(jointC h 31 0 41 0 (by decide))⟩,⟨(jointC h 31 0 42 0 (by decide)),⟨(jointC h 31 0 55 0 (by decide)),(jointC h 32 0 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 32 1 35 0 (by decide)),(jointC h 32 0 38 0 (by decide))⟩,⟨(jointC h 32 1 38 0 (by decide)),⟨(jointC h 32 0 41 0 (by decide)),(jointC h 32 1 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 0 42 0 (by decide)),(jointC h 32 1 42 0 (by decide))⟩,⟨(jointC h 32 0 55 0 (by decide)),⟨(jointC h 32 1 55 0 (by decide)),(jointC h 35 0 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 116561655005256) (leaf 117661166649416)) (.fork (leaf 131954818023496) (leaf 116562057658446))) (.fork (.fork (leaf 117661569302606) (leaf 131955220676686)) (.fork (leaf 131955623329876) (.fork (leaf 131955757547606) (leaf 2236427))))) (.fork (.fork (.fork (leaf 2236555) (leaf 2482187)) (.fork (leaf 2629643) (.fork (leaf 2629771) (leaf 2695179)))) (.fork (.fork (leaf 2695307) (leaf 2727947)) (.fork (leaf 3088395) (.fork (leaf 3121163) (leaf 3285003)))))) :=
  ⟨⟨⟨⟨(jointC h 35 0 41 0 (by decide)),(jointC h 35 0 42 0 (by decide))⟩,⟨(jointC h 35 0 55 0 (by decide)),(jointC h 38 0 41 0 (by decide))⟩⟩,⟨⟨(jointC h 38 0 42 0 (by decide)),(jointC h 38 0 55 0 (by decide))⟩,⟨(jointC h 41 0 55 0 (by decide)),⟨(jointC h 42 0 55 0 (by decide)),(endpointC h 4 0 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 7 0 (by decide)),(endpointC h 4 0 22 0 (by decide))⟩,⟨(endpointC h 4 0 31 0 (by decide)),⟨(endpointC h 4 1 31 0 (by decide)),(endpointC h 4 0 35 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 35 0 (by decide)),(endpointC h 4 0 37 0 (by decide))⟩,⟨(endpointC h 4 0 59 0 (by decide)),⟨(endpointC h 4 0 61 0 (by decide)),(endpointC h 4 0 7 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3285131) (leaf 3350539)) (.fork (leaf 3350667) (.fork (leaf 3481611) (leaf 3481739)))) (.fork (.fork (leaf 3530891) (leaf 3580043)) (.fork (leaf 3678347) (.fork (leaf 3743883) (leaf 3793035))))) (.fork (.fork (.fork (leaf 3940363) (leaf 3940491)) (.fork (leaf 4071563) (.fork (leaf 21543125008) (leaf 22079995920)))) (.fork (.fork (leaf 22482649104) (leaf 25301221392)) (.fork (leaf 25569656848) (.fork (leaf 27448705040) (leaf 28522446864)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 7 1 (by decide)),(endpointC h 4 0 11 1 (by decide))⟩,⟨(endpointC h 4 1 11 1 (by decide)),⟨(endpointC h 4 0 19 1 (by decide)),(endpointC h 4 1 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 22 1 (by decide)),(endpointC h 4 1 25 1 (by decide))⟩,⟨(endpointC h 4 1 31 1 (by decide)),⟨(endpointC h 4 1 35 1 (by decide)),(endpointC h 4 1 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 0 47 1 (by decide)),(endpointC h 4 1 47 1 (by decide))⟩,⟨(endpointC h 4 1 55 1 (by decide)),⟨(endpointC h 7 0 31 0 (by decide)),(endpointC h 7 0 35 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 38 0 (by decide)),(endpointC h 7 0 59 0 (by decide))⟩,⟨(endpointC h 7 0 61 0 (by decide)),⟨(endpointC h 7 0 11 1 (by decide)),(endpointC h 7 0 19 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 28925100048) (leaf 29327753232)) (.fork (leaf 29461970960) (.fork (leaf 30133059600) (leaf 31475236880)))) (.fork (.fork (leaf 31609454608) (leaf 32280543248)) (.fork (leaf 33354285072) (.fork (leaf 34293809168) (leaf 2236563))))) (.fork (.fork (.fork (leaf 2629779) (leaf 3088531)) (.fork (leaf 3121299) (.fork (leaf 3285139) (leaf 3350675)))) (.fork (.fork (leaf 3481747) (leaf 3580051)) (.fork (leaf 3596435) (.fork (leaf 3678355) (leaf 3858579)))))) :=
  ⟨⟨⟨⟨(endpointC h 7 0 22 1 (by decide)),(endpointC h 7 0 25 1 (by decide))⟩,⟨(endpointC h 7 0 26 1 (by decide)),⟨(endpointC h 7 0 31 1 (by decide)),(endpointC h 7 0 41 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 42 1 (by decide)),(endpointC h 7 0 47 1 (by decide))⟩,⟨(endpointC h 7 0 55 1 (by decide)),⟨(endpointC h 7 0 62 1 (by decide)),(endpointC h 8 1 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 31 0 (by decide)),(endpointC h 8 1 59 0 (by decide))⟩,⟨(endpointC h 8 1 61 0 (by decide)),⟨(endpointC h 8 1 7 1 (by decide)),(endpointC h 8 1 11 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 19 1 (by decide)),(endpointC h 8 1 25 1 (by decide))⟩,⟨(endpointC h 8 1 26 1 (by decide)),⟨(endpointC h 8 1 31 1 (by decide)),(endpointC h 8 1 42 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3940499) (leaf 4071571)) (.fork (leaf 2236451) (.fork (leaf 2236579) (leaf 2465827)))) (.fork (.fork (leaf 2482211) (leaf 2629667)) (.fork (leaf 2629795) (.fork (leaf 2695203) (leaf 2695331))))) (.fork (.fork (.fork (leaf 2727971) (leaf 3088419)) (.fork (leaf 3121187) (.fork (leaf 3121315) (leaf 3285155)))) (.fork (.fork (leaf 3350691) (leaf 3481635)) (.fork (leaf 3481763) (.fork (leaf 3530915) (leaf 3580067)))))) :=
  ⟨⟨⟨⟨(endpointC h 8 1 47 1 (by decide)),(endpointC h 8 1 55 1 (by decide))⟩,⟨(endpointC h 16 0 7 0 (by decide)),⟨(endpointC h 16 1 7 0 (by decide)),(endpointC h 16 0 21 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 22 0 (by decide)),(endpointC h 16 0 31 0 (by decide))⟩,⟨(endpointC h 16 1 31 0 (by decide)),⟨(endpointC h 16 0 35 0 (by decide)),(endpointC h 16 1 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 37 0 (by decide)),(endpointC h 16 0 59 0 (by decide))⟩,⟨(endpointC h 16 0 61 0 (by decide)),⟨(endpointC h 16 1 61 0 (by decide)),(endpointC h 16 1 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 11 1 (by decide)),(endpointC h 16 0 19 1 (by decide))⟩,⟨(endpointC h 16 1 19 1 (by decide)),⟨(endpointC h 16 1 22 1 (by decide)),(endpointC h 16 1 25 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3596451) (leaf 3678371)) (.fork (leaf 3743907) (leaf 3940387))) (.fork (.fork (leaf 3940515) (leaf 4071587)) (.fork (leaf 18322096168) (.fork (leaf 20738015272) (leaf 21543321640))))) (.fork (.fork (.fork (leaf 22080192552) (leaf 22348628008)) (.fork (leaf 22482845736) (.fork (leaf 25301418024) (leaf 25569853480)))) (.fork (.fork (leaf 26912030760) (leaf 27448901672)) (.fork (leaf 27717337128) (.fork (leaf 28925296680) (leaf 29327949864)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 26 1 (by decide)),(endpointC h 16 1 31 1 (by decide))⟩,⟨(endpointC h 16 1 35 1 (by decide)),(endpointC h 16 0 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 47 1 (by decide)),(endpointC h 16 1 55 1 (by decide))⟩,⟨(endpointC h 19 0 7 0 (by decide)),⟨(endpointC h 19 0 25 0 (by decide)),(endpointC h 19 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 19 0 35 0 (by decide)),(endpointC h 19 0 37 0 (by decide))⟩,⟨(endpointC h 19 0 38 0 (by decide)),⟨(endpointC h 19 0 59 0 (by decide)),(endpointC h 19 0 61 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 19 0 7 1 (by decide)),(endpointC h 19 0 11 1 (by decide))⟩,⟨(endpointC h 19 0 13 1 (by decide)),⟨(endpointC h 19 0 22 1 (by decide)),(endpointC h 19 0 25 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30133256232) (leaf 30670127144)) (.fork (leaf 32280739880) (.fork (leaf 33354481704) (leaf 18322145326)))) (.fork (.fork (leaf 21543370798) (leaf 22080241710)) (.fork (leaf 25569902638) (.fork (leaf 26912079918) (leaf 27448950830))))) (.fork (.fork (.fork (leaf 28522692654) (leaf 33354530862)) (.fork (leaf 18322194484) (.fork (leaf 20335460404) (leaf 21543419956)))) (.fork (.fork (leaf 22080290868) (leaf 22348726324)) (.fork (leaf 22482944052) (.fork (leaf 25569951796) (leaf 26912129076)))))) :=
  ⟨⟨⟨⟨(endpointC h 19 0 31 1 (by decide)),(endpointC h 19 0 35 1 (by decide))⟩,⟨(endpointC h 19 0 47 1 (by decide)),⟨(endpointC h 19 0 55 1 (by decide)),(endpointC h 22 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 31 0 (by decide)),(endpointC h 22 0 35 0 (by decide))⟩,⟨(endpointC h 22 0 61 0 (by decide)),⟨(endpointC h 22 0 7 1 (by decide)),(endpointC h 22 0 11 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 19 1 (by decide)),(endpointC h 22 0 55 1 (by decide))⟩,⟨(endpointC h 25 0 7 0 (by decide)),⟨(endpointC h 25 0 22 0 (by decide)),(endpointC h 25 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 35 0 (by decide)),(endpointC h 25 0 37 0 (by decide))⟩,⟨(endpointC h 25 0 38 0 (by decide)),⟨(endpointC h 25 0 61 0 (by decide)),(endpointC h 25 0 7 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 27448999988) (leaf 28522741812)) (.fork (leaf 28925394996) (.fork (leaf 32280838196) (leaf 18322292800)))) (.fork (.fork (leaf 21543518272) (leaf 22080389184)) (.fork (leaf 22348824640) (.fork (leaf 22483042368) (leaf 22885695552))))) (.fork (.fork (.fork (leaf 23019913280) (leaf 25570050112)) (.fork (leaf 26912227392) (.fork (leaf 27449098304) (leaf 28522840128)))) (.fork (.fork (leaf 28925493312) (leaf 29328146496)) (.fork (leaf 30670323776) (.fork (leaf 31072976960) (leaf 32280936512)))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 11 1 (by decide)),(endpointC h 25 0 19 1 (by decide))⟩,⟨(endpointC h 25 0 22 1 (by decide)),⟨(endpointC h 25 0 47 1 (by decide)),(endpointC h 31 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 31 0 (by decide)),(endpointC h 31 0 35 0 (by decide))⟩,⟨(endpointC h 31 0 37 0 (by decide)),⟨(endpointC h 31 0 38 0 (by decide)),(endpointC h 31 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 42 0 (by decide)),(endpointC h 31 0 61 0 (by decide))⟩,⟨(endpointC h 31 0 7 1 (by decide)),⟨(endpointC h 31 0 11 1 (by decide)),(endpointC h 31 0 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 22 1 (by decide)),(endpointC h 31 0 25 1 (by decide))⟩,⟨(endpointC h 31 0 35 1 (by decide)),⟨(endpointC h 31 0 38 1 (by decide)),(endpointC h 31 0 47 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33354678336) (leaf 34294202432)) (.fork (leaf 2236483) (.fork (leaf 2236611) (leaf 2482243)))) (.fork (.fork (leaf 2629699) (leaf 2629827)) (.fork (leaf 2695235) (.fork (leaf 2695363) (leaf 2728003))))) (.fork (.fork (.fork (leaf 2744387) (leaf 2793539)) (.fork (leaf 2809923) (.fork (leaf 3088451) (leaf 3121347)))) (.fork (.fork (leaf 3285059) (leaf 3285187)) (.fork (leaf 3350595) (.fork (leaf 3350723) (leaf 3481667)))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 55 1 (by decide)),(endpointC h 31 0 62 1 (by decide))⟩,⟨(endpointC h 32 0 7 0 (by decide)),⟨(endpointC h 32 1 7 0 (by decide)),(endpointC h 32 0 22 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 31 0 (by decide)),(endpointC h 32 1 31 0 (by decide))⟩,⟨(endpointC h 32 0 35 0 (by decide)),⟨(endpointC h 32 1 35 0 (by decide)),(endpointC h 32 0 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 38 0 (by decide)),(endpointC h 32 0 41 0 (by decide))⟩,⟨(endpointC h 32 0 42 0 (by decide)),⟨(endpointC h 32 0 59 0 (by decide)),(endpointC h 32 1 61 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 7 1 (by decide)),(endpointC h 32 1 7 1 (by decide))⟩,⟨(endpointC h 32 0 11 1 (by decide)),⟨(endpointC h 32 1 11 1 (by decide)),(endpointC h 32 0 19 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3481795) (leaf 3530947)) (.fork (leaf 3580099) (leaf 3678403))) (.fork (.fork (leaf 3743939) (leaf 3793091)) (.fork (leaf 3940419) (.fork (leaf 3940547) (leaf 4071491))))) (.fork (.fork (.fork (leaf 4071619) (leaf 18322358344)) (.fork (leaf 20201406536) (.fork (leaf 20738277448) (leaf 21543583816)))) (.fork (.fork (leaf 22080454728) (leaf 22348890184)) (.fork (leaf 22483107912) (.fork (leaf 25301680200) (leaf 25570115656)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 19 1 (by decide)),(endpointC h 32 1 22 1 (by decide))⟩,⟨(endpointC h 32 1 25 1 (by decide)),(endpointC h 32 1 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 35 1 (by decide)),(endpointC h 32 1 38 1 (by decide))⟩,⟨(endpointC h 32 0 47 1 (by decide)),⟨(endpointC h 32 1 47 1 (by decide)),(endpointC h 32 0 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 55 1 (by decide)),(endpointC h 35 0 7 0 (by decide))⟩,⟨(endpointC h 35 0 21 0 (by decide)),⟨(endpointC h 35 0 25 0 (by decide)),(endpointC h 35 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 35 0 (by decide)),(endpointC h 35 0 37 0 (by decide))⟩,⟨(endpointC h 35 0 38 0 (by decide)),⟨(endpointC h 35 0 59 0 (by decide)),(endpointC h 35 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26912292936) (leaf 27449163848)) (.fork (leaf 28522905672) (.fork (leaf 28925558856) (leaf 29328212040)))) (.fork (.fork (leaf 29462429768) (leaf 32281002056)) (.fork (leaf 18322407502) (.fork (leaf 20738326606) (leaf 21543632974))))) (.fork (.fork (.fork (leaf 22080503886) (leaf 22348939342)) (.fork (leaf 25301729358) (.fork (leaf 25570164814) (leaf 26912342094)))) (.fork (.fork (leaf 27449213006) (leaf 28522954830)) (.fork (leaf 28925608014) (.fork (leaf 29328261198) (leaf 30133567566)))))) :=
  ⟨⟨⟨⟨(endpointC h 35 0 7 1 (by decide)),(endpointC h 35 0 11 1 (by decide))⟩,⟨(endpointC h 35 0 19 1 (by decide)),⟨(endpointC h 35 0 22 1 (by decide)),(endpointC h 35 0 25 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 26 1 (by decide)),(endpointC h 35 0 47 1 (by decide))⟩,⟨(endpointC h 38 0 7 0 (by decide)),⟨(endpointC h 38 0 25 0 (by decide)),(endpointC h 38 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 38 0 35 0 (by decide)),(endpointC h 38 0 37 0 (by decide))⟩,⟨(endpointC h 38 0 59 0 (by decide)),⟨(endpointC h 38 0 61 0 (by decide)),(endpointC h 38 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 11 1 (by decide)),(endpointC h 38 0 19 1 (by decide))⟩,⟨(endpointC h 38 0 22 1 (by decide)),⟨(endpointC h 38 0 25 1 (by decide)),(endpointC h 38 0 31 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 31475744846) (leaf 32281051214)) (.fork (leaf 33354793038) (.fork (leaf 18322456660) (leaf 21543682132)))) (.fork (.fork (leaf 22080553044) (leaf 22348988500)) (.fork (leaf 25301778516) (.fork (leaf 26912391252) (leaf 28523003988))))) (.fork (.fork (.fork (leaf 29328310356) (leaf 29462528084)) (.fork (leaf 31073140820) (.fork (leaf 32281100372) (leaf 18322473046)))) (.fork (.fork (leaf 21543698518) (leaf 22080569430)) (.fork (leaf 26912407638) (.fork (leaf 18322686064) (leaf 20201734256)))))) :=
  ⟨⟨⟨⟨(endpointC h 38 0 41 1 (by decide)),(endpointC h 38 0 47 1 (by decide))⟩,⟨(endpointC h 38 0 55 1 (by decide)),⟨(endpointC h 41 0 7 0 (by decide)),(endpointC h 41 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 35 0 (by decide)),(endpointC h 41 0 37 0 (by decide))⟩,⟨(endpointC h 41 0 59 0 (by decide)),⟨(endpointC h 41 0 7 1 (by decide)),(endpointC h 41 0 19 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 25 1 (by decide)),(endpointC h 41 0 26 1 (by decide))⟩,⟨(endpointC h 41 0 38 1 (by decide)),⟨(endpointC h 41 0 47 1 (by decide)),(endpointC h 42 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 31 0 (by decide)),(endpointC h 42 0 35 0 (by decide))⟩,⟨(endpointC h 42 0 7 1 (by decide)),⟨(endpointC h 55 0 7 0 (by decide)),(endpointC h 55 0 21 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 20738605168) (leaf 21543911536)) (.fork (leaf 22080782448) (.fork (leaf 22349217904) (leaf 22483435632)))) (.fork (.fork (leaf 25302007920) (leaf 25570443376)) (.fork (leaf 26912620656) (.fork (leaf 27449491568) (leaf 27717927024))))) (.fork (.fork (.fork (leaf 28523233392) (leaf 28925886576)) (.fork (leaf 29328539760) (.fork (leaf 30133846128) (leaf 30670717040)))) (.fork (.fork (leaf 31073370224) (leaf 31476023408)) (.fork (leaf 32281329776) (.fork (leaf 33355071600) (leaf 34294595696)))))) :=
  ⟨⟨⟨⟨(endpointC h 55 0 25 0 (by decide)),(endpointC h 55 0 31 0 (by decide))⟩,⟨(endpointC h 55 0 35 0 (by decide)),⟨(endpointC h 55 0 37 0 (by decide)),(endpointC h 55 0 38 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 59 0 (by decide)),(endpointC h 55 0 61 0 (by decide))⟩,⟨(endpointC h 55 0 7 1 (by decide)),⟨(endpointC h 55 0 11 1 (by decide)),(endpointC h 55 0 13 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 19 1 (by decide)),(endpointC h 55 0 22 1 (by decide))⟩,⟨(endpointC h 55 0 25 1 (by decide)),⟨(endpointC h 55 0 31 1 (by decide)),(endpointC h 55 0 35 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 38 1 (by decide)),(endpointC h 55 0 41 1 (by decide))⟩,⟨(endpointC h 55 0 47 1 (by decide)),⟨(endpointC h 55 0 55 1 (by decide)),(endpointC h 55 0 62 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72022507954179) (leaf 72022507970563)) (.fork (leaf 638797008801739530532833755139) (leaf 4210947))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251))))) (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4374787) (leaf 4399639)))) (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 37933755179011) (.fork (leaf 37934560485379) (leaf 37935634227203)))))) (.fork (.fork (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4243717)) (.fork (leaf 4276485) (.fork (leaf 8246941245443) (leaf 12644987756547)))) (.fork (.fork (leaf 39033266823171) (leaf 39034206347267)) (.fork (leaf 13745036271623) (.fork (leaf 40133315338247) (leaf 40133852209159))))) (.fork (.fork (.fork (leaf 13745036271621) (leaf 40133315338245)) (.fork (leaf 40133852209157) (.fork (leaf 40133852274697) (leaf 653673446877058986332691415044)))) (.fork (.fork (leaf 18143619719177) (leaf 44535120011273)) (.fork (leaf 4227337) (.fork (leaf 14844279480323) (leaf 14844413698051))))))) (.fork (.fork (.fork (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 24740152582149) (leaf 24740957921293))) (.fork (.fork (leaf 42334217707533) (leaf 42334217674757)) (.fork (leaf 42334217805837) (.fork (leaf 25839664226311) (leaf 43431850270727))))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 43432789811215)) (.fork (leaf 43433863553039) (.fork (leaf 668530540958600925356459376646) (leaf 44535522664463)))) (.fork (.fork (leaf 61028197326863) (leaf 4260111)) (.fork (leaf 79716807745545) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)))))) (.fork (.fork (.fork (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)) (.fork (leaf 673482905652376172523805573128) (.fork (leaf 673482904471784551806394269704) (leaf 4227345)))) (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4374801))))) (.fork (.fork (.fork (leaf 29138736029701) (leaf 46732801155093)) (.fork (leaf 683387635040142857783157604356) (.fork (leaf 683387635040034771392100712452) (leaf 683387633859443150674689409028)))) (.fork (.fork (leaf 4227349) (leaf 4243733)) (.fork (leaf 4276501) (.fork (leaf 688339998553290462583100424198) (leaf 4210967)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260119) (leaf 4276503)) (.fork (leaf 18143619768341) (leaf 84114854322197))) (.fork (.fork (leaf 84118612418581) (leaf 84114854322185)) (.fork (leaf 84118612484121) (.fork (leaf 35737953378329) (leaf 698225385127853240133640929290))))) (.fork (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043)))) (.fork (.fork (leaf 4374811) (leaf 51129505521691)) (.fork (leaf 703197093815532109814848192524) (.fork (leaf 4243741) (leaf 4325661)))))) (.fork (.fork (.fork (.fork (leaf 18144022454295) (leaf 34636831121435)) (.fork (leaf 34636696870935) (.fork (leaf 34636696870927) (leaf 52231030431771)))) (.fork (.fork (leaf 35736342749209) (leaf 35736342749201)) (.fork (leaf 35736342732825) (.fork (leaf 35736342732817) (leaf 35736342700049))))) (.fork (.fork (.fork (leaf 53330676293649) (leaf 713101823203087120943374598160)) (.fork (leaf 4227361) (.fork (leaf 4292897) (leaf 4342049)))) (.fork (.fork (leaf 54428308889603) (leaf 54428711542787)) (.fork (leaf 54429248413699) (.fork (leaf 29140078338053) (leaf 55528894341157))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55528357404677) (leaf 723006552590849304252500951044)) (.fork (leaf 4243749) (.fork (leaf 4358437) (leaf 4374821)))) (.fork (.fork (leaf 32438747504683) (leaf 737863646672391243276268879882)) (.fork (leaf 4358443) (.fork (leaf 95111849812011) (leaf 95111044505637))))) (.fork (.fork (.fork (leaf 95111849844781) (leaf 95111044505613)) (.fork (leaf 95115071070253) (.fork (leaf 95111849812005) (leaf 95111849811981)))) (.fork (.fork (leaf 95115071168557) (leaf 95115071037453)) (.fork (leaf 742796666782183246296282071052) (.fork (leaf 4292909) (leaf 4309293)))))) (.fork (.fork (.fork (.fork (leaf 4358445) (leaf 34637770743823)) (.fork (leaf 747768376060085868192602603534) (.fork (leaf 747768374289135386171611070478) (leaf 4210991)))) (.fork (.fork (leaf 4358447) (leaf 35737416622125)) (.fork (leaf 26941189365777) (.fork (leaf 35737416605713) (leaf 757673105447744466510940487698))))) (.fork (.fork (.fork (leaf 4210995) (leaf 4276531)) (.fork (leaf 4358451) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141573763470884896788)))) (.fork (.fork (leaf 762625470141591779518863261716) (leaf 762625470141591779518863261732)) (.fork (leaf 762606125262424593148619816980) (.fork (leaf 4243765) (leaf 65425170161715))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100613300412471) (leaf 66528439902263)) (.fork (leaf 35737953558581) (leaf 66524279136309))) (.fork (.fork (leaf 66524816023607) (leaf 66524279136281)) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 66524279119897))))) (.fork (.fork (.fork (leaf 66524816023577) (leaf 70926620696633)) (.fork (leaf 34638576115739) (.fork (leaf 34638576050203) (leaf 67624193450011)))) (.fork (.fork (leaf 67623924949019) (leaf 67623924883483)) (.fork (leaf 35738222026797) (.fork (leaf 35738221977645) (leaf 35738221912093)))))) (.fork (.fork (.fork (.fork (leaf 68723839311917) (leaf 68723570810925)) (.fork (leaf 68723570745373) (.fork (leaf 35738356244535) (leaf 35738356244527)))) (.fork (.fork (leaf 35738356211759) (leaf 35738356146207)) (.fork (leaf 787387293610796814962434359326) (.fork (leaf 4292927) (leaf 4358463))))) (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)) (.fork (leaf 792339658304644129070137081888) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)))) (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4358465) (leaf 4399639)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))) (.fork (.fork (leaf 54431396159491) (leaf 46734412161093)) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55530236715013))))) (.fork (.fork (.fork (leaf 802244386511814691661852196868) (leaf 44535388905541)) (.fork (leaf 51132995575877) (.fork (leaf 4309317) (leaf 47834058006599)))) (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 44535523123271)))))) (.fork (.fork (.fork (.fork (leaf 48934106505287) (leaf 52232641437767)) (.fork (leaf 48933166964805) (.fork (leaf 48933166948361) (leaf 57729259970569)))) (.fork (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)) (.fork (leaf 812149115899509316028228730888) (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208))))) (.fork (.fork (.fork (leaf 812149115899509319876720771140) (leaf 66527500640329)) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553)))) (.fork (.fork (leaf 4309321) (leaf 4342089)) (.fork (leaf 4391241) (.fork (leaf 50033081294923) (leaf 58829174317131)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 817101480593356630685620125706) (leaf 44535523156043)) (.fork (leaf 4211019) (leaf 4292939))) (.fork (.fork (leaf 51132458688581) (leaf 822053845287203943693542785036)) (.fork (leaf 822053845287203942044074016780) (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828))))) (.fork (.fork (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244)) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4292941)))) (.fork (.fork (leaf 4309325) (leaf 4342093)) (.fork (leaf 4391245) (.fork (leaf 43435743043599) (leaf 827006209981051255051862458382)))))) (.fork (.fork (.fork (.fork (leaf 827006209981051255601953816590) (leaf 827006209390692394298373619726)) (.fork (leaf 827006209981051255601953849414) (.fork (leaf 4211023) (leaf 44535523156041)))) (.fork (.fork (leaf 44535523155985) (leaf 44535523123217)) (.fork (leaf 44535388905489) (.fork (leaf 50033618231379) (leaf 836910939368709853920291733522))))) (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 4211027)) (.fork (leaf 4325715) (.fork (leaf 4391251) (leaf 841863304062557166928214392852)))) (.fork (.fork (leaf 841863304062539150880236142612) (leaf 841863303177095435342177665044)) (.fork (leaf 841863304062557166928214507588) (.fork (leaf 68727329235029) (leaf 4342101))))))) (.fork (.fork (.fork (.fork (.fork (leaf 846815668756404478286534066198) (leaf 846815668756404478836625424406)) (.fork (leaf 846815668756377456688769843222) (.fork (leaf 846815668756404478836625522710) (leaf 846815667870933741150711365654)))) (.fork (.fork (leaf 846815668756404478836625522758) (leaf 66528440164439)) (.fork (leaf 4211031) (.fork (leaf 48934106603593) (leaf 66526426882133))))) (.fork (.fork (.fork (leaf 66526426882121) (leaf 48934106505241)) (.fork (leaf 66526426882073) (.fork (leaf 66526426865737) (leaf 48933972287513)))) (.fork (.fork (leaf 66526426865689) (leaf 66526426767385)) (.fork (leaf 851768032564776548909739212824) (.fork (leaf 4260185) (leaf 4391257)))))) (.fork (.fork (.fork (.fork (leaf 67626206978075) (leaf 67626341195803)) (.fork (leaf 67626072694811) (.fork (leaf 67626072629275) (leaf 51133398294605)))) (.fork (.fork (leaf 68725718605909) (leaf 68725718605901)) (.fork (leaf 68725987057749) (.fork (leaf 68725987057741) (leaf 68725718556749))))) (.fork (.fork (.fork (leaf 68725718491165) (leaf 866625127531766708720460546078)) (.fork (leaf 4211039) (.fork (leaf 53332555800609) (leaf 4366867)))) (.fork (.fork (leaf 124801751228515) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 4391267)) (.fork (leaf 57731139264549) (leaf 881482221023039860632889884708))) (.fork (.fork (leaf 4391269) (leaf 61029942616163)) (.fork (leaf 57731273482311) (.fork (leaf 66527500755017) (leaf 66527500738633))))) (.fork (.fork (.fork (leaf 891386950115555052973120356392) (leaf 4358505)) (.fork (leaf 67627146567755) (.fork (leaf 59930564993069) (leaf 68726792429613)))) (.fork (.fork (leaf 59930162339885) (leaf 68726792233005)) (.fork (leaf 4334095) (.fork (leaf 65428794531939) (leaf 67627952005219)))))) (.fork (.fork (.fork (.fork (leaf 65428660183123) (leaf 67627683438675)) (.fork (leaf 67627683438643) (.fork (leaf 68727597867123) (leaf 68727597867109)))) (.fork (.fork (leaf 68727597867093) (leaf 68727597867061)) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329169461))))) (.fork (.fork (.fork (leaf 70926889590901) (leaf 66528440377431)) (.fork (leaf 66528440377399) (.fork (leaf 66528440279127) (leaf 66528440279095)))) (.fork (.fork (leaf 66528440148023) (leaf 926053502972486242928262037558)) (.fork (leaf 4260215) (.fork (leaf 4358519) (leaf 66528440393785))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528306077753) (leaf 66528305946681)) (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664))) (.fork (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032)) (.fork (leaf 931005867666333557036501762104) (.fork (leaf 931005867666333557036501762136) (leaf 4227449))))) (.fork (.fork (.fork (leaf 4276601) (leaf 4301323)) (.fork (leaf 4358521) (.fork (leaf 137997233135739) (leaf 68727732068443)))) (.fork (.fork (leaf 68727732068411) (leaf 137997098901619)) (.fork (leaf 68727732002907) (.fork (leaf 68727732002875) (leaf 137997098901611)))))) (.fork (.fork (.fork (.fork (leaf 137997098901595) (leaf 137997098901563)) (.fork (leaf 68727732084829) (.fork (leaf 940910596906454227163330347068) (leaf 4227453)))) (.fork (.fork (leaf 4243837) (leaf 4268551)) (.fork (leaf 4292989) (.fork (leaf 4325757) (leaf 4358525))))) (.fork (.fork (.fork (leaf 69827243728959) (leaf 4235779)) (.fork (leaf 70926889590849) (.fork (leaf 70926620958785) (leaf 74225961426947)))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4473219)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4505987) (leaf 4538755)) (.fork (leaf 4563499) (leaf 4571523))) (.fork (.fork (leaf 108311895646339) (leaf 960700713901814876047806603268)) (.fork (leaf 4473221) (.fork (leaf 4571525) (leaf 78624276406403))))) (.fork (.fork (.fork (leaf 83022322917507) (leaf 91818415939715)) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315)))) (.fork (.fork (leaf 91819355463811) (leaf 109411541508227)) (.fork (leaf 109412615250051) (.fork (leaf 84122371432583) (leaf 92918464454791)))))) (.fork (.fork (.fork (.fork (leaf 110510650499207) (leaf 92919001325703)) (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 84122371432581)))) (.fork (.fork (leaf 92918464454789) (leaf 110510650499205)) (.fork (leaf 92919001325701) (.fork (leaf 110511187370117) (leaf 110512261111941))))) (.fork (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261177481) (.fork (leaf 110512261243017) (leaf 88520954880137)))) (.fork (.fork (leaf 101716168220809) (leaf 128106594902153)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587))))))) (.fork (.fork (.fork (.fork (.fork (leaf 111610833232003) (leaf 95117487743109)) (.fork (leaf 95118293082253) (.fork (leaf 87420906365063) (leaf 96216999387271)))) (.fork (.fork (leaf 113809185431687) (leaf 96217938927759)) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062))))) (.fork (.fork (.fork (leaf 985462536780692576485103419406) (leaf 985452865374135659451705769998)) (.fork (leaf 114912857825423) (.fork (leaf 4407695) (leaf 4456847)))) (.fork (.fork (leaf 4489615) (leaf 88520417943569)) (.fork (leaf 990414902064898750246514917392) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)))))) (.fork (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)) (.fork (leaf 990405230067978467210733617168) (.fork (leaf 990414902064898750246649168008) (leaf 123709085196433)))) (.fork (.fork (leaf 4424081) (leaf 4456849)) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4538769))))) (.fork (.fork (.fork (leaf 4571537) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643)))) (.fork (.fork (leaf 86321931657349) (leaf 99516339658901)) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117110136316053) (leaf 117110136348821)) (.fork (leaf 117110136283269) (leaf 101716973527189))) (.fork (.fork (leaf 119311307055253) (leaf 134704470073493)) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))))) (.fork (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 101717107744919) (.fork (leaf 119311441272983) (leaf 88520954929301)))) (.fork (.fork (leaf 88520954929289) (leaf 88520954814489)) (.fork (leaf 119307280392217) (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936)))))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240)) (.fork (leaf 1010224359954776731096469012504) (.fork (leaf 1010214688548219814063071363096) (leaf 1010224360840251973481320841352)))) (.fork (.fork (leaf 123709622067353) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393))))) (.fork (.fork (.fork (leaf 4538777) (leaf 4571545)) (.fork (leaf 87421711769627) (.fork (leaf 102814874558491) (leaf 120407060602907)))) (.fork (.fork (leaf 120407194820635) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4571547) (.fork (leaf 121506572230805) (leaf 1020129090227928585098253926428)))) (.fork (.fork (leaf 4440477) (leaf 88521357615247)) (.fork (leaf 87421577519247) (.fork (leaf 105014032031887) (leaf 122606218076303))))) (.fork (.fork (.fork (leaf 122608365592731) (leaf 106113677910169)) (.fork (leaf 123705863954585) (.fork (leaf 123705863954577) (leaf 123708011454623)))) (.fork (.fork (leaf 106113677893785) (leaf 123705863938201)) (.fork (leaf 123705863938193) (.fork (leaf 123708011454621) (leaf 106113677861009)))))) (.fork (.fork (.fork (.fork (leaf 123705863905425) (leaf 123708011454617)) (.fork (leaf 123708011454609) (.fork (leaf 141302345244833) (leaf 124805644050563)))) (.fork (.fork (leaf 124805778268291) (leaf 124806583574659)) (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437))))) (.fork (.fork (.fork (leaf 99517413499013) (leaf 100617059377319)) (.fork (leaf 96218610196615) (.fork (leaf 100616656707719) (leaf 127005875314855)))) (.fork (.fork (leaf 127004935774343) (leaf 127005875364007)) (.fork (leaf 1044890912811712427400822308902) (.fork (leaf 101717107876007) (leaf 105015642808487)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456871) (leaf 128105521160359)) (.fork (leaf 128104447402121) (leaf 128105521160329))) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792)) (.fork (leaf 1049843277800703140339202981928) (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168))))) (.fork (.fork (.fork (leaf 1049828770395719859609753681960) (leaf 4424105)) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))) (.fork (.fork (leaf 4555177) (leaf 4571561)) (.fork (leaf 102816082665643) (.fork (leaf 129204361732267) (leaf 1054795642494563965795006758954)))))) (.fork (.fork (.fork (.fork (leaf 4489643) (leaf 97318390292525)) (.fork (leaf 95119232770093) (.fork (leaf 103915460059181) (leaf 95119232573485)))) (.fork (.fork (leaf 130303739125805) (leaf 97318390243373)) (.fork (leaf 103915728511021) (.fork (leaf 97318390046765) (leaf 130304007577645))))) (.fork (.fork (.fork (leaf 103915460010029) (leaf 95118829920301)) (.fork (leaf 130303739076653) (.fork (leaf 103915459813421) (leaf 130304812884013)))) (.fork (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172)) (.fork (leaf 4571565) (.fork (leaf 131403384938639) (leaf 1064700371882245078263190896686))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)) (.fork (leaf 1064700371365736244199323451438) (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)))) (.fork (.fork (leaf 1064700371882249584611865968782) (leaf 4407727)) (.fork (leaf 4489647) (.fork (leaf 97318524526761) (leaf 106114751783085))))) (.fork (.fork (.fork (leaf 97318524526737) (leaf 132503030849709)) (.fork (leaf 106114751766697) (.fork (leaf 97318390276241) (leaf 132503030833321)))) (.fork (.fork (leaf 106114751766673) (leaf 132504104607917)) (.fork (leaf 132503030833297) (.fork (leaf 102816619602099) (leaf 133602945179827)))))) (.fork (.fork (.fork (.fork (leaf 133603213631667) (leaf 133602945163315)) (.fork (leaf 101717107974323) (.fork (leaf 99517816021045) (leaf 1079557465668652625654730358836)))) (.fork (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)) (.fork (leaf 1079557465668652625655670014004) (.fork (leaf 1079540540559590555808458506292) (leaf 4424117))))) (.fork (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4522421) (.fork (leaf 100617327796375) (leaf 105015642742935)))) (.fork (.fork (leaf 135801968320663) (leaf 100616522358839)) (.fork (leaf 1084509830362486425114991837238) (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830141125496230477217846))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 1084509830362490931464203714614)) (.fork (leaf 1084509830362490931464203714710) (leaf 106115691389111))) (.fork (.fork (leaf 4407735) (leaf 4456887)) (.fork (leaf 4522423) (.fork (leaf 4555191) (leaf 106115288719541))))) (.fork (.fork (.fork (leaf 101717107974313) (leaf 101717107974297)) (.fork (leaf 106115288719529) (.fork (leaf 106115288719513) (leaf 101717107875993)))) (.fork (.fork (leaf 106115288703145) (leaf 106115288703129)) (.fork (leaf 101716973658265) (.fork (leaf 106115288604825) (leaf 106115557187757)))))) (.fork (.fork (.fork (.fork (leaf 103916399665325) (leaf 106115557138605)) (.fork (leaf 106115557073053) (.fork (leaf 103915996946589) (leaf 139100905971885)))) (.fork (.fork (leaf 140200686117051) (leaf 140200686117047)) (.fork (leaf 140200686117039) (.fork (leaf 140200551866543) (leaf 140200551833775))))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 1109271653573446052925511303232)) (.fork (leaf 1109271653573455060124766044224) (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688)))) (.fork (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264)) (.fork (leaf 4424129) (.fork (leaf 4489665) (leaf 4571585))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124807926014083) (leaf 124808194449539))) (.fork (.fork (leaf 124808731320451) (leaf 125908377215173)) (.fork (leaf 117111478853765) (.fork (leaf 125908377182341) (leaf 1119166712108040132263515553860))))) (.fork (.fork (.fork (leaf 1119166711812874212685653246020) (leaf 1119166712108040133912984830020)) (.fork (leaf 4473285) (.fork (leaf 4587973) (leaf 113812943986823)))) (.fork (.fork (leaf 1124119076801887445271303995462) (leaf 1124119076801860423673539772486)) (.fork (leaf 1124119076506712518494186946630) (.fork (leaf 114912858284231) (leaf 4407751)))))) (.fork (.fork (.fork (.fork (leaf 4506055) (leaf 4587975)) (.fork (leaf 1129071441495734758279226654792) (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 132506789224649)) (.fork (leaf 4424137) (.fork (leaf 4473289) (leaf 4538825))))) (.fork (.fork (.fork (leaf 4587977) (leaf 1134023806189555049689116655690)) (.fork (leaf 4587979) (.fork (leaf 131406606491847) (leaf 1143928535577249675704961974350)))) (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 1143928535577249675705230868558)) (.fork (leaf 123709085573321) (.fork (leaf 132505178595529) (leaf 114912858284177)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132506252353743) (leaf 123709085573265)) (.fork (leaf 132505178595473) (leaf 132506252353737))) (.fork (.fork (leaf 123709085524113) (leaf 132505178546321)) (.fork (leaf 132506252353681) (.fork (leaf 141303419248849) (leaf 1153833264669805403740172337234))))) (.fork (.fork (.fork (leaf 4473299) (leaf 4522451)) (.fork (leaf 4587987) (.fork (leaf 134704470204565) (leaf 1158785629363652716748094996564)))) (.fork (.fork (leaf 1158785629216065251710269030484) (leaf 1158785629363652716749034520660)) (.fork (leaf 1158778375661147563935220793428) (.fork (leaf 1158785629363652716749034913876) (leaf 123709890961621)))))) (.fork (.fork (.fork (.fork (leaf 1163737994057491022556762914902) (leaf 1163737994057491022557568221270)) (.fork (leaf 123710025179351) (.fork (leaf 4407767) (leaf 123709622509781)))) (.fork (.fork (leaf 119311441764505) (leaf 123709622509769)) (.fork (leaf 123709622509721) (.fork (leaf 123709622493385) (leaf 123709622493337))))) (.fork (.fork (.fork (leaf 119311307448473) (leaf 123709622395033)) (.fork (leaf 136904298930329) (.fork (leaf 122610379350171) (leaf 123709890978005)))) (.fork (.fork (leaf 123709890928797) (leaf 1178595087880760525202285363292)) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4522461))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123710025195727) (leaf 140202833862875)) (.fork (leaf 140202833862871) (.fork (leaf 140202833862863) (leaf 140202833862815)))) (.fork (.fork (leaf 141304358772959) (leaf 123710025113761)) (.fork (leaf 123709890896033) (.fork (leaf 141302345474209) (leaf 141302345375905))))) (.fork (.fork (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952)) (.fork (leaf 1188499817268455153417153937504) (.fork (leaf 1188499817268455153417690808416) (leaf 1188490447982663666200514658400)))) (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 4424161)) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849)))))) (.fork (.fork (.fork (.fork (leaf 4563499) (leaf 4588001)) (.fork (leaf 127008828317795) (.fork (leaf 127008828055651) (leaf 1193447346517305449837751713954)))) (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235))))) (.fork (.fork (.fork (leaf 4588003) (leaf 134705812644067)) (.fork (leaf 128108474425541) (.fork (leaf 134705544192197) (leaf 1198399711211152762293703704676)))) (.fork (.fork (leaf 4424165) (leaf 131407277777123)) (.fork (leaf 127008828350631) (.fork (leaf 132506789404873) (leaf 132506789404841))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108608430249) (leaf 132506789388489)) (.fork (leaf 132506789388457) (leaf 128108474212521))) (.fork (.fork (leaf 132506789159081) (leaf 1208304440340565946931072008296)) (.fork (leaf 1208304440598833875863278780520) (.fork (leaf 4424169) (leaf 4473321))))) (.fork (.fork (.fork (leaf 132507057873069) (leaf 132507057823917)) (.fork (leaf 139104396091565) (.fork (leaf 140203907735787) (leaf 132507192090831)))) (.fork (.fork (leaf 132507192090799) (leaf 140203907735783)) (.fork (leaf 132507192058063) (.fork (leaf 132507192058031) (leaf 140203907735759)))))) (.fork (.fork (.fork (.fork (leaf 140203907735727) (leaf 132507191861423)) (.fork (leaf 140203773485263) (.fork (leaf 140203773485231) (leaf 140203773452495)))) (.fork (.fork (leaf 140203773255855) (leaf 141304358904047)) (.fork (leaf 132507192107241) (.fork (leaf 132507192074449) (leaf 1228113899115946189564484649072))))) (.fork (.fork (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)) (.fork (leaf 1228109365533442170262822191216) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)))) (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4530727))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4555249) (leaf 4588017)) (.fork (leaf 135806129692899) (.fork (leaf 138005152948451) (leaf 134706483716275)))) (.fork (.fork (leaf 138005287166179) (leaf 134706483601589)) (.fork (leaf 134705544077493) (.fork (leaf 1238016210762704572061983342708) (leaf 1238016210762704572061983604852))))) (.fork (.fork (.fork (leaf 4424181) (leaf 4588021)) (.fork (leaf 140204310421687) (.fork (leaf 135805995245751) (leaf 140204310323415)))) (.fork (.fork (leaf 140204310323383) (leaf 140204310192311)) (.fork (leaf 4497955) (.fork (leaf 140204578857179) (leaf 140204578857147)))))) (.fork (.fork (.fork (.fork (leaf 140204578857083) (leaf 140204578791643)) (.fork (leaf 140204578791611) (.fork (leaf 140204578791547) (leaf 140204578660475)))) (.fork (.fork (leaf 140204578398331) (leaf 4465183)) (.fork (leaf 141304358756543) (.fork (leaf 140204578889967) (leaf 140204578824415))))) (.fork (.fork (.fork (leaf 140204578824383) (leaf 140204310388959)) (.fork (leaf 140203773386943) (.fork (leaf 1262776220732490710621275799678) (leaf 4407807)))) (.fork (.fork (leaf 4432411) (leaf 4489727)) (.fork (leaf 4522495) (.fork (leaf 141304358904033) (leaf 141304358904001)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304358772929) (leaf 141304224686305)) (.fork (leaf 141303419248833) (leaf 1089541))) (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1155085) (.fork (leaf 1171471) (leaf 1220629))))) (.fork (.fork (.fork (leaf 1237015) (leaf 1286173)) (.fork (leaf 1318945) (.fork (leaf 1351717) (leaf 1368103)))) (.fork (.fork (leaf 1400875) (leaf 1450033)) (.fork (leaf 1515577) (.fork (leaf 1531963) (leaf 1548349)))))) (.fork (.fork (.fork (.fork (leaf 1564735) (leaf 1581121)) (.fork (leaf 1597507) (.fork (leaf 1613893) (leaf 1630279)))) (.fork (.fork (leaf 1646665) (leaf 1663051)) (.fork (leaf 1679437) (.fork (leaf 1695823) (leaf 1712209))))) (.fork (.fork (.fork (leaf 1728595) (leaf 1777753)) (.fork (leaf 1810525) (.fork (leaf 1826911) (leaf 1843297)))) (.fork (.fork (leaf 1876069) (leaf 1908841)) (.fork (leaf 1941613) (.fork (leaf 1957999) (leaf 1990771))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2039929) (.fork (leaf 2072701) (leaf 2089087)))) (.fork (.fork (leaf 2105473) (leaf 84122370514961)) (.fork (leaf 137998441078801) (.fork (leaf 98416558759961) (leaf 99517546799151))))) (.fork (.fork (.fork (leaf 138000454344751) (leaf 138000722780211)) (.fork (leaf 138000856997941) (.fork (leaf 138000991215671) (leaf 138003004481621)))) (.fork (.fork (leaf 138003138699351) (leaf 9663807499)) (.fork (leaf 9664815120) (.fork (leaf 1204235) (leaf 11274616843)))))) (.fork (.fork (.fork (.fork (leaf 11275427880) (leaf 11678081070)) (.fork (leaf 12080021515) (.fork (leaf 12885426187) (leaf 12886040640)))) (.fork (.fork (leaf 13422362635) (leaf 13422911560)) (.fork (leaf 13825064971) (.fork (leaf 13825564750) (leaf 14227767307))))) (.fork (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 9866182672) (.fork (leaf 9663963152) (leaf 10939924496)))) (.fork (.fork (leaf 92368640737296) (leaf 95667175669776)) (.fork (leaf 98965710602256) (.fork (leaf 105562780467216) (leaf 9664225296)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13087408144) (leaf 109960827043856)) (.fork (leaf 113259361976336) (leaf 116557896908816))) (.fork (.fork (leaf 117657408552976) (leaf 131951059927056)) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11275493416))))) (.fork (.fork (.fork (leaf 11678146606) (leaf 12080799796)) (.fork (leaf 12886106176) (.fork (leaf 1204291) (leaf 1597587)))) (.fork (.fork (leaf 13422977096) (leaf 13825630286)) (.fork (leaf 14228283476) (.fork (leaf 14362501206) (leaf 16107331696)))))) (.fork (.fork (.fork (.fork (leaf 11274616867) (leaf 11275624488)) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868)))) (.fork (.fork (leaf 12885426211) (leaf 12886237248)) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168))))) (.fork (.fork (.fork (leaf 13825064995) (leaf 13825761358)) (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 16107044899)))) (.fork (.fork (leaf 16107462768) (leaf 95668786282536)) (.fork (leaf 98967321215016) (.fork (leaf 105564391079976) (leaf 11274838056))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13087604776) (leaf 109962437656616)) (.fork (leaf 113260972589096) (.fork (leaf 116559507521576) (leaf 117659019165736)))) (.fork (.fork (leaf 131952670539816) (leaf 98967723868206)) (.fork (leaf 105564793733166) (.fork (leaf 11677491246) (leaf 13087653934))))) (.fork (.fork (.fork (leaf 109962840309806) (leaf 113261375242286)) (.fork (leaf 116559910174766) (.fork (leaf 131953073193006) (leaf 105565196386356)))) (.fork (.fork (leaf 12080144436) (leaf 13087703092)) (.fork (leaf 109963242962996) (.fork (leaf 113261777895476) (leaf 116560312827956)))))) (.fork (.fork (.fork (.fork (leaf 117659824472116) (leaf 131953475846196)) (.fork (leaf 12885450816) (.fork (leaf 13087801408) (leaf 109964048269376)))) (.fork (.fork (leaf 113262583201856) (leaf 116561118134336)) (.fork (leaf 117660629778496) (.fork (leaf 131954281152576) (leaf 13422362691))))) (.fork (.fork (.fork (leaf 13423370312) (leaf 13825065027)) (.fork (leaf 13826023502) (.fork (leaf 14227767363) (leaf 14228676692)))) (.fork (.fork (leaf 14362001475) (leaf 14362894422)) (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 113263120072776)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 116561655005256) (leaf 117661166649416)) (.fork (leaf 131954818023496) (leaf 116562057658446))) (.fork (.fork (leaf 117661569302606) (leaf 131955220676686)) (.fork (leaf 131955623329876) (.fork (leaf 131955757547606) (leaf 2236427))))) (.fork (.fork (.fork (leaf 2236555) (leaf 2482187)) (.fork (leaf 2629643) (.fork (leaf 2629771) (leaf 2695179)))) (.fork (.fork (leaf 2695307) (leaf 2727947)) (.fork (leaf 3088395) (.fork (leaf 3121163) (leaf 3285003)))))) (.fork (.fork (.fork (.fork (leaf 3285131) (leaf 3350539)) (.fork (leaf 3350667) (.fork (leaf 3481611) (leaf 3481739)))) (.fork (.fork (leaf 3530891) (leaf 3580043)) (.fork (leaf 3678347) (.fork (leaf 3743883) (leaf 3793035))))) (.fork (.fork (.fork (leaf 3940363) (leaf 3940491)) (.fork (leaf 4071563) (.fork (leaf 21543125008) (leaf 22079995920)))) (.fork (.fork (leaf 22482649104) (leaf 25301221392)) (.fork (leaf 25569656848) (.fork (leaf 27448705040) (leaf 28522446864))))))) (.fork (.fork (.fork (.fork (.fork (leaf 28925100048) (leaf 29327753232)) (.fork (leaf 29461970960) (.fork (leaf 30133059600) (leaf 31475236880)))) (.fork (.fork (leaf 31609454608) (leaf 32280543248)) (.fork (leaf 33354285072) (.fork (leaf 34293809168) (leaf 2236563))))) (.fork (.fork (.fork (leaf 2629779) (leaf 3088531)) (.fork (leaf 3121299) (.fork (leaf 3285139) (leaf 3350675)))) (.fork (.fork (leaf 3481747) (leaf 3580051)) (.fork (leaf 3596435) (.fork (leaf 3678355) (leaf 3858579)))))) (.fork (.fork (.fork (.fork (leaf 3940499) (leaf 4071571)) (.fork (leaf 2236451) (.fork (leaf 2236579) (leaf 2465827)))) (.fork (.fork (leaf 2482211) (leaf 2629667)) (.fork (leaf 2629795) (.fork (leaf 2695203) (leaf 2695331))))) (.fork (.fork (.fork (leaf 2727971) (leaf 3088419)) (.fork (leaf 3121187) (.fork (leaf 3121315) (leaf 3285155)))) (.fork (.fork (leaf 3350691) (leaf 3481635)) (.fork (leaf 3481763) (.fork (leaf 3530915) (leaf 3580067))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3596451) (leaf 3678371)) (.fork (leaf 3743907) (leaf 3940387))) (.fork (.fork (leaf 3940515) (leaf 4071587)) (.fork (leaf 18322096168) (.fork (leaf 20738015272) (leaf 21543321640))))) (.fork (.fork (.fork (leaf 22080192552) (leaf 22348628008)) (.fork (leaf 22482845736) (.fork (leaf 25301418024) (leaf 25569853480)))) (.fork (.fork (leaf 26912030760) (leaf 27448901672)) (.fork (leaf 27717337128) (.fork (leaf 28925296680) (leaf 29327949864)))))) (.fork (.fork (.fork (.fork (leaf 30133256232) (leaf 30670127144)) (.fork (leaf 32280739880) (.fork (leaf 33354481704) (leaf 18322145326)))) (.fork (.fork (leaf 21543370798) (leaf 22080241710)) (.fork (leaf 25569902638) (.fork (leaf 26912079918) (leaf 27448950830))))) (.fork (.fork (.fork (leaf 28522692654) (leaf 33354530862)) (.fork (leaf 18322194484) (.fork (leaf 20335460404) (leaf 21543419956)))) (.fork (.fork (leaf 22080290868) (leaf 22348726324)) (.fork (leaf 22482944052) (.fork (leaf 25569951796) (leaf 26912129076))))))) (.fork (.fork (.fork (.fork (.fork (leaf 27448999988) (leaf 28522741812)) (.fork (leaf 28925394996) (.fork (leaf 32280838196) (leaf 18322292800)))) (.fork (.fork (leaf 21543518272) (leaf 22080389184)) (.fork (leaf 22348824640) (.fork (leaf 22483042368) (leaf 22885695552))))) (.fork (.fork (.fork (leaf 23019913280) (leaf 25570050112)) (.fork (leaf 26912227392) (.fork (leaf 27449098304) (leaf 28522840128)))) (.fork (.fork (leaf 28925493312) (leaf 29328146496)) (.fork (leaf 30670323776) (.fork (leaf 31072976960) (leaf 32280936512)))))) (.fork (.fork (.fork (.fork (leaf 33354678336) (leaf 34294202432)) (.fork (leaf 2236483) (.fork (leaf 2236611) (leaf 2482243)))) (.fork (.fork (leaf 2629699) (leaf 2629827)) (.fork (leaf 2695235) (.fork (leaf 2695363) (leaf 2728003))))) (.fork (.fork (.fork (leaf 2744387) (leaf 2793539)) (.fork (leaf 2809923) (.fork (leaf 3088451) (leaf 3121347)))) (.fork (.fork (leaf 3285059) (leaf 3285187)) (.fork (leaf 3350595) (.fork (leaf 3350723) (leaf 3481667)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3481795) (leaf 3530947)) (.fork (leaf 3580099) (leaf 3678403))) (.fork (.fork (leaf 3743939) (leaf 3793091)) (.fork (leaf 3940419) (.fork (leaf 3940547) (leaf 4071491))))) (.fork (.fork (.fork (leaf 4071619) (leaf 18322358344)) (.fork (leaf 20201406536) (.fork (leaf 20738277448) (leaf 21543583816)))) (.fork (.fork (leaf 22080454728) (leaf 22348890184)) (.fork (leaf 22483107912) (.fork (leaf 25301680200) (leaf 25570115656)))))) (.fork (.fork (.fork (.fork (leaf 26912292936) (leaf 27449163848)) (.fork (leaf 28522905672) (.fork (leaf 28925558856) (leaf 29328212040)))) (.fork (.fork (leaf 29462429768) (leaf 32281002056)) (.fork (leaf 18322407502) (.fork (leaf 20738326606) (leaf 21543632974))))) (.fork (.fork (.fork (leaf 22080503886) (leaf 22348939342)) (.fork (leaf 25301729358) (.fork (leaf 25570164814) (leaf 26912342094)))) (.fork (.fork (leaf 27449213006) (leaf 28522954830)) (.fork (leaf 28925608014) (.fork (leaf 29328261198) (leaf 30133567566))))))) (.fork (.fork (.fork (.fork (.fork (leaf 31475744846) (leaf 32281051214)) (.fork (leaf 33354793038) (.fork (leaf 18322456660) (leaf 21543682132)))) (.fork (.fork (leaf 22080553044) (leaf 22348988500)) (.fork (leaf 25301778516) (.fork (leaf 26912391252) (leaf 28523003988))))) (.fork (.fork (.fork (leaf 29328310356) (leaf 29462528084)) (.fork (leaf 31073140820) (.fork (leaf 32281100372) (leaf 18322473046)))) (.fork (.fork (leaf 21543698518) (leaf 22080569430)) (.fork (leaf 26912407638) (.fork (leaf 18322686064) (leaf 20201734256)))))) (.fork (.fork (.fork (.fork (leaf 20738605168) (leaf 21543911536)) (.fork (leaf 22080782448) (.fork (leaf 22349217904) (leaf 22483435632)))) (.fork (.fork (leaf 25302007920) (leaf 25570443376)) (.fork (leaf 26912620656) (.fork (leaf 27449491568) (leaf 27717927024))))) (.fork (.fork (.fork (leaf 28523233392) (leaf 28925886576)) (.fork (leaf 29328539760) (.fork (leaf 30133846128) (leaf 30670717040)))) (.fork (.fork (leaf 31073370224) (leaf 31476023408)) (.fork (leaf 32281329776) (.fork (leaf 33355071600) (leaf 34294595696))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [290167876593017188353740800,43893531317140859200334999466348546,513829190448619188720340997,62721974620447916003342,329669314667782341886561420658827857935,1862084285640941804983915515923,249914984625692740376979467474434691092,26611551472501694385986224773140510,20690494333762205640413192758431778,20690286321145109852730974383214633,43974660955555465882030788471492650,4476666847251496850742612987947,180786690887054981592196098807461842988,2795589178279578608743152335584827031729545696354209435696,43567507215594198805125342282715186,252573765135816230549585931142220648499,42512821916204311943080085215842356,38944762048520955777485351886524475,180786690887057399296261342489443831869,225985959915699185630443369616426799169,65041907921175605201674990179909239969990794612805,32886730854116157514563312765433374896712696565833,4496476306026850073976747790410,2177945403340812686520137377560824216293451,22068687851214777970012097658523728,36348613619248819020206102291976276,204715716399240931661029344854877540438,43567269502090665129625028923592792,170161711487523218001715892016308031581,17525824332698954829484502415052896,4753999269073820604872522731617,3169205089899514502266808701026,281811994949073091083036218040371122275,34400878286054996355003299541553254,271180037251692689122361962511932854375,140940972136,145237708905,110339657835,297766625527204496884829708158133866605,281815159004971260743622292214492958831,252573765135816230549585931148931764336,319035490701483669729178003869753413745,271179793743935201530920368754601496690,129130860660,42269670743487100654289191162679414,2951377208353343733151826251895,149531234424,129667010681,139865002106,149533528187,212692057483959033993285391561339703420,212692057414605377573633345066795798653,133428187263,3347527697054309484932488564864,129667797122,146311647363,281811264772426257750606996552715341957,139864215686,142013272199,285803329829589708031888176537700601993,42918648374063510722972253082226827,159516447083345077272912675471578501260,3288099320137791868688260272269,3288099321908733349556975440014,3723878398533872701730916634769,3268289863133344097525284802706,28337441763843861024916,2341300881777161219535163002824500014649493,212692057929625910616795628322530791604,2206991148294064896001969964121238533673771585601999573174,996467079515227683972526184061653845971251,39674790119581311752153971198857590,736386377142014177340623246297564674340551140163195279,163509973147561488850522944444506804640,212692057483959033993285395959386706361,11374605189409931896299552991606686322655662577,126832664931676404568945098784843649208003130495432115292233119510033199671067500316529147,220668398984603230484223859161219600893,25962752021863400093072131648688639]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 15406061743562942988717206166481624638051842078989475332522452618049550888423372120884200433040022216084632073699888612995118475288533192801251024543136234312439470243264464154442894874133463953530660850106391773574412478043854612228872739159069701952001636649019391563311932644714640584094483074965803079876370348827176920767823198857933492254952262508792867023526011976717292821440851095073711086185790746470531710631600466803895606772635965819569239401757027717986345310159359521070434289695940255918674277899332001638381442221401451850034653442284712471926766853928760169473160224705828722961010490473487144267599905329636784840932490990672000890781279775473427661502108382120572889193840279743677747147602421288580286305401640632971665002920165011347559800031422144439643466635843599787191615444419100083065465351434004428717540040138077132868771286060681251594265571363239571738012885167458677709026102197289650999374506601937656295016550495852199579550394723858721389439581584203597140070837108334627700139328445825313937475916899627255887060168143555078023790170628444756492696229238026268551724669412326633453345900390131548802897291031477999519805735014914420990273275288396143144802528225531923589037033871083105629361245544606406345344979275005170924957346535096309815044974406352686332948539403310477851314764816457398693836923516541794158412414586409844363577771331340523384265005992199304213959893784481402816344473962629927371294027377235631695880616217799136044090760959585740942407133543047851983197351283250938173366709564771810317926566521734504885559613925150709218866151501318781825750198563273303118150345592231165010380210979873913344427923285925387836470929652023381146631025699565873027398853734220280588609286227222371073197957943386433523950951263221911733509365158333043181011515350614599556422680803486608049888945767927604310983541834674145117920644388966996963719088978233418305232071692031254964952326811695068021457519806197041999551002227810080188528448456771162010568185882958363688476016733661199291505598104290272170868106044345725956768232708987020445871905466602847285081927959640183271556016618765734509582840154892917492840802023934953085636648263049341249007130863131657324967914307643860175109692383767683356218823138635565341749948843951361788436417254933478096493664046767464850675861118074937865536199937410679867839343618882292846464344850813890924859537562636913356624366942349009800021738048700157901933781812630806034117853827516612977627858139266177577507599548805515468224619673180685035619546961694792380422969773857132761541878727550729467389464537908372918259189752526881315339508406097329744975284135581041548626982893885520384060508044108918069276407582120357057298332099675262256843230518427494223002266508656706340656976619722972824945664965580320418799144158776923951759307592426328139142192324597198623327632116510649558585413269438661938951406601701119728752593873473785472804592897853017554137688508524129245565505513351807699031995303336598991918447415960790512874174052470090360315197761433675926982888540441287526478001280713972619787415540651111337712930557397253392731999566)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [25962752021863400093065534578921984,25962752094399687139706233443357185,225985960004859882678661500509356691971,265862476112590165051119559366939251208,3169205088866370713557492830743,2177964678688214697677821434983189379027480,34401264525765547754731697400451641,265862476172014914599720371987679810160,43162096766047774152942870219264625,2341300877964058310528334680080217579885212,43242750948432238402841872903017118,180786690857339584946068513693184037535,271180037251692689122488069898568995526,271179793743935201531046476141237637831,30830530399284353119650688324735688,265862476172014914599720371986606068428,285803329829594543882776625237187826381,38944762048520955705410162441327312,2572472060365256038787794422427248468084800485609442542936925368942337338553770262762309024082104578195640041888302043858,265862475835286759219624245176182510293,2341300877963929563555027474510490168103638,33103002166007272092614770647896792,25962752089563983969351706162402011,289791500535351403257753963260164870877,38332820838172078710612571573663302237678138330728762354881672511901229845847388172913709787271572544527207568095,271179956122054270383555546618413191904,271179956122054274810828167504234025697,285803329829589708179498160130666992354,2373932095302306527045963500417030018208483,25962682735907564155164629111149285,36348465030176330186136438178845415,38332820804573446520244019452522762095347813751544323277588894018154388217628413943009365159957711318933828080361,34888101785837554388561591848637162,311059148824479106845913790120268010219,36348603640774365979220955191317229,25962752089563983807211123655054063,41657524977320113908159717963498964063937754141429,42594189297145527381072347183256311,281815565128544398711162796566763541241,35374632025900666463176820036080379,249914984625687903935524994637622907645,38944762012252738377101318684676862,329669314529129430118844100839923421952,152295843309068418765950535709940761382782203519166376105538997930352241060145479957126492664812344065,329669314529127012267078770800868201218,44542568424457712653901311507501828,329669314667782341886975683652945974022,329669314529127007691781828566540882695,1644360053834124851059899494347431228150536,212692057454248473050364196373801210634,23447356888771741744569669006988045,45676208416060176035548359264218801572232045073169,41945152189828673927506035142103826,2733473160643470340087429075733,2693952182760441666778899551000,40242826342711010456606833787802394,34400779250852148744550678072136476,150108592584285406841578033482823140017429034088273163669113227323942288060946104033902979487789290270,30830530399284353119650679734309664,38944762048520955687408959950426914,26611551472501694331934218119287587,291121621541477460303176515840265360166,3704068939758483449699226030887,30831451430300949431451815907857192,115659393668952969032711123405720603513116615551705067795407340272985528323555933243132646949676192555,220668398984582678007402633110841856814,220668398984575424452448907742681633583,297767842768886324675532517439380132657,38944762048520955687408947063329586,329669314667782341886543331485206188852,26936099741556029352577140663915320,265862475865002157194043504385235358522,180786690877146625427060612515202601788,25962752089563983933327306921513790,314022468031065670612962907953856813391731352075691559620301975136376443926151171688999918146476070445422991903232834,180786690887057403723516010550748517187,289791419692923541869961864077247124293,30506011845625926320801136804270918,149014967221893900879569641733314366210651660870879169332337389056194473434049484864694983099842892616,281815158995077412869076046160164295497,32453915510862602248077773164024651,34401264537855543892709526683784014,42837340469862738669863241236419413,43162591934802553608735312398390103,5268800961895575607762986799962,43486615319706200879726026239841115,149835186243687530351209330068483474222659099407464123995997053033598205808749250835903800541226537823,150928811606079036313395581182042284905335684122910730214209938336803182308348938797515557129738064736,44461359499843887198057040104985443,45110475893359959425771834543510373,45434994447018386152554990564086630,138791064423,138792375144,138791195497,138790277994,138791981931,138792113004,138792244077,138792637294,41944676733798531495709248820712303,41944914447302065171209562179834736,139867362161,139863954291,139865789300,42269195287456958222492404841288565,42269433000960491897992718200410998,42270165912241880110081633341805431,145238496120,145239020409,145240331130,145236661115,145237971836,147921341859502394917205531255705518652075864657379951232687456717532335061746728110679466310766236541,147921341859502394917383390619755555527975076155432563114124503752989496934449796903083226511331365758,146312958848,44218049870799285927118155486925697,140937696131,140937761668,140939400069,42593713841115384949275560861864838,142011306887,142013010824,142013141897,42918232394773811676058716882441098,143086883723,143085048716,143085573005,143087014798,143087276943,43242988661935772078342186262139792,144158790545,43568240126875587017214257424110482,147384472467,147385389972,147384996757,147386045334,147385914263,147386373017,147387093914,148459721627,148457952156,148461097885,148458738590,151202217946676912803764284596381950700105618803719769887326112627147264560545791995514736076300817311,44867086978116139380684467528078240,149531956129,149531693986,149534315427,152295843309068418766128395073990798258681415017218987986976044965809402932848548749530252865377473444,150607008677,150605697958,150605435815,150606222248,153389468671459924728136786823499572065458788234612982323751883233557217559745167918738249253323871147,153389468671459924728314646187549608941357999732665594205188930269014379432448236711142009453889000364,42269848960903835281478738002482093,42594367514562262008261894023058350,42837994143311386508185462827783087,42270086674409139736314939791774640,43162037289307330768059620097659825,42513000181990477314493308056507314,8762595218031459531729811590747059,132931562292566370073920231939003257780,43487744333112172858460556668048309,44542112777886345611356556604085174,45515668438861625791706024665813943,44217831937731452542039522345358264,146230333572347556178044010528775214009,159525209876696388606557190382930498490,45516064608692549449367529447625659,43812421488185027889804267282895804,25963197756440607443559670334100413,26936753373896771997326899487871934,127415866314669118096406038611692658346712124101008215816030849313993250643242623952063512365807244223,36672854840490146402280107889759168,37159692081219339868212979138925505,32291636424574613711617968346076098,3169281252668908119266956415939,3169281252668872081673844429764,2614616411533125862831633339333,2852329912262680086762054226886,2733434475017242671953838478279,4437086614293784211702045217736,4437010451524426632295009489865,4437086614293820249297304687562,3723878398533908730527935632331,3723878398533872701730916668364,3723878398533908756916214698957,4952064843050818288247934424014,3723869935610413541557664486351,3763492480381300689683561190352,3723878398533908756920510714833,3466384448821147227396076671954,2674044787859293618926168249299,4753961791930654664802058638292,4753999269073784576075503768533,4516285765982939033117443494870,4516285765982939033116906623959,3941811461496542637806823085016,3941850147122770305940413682649,3307908780684068547398021354458,3307889435804919377075756274651,3406927058127680724413459469276,3723878398533908756920509666269,3248480404358026903089242706910,3248480404358026903088705835999,2753243933792595895187973280736,3347527697054273456135469601761,5051104882929962842485103203298,4516285765982812925730270483427,4575714142308998702820923479012,4516266421989107470946063881189,215350837716757361801984392577199215590,3565402728330794740662689600487,3288099321908733349558586053608,3288099321908679299764377228265,4753999269073820613670764811242,4753999269073820613670763238379,4575714142308998702820921644012,4575714142308998702819847902189,4753999269073820613668615754734,4952064843050818288247933375471,4833217762395335503453115126768,280485769175762097949789580204547707889,4714380351523042100809141457906,4833217761362263787724288037875,2733473164185245202239662986228,4437086614293820240499064181749,4437086614293820249297305211894,4437086614293820249295157203959,3169281252668908119269104423928,3307908780684086572791647114233,3307908780684086572792722691066,3149471793893482829642153792507,3248480404358026903089244673020,3248461060364195340917863093245,3248480403177309174984658392062,3248480404357900795702069695487]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 71243142891277079019609979985872545367712711949152090784560170622517199381978920064192784701540550151793510969633926805486922060293389789070794017527162601578766222049248832529125042163417921644674084116898116069355446102286188999821692023915853396927592719026710650424457082377972589857657617672572551599410299155288033236970045004714317725966413075835719057283136787652429552763010810908695703623959136011202077677752619039177756498361160164997416305655186935766032091393104662840412428650171596157460144242031972795097200730195175048990065709898484975496289373166586767156024270894990926255578449286211385493297563165204233137937862839969341634381939182288813620532076767741875481800549710053355588208325650831487731323552095602526275429760237281625380029741779402362338566798504977149017403474184176692546011725177350751424792192624081453499826048244869987254970514510895067704985061656238619628070421970534925709453138806447811717244819902772267841641647278467219408563339433375666282519384669205548880911352653403735691604851185436752723349980830365045953347900542984504768114419426542561403507792286405154642203705173498855153406076465135690458368737938907372446183655486272735380598395104126433867063264841065212630229874142701598572991138403670818050623793435247960867184242521492798207944630507167897000745967727659059032431319985134561396910521951723942072806565000766537631573511152787736761924736745854454997385137041392776634351320203343364387418872395447944741479318992968436552174220312471130539678041069851241348823528180040522917662587009145965581369623437760346671466618154182369691371968008309972739360648019991315938543701614690449873713173946044060649470251196293278997758881751843387044381079734266041339864795351703025679973416994964491498080020869518296957346740126571823552922004366174139233496152716934840923222219745204584371892125874626422457809287778431139373908855576886358003514353572805960963106867953814899467381562698522409137590818412202050224739571008701737533473958236270788633656917261689542268595182938587424512046741747397488656227556918038529601734980211313183544859216225948441598041648285899288724585067801748742919045495615572264964341517881657610070347058785192141614215449433614690080473571620902327185482180602008108814287924590584921675418837033677199538784679500070518437310149470527534643255342620010014867775420679044498288465253518708125569790576282038196502557299365008777729689021005086302798498257649726309565660822742730861929127942184490274498079639398666510236596259554493689844501935488474422546449537544484463416139795300538230608442897643288754891105274739093187013233284108894730392282399070341452045447811736624919312648035940298296678389693710808046771017894006962844583127634035166429292935809346460782016787027049599634859911163427813523502233593591725714731284756179715456674639296310721411387589317111302411641994711127244297224236362813487697477739879471579203499853568130095334245498203847472373948204707492440302133780197541829940774257059406510386039593073444328951211648642918770246799239202699685674981103525271210137692867277420275795206139338100769041658899375983053639213795374870543548736432793912261867459780208715339137418848390404290220721302266848443585390807144230844212881565210333748924257005249383262511821063457417092448406262393255187232016915456905856242055956010600088634287989189802923456992521377451615781892640395622926953369806832228373473572497976706739105474606679285901892228950684718732870297241104803630904646492276979662113802001210806455190354143796496923007443124853718995023932749895127874762060804520214380973285782347568285681594141334701678584777856146242770411136537229492255963888720757134746831040245736693446340511044580043099002327260918360536701151916480412654781011026901745935158284387494720139718575336930850836686092669221683118520902082064020834160527500581375879533401982289722876217053184290334305160928)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [25962722379003041012127721604518917,34401264525766285732600836907078662,26936277996459205673996728802874375,26936278003712760627722096963097608,329669314667782341886975677055876207625,38944762048520955777487549300511754,5575692690974617825417313494770812951499969550,26611551472501989533895802172478481,26611551472501989515868194491077650,30506011845625926320801142173078551,353584789282056866021444330250694628377,285803330275256584802972368094839116826,252563705030931376126233574522846286879,1211771632513043619162172752393592281970427496292320333169077009855008073826895249349864851326766707971105,2232718262727372800572960734750284181189301456638715931648795241409071259634220921685971375141,372203474579307724337596985681841820712,3479275619725248328983523385117586881175983146,26611719851690145441419647567270958,30506011840787713996916018015605807,1341079759840499971006083916684386130050996685400183856,26611719851689850257485671195481137,2874788520043643710325391624171279861748786,2232718262727372800574065148990187579844585743413002442284008757831708248547284143275581707316,157122042436485520159703673733862617460938336801845,329669314529127012119036443856387707960,25962752094399687247816819930993721,25962752094399687247816819124769850,2700651025758472939898860197533023278109757,3961659608259324773984574411838,1229689590450466052846632290638139836101029328001338371230668882414511408480305762076906485476695778858047,38944762048520955687397962955101248,1256566527356599703373321598004961167438489073968154165649468751626076910934467693421477015395955064247365,220661827315512460072524664324437185606,25962752094399687139712835882325063,3763604910925408855148904453192,30830530399283615249887734573470793,3211666673355196804509224523548354820213675090,1256566527356599703372896557658109267450192341118514195744174667897299376380259387708385334360554621965396,2945653665003042088581688901435088437089365,4728248030571272513877362856824835262816523355,34888101785837554388288912159642716,265862475865002155865607695309296112733,8141586134879372922817173994998779313848241154857617167458,4516285765982921018718397142116,1238648569419177269688437019413561713225219177140636999464974755089589041410818100145338314414381765039206,281815159004974888111430989679873496169,369546073282943220349425811689477051499,265862476172013705378482625205320029295,751327671079381300143742187551609514912241527158019184,281815159173344405303593612030386639985,36997412994932236667391094057833587,4753999269073712500858944394357,36348613619248819020188510105638007,3666789717468756055520180534594975302442822852179804280407148453794940,1227449845708288248637410529562709807525439133582397845964654586746805745641520251172623217291206180017278,47489730822237565450709589855320293242477733425583309436134607643176473733,38944762048520955777469957113123976,30506011845625926573037906215736458,314022468306305668797304803379902148598748988005263280118838912967266343381942280339986838160567855196330862079186060,3723878398533350242383841367182,10544766676478624438165159962418319496776630366195948197007,25962752021863252519134941309998225,168818248102473925805772363052738967083143930451090,107672989922924603427946649144337168615704443799778809363174549,3248480404210543035688134415511,180786690857339584945564070951157765272,22068687851214777970012093631698073,348928272010818129802198241841128772763,329669314667782341886561350289278375068,329669314529127008725411999445253887136,26611393006504373730557868005102753,3248480404358008888690196354211,314022468031065673894272912315806100172132589124507877900331067371720043799685321828976435015362644039736200494912677,150108592584285406841578033482823234388761303119082856302423089087412043473311221290438353385446511783,147926214596236313183327255737686914888254585076372903918096839846843225188069210878322418118038197419,138253991962742876746046859520825103533,150108592584285406841578033482823140017429034259924638694382840880411727442536385285052557141660472495,2572472058110490000538329148252705493675346359800441212658357434712840206681381576065628196919772924474441078980177630386,289791500535351403848500148974770361525,4282233123276535247531950838859133605558686902,2814898825899734948486219871193763530478775,289791500574969112473386983034631886009,289791500535351403996074101564446774459,36348603640774365979214356245157059,180786690877151461277913056608269046981,2308629782487614741473922008970908514129096,3307889435804919377075757356234,25962128096455789640779783964759244,285803329829580036330057194135986017486,5538237673780988729033919078792015861314689332361293338214838790749894308003986984297489226516167103468364297583949583572,153389468671459924728188671631464986259581185787107241595891589202200011858122041243766259996122748118,5538237673780988729032825386582251755960007674262420816693300888203976789313969203171210544699146715580286902537059636440,180786690857339584946068513695331816670,38332820838172078710612571573663302237678138425100094623912482204534539707610857928326074904528107918424864789728,281815889340088927395115333149443495141,35038538817943541128935180321098791720532523252140552858869143130785059871176396559044809093019009928002702507769520993146090,10794834846150292915268020629002363708123714796,2700651025758472939898859693068292361458928,34400957516636542958292661924271345,2308629782974481707271758689410057663419634,41965017434389698994899431035885241410077246356048445281603365106438444279,291120891097433160043116065561255810296,30830530399283615249872344632399097,2700651024622568841397317967286723029669114,11240925983341441521007394059237973753093756156,353584464743682867896637870471059150077,4437085412451604391172205090052,329669314667782341886993695853505942790,34888101768912445249923405085906183,252563705030939839788697532302248219912,25962752089563983933305310782461193,1287211732447319390403899406894977692659990164380325133,329669314667782341887047811617607128334,3288119872614595078127415235859,22554663466326436531393935880426772,26936099727048771907200412662764822,354245183993957794326849152608494523672,180789044280397931634582743388680099098,249905248999747460172139049569671025947,153389468671459924728136786823499666436791057265422674957061744997026972972110285175273623150981092639,348267877318712142683245419468543038753,2308629782568744379888528690664498496017702,571203541923962552343289596574952280191034436222223936682740656971257342763482474656612365387201803523367,354245183993957793293813470082250151211,455767690506018993347859759,2703702151933648721566110946608,26611551472500956462171267321206065,1780496275981116889421365791929984046748808035588040798434365297068456440318835236476660815156,214361797395642462937761772907416085780584262295143572286809425966058569978101781165053240,2308629783948037364619671061099467362276667,312388539099347892855931011531362997564,36348613544294680064089377620137278,271180037271499730046202059476307809599,3723874771756449886640411514177,329669314529127012267511177946068424004,22068687851210498055109441380160837,30506011845625926320768148233295174,36997412994932974555168432090944839,36348465030176330186136438178616649,36348603698803543262561294213354826,40242836246231619959596413208761677,271179956122054274515806374113321948495,22124778550444591446594293426587290517248578898,269412849394183482057630422354510742272736904391791956,36348613544294975410161736666748246,4679299414620781997039361416605961522336771370108299845747626678219352563992338803893643157572310813282735447,314022468031065673894473161100423685551652623644244089832998677736335664697677597458957738273911842945210113625494873,204715715923878001794837172006498735450,38944762012252443193167331306804571,1484759985806680731905260841250496298775802666720433501,271179793743935201530920368754333062494,2700651024622628290324645054591385770300771,38332820811293227793082208398509637474695760451555491997681937975988188193948576850416254670256387065160277759336,24989701541982181408923888724874602,38944762012252295673268945161786735,2308629781919647840565619933301245562066288,291121621264178891503251301274023040370,281815158975264327168581900466495165811,666178500078632335167611018203181119467429141993072305301964276273087250961592524304082233664959667695806410144683381,180786690877146625574670626888589120887,40242836246230291289558373325346169,3169272790188170816862733473147,271179956122054274515680266722927711612,38944762048520955543267370710373757,38944762012252738377101307678594430,281811021314183953288591506789509633407,34401264523347253393620483181909377,329669314529127012267511116365095769475,2896650335486922270927977336381814061733252,271180036964461581656322212317681587592,2700651025758472944737219338763801766401417,2700651024622628283070057119235482987173258,271180767418438420582623331999615292811,38944762012252443103079945596605836,351586728002387961548005855961689462158,5051103672675887553964964517265,329669233399483760924209034749625669011,281815889647099267244372945263656179092,4753998062509238274873430644117,38944752108732128964166139625084311,2308629783948027463517798767140080752792985,271180036964489387983389212711083316634,13732644744760477662855892079464864343780991724931266287004,30506011840787713996911622384948637,10691910169163352806344408622477431478374183553507003209119,34888101777375073651259213396514208,2341300877396022094652780702639967132095905,265862394705648344612942549387177366949,265862475835275876673440246468148991399,33103002145452433817909320525551017,271180036974392908297564157524103140778,33103021987555305858152680596968876,372204529363633854591404245344308794798,717521946815716441880821705164445294881978920020289562225969370544,30505982130226771129770626296583601,3723874771756197643273661879732,34400779250852148744550652301317557,38944752128075679929761952311547318,4753998060147964961446329062840,5659251085311665262114266297519520632828080600517580677822438261372816351080389245088824681871477903859932869540648064445,5620277838513471104152997434859958932336874942,35537218121317955232211248051066304,4753999269073820598275452966338,319035490701515104604555226214753637827,37484418617267437644061476641084870,74707121772284708094713786327997183483326832284996038035690196903005983893769350777592897882336057528417750881738,297767842768886324823232579614715319755,1211771632513043619163022670033941038344583428607843584043221270882625157218263966083852281336459910780364,36348465030176330186129841108850125,11419206704401200025327748303118594524987528655,133426353616,218000937236705274664644539967198205393,1731607412549089223352137937583027995993893550970599181005013545203585484383055543806533899730,27422946905149826026989546490664403,15553694618489882580127690260216388958338882336548854469730328285399566728910714672913678682625492,484814970777868088527394261,1426203646406363384273394832854,32291319492581300620417374741435863,32291636405231357677767748917237208,203386325559850936588295129537867519449,36835133924361464179372770690438618,36835133924361464071286379633546715,36835133924360283479665662222243292,36672854840491327065965033857062365,26773830558788354846927137632523742,71786344200857757136093960369428600287,4437010451524300507314308257248,3169277634155644652601455580641,3723874771756197649870732563938,36348613619248818930112118437975523,32453915507237153225034192329905636,5308427139790646515001352918501,5199430377267353556949168985574,5348195982444461412329622476263,5159845313771883211573554451944,5229169955971864506967905408489,5556111869978225804651614344682,5268793707455106104864683464171,5437269626206829298261298419180,5397684562711358952885683885549,5159816296010221388152397010414,5318311309026521315860648433135,5159854983997992640673560532464,24502874092334789106400322591856113,34400779244806634040597222914266610,36348613544294975211994556972963315,2693952182761000181303219721716,281815889340101016653311479441190557173,571203542424580438819378901116097670234295585365124318672013000791253193547696254307515377968738759939574,34400957528725801118401359754040823,40242826342711010330503845198173688,265862475855098636879760462186579236345,265863855375866753692341680591165986298,19473292221276414624823875779171835,17850382516155707541265138004006396,4679299415441067845845178378602934390472449563435826230776494771657372296101300064702657996973665287513118205,180786690887050145741343654714395563518,265862476172011286936547585587996530175]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1473165299027239899111836839771899615742808258451354455422175992553508170393884453697590741213771239881658536392918752040010037056325549300856522280267214226436135328190942028689686135695115324547059788694356687376182982811167523177890197985052190744032808541082623629371861461276770934787904978446098594251739071510531205257187730544267600405027221685691682684528850046361163687046304742007914241262267985114263599564691902736876697521716222614095921992730920830097605988715467862658535441355154754482810096493955565441378298547249520270973175826548825602030690330606087953404430892088745441933550811493120088747065466657805980487315951728396222023144825845486379016859698850812790534043458248402670886335809716282877668114568000170508328517685137651916122654151864375081361078247383072452189125588859616904276668178058555464284157290351634166941849662776713501683901881360518940067143117143139487333954883674345186140351024147264968303586774609467213130241455397715013118191516539999105469349549769686922305222417085570859011859809854413415638896683573847416560570623450502914818587272056345472974976758578915178739959338169997655273857102552050617176502758573891718152341266148381204217399845839843192189659587727974791410046295607445862826432936922925090610446629575674999938674975530870430877117147194217813207692011767332217875937699241810445642776742851071960615423315443289655907169759720863611480676852685907789366706005631241871125676933534775634907669521643193952327828579906318302348908333991598784449763581024946352600911384456253527224954324192450106194832268740284051454100162321242762860845583784439082370352993995441950369145795864434693288582979872758926523178705325498092670467362986875499273733760205395609609717870543263554473081323850521370730995027117052592536702225193934826385426720293476285881523888673025649528538518252430991407183075249149345223780434886762819057495270849098864210388718954298880941445073546619134824882485016248238163055891070502416210576708052265304691185278716102767578067335989396484971275542810989943196703666273631951138678727596484203926827390081807657331700490450888830781182622416677412596822813597265352887824360704289776202511230250047094415457585652984344266821071004382379083744380574186418393563421584509698766014329708454119123718079354534988028203481091737097248830691020571223149362303185558377973427922239726226581275611063792024066764633704802314996374563577237809529371822526287923074852535415580419952696885446812463621413280371393020393635633046475896424851003042308123603033511511203960293779469899160500169488997677748078624559191831862787435140475946640070291640160798631503385466017552272959188844191058170677025957292857351189696402762781414215877612196569958636568283935325894280971672770689719224218111920166978265290573058789123742704738923377196952527672776926164692505399813467544807730692313014628514144298601586667250972829645276285830923194203224162109853062156884583776450368109974964083351141622710468429294100658212744783489747771301919050033847748474409776876273137229079304941078105403241871809396441212774749727988581559010324461124739898778722148701491584607803756983121044616216946124541603760599433968507198881485734716676520529615084368731093896525879629003905479297475124445156298710086267393692518244113808916210588203633284672256264133046047531606986476945853858284525879180581981846979257231818488376665872314452676451609527211074448663724139098941802464109524153135838776242783878094816270649390413559812115607285694859254498928856480139715924202822859783434969139692133695748944287381011090054077753694199410370663916338144317009665376707618161851713344115779257695196247310273107366956784984924628875147240208256054055159232371395130486516343106933034763602882453239601853848192682736800188197295757622915385433211634173921905702266533628049449539116824050364605778831516847589452069570709768903857937247531630771688451598025084390851214174050795049175087076319711106085087903189822395092718333638105767602118820875808329644164275665591792891632508864900350629724739062076304403763827919376456320985161401158)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [181245115454917079016206844977147822267810532562433,180786690877146625427060645501893744130,38332820838172078710608496506335711498869511232686369817651509003527830132287609561864181553163565610282449966596,38332820804573446520296986366675549337418528945862778064005257245332122318986086584020113017268655121766111843845,88431287059663199561875624992787363496953995433478,1676260544721728072397509576487847205041532556463740423,163706025371154781616953599482190788302644208735753,32887310717063413337113088666322112093838343509517,1287202963437332084736957993318950218541094544068843023,87588128273402520507124119655136813270384987553759181552391697,447606166683197760683615782468577704922341420401486074406953391634,217345736814101182790694066396297010821186999199927658591452209827417526960176981418251795,211377857977183743084829479418535160739981525390359485982166642104699612996026580911855124,55635704398676391728661,27422946905149825990960749471700503,26773830569670458164952863059580441,8762981469831269181649889574098458,43161958108293513674419926818985499,43567606300366547082898871844705820,42269532085732840175766247762400797,4728297049178066305686955455784187424462181918,1604372926958157698836743419768482128931013011853153826,41965017434389698994899431035885241410077246356043609283158967218520299043,44542112798440445962242664922519081,26611551472500956498200064340235832,30506011840789337598651277476894266,329669314529127011234061102679575762498,30506011840787713942842038577436230,271180036964461581656322210144965105224,180786690887057399443330880924664698441,3723878398533908756912188167755,38944762048520955777485337659217488,44708025664206230545753710174623828279459559877642591136870612377682074726131905903059475872782961615112590664738428353582677,289786876145961771415217476801295685206,39593719909542588444285720059876952,2177945404801116451703865372547618703939163,37159692092101738279995128829875804,4714380351523042100796253967965,36672854840489556052283616873846366,36672854840491326993900825030858335,69726994924875541848016825993306135692301682800150195238544901170924604514125622289910589375424042592,2177945402042579981707936028535229224818274,102286268003,36997413005813306931700094663300708,24989711416489013764852949767591529,271180767418434792034277057035974219372,25962752089563983915312908680468077,329669233399488596627505512079257245296,3288119873500074831258585699954,30830500683885788332508126117271159,84329853010420688360537216656023500065707003761417357958216045429321586357982116000266865710185807858232348710521,2700650360008570969491268022784478535915134,271179956122054274811332581657615799935,2341268975356205881830385299460412090521216,81320617685375822464470937530553453782159903366473696082646725273455699427188533440636185032838473826247536875139,36348465030176330060011458282919561,38944762048520955777467745472910987,359576863403677153798818078271645521548,271180036964486970131641859677476361871,271180037251692689122488069902330762899,127896290850328990840797790047608554246517157205652,329669314667782341887047864394165261973,32454083870705731396463146419361431,26611551472501989533882590584608408,329669314667782341738987399898625218201,265863855375867962913309200400767260316,348928596598719402675954264545849153183,36348603698803543136440712900679330,11062487347334487942603347811156493484757685923,26611551472500808888218682208196261,2204199759058689995365202495112552886934580899127392824139889275118109921437534207799403812522,81320617685376642783674172413066230440782549134239921736974966917885578503711359481089646527019046723118655149740,22150490988255205942644603544639151,16054316580032935239818069325729174229470984548795589267948698613658041423946990755486529795724977,329669314529127012709926804134576002740,2373971310124390039708249346681830655825591,291120647708510662520489239448689252025,2373971310124390039708249346692825772103354,291120647708517916223070978194240378560,671146738650028851820603191939429503575142970185813764612739478398806225771224967203033356262667894089166675449026243,19960139378827648578792758921860806,2357306247030429951114795390665,2357312293725581489278889858764,40288013329350044784333,5144641183383655168602588016636237296343103419339667918075259676147572133312915063010023102830723031366199884896145053395,30506011845625926320794537317668564,1077386947982395737884593086784852599242582438687934237019120134717921837361458202963598585947844873098968,2308629783948037376709519607059730924836570,10293792992105431652181511940008964119246994398408344398055812985658690706827765935495952432298827084506666722,281815158995071367797147947480680503013,44715231907040337172198,150108592584285406841629918290788554211551431640767422941252933292585082359322977358930990230588167912,1341088528181432290164463485619342444625044784584857322,353589089083546430226425327349546456814,38944762048520955687397951949018863,5538217972777890520593948322965892166252390026869239780197729797683029732182150544337862402782434739203819616503142618865,36348603698803543172465110799095538,8511596052705683594097040817860881208704957402815650840653672241736981902041053521552323042154229,364229242419534823929560086246864721655,42269215117471162128203851665413880,850780496270947030184693009000118460968403774504092543313112045307,3723878398533656491556548155132,37970849813664483375029323817424638,271180037251692689122488069902327092991,4753999269073784573876480513792,3248480404210434936088977512194,1484768762577240275642494071526380411887058966063519493,22068687843956943137421666868926216,225985960004859883121437423467369731850,146230333701102992113164492121442621197,47371563053654512604942,3773350051625434138254670108432,312389269266093624316066273632409294609,41378651200961074779814674208364307,34401353679209778997006357381781275,203391599669690787708135267567518455581,38944752128075679929750955316221726,4721249388425685598238420749161266628966699136954363979838392368183309986549236928921657910309794161851994680789079496479,33103031854804450847416890883315491,19554342647247642038417989949462309,2248360270018290800717692245800,7798466497908233847548939716650099137174959234071766936019075670808790134581097516521129916605493653298288427,291121621541477460303176515840268506925,4437085405367838472087873820463,951961242420418330738419999783946444206613766360263610716621493327429326867621033780190715712824798680882,1256566527356599703372896557658109267517603726720222714165288816011823117374898412080954793901124882077491,33103031852386599208192030580414261,281815158995067740428888890052562917174,25962722379003040868005932969006905,159517501897453097896885473851262932794,122688935739,388068877769407265973049149,2700651025758472939902402098495965078394686,169495393767231306584718034141315503936,38944762048520955777487551446161217,270789598507585867264605467154364666754174422181538955270788393813607110172199283492976130091774496071842335466726830839607859016,291121621501903273450427572234391066442,223313615651018622496558653374058860902392473009495831200737777550135440924327381924648782,36348613619248819002176310619412304,4679299414620781997039361416605961522336771370108300041933994307232409636449088597969845189389216601415948113,281815159173340778526134768148231231314,290170532924128617082427219,127620492594212726163245535252710430550,2703769857682865580741826778968,25962722379003040958084526076073820,19473014841702500154664995919533918,25111423198109535113332885581654124277511383157483258131879777,7552964202039888681551870985883288603421395771230087878500,330047521977629370054973285,4496472679249391230081975818088,2248356640289046589891889731434,4437068485128946540528741947243,34400759436557670040780546606634860,40242836246231619833434049112184685,3169281252668854067275066939246,36348603679460730058631039705061232,3248457433439234608620227499889,3723874771756449818464516478835,329669233399488596626911032522881636212,30830530399284352705286530546440054,2069001871613459173593639282677774916884343,34888131550802225155689387042215800,25962722379003040994113323095037817,10073617124970384803364157048136225221517246153205043394320464340747348709794355914755571013543814163614734202,1486422505706640579242003248976725815695227,84326752191326328996149098852446307947457628005324516226107254736091205553260433999727134173824821625336860514173,13462141313365143617471599815054015888952075427289453172608,1311161359242983126051279864466926465550610328681322369,239227959216131795045530885314757127785607069835010958158832624810716544828728449941706626,203420686194627156810343363448186027298374226977601922503119218474409061043826046903326595,2060145019929749903983484868484,16588313339013162760407778163908232498140239825275743749520347780167017816483672909075811622459269,181448059778641439907432735099429427078,10073617124970384787066872709027027614410332428205002228944574738535820012058731077431046003738059326884484999,249068236873901411821721483,232138550672848360930056076,2221506862813097089330695594854284559914893,9456006026617632002532508992797327201161811856,220665883629064880959728941110247462802,37484418636612759533123763828103060,220660610093621954070521570096199374741,350926333013140101358080030046031255446,2700651024622568861946400533498435154122647,26611719850481367213785215750379416,285804709508811731431063030512051754905,38944762048520955651366955906537371,2535573241235889011043306936221,140912772126152476445967750501308438431,315254382391991766578913300147750021715974288744835193440621781314496078317653174635758520227980071299240342342670241,271179956122050645967460099145922779043,271179956122053063819099328404272191396,2901987845635574478656286654553290894022565,30506011840787713996916020431525798,2700650360008570969486398046258649544169393,696981374021346674534600306441713573304243,16588313339013466317258954493317347710626340722353949905763983679943231134996356300221269397804986,4575734694490635975088954447803,1023782637246374174374468139226923248000974142375565246,38944762048520955687292396951738303,271180037271498519054347108591663323072,341258444614200913996833975057638725687079334980982721,2874788522477691342063081152862347763980226,140911798570491501165787385638741743556,140913745681813451726148126357649233862,8762912169371864912962428359251912,271180767438244252285369801768826574794,159524641919735272673393884258544392139,311059148874001544120607459632931805132,3763488853012987520906568308686,271180767438244250514482370692709619663,1436853423591922451833212962943371076692218440777635792,951961242420418330738419999783947327805394036813845528885402741367948326141997508355797208050747195332563,30830500683885788242392149883525076,159517501897453101881904655315403970518,12947516102489722038195878557497791462689294171859293902807,137396497518780178539762849709140767549809039775704,72302214167524302869387557735031608345850458786289825788556945891344252170076647313059816142130414669936003192798,169496042804321699804862694326927890400,36348603679460730058631044003796961,1023633074170128436831214472060256304061634573823080555013643362120000882564879343748504932904955883886565,43243335325048703648575686997055462,121319088017330268441941222807873188454673724577768,1069699889406013868998261839851,36348465030176330186134239155099630,19473014846539531868895199793551344,666201497081014969136621209590477277408146279548053305570754640254401959805237603242329894891853689392516560377681907,1023633074170108065476258226869074656587651763810784719562463418691579852029723643860839052899841592596472,319700023431096891877430481797523085305,40323955961776457461724700957120507,83086567264701361609020360454845110271]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 682802760856863012668475530723079594322970790814879640787007294424301372538904317678680008882362167562393198509706968629707810472004871297830153353200801543369830828271028663122743607726006615108553667449602548434436892767803399553383820107103575913175836256265071261095056125703434058613400027429476646839047935813625187251998364216455263898665192782539935721603371948023044890917863498036426953205466727971426309646567143895449050453576365830638420099492287198201014224443058892593065211957994188891781208416119857076404442394960550765279567642647891338785482966525348856546509848460277764929873235738778117920258502038243026253871043229990420254470396169577349749605586626229998358993248372846224410367683029309348857574439022882378738850793951147711178579280903948967695943033874793230487838198690852688089754113526729977360357591249631725810587981318533491996956513965156272768056023512716318943716358266400384932981564949199985583787618294782465211892039295014065549566065170994267244118989723540561535224277524483108708735704079825025636114843833603523938628046694875025071823344455577992906473655405325346572967172203119921433554457026232320999510205824198042343500778100134586284139237822677024718109360543065395682132613308984331909572186090280326379118494171650409271507397877842426246184368433501895456910306361507666197745378765876355566749209672898602687301882405857533396594309548621070531092596220062651341500457738956981189385487131446258673928196929754620633429966006886409942761472870439964575575534628375262930367758989415949049272776137538218747201072628924390007597181245552844957872876360702313523387715097788940262891238142897350707533886776514142099217100162923388391316902765799667649584526235445639425125933012030965008099160724795818840922316622139302235710963127552464688430758524325745573454980940326214388794847366600855924860470514156770385689958062929057226401297100084454694351233137442255976138028576817205470100149141023107250385373399970315244282726252744680391960412470743814733056379385274761724069399467741591040162593085963893514457805698649631856663156633788109826868002344224053796710183553812826355789081422013760232596527202370360674318307929673757244419188626566815951847686974465766307923688894990638909676614973839155332561019819391683322482979651430703720650935444195383397594913083163725516237309196142501571572528941619177169862325959408673049350662502394975388132723080038562763674748975131595426888534360699783787931652327953235923377055967576523518399366723777305902135710293310890430493754989876832317017614136526204860761345489556618899775240209731253248039388992950610016986454894835380578971804708532079772428078310722984715507339232893600153444620664254119013056974089979795943786944599329072538031882117497173321054841126238363290443519469232728341988229935490795416588141951472290784637153222478062704102950397311992351867117496340267025894994802830786997202770419045474946063183014918142382627480343842794670719561653253241478942975374940193215833126369984723868990393526756632172617107541371374170449753866022986535501020512742030670967584067455761826425948387948917785871172045405811745154001849910794933742215293076299979821139548099752598560579146392844614059022260895154219168974392132842044475189961632535308604839743898587977161454301849033543021202332940436344150569879465141514882903308337456621733101198345820353095603156274908010748163910577671655412449352338043238506753910072156680326239995680607689453721074010717051539049553270701604177135379894142653002256696109312313994817350619002536216436303340268592285883119066205029204216700926456240892676798683911193050354030788608353512561478196846300475953738957246098251813508113000997686349043152857577278904477803059535112017889072013736960009238710391891428757828869172384046088599377400205921495122291960883543165514127556259453226653076034474204159524217878901228482366409408773874377163672093227597279100459228700505178371380641789337300248022631189318238920879267000947678535120774874960723906952451434)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [252570520663333108910138647590993303552,169494825671578594733259420500797855745,22392612181561399754918322407315458,2341300881777161219535163002824525784455171,154206026214182859140728755763786553349,159526183382859106899611815577998596102,364888988044835015278616128166884972551,27098339224645602340967028900698121,159526183283815438914518523382678689803,10147009080681900193287676063058133255150465800200626293651892897690539074277946688649660983718790714968578061,159522208010750405368408703335570085906,1306833841974327220991909158584722452650004,571203541823825915933745202151511264359966760532384317818569383781901972000530087867308309235554146916376,1306833842055575701650287236786901236848666,141577630067663713524520483509995575324,289788985546274739647263435732494719006,30506011845625926320794541882087455,289791501119667565757524818067067639841,250567915559458273633900463311363872807,137394892148245466316869732586806952464659808131113,1287202963437326636231403270948787185835954454936426538,4040897443360881755720910542892,285804709479109633116561196507926566957,3831672420585703273945420019742591548696688969573855614466540440085778290398533684,1077386947982432404532166974131965207082116843343714703943013699875384230976399297571913274619266505185341,1388512247835225678711245106779026382821438,3437789811859641156055674889789178019519962920134663579395382866712762,3288099321908715335158465960124,33103031854804450847416860818053309,126832664776050022744273758262622948307744457708610764240442441128451662967772031339796700,24896644247733486843408863216819381188438979689185933962741668874510867295248357353703324458841504177700729161663555849160809106566093023,27748455833808976500777612638623969,45434875596309772331040014178818277,180786690857339587454879779502661605607,30830500683885788242436133570353384,3307908780684068553995091122409,354246563187936337726579457820912326890,149835186243687530351246412485393143383305349190227088547276332804418656190510216369196239352016476400,2177945404801116462586411520497713007827186,159525210124318249928573527304909101299,271179793743935201531046476143653558516,356905019179506169472387071941473016054,159522937622851845070133635881290471678,571203541823825921404422219464928657032431914146046482539188764787677437665716577971601237224475402508546,2232718262727469141405095684527401710479335530838409301017436879030696057983033681342737488131,291121621422635216531779983057375402313,204715715923878002532706965746575612236,8511596057678855234959782254638754530315955112112259076654935102293027421295345599862911919528269,30830530399282434243902862874024271,27423036036831769076487460338374995,4437049137593412180396773513560,22068687851214777970012095779477850,169496042804321699804862659129668540764,26611719850481367339888204340009310,8511596057678733506868693935293879738832201297630695031573273028586079463093406754145966873483660,200728275761249002707384825279825779086,314022468031065673893839007355066588583416303686577296467084647792094020996708012636938652079680741997516585957923215,30506011840787713978870835596466576,312389269295804185258915400229988276625,3248480404210452950499029424531,69726994904507668822478335536220769989934650284686421008894404656815182383116761703704226522429200848,69726994904507668822478335536220877836306149307213585996378522400745388231175972057449891770705451499,419651875775838914181727094788297077766469825710529831772961905141,159525615257484944031515228957016758777,10590215023459111803078659025190019768720095345773807678213630461051558540379978345199791683157978662458185348906691382219873807354708721230896273919]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 588902675911451068427349969834262394888587268677073863121168376262396738761323691228170249101902368165895879198884652020423626721605402846668116877771351856394474554461829978533817627120470692279716031287850283964473021164427256943350963029349164050465359002308589403272039947077313936863818496507046499006820966360523209755741124140598795642219296373218067846233633351163736214142398407075270860416139046062412566318280162752576279181015349755929723647099925331146140749568595237934941151367783930575924921549737752001209765256520978474204367430077993697710228819084138106901002343010966292324851391153522527503995715488308373777232002234868923453486189208770786373002001131703352722355635871885154684426246632643907225754483999648109895138945273742628047678418813790598126865060335430585733595539326661520994892932493966225263401268943069142480251527971077104634384238866631128675939814489201345051491050031733526424650747593480172047524934198196965406569002506561108320246986089498098628180736921382555654293659054010796114458011349224303606960385513088246180662350457347123366194077533185590018229093360430672219282510368030857415330923529635851473367805592414491622920043043768585494402278457869439671278195819682784374511469498060658311691334528293828908070658679784390185713582769473257772898713537738611156625153208291463177174130404460260198729338278783809214578326324161049824529775759161425802545827335112382572189534561972908400890912341093160370532765837576621453707742727470000594551352860167267232426983824613543436239629326849316714595728859357436350928449437916955971996160350558466645831903905785090375633839319198498061074037735206853078517303384773930229682406437139601650719628725626040938261416197026300594158807522140078278978042353952766706280264905709241422108586046606781077506493578470756637506637776979917559555863650354505168655841066096158507126056357024212131462598135225777525537020707172244047473037701391617665291421849614624903930007752015359784391496418538642688110323334118545088325530846705305816539953611319464772405121264163659327890335371265811707453806143414758370316096588147709711726364479094846145500869456972698720946430205448184373249097828008364133069846769726386860139169895808572244374853964172262930135619765101390976359730017046805238907693902604577786981146001130005028431546131978314126784454285471504649055054049920085803827545912039934076738887047357301844505982433764452915993193159479705822187549007784262385840269236075306885377485030040917199706983589835177144868162494027816790115440124685953796756717829959335723660975014820398215699297144183591884412798148220910798519257416201232853220364469892917894225372080225699463832416584179177845762295913352169324906333580920539244710739818363528690841531949180264519262363816169545837448990965013912613358382140856840381870180938541637191867364774231371308678556864135890251764534926261356443904746604177044994208480991565400297716228181229744752259886839553237519351262556731031395785197392305551918449489587595753410602467374)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [447606166437974528901801482594923707482724822594568421091072645664,26936753373896624423361110571653666,180786690857339584946068513693184006691,271180767448148981820602349378037619236,12163321420428110762377733169304316075284819795064770697766,26936109630568790988305223232166441,22068687848796336359231651895089706,3288235932887478994295941634604,25963197756447100751516811624716846,265863855385767855564563582384811285039,281811183622982011441178835392545430064,38944762048520955651369154661358130,6471137617292096751133777456745589411463418167251852678410321908865593,40242836246230291163457577316522555,2700651025758472938690081951870983779818044,175401428183101427229613827673078337083423846734399,12163081967999850429120689927180798771620075045264288127556,289786876145964189709578563828674337349,13070103765463135331502226614322835946057890073998031690313,26611719851690145459447255248673354,32453915510861569230414072198470220,27098388731365070221992709853747789,289791501060241607873256039778228804177,289791500535351403258168309819045747283,26611551471292030678585439728966228,33103021987555305858152680600640085,329669233399475295786528078589718862423,271180767448148981525418415401665829465,285804709508816567281951479211538979418,38332820811293227793163698293575901594708748829731180328542132476753626994516074968052531654799561956688264763996,271180767418438420582623332003373390429,180786690857339584946068480707029899873,2341312177781236247344510581603462275340899,36348613544294089822331009730648677,2700651024622568861949056900735418999675494,26936258217225494326579274665302632,33103031854803417739650354673097489,12775265998220678804257770508992953493184820728499219536659,343615579333458902830439810956124035860,1039013190634625883171482557994706653002196110870639438748160305663570197369314342527303785241,1633829685685033891210037702352989885149543874393626392614135359373337001057194099565742594843,5239543750348186795611487574814,1077386947982375366529576274003920624358648287696933690231294498622209981187621685751525953177650125675301,16054316580032935239795453351881379949956453067391900088668428961775172310815372762731096421505834,43486635129164976250902078178892587,14385576708219724237915295282631393613557528852029694132951701946947595002606403906904210042067756,13384332785131797636792628857864416059837511110169264626520713546950728807174213485601038361238318,271180036964461582246708094695778294575,690804753951345287136453446323214864670940144399803600382000111036466676016701261351289426811974135189692485428845360,3268310416200443119517873314610,44785699787716738831225136798767923,2177973983284185192088931761632634967268148,1236408824676999465479518963421275524883740274621202249936142985143637250771810074893543033794308956822325,2177973983284185192088931905767614252423990,364890610667298150696040607894729399095,401546504414265233750728806486720291108759901489477426010223287101,3248500954916242623680628398911,36997502145960387247928571922225984,303083537579707492335247044964052540225,289791501119667565757524826864502840130,1666183984494106938949673210006052249115459,353595011656118440685056017081438378820,46360584890873161827240069509713830209569318596626787528567321700594959252692465794026396673992773982681602722020673580440392,84326752191326328996149098852446307947457628005324516226107260722401912060638786962020208979720070136036556544841,2373971976685786453786828064611498833910603,354246563187936337726579473214343551821,25962682697221200165817739172125519,281811264772426257750606972362654227281,291120647708510662520489259239898553171,169495880129076463734144585420824386389,22123733203013410254319563146368901555558980438,27423036036832654574369339227609943,7553053985371306307080969106229152719516152734516737317722,329669314529127012710233048909237197659,766340951198830291271121039015334494178677766228548451,2923872924840597328651607569360796778830692,329669233399480131637884917059992165222,1592496034794548607265782442496315743960226275346029416,5517621556079216574759873318495792847655202077285506620271,36348603679460730058648637263879024,985572726537097490194943654380271779191675,21073691100041133644035859844684875594170174149191398762540103388414704304371810180834570326881575094001081739497241982802943]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 311787548299933816601670138909581134850273740888359166998003619678441964035824230107080255374019546050551225787888828991521692291055737081379528269811906516737692088599562242617447053932594174194491436718561369317047730419629723155167639301194716355192048910296317830299544632684949208467636750276800256003717993153508709081162554968917220145076003301923833527655995542916332737823468784904270139194593291501439149568722663888198282251464282542726910580416538130341541469120741238577297813840107388472957500960047085013228239454648948183833619397609253289607883441338956485570037230015725150788807521807082320765745043671464831597658452355687294249960124301614370482953422068933898347943001249954686454918108913959070405120134842397767056950265946727806847042741795471888199812555503797348535984198017227220463346165761154236724909386492262746321866353262759742098133194637957551442246939458277626917531699245946725403638245589866117025153288979079170656982780915085470303798545656582386729169952721451203001751744146462624195205800447701354333677817826780212297875288350750324108484447368979943396446296810118081469838532722252913696384422836637495361692988152014658982161178088458788980945765499871614038266679970377254471310922617093327848640753430059962062053711086731042078107263603080187905863474709967508088184541401091965951822632279850751126453775869298871162897084896023329652741416318042495336569082123057829389952709277292758166868491455708964373515698129048608719193421356389491897212567953853389361073760247043692237083244677550085243426511173675807165891239544805507613104028377527224563554371148840977426987448690056129209616685015822657551220106695317136935336787348173447760343812635103171691502311539582113933704360382130262905812874389076181331344999213708730836124910532336350877097453136336065781599150706460288900888671825525327747867939246549914113251066073292464059566358341177731566633710005896194569947710407375807571296516448232806513002739185331094663914299314754483248367648736718416349291806358673864723630129723024912198072171276981153826086842782408103801548202911579310165826921632046076490850938272657567118052913357130859537402883556682303556120969313154298419968908672922429479333080942105854511086583770872346479844320058674842936612012105216452644965042274559975067684619407124180302012975971184750361104270439481279723272348426167444455423887758671346806291514390029083955360148191366452569051073549723093161450136852215043164475393200614558387083779364612028592116695049798468702899646050105399630241788282336111336011580435002947258522351920827177656678656467719515245469566898423406967976355408890991999763969998561410295294038882254847921894819271772143931023387012431623250451696958495710936919117186069495192007114382764552471281365939414018889423142907989672377441456058180297925421271596035653317782927468100334726006728781185525033688377681367327214456110587965485462645811571204644629742042007063368314727698609703441987091838330206759412039770521939014861430087998261331558891894526667644530286626481875326254470157517157369195869906953826533213473416)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [2700651025758472938690081447459029421300746,329669233399488596627487493281627511869,1227449845708288248637107046833849226863996733317770051795624022220479801338476268199106836002979868908606,10294171510061119205007246996940682880193322460606086303704330850597651496762249170295418081430083531136638122,126832664776050022744260248668600133376812572626389901181971215615323926997250562089655538,285804709508811731431063030486280936691,30506011845625926518957323532901621,4753998062509238268276360879352,169496042804309609070566608798129331451,281811183622982011441178769421579328764,1595389806252153703421801825166832420255186735115377938,271180767418438420582497224612979154195,3327632183596769310482720335931462956866777672842677325467398697325275741883538712,34400779243598298606864944455752985,26611551472500956390102677898501403,696981374021534847465200782327642183867677,571203541823825927372968922925532412394620474474717806473202047054243363657444209537673466053805776379166,199442100303348863673100305463011460577570577771223140763595506659263785067725779899063583,1633829685685033891210037702376027351054383680074941009911034578616337611114530636093140311328,1069691426925276478632840240417,895967623865973225473998268126937501195297636252883126678200793612288237566638263745534148874247505812770,609280296867214286521127872018904135183801770197476125582668553957339001767129470586211126581790207221027,895967623865973225473998268126938495114174733980526010251946875364864258223228446436496207613696791387428,74375036238673618960098617189807633689428927026059097361165594964830869636072175204222225142736067877,74375036238673618960098617189807633689428927026059097361165594964830869636072175204312316929177132326,74375036238673618960098617189807633689428927026059097361165594964830869636072175204222240538583211303,3763492480380742175149576854824,74375036238673618960098617189807633689428927026059097361165594963501317299996966561686409907756178729,3169272790188116745079097400618,4991224191936219435181079527578862675425704101457724420773220794018521104470572344145896863322265350918217003,7339766774710052663082993812518115851611672796422307885105227951515716931213144142410407407641213373180386604,7339766774710052663082993812518115851059506110631845500937386351813806867255526232682259420686351834831494445,7339766774710052663082993812518115851611672796422709717696007314501489356670439170680825709988962891139751214,4991224191936219435181079527578862675425704101457724420773220794018521104470572344139850905986561303919041839,4991224191936219435181079527578862675425704101457724420773220794018521104470572344145896863322269750038469936,7339766774710052663070560306626807169359759416348459526740281096843907946875373767010604689335330987235712305,609280296867214286521127872018904135183801770197476125582668553941002789942371297025759386927672210857266,895967623865973225473998268126938495114174733980697649752523854917000393090269281065061506395381354831155,7339766774710052663082993812510705158894403437013328768499167726772189186205389895955097510871543990253100340,895967623865973225473937559725866134186807760945587027537211797106181379901867394857361621484322907331893,7339766774710052663082995269571661687573751214766488565111370096141292674901333120804645229453527521358355766,609280296867214286521127872018904135183801770197476125582668553951894484139832897688333181979610964925751,4991224191936219435181079527578862675425704101457724420773220793973919630689023353978376029410076488783469880,4991224191936219435181079527578862675425704101457724420773220794018521121086084600261447465955373211526995257,7339766774710052663082995269571659877880645115506338964898976306352781104867399311546980435498549892454915386,4991224191936219435181079527578862675425704101457724420773220793973919614073511097862825426776968627906256187,895967623865973225473937559724056441080708500796109414786691279703280013730230161927257165636468692065596,4991224191936219435181079527578862675425704101457724420773220793973919630689023353978376767441982218964147517,895967623865973225472480506180029619874300466014257289733856424208771142655487216844890291049112300264766,4991224191936219435181079527578862675425704101457724420773220793884694855207905665235020897711503947837054271,4575734696852143495494330948928,124955209249283256449122860357813712959919793304941645853184384175617207446480996349392719313443036481,7339766774710052663082995269571659877880712518666627230462795917398192707458838803602607098061809416535121218,30830500683885788242436133569862979,3248500958310695756813893377348,609280296867214286521127872018904135183801770197476125582668553941002789942371297025759386943068058000709,109371047835201809750243929214714171758639108116725023024336567616821727613114897879539706128209386822,609280296867214286521127872018904135183801770197476125582668553941002789942371297025759386927671942421831,895967623865973225473998268129652813850037367020488937783176686960828296872643045693364009108291270581576,609280296867214286521127872018904135183801770197476125582668553941002789942371297025021355026341150432585,43486635129164976250902080594812234,329669314529125802308349581039601458507,2700650360008501615829978394264931558399308,289791419692917496797961727574533381453,84326752191326328996149098852446307947457628005324516225886560410237409619338782799932430769276611610781759413582,33103031852387927499872723498966351,4679299415441067845835230517396195980797822309227586015677873241659032273725228354879853017177748824243379536,35537188440980157873470171854347601,551688214137298088192030813812617148616916443263370517292272729618732263224486703967998539783358190847933463297891666,3479275619725248328994404160306048305324989779,38332820804573446520244019452522776926686560508615392635142168917741055082294520520538938342502797938877975305556,84326752191326328996149098852446307947457628005324516225935600267545118062806249904801240663152411262691634683221,41657524977319447509379147341180510025884494830936,529524585633469239166415573165872674488980243533871554335866059682372652498830177064869390954221194334618755824459097,13731926387110321368124134350590634615138937980970755169629,270789598507585867264605467154364666754174422181538955270788393813607110049572699633184068348351581428609106879619098704865238366,172635677663016965064133487897865340526743295154287328163712587165319510811786178505786242240875283290625553365323123540025777503,2384782974058681665141351010199418977553503505122953061167274255615733523085286715498505095724865414639598328540105317819614996045152,3039141143522154155689558498146896844256257073239084903218390529230011868176956862151387631373652518665042864464658201209117111557473,1039013189845401809844340443258552301947124187812109403637470566254006933965182222135906639202,8511596058176178471351476935138829777558317826032603815235397603254358499177332776908932940111203,124955209249280769711457293133500207339347759962125983354649242976711787271812810354450717736155290980,571203541923958477276022699404972420656313486836844955519139214779947390811692813179082908416280227290469,285804709201802601688288724543343107430,74559475516588111207387283848088275680823954457151388118728801626727424270833866446935631746660479345357070900583,184143670566310402902321250252540734658816256928414920904185850155247622228618324830299291192632598834740861278119604567331151209,81927092120364849942249887192136539522095855030229753633197782054280974369462596233745622760570958372927103901035,7339766774710052663082993812518115851611672796422307860585299297661495197479591708005460469741387418242751853,7339766774710519918403701369009094505875442482948772250588088814067844287761029833842907095681132422884334959,1486422505706709907511571975740275187359090,139213606577682076026877718164925830325994923629940,25962752094399687247799226938989943,26043505326505768456881824881745273,42269779647145509667787327188376954,609280296867214286521127872018904135183801770197476125582668553951894484139832897687595150065083885919613,10714348990231509966298585275449583180335404737894154496212776846488370283988265011364085593382319,8511596058176178471358714492842373353834776453288865596631946738372229107229695169980783705791929,87771946927976529643918010576482985436346106074664650452956815721074063048455640641152522741304368635,11374692334266168760002524047038643832471592447]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 439720035992631314300750870801803091944322983935450194186029002522268459253423323589468884280769512988866635708612784351328087545290161591858296370636675597347074350286559507177770003233396684172779795684770368857433142948018596577641627348275391399075804526598303627547184035363676547920116341061161561255731478187807661582688272987055570835953532805807177613060951050620918639361914993115434630284701831192230959034625332218799635463663059037088208061850055510102560379967343556954766366947509697209312243824957436253969395955663082280956171684617016592230653654759972493349249716613645404642527021910088884973216778260454752122353243544089078688865847679944326435456822632352239724966546678807226264386772089896155686311305964606928299251039253458998003284005093965516448152397155235319164174882963068166227891656466425699368297313504878388274897263812496222455245297982437094543676202531787981614468467711459972167302497121442234873834152534524398748217829975135658625494819985580829584558425871456780828399769215124127399649694594927199699844453365687962973829154569284273560727533650959976887681313686976946406175911746862413599933232286596365097932952502266734399236099473946931807338683226663599601812718299045025372184034149938494054931690855787389570051581188453914040209221150317098342979029040048559755269872905145986120121790699996035999318168329970595336248244139053014576838793673556613374597766337676839394405990192694993678173389067356750476383746120416483352123253647317491188277141615411444112287923732918878742744356496352064088135830524984321806659937107312419644654988822108886898789901741906722379962435577679208745365794129482333414150971013456373009505179580562576723270475884941326903960523246139290413056831761072487200229246339750736405204785031873789783826408005784797806184878384875985843031324361627333431644952166875157333499871389202831588740618223277206281304934281739848437170094159463374883924729119978871934948140989740952165598712345066100500856398818836191236785448671354025448538798499252325532560412971750343480899947729112058517919988088286244773425141888111871370596829249943161530187816793597187926838667613521487763106167626134020154757551280033246819807781301509648472776232486690693660511457874651767071024087223536446994072894295154233553445144215893496884694260448643416667366452517131760216939340369343235564067831797805862148652056621685839537357761138900699080837886657418567197861575399511788017489564602134832191219084985948660833915046008612905723449354849457495886863580237390760129606280032831194181007176808647902549355052823875728600493427801184587955293022223502174718722664505464001459845102502626107085371328482334949994725579477308036223809336606105404756296529242181291888870794153421598056858535759052643309786453311980677048259990545744893922378705515752655613886145797261110842821091088491993285027048151877710242187735823744580250764692236036701908848443231094016691449360748026111282520822847834124593605556563988712588807221186095200253173068833307326971843418043733552103547796651143319225631408236968817276774072669116184917064253227424957100876398735371383879642146043873374290809818893446653813128242399805452)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [131516961423629805484515514264611425835607154807513331480696649561110335793481627938992707895160282688,30830530399283614961624373072928321,916125326545573463369015248654768812420535336382254450964474838290432134313414778711194010278238150532676,46362128188651862206201856055156472634634835959860865719985863885370385416922291818854555500250933981340445677289668646280795,895967623865973225473998268128748188341601982057291097461119805712366877522474112304421751794450707881575,13070103765463135331502226938910752933639117512372444569192,5457512813586125528547397612206785330146072341785398394334529018340085600233551611856798858916165102235185324756083777136,1039013190695334286053647019390969151363365098625292770816566101154462041678375941168947601017,21073691120973750618180357409374007252951500751881468358162537816424205912261753333687289336317641221439730979296518642704066,26936109630568790988305232090537864,109644454175802172978515328483844256061212950026805009487303154860100769359293536226408686723686539223,19489287279121817907796597364656468916083015339718654565221680489533041736689054228457,10147009080681900193294638588367870267146668343164283956040108037071088797811897113083163178748181258585612266,1043089252548032926193292934375434857990691130031893145871800075933903953509660580224812261355,8544987156873485731375455939272941883140523094858324943094116870340302395827018127522800106807276,70000534789107595111427735054965651677820886344366398913179639466591575929409535897733006434882887661,60127387775379220124252410606555345800093476854263940996621959292158423525755408198812214969371876640671433596910,8544987156873485731375455939259445453957905540771074748087800435327852694995990008592218397941743,126832664879801548590533083423356200093792875834859137458292997308499364895528720909541360,8544987156873485731375455718403562356659864342858887155222985956892365585543620243391443236364273,126832664879801548590533083423356200093792875834859137458292997308499364895528720909541362,126832664776050023848674506675562197812423335417243319476247979520471489721710792501960691,9101565668214735122461531050050619940655183609424211128033845714674497556788914113658933031513113563801133044,1889953982473165152202166520176978104374978493339947639180468423204080044284125173,8511596058176178471351476382958665658463446637370217622980025341479553880292839672495309717053430,8511596058176178471351476382958668950276250981269681758684975104323054791548113534980027270635511,1039013190695334286053647086807291668159593142706537060463435900005982511770326154171627675640,126832664776050023848674493510722392826278006020609586797834230826529480469860275544727545,1077386947982375366529636767495779323781425914205698223814867133642206474282922906084774653247494048784379,5659072544369420592221826398611375347348104980237696113953096077481442613090502179179519391228165697595443630482013659132,346270140607149572258312223732376182781,343611360027678466310583013600007397375]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 132259916541701514892135832364864647708183134097027418805116382361333597573256372743430034441616923881589961220025328608990181167490325707505465288642704773138652333761191182629694795855767763407514005463676283449600905545266334019464036676084027587895516083020073023187717185372850041138637789256179923261363163463584227304073285593809198735309539760564084824436481864605978529778771347812743007809541770213867542809723809597816275308653711162036701708007418524653998231028450619246204474402151098049798575876834497535224026068693656406136224633365567360662179746707908020207634308501902355382262839705700166347869012078239353225596476674108532962948266699435649477034022928380900935545347616487151131705142841944852872284344512318866284498837957798608423966793745686177952180272012713066618021489325001226418856254084746242304031393325835424530425865474865979327428645559441021352404751278271442680416348725161403680630354859396082530927990713737259477435016841959218888983908886649389706368282688856416907059932901031108918058066239260244907763627934866869029517845459452205027200676777043224064418315326065433398909093407719117722387625936920736702581911149884493131669961012773826438296463054443884653447182964771247473194425073650072324161348978392558384041788030902520820473051856949348134228160453975083401658762906641412591966065274591820462214145636418596178323896093080028748538106799053009561176719673825689534907075528415440496974085441029931083129393619496357198519051919416772058126680291746706037446163214745979225381762124316530509366546961050253962025224231431470020806542639649667227609988101505224320200115004330548445969924088409637101647710330225424633850009224350412684503815944352840502477641592003105857786790090286001675979550007257102128757474299712871745894110780537752849657109968963931846418284479632243006113087718707573911656993604750671951413995352922930363502067196698219471827996025424098832386285747160380759269990932371641246661316848415068235635669188672883027413612616694498415833270357665437212181095546272721651969827208871257639157535484558203352782769606715447167609289983136505891385954430506045711031580789294676323556782399708962098314290200729625718495546040619849986724217467785086895216271134018277550574486402439977431974948383478866945452623392527114833885318847554442494164589567858409832600610893061805811148212565961949755397827784920442835024379156308000471163363855984797116857638667451568294186900300577038785712546762141620871608652097109366289375559119779369029608447336236338866628381234660368072991013576038056542680561359830716059091218103584573665474243718548931473828833719354392439883713162414173245593870379217010518573824622463693455895156443031648063946871338109185939271125462492414470601640832863444184627842030142770219762629493750002373615460806381524859820311199665964580255726195781036661089838399611217591382827351010354919541201135225985)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [916125326545630501372031129933752531779501259402405566699563564733391830247589680516580170632593303740622,763342680902110853797198733399852469080582066925740381,19974954502178250175526462841362348642743617049481689445534633591967767807990356353379,951961242420418330738420214694969798817302373036381551242727684181958015761571791948001154313352789959015,11770924739927883088588951477190821762804332264911628509547,571203541823825915933259401521490816775004975106701774106259502455305116167133975275330611709208462205294,69726994851541249503571704287291359464668184044788324906530754866870759712707071135950845671817453937,402582038136814802204467574,281811183622982011441178789212788629879,38944762048520955777485351886037368,895967623865973225473937559725866134119404601661657741379469673908305096175601965807075929339044349190521,1069676919372557115727129190778,8825953877871619002606807209727414929835811225428526861382332098204324390625684740300368364213953876579590527,1486495614544562196038602875303413881610624,33103121022758153324481315750027651,1039013189845401795369114581236995547087451344463668299634004038973791873427808500370050195844,35535793401932841019402456340109788057689897450488836417775603759839969237693544020871470613783423615073487114560333609542022,106067228877151385419309299435674035805658289848732960367649160,656327998529500117824874802206270494561156895853189497644417431996170000666416217752481398768362580399224454215999881,116206206350148722013907998674788076278134968791260844425716255316240664799085996476428115655998906763,2852485863693410373925591327116,285804709201802601688288722337874256270,38332820804573446453551460094754864728154007640637277860594364484897311928564438702428753293475695047134387741080,27748455837436639403337035805303194,5457512813586125528547397612206785330024625886913844771004046789625562690639746737731736278443878882242484945919619998107,523368022165282601789496977220815499827932666553913145762101623197747459261136633375671248649893863773427834265117085,69726994851541249503571704287291359469605099500329806409455505670813044895998424030226011783579148703,17200721430230537551976871223206308,17200681789551288624370806341869994,7339766774710052663082994905321242585556511721267519823652644191218019053850440740912514961516385715246703019,895967623865973225473998268129652813917440526906921910823424746600005431017106830901724224618296586117565,126832664776050022744260248668599814599780409561914572038961043874064496686933479874732519,69726994851541249503571716952272272248511124323605563385919156701635716341755477426120897491858727411,69726994871912606463216428991671134687927203651338609043216996574601731026435756319636304521129468410,20771713103851376691980801761452543]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 322879940157851431389488818407856493853440978239542223392734467312954201903790734377585331644567836302011204184249695659987670405351528272021475305168203824917229072430556241142175778372741570706053657459178537977396057089113969753197727715582354809575638777442886250956889974683752986134906072208615938703422205607082363607095700105925349518391618651794776752928876273216960485880556058688771182906812754091790778703197490718067017862357546850200833324415891876698103884061645544347820859138685144605829687341693484775474573160526469895487586128516696400660714251568107618220643246100071845662029542855051012207102939393449002558638821335856324281798912590854686680198848808434853304284213648537201268517057399302328897626475111163537095485970090593480191000535156128844463875366190577883464673964441612965680775344238305638507142204684756142458515461787697140399912673003362653822837687092663212325095639516184972709474114235605073941409530163766137044143147084126362441804970401788337140545824190642726181225519379270383006027702088758395259770812252933100635574789549543692746998071861593368794320048167312969059773335606162241865470970969141802950993611746957107571519345096865051372849675479975427271354658990335042049511337927852609018134078768967742421440134479462489322297645758463332515645356213203087510254403361849936258727100775513433484978381169020476153414889417314950315422765200532658615494735931638305226227124300809675476957407435217147872314432732687236992341358232561788752050881166124551831929641695657074618734469222432353312417802879206354271450542673760498106590350720862726542902383426158804892504233890587673423745188604627346613010242262892866940765111258332506903268666793852687996287020963666964755341243434754006465556868107559581633666954131075486317594669479602228343389161568215827712211885391052071635014341684917146688645990661367807857316436535257570955094910643925197764827300822135433803912471114858464858004802539271605241984241761920461368304481407285156290999648042915235627598381342003819908147471173817577742373712396394499054071969195413681989238267410398265460778727895514880713913313364331252648901292493763931303896552150948472198780882104853237650006120286998797751825192510078323817223863305718211840385824859520414570078329895751529937233768670574137326666616454756405855514052647333273238324447918138685548165786708119808005638301497280669064148003672351870771485211841568931250048097667058521286294519727286740254355152138773807036471007508120725849475495231465572065407506504988054528084555117670157771684155703201313031352464940976671372407515992621362970808454031809531728792016764810471082106987646002629775498487308757110316206608249697835199434377945901455855297206032292937682984223286150737457626644010109358521222837011130605840500386976906390986660185889864706340586687165714782753658121988319979033558138602316491801057534567120266784423219139163081599914893874038225)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [15482503024420168792023956136303688305637257026600899907070014147585501425284711293636,36665756832581306436978679590711146373297222077351788403636435744110781132,8511596051213531433541469354525423861273119308921080215596796353828198824999015180170544749323131,17201464199093058415306137727837052,38332820804573445352040538253427120300202727473759034847178355998976180183567030851675884895094444382250539787139,978838179326551981264623632507970933404675617378232562971900326322258291009328806362526574690701192307590,8511596051213531611407165121726531554241701161293885606750158474675082577576186370477280412672965,4679299414620781907404307780863845091740647866562008162472226278975918498181713319229160042581464389884421119]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 18310284589970521898244071515089268792822616577780350154076455483564024006036866372115019177679488494273981468893807895432300687726425677784689539222795977602880589332598757761597705832014547848489085443717154065711178667675359504633507413345153432580484363655283118089073478080976220579302881578757525800927855119839756392861157990783578104115323540293797964058656191193955731865262377897962049702254915884400218832626225587347320237533569772923912557183803540114663707263219973848824187447505315283124059748344343686058489863540785928807319889513637107613959226876527421176775888397311774873816644268231152320594019286413685895140038296890242195630706754142675493015155597183629075957543942455261235581244777112940482315040587738372419852510555003000706184661460392206401209448695474807929651647730949523937556530269250374612615822587077649978316588745695229770727924597918890246999134578128253945753235959989278864191445025314098039288000501659040841962522136820050204814927287261559995525648006175125678761870993652843019879808266565161434799434269487371357687944988179346238486578986010133664721743436083332888040308941035249876703982292756877142888342931980041121991089819996171903798491596989070774110313519907360543078940535708106762909871915760334009089701737423740190944849922081836762007333188961163646322677864814711390295994194966917016931147350060798593236627256564898260648532462537092658209577174868725133642796146631237122421499684332573744135461506085409808504179833407967380467834171304382374274825027252564366653527102006543350274360077086640091715709344878739416819399839394477964128310078878170458697723791958445667825936723711894633790724848381654621533787209806040274850858904124064304321605627170944076022995395222647724740801987018467700146869033366999971426216387039739868663174543468350138824985485350714300958590936610349100227445889925088033767524134153876667031058594410151453643162218945923923169295261066420889515746050808465087674433825078656131830713295680576690736865012178033269191939414908290418697999936035359987468724480896473557299065094804423058708793888781470313893303799871606180153850453158280280455686910181698454656019077127994083300803549644142600020469753022594587323725962181906726265892713407188387648894382501682554204670164033204489855817349288068304424265641687414430664208346938486469644076812802924417189814533375622184932203372550042024343038575443478368755184278970995394091094447927437023176407988865893691526737644399842253107213521798970118439527575401656063386295339937477472431394757598566180329123546631610966554660719414141203761914207597010848598440207329720456243970051338159986836743514539472623459892640550058887990969647647704119809376103335479372981276658662685074572994320470709058818885949683889234128195730793279510536751203517599352733)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [1039013189845401786320979957093172493490104127329170513227969741164149885918172607741998244868,295170747420881123578156554107101086681994301088515899971380601490807962899829799107159916759592507502465186824735723282139030533,1039013189845401786320979957093169681201401115131204174141174055767962804626992585086815282182,9101173711790894859692167319244151907637434399519545123984995383044064587504452553915705771596959110188835849,7339766774710052663082496489281707875656542390532440188991731701929399622474693974954182182305319345828504586,6471137617292096751133777456745589411463160673301549999291447904609291,571203541823825915933259401521490816775004975106701774106259502455306446368715137773679046620357291254796,571203541823825915933259401521490816775004975106701774106259502455305116816200799199379416030140990333965,69726994851541249503571704287291359469605099500329806409455505670813775151875838318908653677362390030,571203541823825915933259401521490816734561763694905957634300077673876454750482770014423761299266223580175,4714342874379803979978128139280,571203541823825915933259401521490816775004975106701774106259502455306446368794369563708783679974817244177,571203541823825915933259401521490816734561763694905957634299720845617065948907167080494998982871291634707,571203541823825915933259401521490816734561763694905957634300077657540242438877431651987361356655387321364,69726994851541249503571704287291359464668184044788323078672366507532052523440223213798872447874868245,69726994851541249503571704287291359469605099500329806409455505670813044905901944344509053982772143126,69726994851541249503571704287291359469605099500329806409455505670813775122168904891532249103765447703,8511596051213531433541467808507246028401877935154824594564497864770051373697207236144583372022808,571203541823825915933259401521490816734561763694905957634300033066941539818253877473168424640057819898905,1166976737669487534949930999880446760260841972243297201997034874442045471739345756009327943356034140185626,1191613929833443381266062864966699647320180072712878346880934754552647182322327526408517595782021818459163,69726994851541249503571704287291359469605099500329806409455505670813775151875838318818561893337244700,146827716497110888954937753463078841395359899926642039619674416439839286951896965305930289326975984669,144640465772327877030565251235961220030006730495748827183248645833429333952697589382706776149952930846,143546840409936371068379000122402409347330145780302220965035760530224357453097901421095019561441403935,145734091134719382992751502349520030712683315211195433401461531136634310452297277344318532738464457760,141359589685153359144006497895284787981976976349409008528609989923814404453898525497871506384418350113,145460684794121506502204939571130328042014169032333783674365333778529546553540073528137853280949740578,69726994851541249503571704287291359464668184044788324906530754864876592923171423552221581750965478435,69726994851541249503571704287291359464668184044788324906530765759229733471124952777746541053942539300,69726994851541249503571704287291359469605099500329806409455505670813288294817188164554141349787575333,660021936610412100251025962215658958355383121409795636562153857934703722304792858829660571245369325335423080797938726,571203541823825915933259401521490816734561763694905942660484026467814199448297054889945000836535079248935,1039013189845401786320979957093169681201401115131204174141174055748158182588169699867530208296,1191613929833443381266062864966699647320180072712878361846711520810203362587522367566230053481683976561705,11062503686205093260427672151650747020260320298,69726994851541249503571704287291359469605099500329806409455505670813288265100580674019437359497585707,69726994851541249503571704287291359469605099500329806409455505670813612783654239100746220515518161964,69726994851541249503571704287291359469605099500329806409455505670813775151879465834381375701344429101,38332820804573445352040538253427120297488629499401580399113021688556848053337643086391922354092645309518507516974,69726994851541249503571704287291359464668184044788323078672366512184918426059851330017109881085076527,69726994851541249503571704287291359464668184044788323079029254668581863310509890061397442597455242288,69726994851541249503571704287291359469605099500329806409455505670813531762963013088516673705154290737,571203541823825915933259401521490816734561763694905957634300077668431936879500160544605096039768616182834,571203541823825915933259401521490816734561763694905957634300033066941539818253877473168550743048825447475,8511596051213531433541467808507246028401877935154824594564497864120984549773601153681419873133620,8511596051213531433541467808507246028401877935154824594564497864688921735282600554448794366878773,38332820804573445352040538253427120297488629499401580399113015695303428922035762104248679181004430678594882217014,8511596051213531433541467808507246028401877935154824594564497864526662458453387191057216356590647,38332820804573445352040538253427120297488629499401581001960047435323228826092553703220030416459629567753907708984,571203541823825915933259401521490816734561763694905954641144724420188607821880281746718616760730255467577,69726994851541249503571704287291359464668184044788324541155356423180771631816693784867528574685520954,42724575324255068993270961610554859791736580292863648139956299872274221676840404382735123533426395451106863382649855067399227,4679299414620781903325261017264052770689529968188669482277682683968832195951934902394390981263590114080171068,571203541823825915933259401521490816734561763694905957634300033072387387241780536078229695719357091521597,175401428183083481921464366653289968014589962921022,4679299414620781903325261017264052770689529968188669604940185870928997476284666151552857667459096074810139711,571203541823825915933259401521490816734561763694905957634300033072386057689216679902358649918144825631808,69726994851541249503571704287291359469605099500329806409455505670813531753060701700053246135136003137,17756431249282410461694938912491495122316182743204807354375273381570731782637894904210268608373826,1175935716638198751792160769002720537373328554232235794145572950416047760193195068374237721688498484913219,69726994851541249503571704287291359464668184044788323078806236324902116456365640260936275868629705796,141359589685153359144006497895284787981976976349409008528743919654808773028526135113876933290240353349,8511596051213531433541467808507246028401877935154824594564497865013430385420712998189751194461254,69726994851541249503571704287291359469605099500329806409455505670813775072647675804554239693224518727,1356792792903543783477529088729314455074877730591075457495708256608031472608109637504478585928,80118163882995619851669287378695128730609972638328796099172049804219970784474634252341520435191433079979518305353,573444380992418309012837419505564224554624378380232679434941256791847714789736380097163696205830017328202,38944762048520955687408947065431240,696981374021346674534600306441713573471449,13384336861194500267932500066171322466602687664747540519756658411299641391982695058679875367970095,329669233399475295786527962039607272752,109644487566905346194903074920944258403732655833899103150266212922086037093212855847504100787866412391,109644454175799686240849804682668628675766719787780277095520809209264359905450771162507903999746319730,109644487566905346194903074918956420634731074079359870792096486892556967487098903094123677400053163409,949761415137564787449334042290409616912842781928554961531201220551004456182124724519043092075341519857043,83086567452874292209586307380886807961,898207642148088596028645989736090997839716958858116061528854420623830002509551907103573670897878487377312,898207642148088596028645989736090997839716958858459358489671339320889554866492329097272175864770164008396,33138002907669321512460810646902832811555923810333314348652694588287381381759262303797301258163002148295189231194264016365009,898207368608151029685041614808948703736685345845488829840241897162073479728164272225361284129017817540058,898207642148088599012706854677726684538880555810508092173094767508445389144318655175937977819609868379636,9833257731147901525878060910973517709929772234618923656702,266541044200261600581040037245673186815]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 2338959878774054135579686553444970460740355948369746234383473495337802444048890567027502960673743123812442901016552340060087042219920655453369653703693509008327878819524846280211344434155729937372511577412429064678631581607076101360557380100253833713679541837289985823424733947861635885116698978804866943357566849872186338318192000523282896438461300260459980240838723302823473333139244122931519573401432171784367741392173102901408518401179354795622765689138182764197399210929407405431192708810682222273568206512012748060666218675537277580456888702700198421000679303782543853048021639915905844684606501295649966623862101265634300974165768788353342907073420147057369389603175584031156224970372046973788874074504995206535888513047669942963980336716003720265304054341388317793126549158215446085543910831399762645559426889136374832296564894881549701459111874482014445748908945356910458361476047567525050326857298598934458916553302498987156758560157876836529728343076298907599658988363576238207423890117921318773475503582723130501310031915358813994873631677374118742472931499595992359922930015204464474068542856331841835615639428706073255095088271470908103854475653818541616499013731307938216087122078919926918436639244819755736955390709263558774045346979423882717925579034716272233709501590951767673466689265607705972305170226646312299417652485491881449648653220013306382439090166917004249046018756454596202759002268770985464848121271959098452615610022835861751587617394665658584342975368361587401957020292245898195263157340342350737450229754139750616517440639373429526459136142382410153673234032978145205554078918717783545944663541469753305702276791722507230571073655684924056118315026592364796852175046583215534550836975909155163413427597737087207008763470948906351725536656157589740845488368839379021405781238259627994356749382929768858161264759290133200196797193783722716564014386517412015694696711773812485944326918636374625400866306963549371375255023959584310958800883823671242126347318828761439049460701401130755166430196159215887194839225047234869992902270088356984610169453099392241596755522137657403610824808198529521368732861915281731579518071090539658663013637448594018327638221471373053389957368895279918981726095007880798738662165249487941197247933239712889521621708543865451959136402406461802483335597485344238833632483202149101315962917339168245579919059183346513095865059154893948695379365270394548356631365936650612034055117658027763899938236745409612309502033948686988986052642628356441715775437562182866983368761328663796538656864982006752311860910986030737251664708332023785237989363171972422373618135642851306563019379214095080939512396457587496318232042019854515479969451758424028087290938868616409230844695238308099873108253292044461646915886647195458933597876261481969250884775818350485860024384518581880639580111387094246501107521791018318680209736731899264922420512609627350146150902091141791153663819405751556808229666127069564082199246835685682021538875048176264406648358394381837673154583014274830976747210298344744039142911258955806773086093)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [24345959509686140585095252131715266182689032437349003368351211513880302449702075475731,4679299414620781903325261017264052770689529968188669604940186236616622686307695161470981316214524178101020436,506876872688967926151555479303217893757602563304115717619648145178,4679299414620781903325261017264052770689529968188669604940186236304406809010395702474065846529850988524840732,38332820804573445352040538253427120297488629499401582207139039749922206763641907030940113198055102126366556006177,330047522103732358644606755,336186698183794974225942012079674766933141715277877196868838663054608604725856759654281406854447785670111868722718507,16575283940783224301433861559108322650397408324156905238318705089008231263201219127086,2754042663436009334794173064261158562272961545772375043911945491357191392305182859597688270381020002518837876218516318110,2754041431521905311908101157357699862452620346358666134624615908174219493391979390092172355585476608425527450553182398402,106067228877151385419309278831504256482633162117932760737064899,41038415305639034939616853726114477342843255254342333899083132388512371923478386027036681387858643248283325147092,74648442579271495450645179968197336338705911357978473246350888680270754153113718682001451525030914015,16575283940783224301465126145697425565198352738625494897913377070455269280604842698724,184820591878368856146743089842004891909177847404244348366510983927048357022533939937974018813757436352687656776522708489804556280,144375803958709357138778919944180343943632579797798505462696904165176737254975360130097136887050381311]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 3385453542076169281410754714541443295971125751128201372448013452369913373436720064833794531003367049798472368475853782747835175664366893947056113295790846295344626363001649063539203518683589892011475044162855479569887744948675803974252437081575954469089197430905977171829801540068504492436626324859881080366643358334168588576649091603218465808111348838679516955136845140072970421945514562117336203514770516421671500394820274842732866274933374718836964248692725529135075056702154476072822774673490875504655596157234537803721654946851553537648681083195609319316170669768426131840605724695683318427765139259695546794856807233035623410274005220948095596004516659044769825995975563355774759246201821599809267580482450129517316540788403095728322110528976543735644100561268580592057731735837651913377500445715337383541088314237125421716510316334161881188608255116620658721703735228107695189460659289431603129243237006782382659224900866583318024926331440735445812197017861993269129948577492268145642750942904863025094117275493491719995125086938018083277263431609049558040873662740654373494241504891372394329305323709628034553498036159479023891285018414374356018293952964903770621525560327142948110673796646654779723932874242842079667829641126181123879823876504468514276553642959216226347523175410584993518789802095897594120162346815174758388726965559923040789011193539005926974264520739028077050100688087212740043484439252875099962741984669253403442708339907188166092371482874605576898030582648241206147548201586884533739216790597116601152515310268144397746505006621611737675606896433257961572946837718900256673766429889230558264809773119010940506117193965882191111977135175724134528498901083687064958838045458802742959824118334547794525448757411915781979013457305522418329456948646485914160570655569193973910486631926914909737552986810979642547266894706725607261665037158720548089473214951399448138709858566660125043657095852482351367322570538270574736635901893449136136478610571793960364025710627974930457276573630863059753684356241391627532807157211489931399115234726061817198325541451082107078404588262224693497241621616642166146316836951074863117800113533497052553868137090109281702026747604363946928103676602163373977090371800625129756282690347670761636637347649495889905523021380910763288473635820850267695638291583176674491689592173982487478764407754537442487541766936918384491772124828186083103833895540532758322048686074699777860308149366121550710661519296709873867983674081997293399321728555878617310470467327879428394640024311796508719514557430472893654120415741345888174361925915628802640225583335021372196971266175720155292189692800207740488580125523150174064594931829886097061236932140613167551408141983113022440134099268571269294213574087584338585267087716276191751450580497627712069671343792)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [22149282682604647735483952634832951,74648442579271495450697063872420355603607491009999703636925475272103067857791024334396672020823779456,135784726042896173477211377700218393035730166424702527761153735679383022050370527336442332,1112348475743405453125315606120189075748701523351163107419371402952906811669872984930434263539,9112358713289977472002585445336588908533362879292728175979490532422384366506414706607987963832830,126832664776050023848768869779906682979107141948872565726839501605150571404667762523056639]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 909593380570328935890746550683508631166652662145652342767222600362412932890075333251958277323468587588181329316164412779829473956475074946554700806017198904248914211766467160511397275549698807816407447461172432843214721668689309944770188234363593701203086903420671219774541244859086700232555881919712378130412463973407959200378343891344445807991101895220685443010902282543830100848087587415450281027306685788007864390894842884573317520154976340330044332016044996028580115859614307785445643392617856198314196467793192581872772226093226035452171939995993746189903777437262119482625255201239190865753637026868686711169027851952401606074437494627359536042650612325423923195449299789610686076434516096060825516277561108974933605840032179993940299255993609931304568125721107697607972948344615054585432601927724131495197899791010882982815801577354357449228480181778143995738476404180528816398127137469619954780053368836299584174832276793572320205620393812672276082760832832448278251164659008625112912557835281453602770588058757152567354450191143473962441241209213537083681251655426290498743653869284420934151789664713737027262606186549803620119567006056102142515982204409041050966712507359725283378674613923383288814563626365244425193400409876338117510234948477882386945003293600378200069932960023279759135025082178247822335287639003790714484582489401795720721501430915867573682504722392657703274827272461449921367457142389202868656681494043844325828133240831240969873070968609028161345258571386220497991131604390587773539519611660842550775983921176740114463080599802540922244586602680082574610405232675881147558724235601360866776519624500069755351772807360314089256581116428686792495342198786651827783555623499063144737514160505020164076511680357000864131685240125413258615774317333198420607311768943412023261383453189179519864005228755177030885906964565882779697470464711479977674650391294271724830719681092329423411761798134920140581279204090089351191532171391070443723779283880921479441686422281390406892859424053096145106073722772618566177182294893883416378735003099584931894243738841258223097945388815107789799644256945607899029861633144168169880792870766162940478977151236609138274195309953120839600574955712019834664691221418896689570051856457687380240185562349935537624588078490442934347480536250407033884076615861246214461410449616968800778016408945700831076859110410793941504877742948960658963285480260657064823066356727012106419825553464314240457200342312798379977666436169917708311650715123819526457489340380452570752079792474162325509732576718293377631399773452017263100906583899977053396999614237916340079814404650452085637254930440363695980671649828115764028174661600880278809881999406432134442821023256496444367451580897989679339426089909302190854329159877963588388260496)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [16575283940783224301417404504421190556119405081140445283343961874924685308881241483964,175401428183083482408301623105602656685133379578564,311057931879902887745940554864323603174,49906512098193029208099008981597097210449192329172169282270838151072845399417011044180426893210228156245290887924,1484762178059212957493869436818953846679549267085273861,49906512098193029208099008981597097222209988986949626758490222074552656861723813061102612085948964801014740921320,8511596058176178471363236516913961175595931468393171009337450338112784460050437696308460782726142,36031585378525527780536688733776988120360632434850384250930620713151988434240842184244676210835895572611379481998823268658175]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 259872848879220152032688689645300432721126315826427686521795252475373388286732612808086147376676654912993422027244963951169763293123405549648327412751206691227305769752949522990059757735412764149501091520044838942676489152580742068218314018402200139589701745800790665546374056109570155905024414345942258059227351592210006147465122615332958209483618900241582226975963309051879906613492676347041634341799497560118653705191230976974964116096445495128472479044862570930945159974038224223381674113262067752620848197947569039491159004117518696864775201276550401289923052684956627693335334598080051429438734721365480773675321874323373818606665586064863190439880032410559205187342769989448189578275204135074622169316689026004383125134461721010137049891217438649152660490055303388745274396496388859659356714667301116282037703353267401444018019414844545140939697773623389664311246675003316321007002114337870866016463586019213865172147233538994805841948663702845167904317519784472677642675521766729517024991419831088647177450610294501033499135427063709053889830543335177945066877836475642587262740666387553295031838763798907657569653565456802679829885389288318433991274908671941813825544953740784187272292489425082962611246333226562208514619101435099635060580376538106517297500186163104496644236531235492305591705914763514031698773840833431238833078114019718062476694605734575349339116513308871489690277820744313678379193742339593593851751414853736228664878803263481893751917539939610654196109950324822932220552546309517263917714252366966978412593753081698901146549413691668515305693817440831301015254858732475655184519712814075155623286277076699355048332575488974317996877602188819084359337504673955762172466541497291197096319179328564667518022985503978619820917386445121531969856107098873908295293209697352917113113319304335313206373386140344940019275680316600533702546843315174831637398335356257004075761643372125601922269960458414312862122762177240091058633283142740457544069760664303188608545086430616669571669293772318954571958781733660020454038031602831843354294753842071365632358273447760699770622590591884512162198534535738003588460844013419790788583206306356137979208940690298507735598023195998617534790896312551075126077141161810705298087012992278395118363315273072580688636471247861625920760323607198541011725838928370687410477134595485574350652601420157628512439429576089196536185376502711307660258903749644667063621288768534535149959815239081586805431065215713617982973984812482241243167910807634513123609751359006423575908263091422334495860872582159717096018599494159862768798738295557392017157155771406035805657451941659743875845829161217853481708085918393639119126054849716954406573743991116602614679409068936130237993181229795037126181056902087191836647459618837288852574)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [4398208346085109177724809624529373257404828174174409473753182168886340433719955064859035749217567800204100518608908692480,571203541823825928366947551437641062664831083808289144943665477563727729992756586348037688811176205593602,69726994851541251021355899559789946639437359023312718205153226771489094573885593183151565604659506179,571203541823825928366947551437641062664831084210121735723028463336153187287784856766340036560694164958212,571203541823825915933259401521492252378685027544695520227479512576926102029401779490534418927809976183813,69726994851541249503571704287291534714194949651452089871518495187612806125693442612448411913071733766,571203541823825915933259401521492252378685027544695520227479512576926102029401785536491754636256095611911,69726994851541249503571704287291534714194949651452089871518478851400981367519882160708757795075369992,69726994851541251021355899560783865516535086666196291951234979347509751164068284145210305053945080842,4697656369089490281707328748317899276003602210952306515310420933872482821432046141520610721797843053898214411,571203541823825928366947551437640510498150229859454323117260009859752169591959444187075169309005914942476,291111202716540206030152490410398566086082757811915385816267577684474535340069070951427116409317441142402817937956265654449449997,69726994851541249503571704287291534714194949651452089871518489743095178829120544734503809733829438478,571203541823825915933259445987464764834800787021211875294699204133338813188579338562160557460560489327631,571203541823825915933259401521492252378685027544695520227479467975452320480411618015657842442994840611856,571203541823825915933259401521492252378685027544695520227479512576942717541657901087094387739717584137233,8511596051213531433541467808507267421166375689874522689394346892467663293393814622777123952241682,571203541823825915933259401521492252378685027544695520227479467975435704968155502465055209335133963398163,8511596051213531433541467808507267421166375689874522689394346892467663293393814712868910393306133,4679299414620782005182034159155603397593299203134666761459643995091651256019860893764668716686472839574957078,571203541823825915933259401521492252378685027544695520227479378750676839362722874660526143870453894196247,64636571177350511213519622938699510313808397486018709462625061486108035664629522201638456282039167189513519868952,8511596051213531433541467808507267421166375689874522689394346892467663293393814622792519799385114,69726994851541249503571704287291534714194949651452089871518478851400981367519882160708773190922513435,8511596051213531618817858833103490980636572064401203048037296324077653146101718364047277056699420,8511596051213531433541467808507267421166375689874522689394345562915327218185172086961888972352541,69726994851541251021355902275102668782328013282782209816842387342804301397543945078564558160101747743,69726994851541249503571704287291534714194949651452089871518478851400981367519881422676856464014945312,69726994851541251021355901370477092943783163431283501124165326850129050409734152070754485807861574690,69726994851541249503571704287291534714194949651452089871518489743095178829120543996471895206750432291,571203541823825928366947551437641062664831083808264625015011623341993996440322181401099788985221267958820,571203541823825928368040354564375007503755929020227692359905179865850367289355088455591563983518271908901,571203541823825927869624315029665107534425193940593031447415891246418991542589130122812352917148853709863,69726994851541251021355902275102668782328013062096863429106214488682545042452749373227309653739809832,69726994851541249503571704287291534733942209591885603527458339513219679536220474515125186059000982570,1043089252548032926193292934375434857990691130031893145871800075933903953509660580224812264491,126832664776050025284237733640347347323907456066096745994713803022744134025462080956640302,4679299414620781903325261017264052770689529968188669506860467600508990344774202320312553515631742925137882159,69726994851541249503571704287291359464668184044788324906530771198430205375811724199000382052939967537,38944762048523317050809772762213426,8511596051213531603996471410538295046932290865205485719698134194531262875862120675734718983023667,8511596051213531433541467808507246028401877935154824594564497864039854911358994471985630867991604,131243555083038891640821505909831167555921454312117828166394577207707826905763216907673246481879510085,49906512098193029208099008981597097210449192329172169282491538461045050772335245445362107843912284746308477103176,19807769468525876912750327686330124037486203871774982746263364003116888788259646847248659779269843310039836173948673516914221060878576713,140914395382511031741242093691549920330,69726994851541249503571709715266694926123142946925277745934961440728408070066906675412607508890627152,172635677491536968916639598407166402424269399469831416386646452972241819166608920481049674494821756338197098710857482735901060177,2475472054374049369257465648737765000723856582478729734739222265930765986993122392,571203541823825915933259401521492252378685027544695520227479467975452321940764922565754436699778623581275,27099507848503397319595285457349724,39665940691315470876770246655006557820404049722808052217474212142146790577820227667910551246280941540322433804908341144136803,1731607412549192974876769233415204000918999795131233108573041266497416646826574923440559598960,571203541823825928367554687344032893971888696181480509884534424427489778896387629563156992875608926170494,571203542291081249074807762296402357843164847033352646820384706731868278318336281550326318759140894289329,70000534789114558426235760064631569323968199211553513699355836308548892879513769548989773623526010290,573444380992426461633076873629888531591187931776736372933983116016400991919424654867651391823553597910451,573444380992426462627966180060990032035817360808730992998225718465977944240509085205187748884271000038836,573444380992426462627966217116269716646339288938289674672711519423503447457530641989874160373185000877493,69726994908583730371649804366796392046684484666091999585906169670272897303452850146753546022176271798,70000534789114558304781899020728126912233050839930072416715296968504090865066550241992648075465829815,70000534789114558304818954300523165379004454193516500359277067661947948297108325258083603096283491768,949721771218178099834113918391001526235420541427554718632582919551484559908050465858923353816385227697593,70000534789114557879823078846460320590152219933525523466001904747628339410450843108522750670528425402,8511596058176724861827752964243225871758382974277856209987506644368062599520709270671993312751035,1039013190695371341334988372571942870958337202820404480293110501781803016901958709388628831676,70000534789114558304818954300523165375709829419210702996312686901246525630178061113286737377047457213,70000534789114558426198704784173626195410338083447523302603801380368055557640000053411378171427794366,70000534789114558426213527983497667598657685157200222366671957919489993795784292177871550477603286463,8511596058176482028216224858537300842164493312164577550595849808795144694959811156656866893868480,70000534789114558304781899020065559262943968906977591637453373939609335479401724444729860346102263233,573444380992426462627966180060989259040226520265586800305569143439127269716304202121893570681557934517698,8511596058176724861827750313864783977383954413149531915911711121674496795402099367892694348180931,70000534789114558244073496138784521392488644603921066083055865598622721741415138632964935132968496580,8511596058176724861827753074671165774902846252027907851450731326235301171511028519692517544930757,70000534789114557879823078845687324999308864598691575025910206482413264129904228502311733361341738438,8511596058176482028216222097730919044645601473286201615056829604234340318850882004857043697118663,573444380992426457156742594405599738616640343643400596742122942824392252866238146682564429234114352229832,70000534789114558061948287492511993050594937261296006449378822847688073375520263169426478144050802121,1039013190695334286055193010572649434060122716824800812337134137158528554684465265417402822090,70000534789114558244073496138674093450939995583322109989259433191383503997860412448082334745387707851,70000534789114558001239884610568387522618589109995455131152332188387059488689118717204268495853956556,70000534789114558001239884610568630178594442507987797050975578171682797854117541340189288458249940429,69726994908580248805438084683198913144869569055741216054831512463222449257551363653179072080611749326,8511596058176178471358713388455118080675845298911641067718596088658420583885203283862712198737359,8511596058176724861827752964243220934441241988530234607308977926145966350052010873041006849273296,4679299418448704474562614767377830352195768318407679952837577578533807598344892365800676196191321621123935697,573444380992426461632773316778712091767609500278438175384165720565888841510582937254517958459807798242770,33103031854803417739423852861369811,69726994851541250535688676502805512205677454740598824322221003156280937758495988868987896701512691191,7890206442548137081190297351838748187435155010584105913078380607614915012891641918440456823332654565214498298,314022468287942000288256021529940473563867468497120144445391865669939068945448080866290352159813582956355935688306175]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 513897219374576421939410974838562915528665048053802257935195713858224741633892164523236611207480626233142054940247354692695088525157998104781205161167525894611441159328606661852991647217629265382176654619645913772484413310302410776380052043369643316518829776630686655531419830799205215693706930510385624644381512114218905804706945702443247872522838773740038729628271479231109125837151122637554503284894967782109251761714013801113234750107192400741197717633043102112589360723671099558728673380443526114164568827846660031598692054880124154290412162735246589013361065918563826659776876568231556733616110193434229544442255073096395892173336081761818683451778776558488846772026199388129889536543222397453346962225290038747051860716737037150627287288951032246535380667740807943611854099804594485928612295443224089871318762974638924266240540391876571512109601846076254323429148425699310837638679337087246175601481790175039329568328335535438136767576724507626438923326062592961426643498151335988273079949145273721751728608860551846734860402240767082330944725567795910964788022416730460001983988685490502470887528834772248160448523083921931562157418634829699211288517371616570584277724309686539454497518876691120692370623746249077587317763030338148756951014016820645218424475547964777821658691414246245539330625322233924516077337250853956502689082251186898397744869149626041054372186185574534599785776310499749968961883439839120582837682385298589852330070013055078323346451852224906516229674433364428821740535350954563013597173865061111584341614639245658333201521459790011590060871068571983638739294662030540756666951125781959612141087812152436523246568376135012076153267868282742619888653755739392588891474285231569624912212622046477606799015753722255761436249101857748312176340215267204946416179704240320195939061560981404704390188076232412996291982126859399433932413902141059219362053109971750446258773416361179017488938839254664326135599199819428340810166426704551235226435612668976669766680341006500687711520862941480261974785079122567270490182777937244254632590032046515206528954114919877762936349494821815887382913176349473124248811648901985453276707967015071195769998794100643947074474566386310399447280462569008023504963702207980681451885739905313741674807447189001056094908117954685318253904622751427823617101037860083939431661421900266658918497193161899798552198271721436674589780015371666019500714179048663797628934428422989321758685789343642289558775899958248100013068797064213830748698442555955702781757361415648780057951461496410335153343428652738651815816797195095834145126980676670056617500610882780674690985509955518280072490054923740871714311720958757981491424777864899790215239708883198095226593014058962254511692962422042077732575394862012881105910482602089872127221000234018319774908766648109530358620421427125089240424850184532060071522691953539420207356421571300925574783258371036768805176461479883076411825072906715354901102303958424734839118526459659190694914452124336022576472540239130237134697674140320441157936497033661181440535536759122496638827956846968044637216648026286352896612720649569633337883952030394244065274099777201441748470171537490636616669760837681823422975980641356)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [30830530399284352993549892046991023,7890206442548036956797989591221484915711166358952870116081969475330998869996568703384499206793715551630896999,1039013189845401808033101211169650207543241333817174779088881502754498878408389101371634331497,1382959088455482743060231832399400340236019821529411435,19262640425305328713834069578880075928469882917752980694550676745365134279084596275526270853861012569238911602195862219880004425987207021,4418382173257699847059352334229276992523367667107161875742974211000692514912133712172797360548784090662494436584367173489,69726994908579254037429865627692734660005807639646004810982117347744288224831058244253625998685351794,69726994908579254037237178544503157079298823059665369874817776567056826114375667810977295815103590259,3046561925523681042524041097759806872862165517523272436576477073093949895404075029423811146774954283995842318378620530548,126832664776050023848674496802535197170177470156314536560677731737784754332344993098313590,126832664776050024621670084348453223730170893287502302559407331784822081348744410405384058,69726994851541250596397082100724367115536437113245659474373407504677508240809522208749155807098154877,4337894957014027327748425161964959223389282695071862581263876393138585863485967217850949133248554411032174711551522090878,573444380992426462627966180060987271242913891118857110904773848279764360594810149683946168607197584535425,8807605888944165685834627106252847439757278190916327198822369246742748571611164400634944232621255140650889104,3349169333111990642874344092280778100280067930366700276986281158555472038825944468796077947000817130086760808719136698264,39665930599475130849725710840308080735968667615789510423081405326166871433232712793446336310012037273938946305725606014332904,8511596058176785570230632367965650077236419205695664741621459940160424888550838251247581716918258,38483200975582744892608885920918046086818868471774313028892302888300389059661696457571056372014450066004035874813,1419779519067489975410568386127566832246045639074870796118156471161310513871306873341176644870835938575297891760557656516187973070847]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 35683000536194840296360470108600908128631066593032568182661475531524405423153988188678685697240323411178826402559234243673956053626334517557593815407336894309487843082491711804901827055582033852174125616385686831695838581430397499267513557981521545514391531534707023327120129595417449404725041107279664386210576364782699420721642115606950768949467299560496475053078135485872114867814747506658586081826317472817384633609865923631248539891795172300585849555360845814801877280271188527196379011327283585656558802749665173927682904524177117047684563197541310770742315676203470126911651920649381651086411009821192930277459928571848513320576574994478844022688751664079751711282114830590598772516035732478520826993099758709806797880519519413236696132940192146365830373102151695578772183233008200244431030570155462666311312416816305134028721445552410859909018975015029557414793375787427972467694000407846336876692917172519419674248370457024314509086054721801864197118265099832349314548023465774771892393743754187622012524176418663338813173463295442696828513529286798647824390649707207044295759377695219281358714538763840441759164659867803990275021972227366505871849075369052118561279276387519778408363059308737508819046240091237769287561154022363798294611058108490425808932304174649602351024193531936091652892233967258624053586181062088107883983993011711375105250766438672631135489907929251529411988846648191666343464324274869085933135950301511064812632925708093674422646574824236034284214495002787012516826555096931469099568379530720099771055994333984927313105512984663276531740933799831460266347870837887272389887750251793385847603535083922487701708576590961176348560289806929461825523940436636515510201291939584192905187547748097707969886793755091345125392384533971989722891681361537581317171436090451331630039971947742292916344865344093480288836676015296394109903516849956873863437562111568992299481490868636058393942204465459535738398921526385636430354453557816987155386738072512613126710315243537658069412078524806768644147200224740972792570480790196566691570700484708827924963946123017086251910377279493451044216856899165968981361668633136904999402335473922898973161247765870859118193201443264294943010945988524420307496293553376207630026290826874831526990916393501038379750706012483316455825332524342367047802416182667997518238350969045505671943028516349774448319663906950544925851404158921382577624663234324437602163103892498294641737829342394300875469655680500852244944654401890389706112056471354342863433181984878849869593711749568724885559354706599480804491272642503505910704479456245633611434930709535322881688971391656754148292457236323661690738081006662126760893898361618459449268184696773834069906742057098817432058456393037569910509102909214606048834596343702207858699045029919558802948142147229138494686105370956786903107814492459617654648907091495618638)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [69726994875986678415885401162662007896790133617277069175904221441288247150957635709443267342935109662,8511596058176178471342429021545795541906471985191698053985348443181160735811411404350054687944735,69726994851541251021355901370477092935555238714006976934987821576950793118930266688639533153408626730,4337894957014027334467659388498371855061609536777195415628812884842534468185934520742324746789037247174807191366343438469,126832664776050022744354638101419147588225298225520850046695235613664611093523582622478496,8511596058176178471358713388535997920677297218295642112979654980679332017152825001306023029485730,69726994908579254037370580078886921932719916382885681175968190286763272821150348361568434923354828963,69726994851541249503571704287291359469605099500329806409455505670812639227993264115749820417259450532,19807769468527033881746061983839205218511304283488370953779288932869306326793624707181831869610090895307609181864390434927846795180617912,210377886208024209373016249,571203541823825915933320243330431708261832702843920153811342316752068329254090396616631184948351543128250,362234345463195411871219212359812165819,109485920247027846831139769272137231551908702872393849461190844,69726994851541249503571704287291534714194949651452089871518495187613049564135960148497528641315516606,1463471478248156025361611295066067161720638825939106699352418153016252661862056239486180616221282360336771525924728880940285568833980283001876677,976598434584374177054369761894540032882099171148308206628650682748556284812672523800932259305970854899947,4398396737528591025941140250924493274382970205239998135159237662136566090071544250280048302264689996245101451004642177264,9456561426596772802169527812690428811875365108,69726994937104720352957784711928228365791464118502329164993006375012299840977204685541256998653374849,1039013190695334286053647019390966339050076298855984636681653150050513072468684330007248613765,295171408476849913376018821223032145268490419659510683378080237599339232169826669975761568660477790408422576633933731691237585290,39667958171318604430005816723284544046191143442592077279825628568192344003426144229254972342184351107599962797483049886003604,7486550686133417239830064935686479343790692341137718112588020729600608193044292886787877308475375734245929366,8511596058176178471342429021532315568572675967976816898853444418800390362986669388240846273491351,5649208498982359250584744678130438857084182652375880177282261438122093461256316480004635402179861089975064326141796004254,571203541823825920409775761470362070841952542383723010431923855294412352203643738949958152258088893264289,789934996327617504742216281321682743534171767984096483009351791037,314022468287942000287988994627967983783026099831900341501949925322615183981016304662957802907892086898562605074461143,11476679599173477861468605999297224510253515084018355712473,11630833820200877787778686356696211308512801699840606196336099271608278053725128825917230176206364007589678394242806650508249970660979199]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 46867764721823707592637441394976308358205140283433017163640529196122315057230801065425747185473579785466578007389678409258977399527671790759626474377785230712072135132243983635625431046954187054183741808413387175633374278129967877836214550017115990136532905194845097477238769919698916704386987935371838913275213000142112485837618457370176316914545350622981336524530301914511294587474461547253013805359185838528263842448034031648776331286154957786301048894431532426071985034479379782904864746326057579075511481688325991902893296587262310207923161642618840328300808673256559686146736784563077810702053000808930672122675245915032007379500626560258742657191256487948730809403852409894806827517894644397470941430527595710599369383824019291629418253404397378691642736258537377622324301712962953521795206925704571993878915523546490742764819236865385347113534163812279763979934026433779504988005374211791168280529304850222775714441708072437119974723921572778862260116347401224496181675405345260871134070307873176641649226001475831104146630488616013742211146061310015445395929438300737875281739244089551572062071908931578864288220404648377400833406232848270864922275741998575493775055841423776410660315127727939866403756396688643704455634162401307924735091450595336438210476066868472052548261552033668315977625269147151237398418851071786753194194772996866572977698074221252308225244501859756313328887720785649636518444187503757266166622628376649035163628977077523711790595284278230073570327588549778847718095785135317863256103405294880641096502151831534963360373329457692810323337844633801668724445671122058095261663516425252948327132771502530762779300914953263535026070543273898015244779998495100980111013345262226700734808222435065505924590079290377364923249537929280314865813793554892533657545292657749029142717116551216633720111964279546357181986933681157027995574052806624450815433944422600920405119583251871088382971778877663094393070984158407928736277916561858723650364522582916074407631442458945285072436849284570777461048441178435823097716280437364692196919819722418503640649148144340588283409954058641530952469922121365700715017094302220312278822062486057079328898181976960625987521847605837978456143578815568050401765329496973265311321303403787071612491329506970636297955711291268265162142502528970276849578894981761814404664884308048605800728553808337021162254387244708786213250813799170070623411756162182300344818436070614052040187872535048550979144741693985295708604882834968376895602227042057665650595796960471469421087900271045423537192798455866524639555322796991389698921581043001994526496961720213506947103752920173686782913595653976914197022796406665959584699182303678013074224713329966910718865447892888421609500412389499169563488823825259244272992449394450090947776859117570062389292661320311209076030819485190854784777603855203076513867990560026790197031880629460302038644)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [30831362340930524570515877785940535,2248326416552882041053756666613,8511596061658291058710667079092801314183528334778116353148560348512243618423644738196225375974217,408834147108397295272747081577243420444344229781091342405551899237728520364457056142186300930575697155907508087403346,3349169333111990642874344092333742030857709358567670989777165135190477304031166752214032415326582541577402411103159432024,1414231470010670819810149649627546791414014072574225844335960412050304154747164648870190824212852718401999814203963293419853668529015,8511596061658291058710667079092801314183185037817299434451497471706119784612264667925469104026542,69726994937104720352957800091669602276539740945101292990377311510221288043279258511494771694962324472,63734730825565359253912274715171474756048784192058146117049835492607579480024121001066931189632271746901320250363,21073691100041133442201259668567699093606274734891105806333785222144852859731848569872493516897208675069095504435261766480895]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 24113717485339781892390214965726195656251105252964878901694553267325373216372213923381179039379557120472844674375082353508924358084570798977617165617982197647902506885089314383240543554048097049956959719417350397356620089901605960132618941512696189107688679163901541159713789667308341759524203007404804651062106881494233120082099117581508627092742453567930370807372129497829391690760270468127573185854740468891461497921043739082971014702265886174708916954185855588490135188123566524659457985957948287807588187090910905023119520247494807880473932986789217123557815091725813957464832568811729714832683737916435314294015082623035473752536103595186861657605389196020500632132038801280170510153050645194804684248017910936909099608622542713903507572349076256384342628488606072214599774886172550964268256329052494748433980571222784713124923619128782463120096391954661157672883615549432033736201383640471591576316702462983718548079077154918336386705058881709013318431713814706563923253214408021032480214870233605553194252882136723538592173434736989743350157986464224802804063148142843072771617546763877674459730267406458444379195675926177171882007869973033407027189683173143932752038126488274102340555166334453574424370588837844610164174210261482385494820695759821871378699157635297845046480919049058679944779376140218755122653326477626540683114400948383644891667385340393582903118759365228647991231565354277014827099079064402470373438076918004011953857542331658011748384822568039753229305320496631801553849136106589578151716063257701649493756364704810126577277872199666822415838097139824782264106857536431910312862749813263502369721390693031389299208680426331541118120217116175417530860035116609499234068016268209218534036903777263254043328753262530018495162655248943931241119656705261320013679345446256196437530228577505803975740361280139491281532294338894015284107981551239617333240432580120906035868649161822410712571753270890830531912687254966293835898277134792563745674340486921482557681081518529362839376667988408930399866078870654998606122788931798968241003825319060548051940641949512235876512593493465264328099998595453900187427026640732970508242139896171347291094717355636627658413976726931374369062524719978180191006117168752340951963157337796616641076493665345093421132883025037429106707860854121868249436049226426732259881647218752378500994403590805846867571912048993570363919202731502683478979276022381971514698264711373002228049330611022217188361813795320908294067143323495383451528176913347548803951043498511800603160125160294488544187647298634824874927553337627648942351397365699399732505061320065023767343921871790635306720640883734994922511336019373799273185084621017406201737818157676759310967898209635018509863844100617432118813206077264305950095237423314563170959733897406852096055119105374846239361)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [581529036347038422503896324,126832664879801548590398267229751834568498364383402597143775266641965298817301804231013637,126832664776050025284237733640347347323907456066096745994713793089000674252054152395994543,69726994851541249503571704287291534714194949651452089871518489743096558062690199800703535994101675442,1039013189845401786320979957093172493490104127329170513227969741035389613984553726876317758910,126832664776050022744260248668599814599780409561914572038717526194922703668078085729793471,38332820833690675214815430738218729599172810754274016930894563401689640933269658775333588946970188028466474104319]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 391534888552647616451049479151454407284205307380259470162655330341851605963964005770515344004481447778848139107773774701717414391740613471053820556084757371785351938530539664942516920625406062563547177471786821733502416092758782971505960747826607932463154521459678897460917947887332118239296840187289905543962760168382523640221310484978689020827583235716170746361311264089159070166408209322208251052979423871943190996881106891436471401374616733537320080030033174607136839161657242566331172135026901625508234978244611280845227575719565649183716358093780071598126684444092599836239968451401887076101456021948721295542089575894788956249295401371047575667069617147937995650122018996273216656400364134369772121241493555300650381331661061766201572727383665360468143569389863163218927937963846008908210658678701345487168631820392030679101994440341026200241046453632586951361579719253742444887081107924058118072509160085595592402843359681116596340181974989514560104141135239919741882730383153826028907193406497385317575733072356853546414692922933128722787704631337527775546140496441072330167160212397924308704108887401325218867061377197184356775047733408221556001305699922876994689215640086073670493340719660945125253240739758508068508600753542382619478184789372713233107674161226823504724755185975408174215135811880702916550530210631140351619033919837315643433729588760905210832120356615975254839253329208498505172145244991207467842828226641263393638415587164309068919200322277520053141363099889592004567748590593151299908147955253010554028322953376182582945676733495020012224006937351040121617226129824237984022017818708234051231905827602382480833661729772350320552859125926084678008079198560864457028980497498497244690503669078050855456904571986523318438591964671488810210696842949551109175966390311689663392415890401360753102090810540899536333344786374237684792600364650885742559679545548028419615666680295290093120993208832369736333406567155048441216917128250815097944254195402680307714180842711800871957188857123098694196893134270759894372583493712346006112845404841513465001217887773754135576533160761626802524097866437085686500327411086127590198299746568074292736811641070588626607336196342936185060642385391851958049956998774272836951511182416033956842637858638330498184077626727760081853365173244709771048140683196682526519458482101780313681826388820759753529312553458678969448327964366508694093017032992555764799899277331492820406483543905325713208242753262513716766457346408934047877592894443981686601698116387197011092474187534554924127000741205189827515957317335984573764198842286720723324739297043201444796194852496482233169222201210456568801572468758097165647621513907847298202333376889847150254802077447533148814974276489763237301478972412301548532127997628236456656514793732571280)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [15482503024420168792023956136303688305637257026600899907069996013698207205847090706032,8511596058176178471365950394005460773926171413354312132177761353296958642566822904301161499702897,15482503024420168792023958747627115935414276476790816473704221277955749604164545099411,126832664776050022744260256896524875173265415658116908093780940856797982245594079948814016,126832664776050022744260270061565719126284539641778596376810452317245641475356141744666341,1039013190695334286052542605154354953845712086034930278137862047864459668444918110064883119956,1039013190695334286052542605154354953845712086034930278137862047864459668444918125458582779766,38332820835930419956993234949626141403994124065245194657526910324495766445156011974578508423660035691134673074114,763342680589802414379914754712556312936959818837931980,11585384211804479402046956249090479575658862532792816922626920422038592078310175076596507711732397909545952633515828787512642197772154879]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 1072946454795284515256461542956127324911648306502577655873844470255857019893734090321614739969247728171279850913843340857976511641511998664378327546975449286908530331111833689084368565008258725855058640204338414609116746046137648453411641363937821772710768522209196006305386295616803225303630611679642432294125524391351273863794398771375422928435821975165983497249423211064017841165632095037906687356018938410624221674532668673829933541665080530416957284654724065722450975792532072191721615908177802917931787867851516302295500174173586881838167069463499484594811005129353797379196980812688242777760823302660210933291014257739653380227809794915197941223918007998838860114987864950675315271659494235756705810076458870081437503317807921882938269268662612650142214173942361461096203347459943091583337425255321598810041302047778076523023809204621011646152827404259305425250033910198098341990843589594280922042676701244686372357488470892379833853155464086123253120754647333635486381501869478698819840873150495885019071097668613186195372886089595130641915145753668419424089319811687029403227539935950115670362479679731972097020080546401376353443832841040619891476354077679174385655560735374161353342010568321456634588463829733365335882450921399974161374604097036083654869007209223194401484612732236432734739012630208278061371512894571029135302403817625923970542657002601160691813328075931001121081893432033663534927011783559502280254779508327795064426950551405725592881088924880361550967232983652914372427737454206760109370781953006662232831258914782296311152669700263421872111949348509289997586033036804717864238642947286433032465300589052953325440344285038383413595640155811602627464565229637871905863874489384526828349160973060099295950620653695990449566031205679435636262679073993446319485837455684275355241663228844349859712114071710137823628020102308683294165867683956562095134341661468346838637574955784904981172535456004564850209036900936248362044370027036786680325504658572371918203524682912696708586707624289945885744265548696184009595613060230494121868260405552875541773506982047614772952402820998175433349482319579828987676593743697842476926206763922816237403626653278534522857386110938479733864614345442110605819515500188815646857484284345221804904774471928264794053396437915861915771079548776129804214299412401252279364684053853721147403430411620375641007569369948150582765728445250069451378525891146971689079625689548887879002355003769520687809454765251285823462662493589820977471186927253073163533015172473141214884007616503482679692615639700309929398807850295692484414581286233867273634634047365811576671875545199458849881243551890851409858885453785637859057653904293788366060115113886178121689746996860644705248598772885088128907282315875040472556378682317368798176368667016552423045099927651075329418510794205992544425721)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [1889953982473165135745111833044883826371735476879992664437254339658125724306487403]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 108 s20 14336 (Replay.Compact.unpack 108 14336 94202302157009874150016235556753897479955880978561638923756984761579415884643561385659929178489784055360600853564736186706372401612147411293788822906690849603127605401323111333748201763789043376499575459872247356806131862965413487101738093613068323041109608588777515409975330732414798493545900531380704952673957724074541182242947503047388439178267005467037117332331540457870462700354196935873689552583168951965118910599300953271998776141963839704229144274725294153176958507731832231807368045733008021668409371990422095978793756153823078192396512653885717993691810083301621014776612335296447944)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 61514547676923695490290755669541031953355888890159835555831420530415389376520 := by
  have h := step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))))))) 14443
  rw [show get s21 14443 = 61514547676923695490290755669541031953355888890159835555831420530415389376520 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 61514547676923695490290755669541031953355888890159835555831420530415389376520)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b38 : f 38 = true)
    (b49 : f 49 = true)
    (b56 : f 56 = false)
    (b60 : f 60 = true)
    (b61 : f 61 = true)
    (b62 : f 62 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b91 : f 91 = true)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 256 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 61514547676923695490290755669541031953355888890159835555831420530415389376520 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (61514547676923695490290755669541031953355888890159835555831420530415389376520 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=77 ∨ z.val=99 ∨ z.val=112 ∨ z.val=121 ∨ z.val=123 ∨ z.val=125 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=173 ∨ z.val=183 ∨ z.val=225 ∨ z.val=227 ∨ z.val=251 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b38,b49,b56,b60,b61,b62,b65,b76,b77,b86,b91,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1.H1 := by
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
    exact Bool.eq_false_iff.mpr (fun z => j7.mp (eq.mp z))
  have b13 : total t p u 13 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 0) (portPin (p:=p) (d:=u) (t:=t) hp 12 0 (incl (by decide)) (by decide))
  have b20 : total t p u 20 = false := by
    have eq : total t p u 20 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j9.mp (eq.mp z))
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b38 : total t p u 38 = true := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact eq.mpr (j4.mpr trivial)
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b56 : total t p u 56 = false := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j8.mp (eq.mp z))
  have b60 : total t p u 60 = true := by
    have eq : total t p u 60 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact eq.mpr (j5.mpr trivial)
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
  have b112 : total t p u 112 = true := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j3.mpr trivial)
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = true := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact eq.mpr (j0.mpr trivial)
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b38 b49 b56 b60 b61 b62 b65 b76 b77 b86 b91 b112 b113 b125 b127
