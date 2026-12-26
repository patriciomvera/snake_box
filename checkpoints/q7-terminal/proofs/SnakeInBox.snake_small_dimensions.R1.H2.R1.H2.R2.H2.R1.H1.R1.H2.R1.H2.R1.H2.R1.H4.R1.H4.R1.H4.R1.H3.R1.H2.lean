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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72022507954179) (leaf 72018749874179)) (.fork (leaf 72022507970563) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 4210947) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4309251))))) (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4374787) (leaf 4399639)))) (.fork (.fork (leaf 7147429601283) (leaf 11545476112387)) (.fork (leaf 37933755179011) (.fork (leaf 37935634227203) (leaf 643768717489364360317315907589)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 18, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4243717) (leaf 4276485)) (.fork (leaf 4309253) (.fork (leaf 4342021) (leaf 8246941245443)))) (.fork (.fork (leaf 12644987756547) (leaf 21441080778755)) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 39035280089091))))) (.fork (.fork (.fork (leaf 22541129293831) (leaf 40133315338247)) (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 40134925950983)))) (.fork (.fork (leaf 22541129293829) (leaf 40133315338245)) (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 22541666230281) (leaf 40133852274697)) (.fork (leaf 40134926016521) (.fork (leaf 40134926082057) (leaf 653673446876986924340606976004)))) (.fork (.fork (leaf 18143619719177) (leaf 57729259741193)) (.fork (leaf 4227337) (.fork (leaf 4342025) (leaf 14844279480323))))) (.fork (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (.fork (leaf 24740152582149) (leaf 24740957921293)))) (.fork (.fork (leaf 42334217707533) (leaf 42334217674757)) (.fork (leaf 42334217805837) (.fork (leaf 25839664226311) (leaf 43431850270727)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 8, 12, 36, 68] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25840603766799) (leaf 43432789811215)) (.fork (leaf 43433863553039) (.fork (leaf 43433863536647) (leaf 668530540958600925356459376646)))) (.fork (.fork (leaf 44535522664463) (leaf 61028197326863)) (.fork (leaf 4260111) (.fork (leaf 18143082831881) (leaf 79716807745551))))) (.fork (.fork (.fork (leaf 18143082815497) (leaf 44532435656713)) (.fork (leaf 79716807745545) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)))) (.fork (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)) (.fork (leaf 673482905652376172523805573128) (.fork (leaf 673482904471784551806394269704) (leaf 4227345)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 40] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4342033) (.fork (leaf 4374801) (leaf 29138736029701)))) (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 46731190509573) (.fork (leaf 46732801122309) (leaf 683387635040034771392100712452))))) (.fork (.fork (.fork (leaf 683387633859443150674689409028) (leaf 64327134912533)) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4276501)))) (.fork (.fork (leaf 688339998553290462583100424198) (leaf 65426780774423)) (.fork (leaf 4260119) (.fork (leaf 4276503) (leaf 18143619768341)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 26, 74] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 2 (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 84114854322197) (leaf 48929945329673)) (.fork (leaf 48930482233353) (.fork (leaf 84114854322185) (leaf 84118612484121)))) (.fork (.fork (leaf 35737953378329) (leaf 85214097530891)) (.fork (leaf 85216110813211) (.fork (leaf 85218258296859) (leaf 85216110829595))))) (.fork (.fork (.fork (leaf 85218258313243) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891)))) (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4374811) (.fork (leaf 18143888236565) (leaf 18143888236557)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 4, 44] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 44] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 44, 76] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 51129505521691) (leaf 18144022454295)) (.fork (leaf 18144022454287) (.fork (leaf 34636831121435) (leaf 34636696870935)))) (.fork (.fork (leaf 34636696870927) (leaf 18144022437905)) (.fork (leaf 35736342749209) (.fork (leaf 35736342749201) (leaf 18143888220177))))) (.fork (.fork (.fork (leaf 35736342732825) (leaf 35736342732817)) (.fork (leaf 35736342700049) (.fork (leaf 53328528744465) (leaf 53330676293657)))) (.fork (.fork (leaf 53330676293649) (leaf 713101823203226734181224775704)) (.fork (leaf 713101823203087120943374598160) (.fork (leaf 4227361) (leaf 4292897)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4325665) (leaf 4342049)) (.fork (leaf 4374817) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477))))) (.fork (.fork (.fork (leaf 29140078338053) (leaf 55528894341157)) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983)))) (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 56627600613383) (.fork (leaf 727958917284696619459446849542) (leaf 4260135)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358439) (leaf 22542605918217)) (.fork (leaf 57727112241189) (.fork (leaf 57727112224777) (leaf 732911281978543932467369508872)))) (.fork (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064)) (.fork (leaf 732911281978507899821858521096) (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960))))) (.fork (.fork (.fork (leaf 66527500378153) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (leaf 4358441) (leaf 4374825)) (.fork (leaf 32438747504683) (.fork (leaf 58827026571307) (leaf 737863646672391243276268879882)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 4] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 52] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [18, 4, 52] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [20, 28, 52, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4292907) (leaf 4309291)) (.fork (leaf 4358443) (.fork (leaf 95111044505643) (leaf 95110776053797)))) (.fork (.fork (leaf 95111044505637) (leaf 95111044505613)) (.fork (leaf 95115071070253) (.fork (leaf 95111849812005) (leaf 95110776004621))))) (.fork (.fork (.fork (leaf 95115071037477) (leaf 95115071037453)) (.fork (leaf 742796666782183246296282071052) (.fork (leaf 4227373) (leaf 4243757)))) (.fork (.fork (leaf 4292909) (leaf 4309293)) (.fork (leaf 4358445) (.fork (leaf 4374829) (leaf 34637770743847)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25841409253391) (leaf 96210421899303)) (.fork (leaf 34637770743823) (.fork (leaf 34637770711055) (leaf 96211495673895)))) (.fork (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766)) (.fork (leaf 747768376060022817247728025614) (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478))))) (.fork (.fork (.fork (leaf 69826437963823) (leaf 4210991)) (.fork (leaf 4358447) (.fork (leaf 26941189365801) (leaf 35737416622125)))) (.fork (.fork (leaf 26941189365777) (leaf 35737416605737)) (.fork (leaf 26941055115281) (.fork (leaf 35737416605713) (leaf 757673105447744466510940487698)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [23, 31, 55, 63] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 31339772813363) (leaf 4210995)) (.fork (leaf 4276531) (.fork (leaf 4358451) (leaf 99513654485029)))) (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)) (.fork (leaf 762625470141573763470884896788) (.fork (leaf 762625470141591779518863261716) (leaf 762625470141591779518863261732))))) (.fork (.fork (.fork (leaf 762625468075538427215415115796) (leaf 762606125262424593148619816980)) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4325685)))) (.fork (.fork (leaf 4358453) (leaf 65425170161715)) (.fork (leaf 100613300346931) (.fork (leaf 65425170161703) (leaf 100609542250535)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 59] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 59, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 91] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 100609542250519) (leaf 66528439902263)) (.fork (leaf 31339772813353) (.fork (leaf 66524279136309) (leaf 35737953558569)))) (.fork (.fork (leaf 66524816023607) (leaf 31339772715033)) (.fork (leaf 66524279136297) (.fork (leaf 35737953542185) (leaf 66524816023605))))) (.fork (.fork (.fork (leaf 31339638497305) (leaf 66524279119913)) (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577)))) (.fork (.fork (leaf 66524279021593) (leaf 34638576115739)) (.fork (leaf 34638576050203) (.fork (leaf 67624193450011) (leaf 67623924949019)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 11, 91] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 59, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [20, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 25, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 21, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 67623924883483) (leaf 35738222026797)) (.fork (leaf 33539064504365) (.fork (leaf 68723570860077) (leaf 35738221977645)))) (.fork (.fork (leaf 68723839311917) (leaf 68723570810925)) (.fork (leaf 68723570745373) (.fork (leaf 35738356244535) (leaf 35738356244527))))) (.fork (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 35738356146207) (.fork (leaf 787387293610796814962434359326) (leaf 4211007)))) (.fork (.fork (leaf 4292927) (leaf 4358463)) (.fork (leaf 35738356228129) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129070137081888)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929)))) (.fork (.fork (leaf 4325697) (leaf 4358465)) (.fork (leaf 4374849) (.fork (leaf 4399639) (leaf 54430456635395))))) (.fork (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (.fork (leaf 46734412161093) (leaf 55530505183301)))) (.fork (.fork (leaf 42336097181701) (leaf 46734143692805)) (.fork (leaf 55531042086981) (.fork (leaf 46734412128261) (leaf 802244386511814691661852196868)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 44535388905541) (leaf 51132995575877)) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4276549)))) (.fork (.fork (leaf 4309317) (leaf 4342085)) (.fork (leaf 4391237) (.fork (leaf 47834058006599) (leaf 56630151028807))))) (.fork (.fork (.fork (leaf 43435608825863) (leaf 56630687899719)) (.fork (leaf 47833655336967) (.fork (leaf 44535523123271) (leaf 48933166948361)))) (.fork (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)) (.fork (leaf 812149115899509316028228730888) (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 4] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771140) (leaf 66527500640329)) (.fork (leaf 4227401) (leaf 4260169))) (.fork (.fork (leaf 4276553) (leaf 4342089)) (.fork (leaf 4391241) (.fork (leaf 50033081294923) (leaf 58829174317131))))) (.fork (.fork (.fork (leaf 58829979623499) (leaf 817101480593356630685620125706)) (.fork (leaf 44535523156043) (.fork (leaf 4211019) (leaf 4391243)))) (.fork (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203942044074016780)) (.fork (leaf 822053845287203943693542834188) (.fork (leaf 822053845287149898848545570828) (leaf 822053844696854088489839919116)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 45, 53] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 4227405)) (.fork (leaf 4243789) (.fork (leaf 4292941) (leaf 4309325)))) (.fork (.fork (leaf 4342093) (leaf 4391245)) (.fork (leaf 43435743043599) (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590))))) (.fork (.fork (.fork (leaf 827006209980988204657079271438) (leaf 827006209390692394298373619726)) (.fork (leaf 827006209981051255601953849414) (.fork (leaf 4211023) (leaf 4260175)))) (.fork (.fork (leaf 4391247) (leaf 44535523156041)) (.fork (leaf 44535523155985) (.fork (leaf 44535523123217) (leaf 44535388905489)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 7] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53331750395921) (leaf 831958574674898568059919335440)) (.fork (leaf 4227409) (.fork (leaf 4292945) (leaf 4342097)))) (.fork (.fork (leaf 50033618231379) (leaf 836910939368709852820780105746)) (.fork (leaf 4211027) (.fork (leaf 4391251) (leaf 841863304062557166928214392852))))) (.fork (.fork (.fork (leaf 841863304062539150880236142612) (leaf 841863303177095435342177665044)) (.fork (leaf 841863304062557166928214507588) (.fork (leaf 68727329235029) (leaf 4342101)))) (.fork (.fork (leaf 846815668756404478286534066198) (leaf 846815667870933741150711365654)) (.fork (leaf 846815668756404478836625522758) (.fork (leaf 66528440164439) (leaf 4211031)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48, 56, 8, 104] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 45] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 46, 58, 62] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4260183) (leaf 48934106603593)) (.fork (leaf 66526426882133) (.fork (leaf 66526426882121) (leaf 48934106505241)))) (.fork (.fork (leaf 66526426882073) (leaf 66526426865737)) (.fork (leaf 66526426865689) (.fork (leaf 66526963769369) (leaf 66526426767385))))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 4276569)) (.fork (leaf 4391257) (.fork (leaf 51133398212635) (leaf 67626206978075)))) (.fork (.fork (leaf 67626072694811) (leaf 67626072629275)) (.fork (leaf 68725718605909) (.fork (leaf 68725718605901) (leaf 68725987057749)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68725987057741) (leaf 68725718556749)) (.fork (leaf 68725718491165) (.fork (leaf 52232909938767) (leaf 53332555800609)))) (.fork (.fork (leaf 4366867) (leaf 124801482793059)) (.fork (leaf 124801751228515) (.fork (leaf 124801751244899) (leaf 124802288115811))))) (.fork (.fork (.fork (leaf 124802288148579) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))) (.fork (.fork (leaf 4358499) (leaf 4391267)) (.fork (leaf 57731139264549) (.fork (leaf 881482221023039860632889884708) (leaf 4358501)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 16] (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 18] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4391269) (leaf 61029942616163)) (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 61029808365607)))) (.fork (.fork (leaf 65427854876711) (leaf 66527500755017)) (.fork (leaf 66527500754985) (.fork (leaf 66527500738633) (leaf 66527500738601))))) (.fork (.fork (.fork (leaf 66527500509225) (leaf 67627415068771)) (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 58830516477995)))) (.fork (.fork (leaf 59930564993069) (leaf 68726792429613)) (.fork (leaf 59930162339885) (.fork (leaf 68726792233005) (leaf 61030076637231)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 37, 21] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 39, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 61029808201775) (leaf 906244044492249402425136169038)) (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4334095)))) (.fork (.fork (leaf 65428794531939) (leaf 67627817787491)) (.fork (leaf 67627952005219) (.fork (leaf 65428660183091) (leaf 67627683438675))))) (.fork (.fork (.fork (leaf 67627683438643) (leaf 68727597867123)) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061)))) (.fork (.fork (leaf 66528306044981) (leaf 66528305913909)) (.fork (leaf 68727329169461) (.fork (leaf 70926889590901) (leaf 66528440377431)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 63, 39, 119] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [58, 60, 62, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66528440377399) (leaf 66528440279127)) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 926053502972486242928262037558)))) (.fork (.fork (leaf 4260215) (leaf 4358519)) (.fork (leaf 70926621139001) (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664))))) (.fork (.fork (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032)) (.fork (leaf 931005867666333557036501762104) (.fork (leaf 931005867666333557036501762136) (leaf 4227449)))) (.fork (.fork (leaf 4276601) (leaf 4301323)) (.fork (leaf 4358521) (.fork (leaf 4391289) (leaf 69827377979507)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 51, 43, 27, 123] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 28] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69827377979499) (leaf 69827377979483)) (.fork (leaf 69827377979451) (.fork (leaf 137997233135739) (leaf 68727732068443)))) (.fork (.fork (leaf 68727732068411) (leaf 137997098901619)) (.fork (leaf 68727732002907) (.fork (leaf 68727732002875) (leaf 137997098901611))))) (.fork (.fork (.fork (leaf 137997098901595) (leaf 137997098901563)) (.fork (leaf 68727732084829) (.fork (leaf 940910596906454227163330347068) (leaf 4227453)))) (.fork (.fork (leaf 4243837) (leaf 4268551)) (.fork (leaf 4292989) (.fork (leaf 4325757) (leaf 4358525)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4391293) (leaf 4235779)) (.fork (leaf 70926889590881) (.fork (leaf 70926889590849) (leaf 70926620958785)))) (.fork (.fork (leaf 74225961426947) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))))) (.fork (.fork (.fork (leaf 4473219) (leaf 4505987)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4571523)))) (.fork (.fork (leaf 108311895646339) (leaf 960700713901814876047806603268)) (.fork (leaf 4440453) (.fork (leaf 4571525) (leaf 78624276406403)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 83022322917507) (leaf 83022725570691)) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 109411541508227)))) (.fork (.fork (leaf 965653078595662189055595044870) (leaf 4407687)) (.fork (leaf 84122371432583) (.fork (leaf 110510650499207) (leaf 110511187370119))))) (.fork (.fork (.fork (leaf 84122371432581) (leaf 110510650499205)) (.fork (leaf 110511187370117) (.fork (leaf 110511187435657) (leaf 110512261177481)))) (.fork (.fork (leaf 88520954880137) (leaf 101716168220809)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 111610833232003)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 84, 92] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95117487743109) (leaf 95118293082253)) (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 113809185431687)))) (.fork (.fork (leaf 96217938927759) (leaf 113811198713999)) (.fork (leaf 113811198697607) (.fork (leaf 985462537371051437238592258062) (leaf 985462536780692576485103419406))))) (.fork (.fork (.fork (leaf 131405532487823) (leaf 4407695)) (.fork (leaf 4456847) (.fork (leaf 4489615) (leaf 114909770817679)))) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)) (.fork (leaf 990414902064898750246649167888) (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 104] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008)) (.fork (leaf 123709085196433) (.fork (leaf 4424081) (leaf 4456849)))) (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4538769) (.fork (leaf 4571537) (leaf 85222151577731))))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 99516339658901) (leaf 117108525703317)))) (.fork (.fork (leaf 99516071190661) (leaf 117110136316053)) (.fork (leaf 117110136283269) (.fork (leaf 101716973527189) (leaf 134704470073493)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 106] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 90, 92] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 100615985504407) (leaf 100615582834823)) (.fork (leaf 118209782161559) (.fork (leaf 101717107744919) (leaf 88520954929301)))) (.fork (.fork (leaf 84122774085657) (leaf 119307280392217)) (.fork (leaf 1010224360840251973481186525208) (.fork (leaf 1010224360840251973481320742936) (leaf 1010224360840220446634527490072))))) (.fork (.fork (.fork (leaf 1010224360840251973481320841240) (leaf 1010224359954776731096469012504)) (.fork (leaf 1010214688548219814063071363096) (.fork (leaf 1010224360840251973481320841352) (leaf 106115288539289)))) (.fork (.fork (leaf 123709622067353) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 91, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [68, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 108] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 92, 96] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4538777) (leaf 4571545)) (.fork (leaf 87421711769627) (.fork (leaf 102814874558491) (leaf 120407194820635)))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4571547))))) (.fork (.fork (.fork (leaf 121506572230805) (leaf 1020129090227928585098253926428)) (.fork (leaf 4440477) (.fork (leaf 88521357615247) (leaf 87421577519247)))) (.fork (.fork (leaf 105014032031887) (leaf 122606218076303)) (.fork (leaf 123705863954585) (.fork (leaf 123705863954577) (leaf 123705863938201)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123705863938193) (leaf 106113677861009)) (.fork (leaf 123705863905425) (.fork (leaf 123708011454617) (leaf 123708011454609)))) (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806583574659) (.fork (leaf 99517413531813) (leaf 99517413499013))))) (.fork (.fork (.fork (leaf 100617059360903) (leaf 127005875364007)) (.fork (leaf 1044890912811712427400822308902) (.fork (leaf 105015642808487) (leaf 4456871)))) (.fork (.fork (leaf 102816082665643) (leaf 97318390292525)) (.fork (leaf 103915460059181) (.fork (leaf 95119232573485) (leaf 130303739125805)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 67, 115, 19] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 97318390243373) (leaf 103915728511021)) (.fork (leaf 97318390046765) (leaf 130304007577645))) (.fork (.fork (leaf 103915460010029) (leaf 95118829920301)) (.fork (leaf 130303739076653) (.fork (leaf 103915459813421) (leaf 130304812884013))))) (.fork (.fork (.fork (leaf 130303738880045) (leaf 1064700371882245078263190896686)) (.fork (leaf 1064700371882249584611597336622) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)))) (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)) (.fork (leaf 4407727) (.fork (leaf 4489647) (leaf 4571567)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106114751783085) (leaf 97318524526737)) (.fork (leaf 132503030849709) (.fork (leaf 97318390276241) (leaf 132503030833321)))) (.fork (.fork (leaf 106114751766673) (leaf 132504104607917)) (.fork (leaf 132503030833297) (.fork (leaf 102816619602099) (leaf 133602945179827))))) (.fork (.fork (.fork (leaf 133602945163315) (leaf 101717107974323)) (.fork (leaf 99517816021045) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)))) (.fork (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)) (.fork (leaf 1079557465668652625655670014004) (.fork (leaf 1079540540559590555808458506292) (leaf 4440501)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [91, 121, 25] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 4522421)) (.fork (leaf 100617327796375) (.fork (leaf 1084509830362486425114991837238) (leaf 1084509830362490931463398277174)))) (.fork (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542)) (.fork (leaf 1084509830362490931464203714614) (.fork (leaf 106115691389111) (leaf 4407735))))) (.fork (.fork (.fork (leaf 4456887) (leaf 4522423)) (.fork (leaf 106115288719541) (.fork (leaf 101717107974313) (leaf 101717107974297)))) (.fork (.fork (leaf 106115288719513) (leaf 136901614297241)) (.fork (leaf 106115288703129) (.fork (leaf 106115557187757) (leaf 103916399665325)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 76, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106115557138605) (leaf 103915996946589)) (.fork (leaf 140200686117051) (.fork (leaf 106115691372719) (leaf 140200686117047)))) (.fork (.fork (leaf 140200686117039) (leaf 140200551833775)) (.fork (leaf 140200551768223) (.fork (leaf 141304358510783) (leaf 1109271653573446052925511303232))))) (.fork (.fork (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776)) (.fork (leaf 1109271653573455062324326170688) (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264)))) (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4571585) (leaf 4596271)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))) (.fork (.fork (leaf 124808731320451) (leaf 125908377215173)) (.fork (leaf 117111478853765) (.fork (leaf 1119166712108040132263515553860) (leaf 1119166711812874212685653246020))))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 4424133)) (.fork (leaf 4473285) (.fork (leaf 118211393167559) (leaf 113812943986823)))) (.fork (.fork (leaf 127007083520135) (leaf 1124119076801887445271303995462)) (.fork (leaf 114912858284231) (.fork (leaf 122609976598727) (leaf 4407751)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 103, 107, 111] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4506055) (leaf 128107668906121)) (.fork (leaf 1129071441495734758279226654792) (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)))) (.fork (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096)) (.fork (leaf 132506789224649) (.fork (leaf 4424137) (leaf 4456905))))) (.fork (.fork (.fork (leaf 4473289) (leaf 4538825)) (.fork (leaf 4587977) (.fork (leaf 1134023806189555049689116655690) (leaf 4506059)))) (.fork (.fork (leaf 131405532684431) (leaf 1143928535577249675704961974350)) (.fork (leaf 1143928535577249675705230409806) (.fork (leaf 1143928535060736335292688089166) (leaf 1143928535577249675705230868558)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 68] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 119, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123710025113807) (leaf 4407759)) (.fork (leaf 4506063) (.fork (leaf 123709085573321) (leaf 132505178595529)))) (.fork (.fork (leaf 114912858284177) (leaf 132506252353743)) (.fork (leaf 123709085573265) (.fork (leaf 132505178595473) (leaf 132506252353737))))) (.fork (.fork (.fork (leaf 123709085524113) (leaf 132505178546321)) (.fork (leaf 132506252353681) (.fork (leaf 141303419248849) (leaf 1153833264669805403740172337234)))) (.fork (.fork (leaf 4407763) (leaf 121510330671253)) (.fork (leaf 121510330671189) (.fork (leaf 134705007206485) (leaf 1158785629216065251710269030484)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [104, 112, 120, 128] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 74] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 122, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 1158778375661147563935220793428)) (.fork (leaf 1158785629363652716749034913876) (.fork (leaf 123709890961621) (leaf 4473301)))) (.fork (.fork (leaf 4522453) (leaf 1163737994057491022557568221270)) (.fork (leaf 123710025179351) (.fork (leaf 123709622509781) (leaf 119311441764505))))) (.fork (.fork (.fork (leaf 123709622509769) (leaf 123709622509721)) (.fork (leaf 123709622493385) (.fork (leaf 123709622493337) (leaf 119311307448473)))) (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 122610379350171) (.fork (leaf 138003542139035) (leaf 122610245066907)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 105, 77] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138003407790235) (leaf 123709890978005)) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 1178595087880760525202285363292)))) (.fork (.fork (leaf 4424157) (leaf 4440541)) (.fork (leaf 4489693) (.fork (leaf 4522461) (leaf 123710025195727))))) (.fork (.fork (.fork (leaf 140202833862875) (leaf 123710025162959)) (.fork (leaf 140202833862871) (.fork (leaf 140202833862863) (leaf 140202833862815)))) (.fork (.fork (leaf 141304358772959) (leaf 123710025212113)) (.fork (leaf 123710025179345) (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [111, 112, 127, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416)) (.fork (leaf 1188490447982663666200514658400) (.fork (leaf 1188499817268455153417691201632) (leaf 4424161)))) (.fork (.fork (leaf 4456929) (leaf 4489697)) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4563499))))) (.fork (.fork (.fork (leaf 4588001) (leaf 133606032564323)) (.fork (leaf 133606166782051) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)))) (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4588003)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 134705812644067) (leaf 128108474425541)) (.fork (leaf 128108474425509) (.fork (leaf 131407277777123) (leaf 135805324288227)))) (.fork (.fork (leaf 128108608643271) (leaf 132506789404873)) (.fork (leaf 132506789388489) (.fork (leaf 132506789159081) (leaf 1208304440340565946931072008296))))) (.fork (.fork (.fork (leaf 4473321) (leaf 4506089)) (.fork (leaf 132507057873069) (.fork (leaf 132507057823917) (leaf 139104396091565)))) (.fork (.fork (leaf 140203907735787) (leaf 140203907735783)) (.fork (leaf 140203907735759) (.fork (leaf 140203907735727) (leaf 132507191861423)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 82] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140203773255855) (leaf 141304358904047)) (.fork (leaf 132507192107241) (.fork (leaf 141303419363561) (leaf 132507192074449)))) (.fork (.fork (leaf 141303419347177) (leaf 132507057856721)) (.fork (leaf 1228113899115946189564484649072) (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616))))) (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352)) (.fork (leaf 1228113899115955198964373520496) (.fork (leaf 4424177) (leaf 4456945)))) (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4530727) (.fork (leaf 4555249) (leaf 4588017)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [119, 120, 127, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 104] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 135806129692899) (leaf 138005152948451)) (.fork (leaf 138005287166179) (.fork (leaf 134706483601589) (leaf 1238016210762704572061983342708)))) (.fork (.fork (leaf 1238016210762704572061983604852) (leaf 4424181)) (.fork (leaf 4473333) (.fork (leaf 4588021) (leaf 140204310421687))))) (.fork (.fork (.fork (leaf 140204310323415) (leaf 140204310192311)) (.fork (leaf 4497955) (.fork (leaf 140204578857179) (leaf 140204578857147)))) (.fork (.fork (leaf 140204578857083) (leaf 140204578791643)) (.fork (leaf 140204578791611) (.fork (leaf 140204578791547) (leaf 140204578660475)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 90, 58] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 93] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140204578398331) (leaf 4465183)) (.fork (leaf 140204578889967) (.fork (leaf 140204578824415) (leaf 140204310388959)))) (.fork (.fork (leaf 140203773386943) (leaf 1262776220732490710621275799678)) (.fork (leaf 4407807) (.fork (leaf 4432411) (leaf 141304358904033))))) (.fork (.fork (.fork (leaf 141304358904001) (leaf 141304358772929)) (.fork (leaf 141304224686305) (.fork (leaf 141304224686273) (leaf 141303419248833)))) (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (.fork (leaf 1155085) (leaf 1171471)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 119, 111] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [119, 111, 95] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 3 (by decide)),⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (.fork (leaf 1318945) (leaf 1351717)))) (.fork (.fork (leaf 1368103) (leaf 1384489)) (.fork (leaf 1400875) (.fork (leaf 1450033) (leaf 1515577))))) (.fork (.fork (.fork (leaf 1531963) (leaf 1548349)) (.fork (leaf 1564735) (.fork (leaf 1581121) (leaf 1597507)))) (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1646665) (.fork (leaf 1663051) (leaf 1679437)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 13 (by decide)),⟨(Wedge.Fifth.gone h fit 15 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 19 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 20 (by decide)),⟨(Wedge.Fifth.gone h fit 23 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 28 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 30 (by decide)),⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 32 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 35 (by decide)),⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 37 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1695823) (leaf 1712209)) (.fork (leaf 1728595) (.fork (leaf 1777753) (leaf 1810525)))) (.fork (.fork (leaf 1826911) (leaf 1843297)) (.fork (leaf 1876069) (.fork (leaf 1908841) (leaf 1941613))))) (.fork (.fork (.fork (leaf 1957999) (leaf 1990771)) (.fork (leaf 2007157) (.fork (leaf 2023543) (leaf 2039929)))) (.fork (.fork (leaf 2072701) (leaf 2089087)) (.fork (leaf 2105473) (.fork (leaf 137998441078801) (leaf 98416558759961)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 38 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 40 (by decide)),⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 47 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 49 (by decide)),⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 53 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 56 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 57 (by decide)),⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 59 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 61 (by decide)),(Wedge.Fifth.gone h fit 62 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 63 (by decide)),⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),(uniqueC h sub rfl (by decide) 11 24 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 99516070404121) (leaf 137998977949721)) (.fork (leaf 99517546799151) (.fork (leaf 138000454344751) (leaf 138000722780211)))) (.fork (.fork (leaf 100617461096501) (leaf 9663807499)) (.fork (leaf 9664815120) (.fork (leaf 11677319179) (leaf 12080021515))))) (.fork (.fork (.fork (leaf 12080734260) (leaf 12885426187)) (.fork (leaf 12886040640) (.fork (leaf 13422362635) (leaf 13422911560)))) (.fork (.fork (leaf 13825064971) (leaf 13825564750)) (.fork (leaf 14227767307) (.fork (leaf 16107044875) (leaf 16107266160)))))) :=
  ⟨⟨⟨⟨(uniqueC h sub rfl (by decide) 11 25 (by decide)),(uniqueC h sub rfl (by decide) 11 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 22 25 (by decide)),⟨(uniqueC h sub rfl (by decide) 22 60 (by decide)),(uniqueC h sub rfl (by decide) 24 60 (by decide))⟩⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 25 26 (by decide)),(jointC h 4 0 7 0 (by decide))⟩,⟨(jointC h 4 1 7 0 (by decide)),⟨(jointC h 4 0 22 0 (by decide)),(jointC h 4 0 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 1 25 0 (by decide)),(jointC h 4 0 31 0 (by decide))⟩,⟨(jointC h 4 1 31 0 (by decide)),⟨(jointC h 4 0 35 0 (by decide)),(jointC h 4 1 35 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 38 0 (by decide)),(jointC h 4 1 38 0 (by decide))⟩,⟨(jointC h 4 0 41 0 (by decide)),⟨(jointC h 4 0 55 0 (by decide)),(jointC h 4 1 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 9866182672) (leaf 9663963152)) (.fork (leaf 10939924496) (.fork (leaf 95667175669776) (leaf 98965710602256)))) (.fork (.fork (leaf 105562780467216) (leaf 9664225296)) (.fork (leaf 13087408144) (.fork (leaf 109960827043856) (leaf 113259361976336))))) (.fork (.fork (.fork (leaf 116557896908816) (leaf 117657408552976)) (.fork (leaf 131951059927056) (.fork (leaf 11678146606) (leaf 12080799796)))) (.fork (.fork (leaf 12886106176) (leaf 13422977096)) (.fork (leaf 13825630286) (.fork (leaf 14228283476) (leaf 14362501206)))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 8 1 (by decide)),(jointC h 7 0 16 0 (by decide))⟩,⟨(jointC h 7 0 16 1 (by decide)),⟨(jointC h 7 0 22 0 (by decide)),(jointC h 7 0 25 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 31 0 (by decide)),(jointC h 7 0 32 0 (by decide))⟩,⟨(jointC h 7 0 32 1 (by decide)),⟨(jointC h 7 0 35 0 (by decide)),(jointC h 7 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 7 0 41 0 (by decide)),(jointC h 7 0 42 0 (by decide))⟩,⟨(jointC h 7 0 55 0 (by decide)),⟨(jointC h 8 1 22 0 (by decide)),(jointC h 8 1 25 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 31 0 (by decide)),(jointC h 8 1 35 0 (by decide))⟩,⟨(jointC h 8 1 38 0 (by decide)),⟨(jointC h 8 1 41 0 (by decide)),(jointC h 8 1 42 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 16107331696) (leaf 11677319203)) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868)))) (.fork (.fork (leaf 12885426211) (leaf 12886237248)) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168))))) (.fork (.fork (.fork (leaf 13825064995) (leaf 13825761358)) (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 16107044899)))) (.fork (.fork (leaf 16107462768) (leaf 98967723868206)) (.fork (leaf 105564793733166) (.fork (leaf 11677491246) (leaf 13087653934)))))) :=
  ⟨⟨⟨⟨(jointC h 8 1 55 0 (by decide)),(jointC h 16 0 22 0 (by decide))⟩,⟨(jointC h 16 1 22 0 (by decide)),⟨(jointC h 16 0 25 0 (by decide)),(jointC h 16 1 25 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 0 31 0 (by decide)),(jointC h 16 1 31 0 (by decide))⟩,⟨(jointC h 16 1 32 0 (by decide)),⟨(jointC h 16 0 35 0 (by decide)),(jointC h 16 1 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 16 0 38 0 (by decide)),(jointC h 16 1 38 0 (by decide))⟩,⟨(jointC h 16 0 41 0 (by decide)),⟨(jointC h 16 1 41 0 (by decide)),(jointC h 16 0 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 1 55 0 (by decide)),(jointC h 22 0 25 0 (by decide))⟩,⟨(jointC h 22 0 31 0 (by decide)),⟨(jointC h 22 0 32 0 (by decide)),(jointC h 22 0 32 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 109962840309806) (leaf 113261375242286)) (.fork (leaf 116559910174766) (.fork (leaf 117659421818926) (leaf 131953073193006)))) (.fork (.fork (leaf 105565196386356) (leaf 12080144436)) (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 113261777895476))))) (.fork (.fork (.fork (leaf 116560312827956) (leaf 117659824472116)) (.fork (leaf 131953475846196) (.fork (leaf 12885450816) (leaf 13087801408)))) (.fork (.fork (leaf 109964048269376) (leaf 113262583201856)) (.fork (leaf 116561118134336) (.fork (leaf 117660629778496) (leaf 131954281152576)))))) :=
  ⟨⟨⟨⟨(jointC h 22 0 35 0 (by decide)),(jointC h 22 0 38 0 (by decide))⟩,⟨(jointC h 22 0 41 0 (by decide)),⟨(jointC h 22 0 42 0 (by decide)),(jointC h 22 0 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 25 0 31 0 (by decide)),(jointC h 25 0 32 0 (by decide))⟩,⟨(jointC h 25 0 32 1 (by decide)),⟨(jointC h 25 0 35 0 (by decide)),(jointC h 25 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 25 0 41 0 (by decide)),(jointC h 25 0 42 0 (by decide))⟩,⟨(jointC h 25 0 55 0 (by decide)),⟨(jointC h 31 0 32 0 (by decide)),(jointC h 31 0 32 1 (by decide))⟩⟩⟩,⟨⟨(jointC h 31 0 35 0 (by decide)),(jointC h 31 0 38 0 (by decide))⟩,⟨(jointC h 31 0 41 0 (by decide)),⟨(jointC h 31 0 42 0 (by decide)),(jointC h 31 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 14227767363)))) (.fork (.fork (leaf 14228676692) (leaf 14362001475)) (.fork (leaf 14362894422) (.fork (leaf 16107044931) (leaf 16107724912))))) (.fork (.fork (.fork (leaf 113263120072776) (leaf 116561655005256)) (.fork (leaf 117661166649416) (.fork (leaf 131954818023496) (leaf 116562057658446)))) (.fork (.fork (leaf 117661569302606) (leaf 131955220676686)) (.fork (leaf 131955623329876) (.fork (leaf 131955757547606) (leaf 2236427)))))) :=
  ⟨⟨⟨⟨(jointC h 32 0 35 0 (by decide)),(jointC h 32 1 35 0 (by decide))⟩,⟨(jointC h 32 0 38 0 (by decide)),⟨(jointC h 32 1 38 0 (by decide)),(jointC h 32 0 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 1 41 0 (by decide)),(jointC h 32 0 42 0 (by decide))⟩,⟨(jointC h 32 1 42 0 (by decide)),⟨(jointC h 32 0 55 0 (by decide)),(jointC h 32 1 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 35 0 38 0 (by decide)),(jointC h 35 0 41 0 (by decide))⟩,⟨(jointC h 35 0 42 0 (by decide)),⟨(jointC h 35 0 55 0 (by decide)),(jointC h 38 0 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 38 0 42 0 (by decide)),(jointC h 38 0 55 0 (by decide))⟩,⟨(jointC h 41 0 55 0 (by decide)),⟨(jointC h 42 0 55 0 (by decide)),(endpointC h 4 0 7 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2236555) (leaf 2433035)) (.fork (leaf 2433163) (.fork (leaf 2465803) (leaf 2482187)))) (.fork (.fork (leaf 2531339) (leaf 2629643)) (.fork (leaf 2629771) (.fork (leaf 2695179) (leaf 2695307))))) (.fork (.fork (.fork (leaf 2727947) (leaf 3088395)) (.fork (leaf 3121163) (.fork (leaf 3285003) (leaf 3285131)))) (.fork (.fork (leaf 3350539) (leaf 3530891)) (.fork (leaf 3678219) (.fork (leaf 3678347) (leaf 3743883)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 7 0 (by decide)),(endpointC h 4 0 19 0 (by decide))⟩,⟨(endpointC h 4 1 19 0 (by decide)),⟨(endpointC h 4 0 21 0 (by decide)),(endpointC h 4 0 22 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 25 0 (by decide)),(endpointC h 4 0 31 0 (by decide))⟩,⟨(endpointC h 4 1 31 0 (by decide)),⟨(endpointC h 4 0 35 0 (by decide)),(endpointC h 4 1 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 0 37 0 (by decide)),(endpointC h 4 0 59 0 (by decide))⟩,⟨(endpointC h 4 0 61 0 (by decide)),⟨(endpointC h 4 0 7 1 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 11 1 (by decide)),(endpointC h 4 1 22 1 (by decide))⟩,⟨(endpointC h 4 0 31 1 (by decide)),⟨(endpointC h 4 1 31 1 (by decide)),(endpointC h 4 1 35 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3793035) (leaf 3940363)) (.fork (leaf 3940491) (.fork (leaf 4071435) (leaf 4071563)))) (.fork (.fork (leaf 19932512272) (leaf 20200947728)) (.fork (leaf 20737818640) (.fork (leaf 21543125008) (leaf 22079995920))))) (.fork (.fork (.fork (leaf 22348431376) (leaf 25301221392)) (.fork (leaf 25569656848) (.fork (leaf 27448705040) (leaf 28925100048)))) (.fork (.fork (leaf 29327753232) (leaf 30133059600)) (.fork (leaf 32280543248) (.fork (leaf 33354285072) (leaf 34293809168)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 38 1 (by decide)),(endpointC h 4 0 47 1 (by decide))⟩,⟨(endpointC h 4 1 47 1 (by decide)),⟨(endpointC h 4 0 55 1 (by decide)),(endpointC h 4 1 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 19 0 (by decide)),(endpointC h 7 0 21 0 (by decide))⟩,⟨(endpointC h 7 0 25 0 (by decide)),⟨(endpointC h 7 0 31 0 (by decide)),(endpointC h 7 0 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 37 0 (by decide)),(endpointC h 7 0 59 0 (by decide))⟩,⟨(endpointC h 7 0 61 0 (by decide)),⟨(endpointC h 7 0 11 1 (by decide)),(endpointC h 7 0 22 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 25 1 (by decide)),(endpointC h 7 0 31 1 (by decide))⟩,⟨(endpointC h 7 0 47 1 (by decide)),⟨(endpointC h 7 0 55 1 (by decide)),(endpointC h 7 0 62 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2236563) (leaf 2433171)) (.fork (leaf 2531475) (.fork (leaf 2629779) (leaf 3088531)))) (.fork (.fork (leaf 3121299) (leaf 3285139)) (.fork (leaf 3350675) (.fork (leaf 3530899) (leaf 3580051))))) (.fork (.fork (.fork (leaf 3596435) (leaf 3678355)) (.fork (leaf 3858579) (.fork (leaf 3940499) (leaf 4071571)))) (.fork (.fork (leaf 2236451) (leaf 2236579)) (.fork (leaf 2433059) (.fork (leaf 2433187) (leaf 2465827)))))) :=
  ⟨⟨⟨⟨(endpointC h 8 1 7 0 (by decide)),(endpointC h 8 1 19 0 (by decide))⟩,⟨(endpointC h 8 1 25 0 (by decide)),⟨(endpointC h 8 1 31 0 (by decide)),(endpointC h 8 1 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 61 0 (by decide)),(endpointC h 8 1 7 1 (by decide))⟩,⟨(endpointC h 8 1 11 1 (by decide)),⟨(endpointC h 8 1 22 1 (by decide)),(endpointC h 8 1 25 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 26 1 (by decide)),(endpointC h 8 1 31 1 (by decide))⟩,⟨(endpointC h 8 1 42 1 (by decide)),⟨(endpointC h 8 1 47 1 (by decide)),(endpointC h 8 1 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 7 0 (by decide)),(endpointC h 16 1 7 0 (by decide))⟩,⟨(endpointC h 16 0 19 0 (by decide)),⟨(endpointC h 16 1 19 0 (by decide)),(endpointC h 16 0 21 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2482211) (leaf 2531363)) (.fork (leaf 2629667) (.fork (leaf 2629795) (leaf 2695203)))) (.fork (.fork (leaf 2695331) (leaf 2727971)) (.fork (leaf 3088419) (.fork (leaf 3285155) (leaf 3350691))))) (.fork (.fork (.fork (leaf 3530915) (leaf 3580067)) (.fork (leaf 3596451) (.fork (leaf 3678243) (leaf 3678371)))) (.fork (.fork (leaf 3743907) (leaf 3940515)) (.fork (leaf 4071459) (.fork (leaf 4071587) (leaf 18322145326)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 22 0 (by decide)),(endpointC h 16 0 25 0 (by decide))⟩,⟨(endpointC h 16 0 31 0 (by decide)),⟨(endpointC h 16 1 31 0 (by decide)),(endpointC h 16 0 35 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 35 0 (by decide)),(endpointC h 16 0 37 0 (by decide))⟩,⟨(endpointC h 16 0 59 0 (by decide)),⟨(endpointC h 16 1 7 1 (by decide)),(endpointC h 16 1 11 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 22 1 (by decide)),(endpointC h 16 1 25 1 (by decide))⟩,⟨(endpointC h 16 1 26 1 (by decide)),⟨(endpointC h 16 0 31 1 (by decide)),(endpointC h 16 1 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 35 1 (by decide)),(endpointC h 16 1 47 1 (by decide))⟩,⟨(endpointC h 16 0 55 1 (by decide)),⟨(endpointC h 16 1 55 1 (by decide)),(endpointC h 22 0 7 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 19932758062) (leaf 21543370798)) (.fork (leaf 22080241710) (.fork (leaf 22348677166) (leaf 25301467182)))) (.fork (.fork (leaf 25569902638) (leaf 26912079918)) (.fork (leaf 27448950830) (.fork (leaf 29327999022) (leaf 30133305390))))) (.fork (.fork (.fork (leaf 32280789038) (leaf 33354530862)) (.fork (leaf 19932807220) (.fork (leaf 21543419956) (leaf 22080290868)))) (.fork (.fork (leaf 22348726324) (leaf 22482944052)) (.fork (leaf 25569951796) (.fork (leaf 26912129076) (leaf 28925394996)))))) :=
  ⟨⟨⟨⟨(endpointC h 22 0 19 0 (by decide)),(endpointC h 22 0 31 0 (by decide))⟩,⟨(endpointC h 22 0 35 0 (by decide)),⟨(endpointC h 22 0 37 0 (by decide)),(endpointC h 22 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 61 0 (by decide)),(endpointC h 22 0 7 1 (by decide))⟩,⟨(endpointC h 22 0 11 1 (by decide)),⟨(endpointC h 22 0 25 1 (by decide)),(endpointC h 22 0 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 47 1 (by decide)),(endpointC h 22 0 55 1 (by decide))⟩,⟨(endpointC h 25 0 19 0 (by decide)),⟨(endpointC h 25 0 31 0 (by decide)),(endpointC h 25 0 35 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 37 0 (by decide)),(endpointC h 25 0 38 0 (by decide))⟩,⟨(endpointC h 25 0 61 0 (by decide)),⟨(endpointC h 25 0 7 1 (by decide)),(endpointC h 25 0 22 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30133354548) (leaf 30670225460)) (.fork (leaf 32280838196) (.fork (leaf 33354580020) (leaf 18322292800)))) (.fork (.fork (leaf 19932905536) (leaf 20201340992)) (.fork (leaf 20738211904) (.fork (leaf 21543518272) (leaf 22080389184))))) (.fork (.fork (.fork (leaf 22348824640) (leaf 22483042368)) (.fork (leaf 22885695552) (.fork (leaf 23959437376) (leaf 25301614656)))) (.fork (.fork (leaf 26106921024) (leaf 26912227392)) (.fork (leaf 27449098304) (.fork (leaf 28925493312) (leaf 29328146496)))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 31 1 (by decide)),(endpointC h 25 0 35 1 (by decide))⟩,⟨(endpointC h 25 0 47 1 (by decide)),⟨(endpointC h 25 0 55 1 (by decide)),(endpointC h 31 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 19 0 (by decide)),(endpointC h 31 0 21 0 (by decide))⟩,⟨(endpointC h 31 0 25 0 (by decide)),⟨(endpointC h 31 0 31 0 (by decide)),(endpointC h 31 0 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 37 0 (by decide)),(endpointC h 31 0 38 0 (by decide))⟩,⟨(endpointC h 31 0 41 0 (by decide)),⟨(endpointC h 31 0 49 0 (by decide)),(endpointC h 31 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 1 1 (by decide)),(endpointC h 31 0 7 1 (by decide))⟩,⟨(endpointC h 31 0 11 1 (by decide)),⟨(endpointC h 31 0 22 1 (by decide)),(endpointC h 31 0 25 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 29462364224) (leaf 30133452864)) (.fork (leaf 30670323776) (.fork (leaf 31072976960) (leaf 32280936512)))) (.fork (.fork (leaf 33354678336) (leaf 34294202432)) (.fork (leaf 2236483) (.fork (leaf 2236611) (leaf 2433091))))) (.fork (.fork (.fork (leaf 2433219) (leaf 2465859)) (.fork (leaf 2482243) (.fork (leaf 2531395) (leaf 2629699)))) (.fork (.fork (leaf 2629827) (leaf 2695235)) (.fork (leaf 2695363) (.fork (leaf 2728003) (leaf 2744387)))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 26 1 (by decide)),(endpointC h 31 0 31 1 (by decide))⟩,⟨(endpointC h 31 0 35 1 (by decide)),⟨(endpointC h 31 0 38 1 (by decide)),(endpointC h 31 0 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 55 1 (by decide)),(endpointC h 31 0 62 1 (by decide))⟩,⟨(endpointC h 32 0 7 0 (by decide)),⟨(endpointC h 32 1 7 0 (by decide)),(endpointC h 32 0 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 19 0 (by decide)),(endpointC h 32 0 21 0 (by decide))⟩,⟨(endpointC h 32 0 22 0 (by decide)),⟨(endpointC h 32 0 25 0 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 31 0 (by decide)),(endpointC h 32 0 35 0 (by decide))⟩,⟨(endpointC h 32 1 35 0 (by decide)),⟨(endpointC h 32 0 37 0 (by decide)),(endpointC h 32 0 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2793539) (leaf 2809923)) (.fork (leaf 3088451) (.fork (leaf 3285059) (leaf 3285187)))) (.fork (.fork (leaf 3350595) (leaf 3350723)) (.fork (leaf 3530947) (.fork (leaf 3678275) (leaf 3678403))))) (.fork (.fork (.fork (leaf 3743939) (leaf 3793091)) (.fork (leaf 3940419) (.fork (leaf 3940547) (leaf 4071491)))) (.fork (.fork (leaf 4071619) (leaf 18322358344)) (.fork (leaf 19932971080) (.fork (leaf 20201406536) (leaf 20738277448)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 41 0 (by decide)),(endpointC h 32 0 42 0 (by decide))⟩,⟨(endpointC h 32 0 59 0 (by decide)),⟨(endpointC h 32 0 7 1 (by decide)),(endpointC h 32 1 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 11 1 (by decide)),(endpointC h 32 1 11 1 (by decide))⟩,⟨(endpointC h 32 1 22 1 (by decide)),⟨(endpointC h 32 0 31 1 (by decide)),(endpointC h 32 1 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 35 1 (by decide)),(endpointC h 32 1 38 1 (by decide))⟩,⟨(endpointC h 32 0 47 1 (by decide)),⟨(endpointC h 32 1 47 1 (by decide)),(endpointC h 32 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 55 1 (by decide)),(endpointC h 35 0 7 0 (by decide))⟩,⟨(endpointC h 35 0 19 0 (by decide)),⟨(endpointC h 35 0 21 0 (by decide)),(endpointC h 35 0 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21543583816) (leaf 22080454728)) (.fork (leaf 22348890184) (.fork (leaf 22483107912) (leaf 25301680200)))) (.fork (.fork (leaf 25570115656) (leaf 26912292936)) (.fork (leaf 27449163848) (.fork (leaf 28925558856) (leaf 30133518408))))) (.fork (.fork (.fork (leaf 32281002056) (leaf 33354743880)) (.fork (leaf 19933020238) (.fork (leaf 20335673422) (leaf 21543632974)))) (.fork (.fork (leaf 22080503886) (leaf 22348939342)) (.fork (leaf 25301729358) (.fork (leaf 25570164814) (leaf 26912342094)))))) :=
  ⟨⟨⟨⟨(endpointC h 35 0 31 0 (by decide)),(endpointC h 35 0 35 0 (by decide))⟩,⟨(endpointC h 35 0 37 0 (by decide)),⟨(endpointC h 35 0 38 0 (by decide)),(endpointC h 35 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 61 0 (by decide)),(endpointC h 35 0 7 1 (by decide))⟩,⟨(endpointC h 35 0 11 1 (by decide)),⟨(endpointC h 35 0 22 1 (by decide)),(endpointC h 35 0 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 35 0 47 1 (by decide)),(endpointC h 35 0 55 1 (by decide))⟩,⟨(endpointC h 38 0 19 0 (by decide)),⟨(endpointC h 38 0 22 0 (by decide)),(endpointC h 38 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 35 0 (by decide)),(endpointC h 38 0 37 0 (by decide))⟩,⟨(endpointC h 38 0 59 0 (by decide)),⟨(endpointC h 38 0 61 0 (by decide)),(endpointC h 38 0 7 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 27449213006) (leaf 29328261198)) (.fork (leaf 29462478926) (.fork (leaf 30133567566) (leaf 32281051214)))) (.fork (.fork (leaf 33354793038) (leaf 19933069396)) (.fork (leaf 21543682132) (.fork (leaf 22080553044) (leaf 22348988500))))) (.fork (.fork (.fork (leaf 26912391252) (leaf 27449262164)) (.fork (leaf 29462528084) (.fork (leaf 30133616724) (leaf 32281100372)))) (.fork (.fork (leaf 33354842196) (leaf 19933085782)) (.fork (leaf 21543698518) (.fork (leaf 22349004886) (leaf 25570230358)))))) :=
  ⟨⟨⟨⟨(endpointC h 38 0 11 1 (by decide)),(endpointC h 38 0 25 1 (by decide))⟩,⟨(endpointC h 38 0 26 1 (by decide)),⟨(endpointC h 38 0 31 1 (by decide)),(endpointC h 38 0 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 55 1 (by decide)),(endpointC h 41 0 19 0 (by decide))⟩,⟨(endpointC h 41 0 31 0 (by decide)),⟨(endpointC h 41 0 35 0 (by decide)),(endpointC h 41 0 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 7 1 (by decide)),(endpointC h 41 0 11 1 (by decide))⟩,⟨(endpointC h 41 0 26 1 (by decide)),⟨(endpointC h 41 0 31 1 (by decide)),(endpointC h 41 0 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 55 1 (by decide)),(endpointC h 42 0 19 0 (by decide))⟩,⟨(endpointC h 42 0 31 0 (by decide)),⟨(endpointC h 42 0 37 0 (by decide)),(endpointC h 42 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26912407638) (leaf 30133633110)) (.fork (leaf 33354858582) (.fork (leaf 18322686064) (leaf 19933298800)))) (.fork (.fork (leaf 20201734256) (leaf 20738605168)) (.fork (leaf 21543911536) (.fork (leaf 22080782448) (leaf 22349217904))))) (.fork (.fork (.fork (leaf 25302007920) (leaf 25570443376)) (.fork (leaf 26912620656) (.fork (leaf 27449491568) (leaf 28925886576)))) (.fork (.fork (leaf 29328539760) (leaf 29462757488)) (.fork (leaf 30133846128) (.fork (leaf 32281329776) (leaf 33355071600)))))) :=
  ⟨⟨⟨⟨(endpointC h 42 0 7 1 (by decide)),(endpointC h 42 0 31 1 (by decide))⟩,⟨(endpointC h 42 0 55 1 (by decide)),⟨(endpointC h 55 0 7 0 (by decide)),(endpointC h 55 0 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 21 0 (by decide)),(endpointC h 55 0 25 0 (by decide))⟩,⟨(endpointC h 55 0 31 0 (by decide)),⟨(endpointC h 55 0 35 0 (by decide)),(endpointC h 55 0 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 59 0 (by decide)),(endpointC h 55 0 61 0 (by decide))⟩,⟨(endpointC h 55 0 7 1 (by decide)),⟨(endpointC h 55 0 11 1 (by decide)),(endpointC h 55 0 22 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 25 1 (by decide)),(endpointC h 55 0 26 1 (by decide))⟩,⟨(endpointC h 55 0 31 1 (by decide)),⟨(endpointC h 55 0 47 1 (by decide)),(endpointC h 55 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72022507954179) (leaf 72018749874179)) (.fork (leaf 72022507970563) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 4210947) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4309251))))) (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4374787) (leaf 4399639)))) (.fork (.fork (leaf 7147429601283) (leaf 11545476112387)) (.fork (leaf 37933755179011) (.fork (leaf 37935634227203) (leaf 643768717489364360317315907589)))))) (.fork (.fork (.fork (.fork (leaf 4243717) (leaf 4276485)) (.fork (leaf 4309253) (.fork (leaf 4342021) (leaf 8246941245443)))) (.fork (.fork (leaf 12644987756547) (leaf 21441080778755)) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 39035280089091))))) (.fork (.fork (.fork (leaf 22541129293831) (leaf 40133315338247)) (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 40134925950983)))) (.fork (.fork (leaf 22541129293829) (leaf 40133315338245)) (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981))))))) (.fork (.fork (.fork (.fork (.fork (leaf 22541666230281) (leaf 40133852274697)) (.fork (leaf 40134926016521) (.fork (leaf 40134926082057) (leaf 653673446876986924340606976004)))) (.fork (.fork (leaf 18143619719177) (leaf 57729259741193)) (.fork (leaf 4227337) (.fork (leaf 4342025) (leaf 14844279480323))))) (.fork (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (.fork (leaf 24740152582149) (leaf 24740957921293)))) (.fork (.fork (leaf 42334217707533) (leaf 42334217674757)) (.fork (leaf 42334217805837) (.fork (leaf 25839664226311) (leaf 43431850270727)))))) (.fork (.fork (.fork (.fork (leaf 25840603766799) (leaf 43432789811215)) (.fork (leaf 43433863553039) (.fork (leaf 43433863536647) (leaf 668530540958600925356459376646)))) (.fork (.fork (leaf 44535522664463) (leaf 61028197326863)) (.fork (leaf 4260111) (.fork (leaf 18143082831881) (leaf 79716807745551))))) (.fork (.fork (.fork (leaf 18143082815497) (leaf 44532435656713)) (.fork (leaf 79716807745545) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)))) (.fork (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)) (.fork (leaf 673482905652376172523805573128) (.fork (leaf 673482904471784551806394269704) (leaf 4227345)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4342033) (.fork (leaf 4374801) (leaf 29138736029701)))) (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 46731190509573) (.fork (leaf 46732801122309) (leaf 683387635040034771392100712452))))) (.fork (.fork (.fork (leaf 683387633859443150674689409028) (leaf 64327134912533)) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4276501)))) (.fork (.fork (leaf 688339998553290462583100424198) (leaf 65426780774423)) (.fork (leaf 4260119) (.fork (leaf 4276503) (leaf 18143619768341)))))) (.fork (.fork (.fork (.fork (leaf 84114854322197) (leaf 48929945329673)) (.fork (leaf 48930482233353) (.fork (leaf 84114854322185) (leaf 84118612484121)))) (.fork (.fork (leaf 35737953378329) (leaf 85214097530891)) (.fork (leaf 85216110813211) (.fork (leaf 85218258296859) (leaf 85216110829595))))) (.fork (.fork (.fork (leaf 85218258313243) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891)))) (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4374811) (.fork (leaf 18143888236565) (leaf 18143888236557))))))) (.fork (.fork (.fork (.fork (.fork (leaf 51129505521691) (leaf 18144022454295)) (.fork (leaf 18144022454287) (.fork (leaf 34636831121435) (leaf 34636696870935)))) (.fork (.fork (leaf 34636696870927) (leaf 18144022437905)) (.fork (leaf 35736342749209) (.fork (leaf 35736342749201) (leaf 18143888220177))))) (.fork (.fork (.fork (leaf 35736342732825) (leaf 35736342732817)) (.fork (leaf 35736342700049) (.fork (leaf 53328528744465) (leaf 53330676293657)))) (.fork (.fork (leaf 53330676293649) (leaf 713101823203226734181224775704)) (.fork (leaf 713101823203087120943374598160) (.fork (leaf 4227361) (leaf 4292897)))))) (.fork (.fork (.fork (.fork (leaf 4325665) (leaf 4342049)) (.fork (leaf 4374817) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477))))) (.fork (.fork (.fork (leaf 29140078338053) (leaf 55528894341157)) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983)))) (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 56627600613383) (.fork (leaf 727958917284696619459446849542) (leaf 4260135))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4358439) (leaf 22542605918217)) (.fork (leaf 57727112241189) (.fork (leaf 57727112224777) (leaf 732911281978543932467369508872)))) (.fork (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064)) (.fork (leaf 732911281978507899821858521096) (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960))))) (.fork (.fork (.fork (leaf 66527500378153) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (leaf 4358441) (leaf 4374825)) (.fork (leaf 32438747504683) (.fork (leaf 58827026571307) (leaf 737863646672391243276268879882)))))) (.fork (.fork (.fork (.fork (leaf 4292907) (leaf 4309291)) (.fork (leaf 4358443) (.fork (leaf 95111044505643) (leaf 95110776053797)))) (.fork (.fork (leaf 95111044505637) (leaf 95111044505613)) (.fork (leaf 95115071070253) (.fork (leaf 95111849812005) (leaf 95110776004621))))) (.fork (.fork (.fork (leaf 95115071037477) (leaf 95115071037453)) (.fork (leaf 742796666782183246296282071052) (.fork (leaf 4227373) (leaf 4243757)))) (.fork (.fork (leaf 4292909) (leaf 4309293)) (.fork (leaf 4358445) (.fork (leaf 4374829) (leaf 34637770743847))))))) (.fork (.fork (.fork (.fork (.fork (leaf 25841409253391) (leaf 96210421899303)) (.fork (leaf 34637770743823) (.fork (leaf 34637770711055) (leaf 96211495673895)))) (.fork (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766)) (.fork (leaf 747768376060022817247728025614) (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478))))) (.fork (.fork (.fork (leaf 69826437963823) (leaf 4210991)) (.fork (leaf 4358447) (.fork (leaf 26941189365801) (leaf 35737416622125)))) (.fork (.fork (leaf 26941189365777) (leaf 35737416605737)) (.fork (leaf 26941055115281) (.fork (leaf 35737416605713) (leaf 757673105447744466510940487698)))))) (.fork (.fork (.fork (.fork (leaf 31339772813363) (leaf 4210995)) (.fork (leaf 4276531) (.fork (leaf 4358451) (leaf 99513654485029)))) (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)) (.fork (leaf 762625470141573763470884896788) (.fork (leaf 762625470141591779518863261716) (leaf 762625470141591779518863261732))))) (.fork (.fork (.fork (leaf 762625468075538427215415115796) (leaf 762606125262424593148619816980)) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4325685)))) (.fork (.fork (leaf 4358453) (leaf 65425170161715)) (.fork (leaf 100613300346931) (.fork (leaf 65425170161703) (leaf 100609542250535)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100609542250519) (leaf 66528439902263)) (.fork (leaf 31339772813353) (.fork (leaf 66524279136309) (leaf 35737953558569)))) (.fork (.fork (leaf 66524816023607) (leaf 31339772715033)) (.fork (leaf 66524279136297) (.fork (leaf 35737953542185) (leaf 66524816023605))))) (.fork (.fork (.fork (leaf 31339638497305) (leaf 66524279119913)) (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577)))) (.fork (.fork (leaf 66524279021593) (leaf 34638576115739)) (.fork (leaf 34638576050203) (.fork (leaf 67624193450011) (leaf 67623924949019)))))) (.fork (.fork (.fork (.fork (leaf 67623924883483) (leaf 35738222026797)) (.fork (leaf 33539064504365) (.fork (leaf 68723570860077) (leaf 35738221977645)))) (.fork (.fork (leaf 68723839311917) (leaf 68723570810925)) (.fork (leaf 68723570745373) (.fork (leaf 35738356244535) (leaf 35738356244527))))) (.fork (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 35738356146207) (.fork (leaf 787387293610796814962434359326) (leaf 4211007)))) (.fork (.fork (leaf 4292927) (leaf 4358463)) (.fork (leaf 35738356228129) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129070137081888))))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929)))) (.fork (.fork (leaf 4325697) (leaf 4358465)) (.fork (leaf 4374849) (.fork (leaf 4399639) (leaf 54430456635395))))) (.fork (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (.fork (leaf 46734412161093) (leaf 55530505183301)))) (.fork (.fork (leaf 42336097181701) (leaf 46734143692805)) (.fork (leaf 55531042086981) (.fork (leaf 46734412128261) (leaf 802244386511814691661852196868)))))) (.fork (.fork (.fork (.fork (leaf 44535388905541) (leaf 51132995575877)) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4276549)))) (.fork (.fork (leaf 4309317) (leaf 4342085)) (.fork (leaf 4391237) (.fork (leaf 47834058006599) (leaf 56630151028807))))) (.fork (.fork (.fork (leaf 43435608825863) (leaf 56630687899719)) (.fork (leaf 47833655336967) (.fork (leaf 44535523123271) (leaf 48933166948361)))) (.fork (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)) (.fork (leaf 812149115899509316028228730888) (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771140) (leaf 66527500640329)) (.fork (leaf 4227401) (leaf 4260169))) (.fork (.fork (leaf 4276553) (leaf 4342089)) (.fork (leaf 4391241) (.fork (leaf 50033081294923) (leaf 58829174317131))))) (.fork (.fork (.fork (leaf 58829979623499) (leaf 817101480593356630685620125706)) (.fork (leaf 44535523156043) (.fork (leaf 4211019) (leaf 4391243)))) (.fork (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203942044074016780)) (.fork (leaf 822053845287203943693542834188) (.fork (leaf 822053845287149898848545570828) (leaf 822053844696854088489839919116)))))) (.fork (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 4227405)) (.fork (leaf 4243789) (.fork (leaf 4292941) (leaf 4309325)))) (.fork (.fork (leaf 4342093) (leaf 4391245)) (.fork (leaf 43435743043599) (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590))))) (.fork (.fork (.fork (leaf 827006209980988204657079271438) (leaf 827006209390692394298373619726)) (.fork (leaf 827006209981051255601953849414) (.fork (leaf 4211023) (leaf 4260175)))) (.fork (.fork (leaf 4391247) (leaf 44535523156041)) (.fork (leaf 44535523155985) (.fork (leaf 44535523123217) (leaf 44535388905489))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53331750395921) (leaf 831958574674898568059919335440)) (.fork (leaf 4227409) (.fork (leaf 4292945) (leaf 4342097)))) (.fork (.fork (leaf 50033618231379) (leaf 836910939368709852820780105746)) (.fork (leaf 4211027) (.fork (leaf 4391251) (leaf 841863304062557166928214392852))))) (.fork (.fork (.fork (leaf 841863304062539150880236142612) (leaf 841863303177095435342177665044)) (.fork (leaf 841863304062557166928214507588) (.fork (leaf 68727329235029) (leaf 4342101)))) (.fork (.fork (leaf 846815668756404478286534066198) (leaf 846815667870933741150711365654)) (.fork (leaf 846815668756404478836625522758) (.fork (leaf 66528440164439) (leaf 4211031)))))) (.fork (.fork (.fork (.fork (leaf 4260183) (leaf 48934106603593)) (.fork (leaf 66526426882133) (.fork (leaf 66526426882121) (leaf 48934106505241)))) (.fork (.fork (leaf 66526426882073) (leaf 66526426865737)) (.fork (leaf 66526426865689) (.fork (leaf 66526963769369) (leaf 66526426767385))))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 4276569)) (.fork (leaf 4391257) (.fork (leaf 51133398212635) (leaf 67626206978075)))) (.fork (.fork (leaf 67626072694811) (leaf 67626072629275)) (.fork (leaf 68725718605909) (.fork (leaf 68725718605901) (leaf 68725987057749)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68725987057741) (leaf 68725718556749)) (.fork (leaf 68725718491165) (.fork (leaf 52232909938767) (leaf 53332555800609)))) (.fork (.fork (leaf 4366867) (leaf 124801482793059)) (.fork (leaf 124801751228515) (.fork (leaf 124801751244899) (leaf 124802288115811))))) (.fork (.fork (.fork (leaf 124802288148579) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))) (.fork (.fork (leaf 4358499) (leaf 4391267)) (.fork (leaf 57731139264549) (.fork (leaf 881482221023039860632889884708) (leaf 4358501)))))) (.fork (.fork (.fork (.fork (leaf 4391269) (leaf 61029942616163)) (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 61029808365607)))) (.fork (.fork (leaf 65427854876711) (leaf 66527500755017)) (.fork (leaf 66527500754985) (.fork (leaf 66527500738633) (leaf 66527500738601))))) (.fork (.fork (.fork (leaf 66527500509225) (leaf 67627415068771)) (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 58830516477995)))) (.fork (.fork (leaf 59930564993069) (leaf 68726792429613)) (.fork (leaf 59930162339885) (.fork (leaf 68726792233005) (leaf 61030076637231))))))) (.fork (.fork (.fork (.fork (.fork (leaf 61029808201775) (leaf 906244044492249402425136169038)) (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4334095)))) (.fork (.fork (leaf 65428794531939) (leaf 67627817787491)) (.fork (leaf 67627952005219) (.fork (leaf 65428660183091) (leaf 67627683438675))))) (.fork (.fork (.fork (leaf 67627683438643) (leaf 68727597867123)) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061)))) (.fork (.fork (leaf 66528306044981) (leaf 66528305913909)) (.fork (leaf 68727329169461) (.fork (leaf 70926889590901) (leaf 66528440377431)))))) (.fork (.fork (.fork (.fork (leaf 66528440377399) (leaf 66528440279127)) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 926053502972486242928262037558)))) (.fork (.fork (leaf 4260215) (leaf 4358519)) (.fork (leaf 70926621139001) (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664))))) (.fork (.fork (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032)) (.fork (leaf 931005867666333557036501762104) (.fork (leaf 931005867666333557036501762136) (leaf 4227449)))) (.fork (.fork (leaf 4276601) (leaf 4301323)) (.fork (leaf 4358521) (.fork (leaf 4391289) (leaf 69827377979507))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69827377979499) (leaf 69827377979483)) (.fork (leaf 69827377979451) (.fork (leaf 137997233135739) (leaf 68727732068443)))) (.fork (.fork (leaf 68727732068411) (leaf 137997098901619)) (.fork (leaf 68727732002907) (.fork (leaf 68727732002875) (leaf 137997098901611))))) (.fork (.fork (.fork (leaf 137997098901595) (leaf 137997098901563)) (.fork (leaf 68727732084829) (.fork (leaf 940910596906454227163330347068) (leaf 4227453)))) (.fork (.fork (leaf 4243837) (leaf 4268551)) (.fork (leaf 4292989) (.fork (leaf 4325757) (leaf 4358525)))))) (.fork (.fork (.fork (.fork (leaf 4391293) (leaf 4235779)) (.fork (leaf 70926889590881) (.fork (leaf 70926889590849) (leaf 70926620958785)))) (.fork (.fork (leaf 74225961426947) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))))) (.fork (.fork (.fork (leaf 4473219) (leaf 4505987)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4571523)))) (.fork (.fork (leaf 108311895646339) (leaf 960700713901814876047806603268)) (.fork (leaf 4440453) (.fork (leaf 4571525) (leaf 78624276406403))))))) (.fork (.fork (.fork (.fork (.fork (leaf 83022322917507) (leaf 83022725570691)) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 109411541508227)))) (.fork (.fork (leaf 965653078595662189055595044870) (leaf 4407687)) (.fork (leaf 84122371432583) (.fork (leaf 110510650499207) (leaf 110511187370119))))) (.fork (.fork (.fork (leaf 84122371432581) (leaf 110510650499205)) (.fork (leaf 110511187370117) (.fork (leaf 110511187435657) (leaf 110512261177481)))) (.fork (.fork (leaf 88520954880137) (leaf 101716168220809)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 111610833232003)))))) (.fork (.fork (.fork (.fork (leaf 95117487743109) (leaf 95118293082253)) (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 113809185431687)))) (.fork (.fork (leaf 96217938927759) (leaf 113811198713999)) (.fork (leaf 113811198697607) (.fork (leaf 985462537371051437238592258062) (leaf 985462536780692576485103419406))))) (.fork (.fork (.fork (leaf 131405532487823) (leaf 4407695)) (.fork (leaf 4456847) (.fork (leaf 4489615) (leaf 114909770817679)))) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)) (.fork (leaf 990414902064898750246649167888) (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008)) (.fork (leaf 123709085196433) (.fork (leaf 4424081) (leaf 4456849)))) (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4538769) (.fork (leaf 4571537) (leaf 85222151577731))))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 99516339658901) (leaf 117108525703317)))) (.fork (.fork (leaf 99516071190661) (leaf 117110136316053)) (.fork (leaf 117110136283269) (.fork (leaf 101716973527189) (leaf 134704470073493)))))) (.fork (.fork (.fork (.fork (leaf 100615985504407) (leaf 100615582834823)) (.fork (leaf 118209782161559) (.fork (leaf 101717107744919) (leaf 88520954929301)))) (.fork (.fork (leaf 84122774085657) (leaf 119307280392217)) (.fork (leaf 1010224360840251973481186525208) (.fork (leaf 1010224360840251973481320742936) (leaf 1010224360840220446634527490072))))) (.fork (.fork (.fork (leaf 1010224360840251973481320841240) (leaf 1010224359954776731096469012504)) (.fork (leaf 1010214688548219814063071363096) (.fork (leaf 1010224360840251973481320841352) (leaf 106115288539289)))) (.fork (.fork (leaf 123709622067353) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538777) (leaf 4571545)) (.fork (leaf 87421711769627) (.fork (leaf 102814874558491) (leaf 120407194820635)))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4571547))))) (.fork (.fork (.fork (leaf 121506572230805) (leaf 1020129090227928585098253926428)) (.fork (leaf 4440477) (.fork (leaf 88521357615247) (leaf 87421577519247)))) (.fork (.fork (leaf 105014032031887) (leaf 122606218076303)) (.fork (leaf 123705863954585) (.fork (leaf 123705863954577) (leaf 123705863938201)))))) (.fork (.fork (.fork (.fork (leaf 123705863938193) (leaf 106113677861009)) (.fork (leaf 123705863905425) (.fork (leaf 123708011454617) (leaf 123708011454609)))) (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806583574659) (.fork (leaf 99517413531813) (leaf 99517413499013))))) (.fork (.fork (.fork (leaf 100617059360903) (leaf 127005875364007)) (.fork (leaf 1044890912811712427400822308902) (.fork (leaf 105015642808487) (leaf 4456871)))) (.fork (.fork (leaf 102816082665643) (leaf 97318390292525)) (.fork (leaf 103915460059181) (.fork (leaf 95119232573485) (leaf 130303739125805))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 97318390243373) (leaf 103915728511021)) (.fork (leaf 97318390046765) (leaf 130304007577645))) (.fork (.fork (leaf 103915460010029) (leaf 95118829920301)) (.fork (leaf 130303739076653) (.fork (leaf 103915459813421) (leaf 130304812884013))))) (.fork (.fork (.fork (leaf 130303738880045) (leaf 1064700371882245078263190896686)) (.fork (leaf 1064700371882249584611597336622) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)))) (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)) (.fork (leaf 4407727) (.fork (leaf 4489647) (leaf 4571567)))))) (.fork (.fork (.fork (.fork (leaf 106114751783085) (leaf 97318524526737)) (.fork (leaf 132503030849709) (.fork (leaf 97318390276241) (leaf 132503030833321)))) (.fork (.fork (leaf 106114751766673) (leaf 132504104607917)) (.fork (leaf 132503030833297) (.fork (leaf 102816619602099) (leaf 133602945179827))))) (.fork (.fork (.fork (leaf 133602945163315) (leaf 101717107974323)) (.fork (leaf 99517816021045) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)))) (.fork (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)) (.fork (leaf 1079557465668652625655670014004) (.fork (leaf 1079540540559590555808458506292) (leaf 4440501))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 4522421)) (.fork (leaf 100617327796375) (.fork (leaf 1084509830362486425114991837238) (leaf 1084509830362490931463398277174)))) (.fork (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542)) (.fork (leaf 1084509830362490931464203714614) (.fork (leaf 106115691389111) (leaf 4407735))))) (.fork (.fork (.fork (leaf 4456887) (leaf 4522423)) (.fork (leaf 106115288719541) (.fork (leaf 101717107974313) (leaf 101717107974297)))) (.fork (.fork (leaf 106115288719513) (leaf 136901614297241)) (.fork (leaf 106115288703129) (.fork (leaf 106115557187757) (leaf 103916399665325)))))) (.fork (.fork (.fork (.fork (leaf 106115557138605) (leaf 103915996946589)) (.fork (leaf 140200686117051) (.fork (leaf 106115691372719) (leaf 140200686117047)))) (.fork (.fork (leaf 140200686117039) (leaf 140200551833775)) (.fork (leaf 140200551768223) (.fork (leaf 141304358510783) (leaf 1109271653573446052925511303232))))) (.fork (.fork (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776)) (.fork (leaf 1109271653573455062324326170688) (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264)))) (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4571585) (leaf 4596271)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))) (.fork (.fork (leaf 124808731320451) (leaf 125908377215173)) (.fork (leaf 117111478853765) (.fork (leaf 1119166712108040132263515553860) (leaf 1119166711812874212685653246020))))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 4424133)) (.fork (leaf 4473285) (.fork (leaf 118211393167559) (leaf 113812943986823)))) (.fork (.fork (leaf 127007083520135) (leaf 1124119076801887445271303995462)) (.fork (leaf 114912858284231) (.fork (leaf 122609976598727) (leaf 4407751)))))) (.fork (.fork (.fork (.fork (leaf 4506055) (leaf 128107668906121)) (.fork (leaf 1129071441495734758279226654792) (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)))) (.fork (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096)) (.fork (leaf 132506789224649) (.fork (leaf 4424137) (leaf 4456905))))) (.fork (.fork (.fork (leaf 4473289) (leaf 4538825)) (.fork (leaf 4587977) (.fork (leaf 1134023806189555049689116655690) (leaf 4506059)))) (.fork (.fork (leaf 131405532684431) (leaf 1143928535577249675704961974350)) (.fork (leaf 1143928535577249675705230409806) (.fork (leaf 1143928535060736335292688089166) (leaf 1143928535577249675705230868558))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123710025113807) (leaf 4407759)) (.fork (leaf 4506063) (.fork (leaf 123709085573321) (leaf 132505178595529)))) (.fork (.fork (leaf 114912858284177) (leaf 132506252353743)) (.fork (leaf 123709085573265) (.fork (leaf 132505178595473) (leaf 132506252353737))))) (.fork (.fork (.fork (leaf 123709085524113) (leaf 132505178546321)) (.fork (leaf 132506252353681) (.fork (leaf 141303419248849) (leaf 1153833264669805403740172337234)))) (.fork (.fork (leaf 4407763) (leaf 121510330671253)) (.fork (leaf 121510330671189) (.fork (leaf 134705007206485) (leaf 1158785629216065251710269030484)))))) (.fork (.fork (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 1158778375661147563935220793428)) (.fork (leaf 1158785629363652716749034913876) (.fork (leaf 123709890961621) (leaf 4473301)))) (.fork (.fork (leaf 4522453) (leaf 1163737994057491022557568221270)) (.fork (leaf 123710025179351) (.fork (leaf 123709622509781) (leaf 119311441764505))))) (.fork (.fork (.fork (leaf 123709622509769) (leaf 123709622509721)) (.fork (leaf 123709622493385) (.fork (leaf 123709622493337) (leaf 119311307448473)))) (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 122610379350171) (.fork (leaf 138003542139035) (leaf 122610245066907))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003407790235) (leaf 123709890978005)) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 1178595087880760525202285363292)))) (.fork (.fork (leaf 4424157) (leaf 4440541)) (.fork (leaf 4489693) (.fork (leaf 4522461) (leaf 123710025195727))))) (.fork (.fork (.fork (leaf 140202833862875) (leaf 123710025162959)) (.fork (leaf 140202833862871) (.fork (leaf 140202833862863) (leaf 140202833862815)))) (.fork (.fork (leaf 141304358772959) (leaf 123710025212113)) (.fork (leaf 123710025179345) (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952)))))) (.fork (.fork (.fork (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416)) (.fork (leaf 1188490447982663666200514658400) (.fork (leaf 1188499817268455153417691201632) (leaf 4424161)))) (.fork (.fork (leaf 4456929) (leaf 4489697)) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4563499))))) (.fork (.fork (.fork (leaf 4588001) (leaf 133606032564323)) (.fork (leaf 133606166782051) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)))) (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4588003))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134705812644067) (leaf 128108474425541)) (.fork (leaf 128108474425509) (.fork (leaf 131407277777123) (leaf 135805324288227)))) (.fork (.fork (leaf 128108608643271) (leaf 132506789404873)) (.fork (leaf 132506789388489) (.fork (leaf 132506789159081) (leaf 1208304440340565946931072008296))))) (.fork (.fork (.fork (leaf 4473321) (leaf 4506089)) (.fork (leaf 132507057873069) (.fork (leaf 132507057823917) (leaf 139104396091565)))) (.fork (.fork (leaf 140203907735787) (leaf 140203907735783)) (.fork (leaf 140203907735759) (.fork (leaf 140203907735727) (leaf 132507191861423)))))) (.fork (.fork (.fork (.fork (leaf 140203773255855) (leaf 141304358904047)) (.fork (leaf 132507192107241) (.fork (leaf 141303419363561) (leaf 132507192074449)))) (.fork (.fork (leaf 141303419347177) (leaf 132507057856721)) (.fork (leaf 1228113899115946189564484649072) (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616))))) (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352)) (.fork (leaf 1228113899115955198964373520496) (.fork (leaf 4424177) (leaf 4456945)))) (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4530727) (.fork (leaf 4555249) (leaf 4588017)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135806129692899) (leaf 138005152948451)) (.fork (leaf 138005287166179) (.fork (leaf 134706483601589) (leaf 1238016210762704572061983342708)))) (.fork (.fork (leaf 1238016210762704572061983604852) (leaf 4424181)) (.fork (leaf 4473333) (.fork (leaf 4588021) (leaf 140204310421687))))) (.fork (.fork (.fork (leaf 140204310323415) (leaf 140204310192311)) (.fork (leaf 4497955) (.fork (leaf 140204578857179) (leaf 140204578857147)))) (.fork (.fork (leaf 140204578857083) (leaf 140204578791643)) (.fork (leaf 140204578791611) (.fork (leaf 140204578791547) (leaf 140204578660475)))))) (.fork (.fork (.fork (.fork (leaf 140204578398331) (leaf 4465183)) (.fork (leaf 140204578889967) (.fork (leaf 140204578824415) (leaf 140204310388959)))) (.fork (.fork (leaf 140203773386943) (leaf 1262776220732490710621275799678)) (.fork (leaf 4407807) (.fork (leaf 4432411) (leaf 141304358904033))))) (.fork (.fork (.fork (leaf 141304358904001) (leaf 141304358772929)) (.fork (leaf 141304224686305) (.fork (leaf 141304224686273) (leaf 141303419248833)))) (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (.fork (leaf 1155085) (leaf 1171471))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (.fork (leaf 1318945) (leaf 1351717)))) (.fork (.fork (leaf 1368103) (leaf 1384489)) (.fork (leaf 1400875) (.fork (leaf 1450033) (leaf 1515577))))) (.fork (.fork (.fork (leaf 1531963) (leaf 1548349)) (.fork (leaf 1564735) (.fork (leaf 1581121) (leaf 1597507)))) (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1646665) (.fork (leaf 1663051) (leaf 1679437)))))) (.fork (.fork (.fork (.fork (leaf 1695823) (leaf 1712209)) (.fork (leaf 1728595) (.fork (leaf 1777753) (leaf 1810525)))) (.fork (.fork (leaf 1826911) (leaf 1843297)) (.fork (leaf 1876069) (.fork (leaf 1908841) (leaf 1941613))))) (.fork (.fork (.fork (leaf 1957999) (leaf 1990771)) (.fork (leaf 2007157) (.fork (leaf 2023543) (leaf 2039929)))) (.fork (.fork (leaf 2072701) (leaf 2089087)) (.fork (leaf 2105473) (.fork (leaf 137998441078801) (leaf 98416558759961)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99516070404121) (leaf 137998977949721)) (.fork (leaf 99517546799151) (.fork (leaf 138000454344751) (leaf 138000722780211)))) (.fork (.fork (leaf 100617461096501) (leaf 9663807499)) (.fork (leaf 9664815120) (.fork (leaf 11677319179) (leaf 12080021515))))) (.fork (.fork (.fork (leaf 12080734260) (leaf 12885426187)) (.fork (leaf 12886040640) (.fork (leaf 13422362635) (leaf 13422911560)))) (.fork (.fork (leaf 13825064971) (leaf 13825564750)) (.fork (leaf 14227767307) (.fork (leaf 16107044875) (leaf 16107266160)))))) (.fork (.fork (.fork (.fork (leaf 9866182672) (leaf 9663963152)) (.fork (leaf 10939924496) (.fork (leaf 95667175669776) (leaf 98965710602256)))) (.fork (.fork (leaf 105562780467216) (leaf 9664225296)) (.fork (leaf 13087408144) (.fork (leaf 109960827043856) (leaf 113259361976336))))) (.fork (.fork (.fork (leaf 116557896908816) (leaf 117657408552976)) (.fork (leaf 131951059927056) (.fork (leaf 11678146606) (leaf 12080799796)))) (.fork (.fork (leaf 12886106176) (leaf 13422977096)) (.fork (leaf 13825630286) (.fork (leaf 14228283476) (leaf 14362501206))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16107331696) (leaf 11677319203)) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868)))) (.fork (.fork (leaf 12885426211) (leaf 12886237248)) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168))))) (.fork (.fork (.fork (leaf 13825064995) (leaf 13825761358)) (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 16107044899)))) (.fork (.fork (leaf 16107462768) (leaf 98967723868206)) (.fork (leaf 105564793733166) (.fork (leaf 11677491246) (leaf 13087653934)))))) (.fork (.fork (.fork (.fork (leaf 109962840309806) (leaf 113261375242286)) (.fork (leaf 116559910174766) (.fork (leaf 117659421818926) (leaf 131953073193006)))) (.fork (.fork (leaf 105565196386356) (leaf 12080144436)) (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 113261777895476))))) (.fork (.fork (.fork (leaf 116560312827956) (leaf 117659824472116)) (.fork (leaf 131953475846196) (.fork (leaf 12885450816) (leaf 13087801408)))) (.fork (.fork (leaf 109964048269376) (leaf 113262583201856)) (.fork (leaf 116561118134336) (.fork (leaf 117660629778496) (leaf 131954281152576)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 14227767363)))) (.fork (.fork (leaf 14228676692) (leaf 14362001475)) (.fork (leaf 14362894422) (.fork (leaf 16107044931) (leaf 16107724912))))) (.fork (.fork (.fork (leaf 113263120072776) (leaf 116561655005256)) (.fork (leaf 117661166649416) (.fork (leaf 131954818023496) (leaf 116562057658446)))) (.fork (.fork (leaf 117661569302606) (leaf 131955220676686)) (.fork (leaf 131955623329876) (.fork (leaf 131955757547606) (leaf 2236427)))))) (.fork (.fork (.fork (.fork (leaf 2236555) (leaf 2433035)) (.fork (leaf 2433163) (.fork (leaf 2465803) (leaf 2482187)))) (.fork (.fork (leaf 2531339) (leaf 2629643)) (.fork (leaf 2629771) (.fork (leaf 2695179) (leaf 2695307))))) (.fork (.fork (.fork (leaf 2727947) (leaf 3088395)) (.fork (leaf 3121163) (.fork (leaf 3285003) (leaf 3285131)))) (.fork (.fork (leaf 3350539) (leaf 3530891)) (.fork (leaf 3678219) (.fork (leaf 3678347) (leaf 3743883))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3793035) (leaf 3940363)) (.fork (leaf 3940491) (.fork (leaf 4071435) (leaf 4071563)))) (.fork (.fork (leaf 19932512272) (leaf 20200947728)) (.fork (leaf 20737818640) (.fork (leaf 21543125008) (leaf 22079995920))))) (.fork (.fork (.fork (leaf 22348431376) (leaf 25301221392)) (.fork (leaf 25569656848) (.fork (leaf 27448705040) (leaf 28925100048)))) (.fork (.fork (leaf 29327753232) (leaf 30133059600)) (.fork (leaf 32280543248) (.fork (leaf 33354285072) (leaf 34293809168)))))) (.fork (.fork (.fork (.fork (leaf 2236563) (leaf 2433171)) (.fork (leaf 2531475) (.fork (leaf 2629779) (leaf 3088531)))) (.fork (.fork (leaf 3121299) (leaf 3285139)) (.fork (leaf 3350675) (.fork (leaf 3530899) (leaf 3580051))))) (.fork (.fork (.fork (leaf 3596435) (leaf 3678355)) (.fork (leaf 3858579) (.fork (leaf 3940499) (leaf 4071571)))) (.fork (.fork (leaf 2236451) (leaf 2236579)) (.fork (leaf 2433059) (.fork (leaf 2433187) (leaf 2465827))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2482211) (leaf 2531363)) (.fork (leaf 2629667) (.fork (leaf 2629795) (leaf 2695203)))) (.fork (.fork (leaf 2695331) (leaf 2727971)) (.fork (leaf 3088419) (.fork (leaf 3285155) (leaf 3350691))))) (.fork (.fork (.fork (leaf 3530915) (leaf 3580067)) (.fork (leaf 3596451) (.fork (leaf 3678243) (leaf 3678371)))) (.fork (.fork (leaf 3743907) (leaf 3940515)) (.fork (leaf 4071459) (.fork (leaf 4071587) (leaf 18322145326)))))) (.fork (.fork (.fork (.fork (leaf 19932758062) (leaf 21543370798)) (.fork (leaf 22080241710) (.fork (leaf 22348677166) (leaf 25301467182)))) (.fork (.fork (leaf 25569902638) (leaf 26912079918)) (.fork (leaf 27448950830) (.fork (leaf 29327999022) (leaf 30133305390))))) (.fork (.fork (.fork (leaf 32280789038) (leaf 33354530862)) (.fork (leaf 19932807220) (.fork (leaf 21543419956) (leaf 22080290868)))) (.fork (.fork (leaf 22348726324) (leaf 22482944052)) (.fork (leaf 25569951796) (.fork (leaf 26912129076) (leaf 28925394996))))))) (.fork (.fork (.fork (.fork (.fork (leaf 30133354548) (leaf 30670225460)) (.fork (leaf 32280838196) (.fork (leaf 33354580020) (leaf 18322292800)))) (.fork (.fork (leaf 19932905536) (leaf 20201340992)) (.fork (leaf 20738211904) (.fork (leaf 21543518272) (leaf 22080389184))))) (.fork (.fork (.fork (leaf 22348824640) (leaf 22483042368)) (.fork (leaf 22885695552) (.fork (leaf 23959437376) (leaf 25301614656)))) (.fork (.fork (leaf 26106921024) (leaf 26912227392)) (.fork (leaf 27449098304) (.fork (leaf 28925493312) (leaf 29328146496)))))) (.fork (.fork (.fork (.fork (leaf 29462364224) (leaf 30133452864)) (.fork (leaf 30670323776) (.fork (leaf 31072976960) (leaf 32280936512)))) (.fork (.fork (leaf 33354678336) (leaf 34294202432)) (.fork (leaf 2236483) (.fork (leaf 2236611) (leaf 2433091))))) (.fork (.fork (.fork (leaf 2433219) (leaf 2465859)) (.fork (leaf 2482243) (.fork (leaf 2531395) (leaf 2629699)))) (.fork (.fork (leaf 2629827) (leaf 2695235)) (.fork (leaf 2695363) (.fork (leaf 2728003) (leaf 2744387)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2793539) (leaf 2809923)) (.fork (leaf 3088451) (.fork (leaf 3285059) (leaf 3285187)))) (.fork (.fork (leaf 3350595) (leaf 3350723)) (.fork (leaf 3530947) (.fork (leaf 3678275) (leaf 3678403))))) (.fork (.fork (.fork (leaf 3743939) (leaf 3793091)) (.fork (leaf 3940419) (.fork (leaf 3940547) (leaf 4071491)))) (.fork (.fork (leaf 4071619) (leaf 18322358344)) (.fork (leaf 19932971080) (.fork (leaf 20201406536) (leaf 20738277448)))))) (.fork (.fork (.fork (.fork (leaf 21543583816) (leaf 22080454728)) (.fork (leaf 22348890184) (.fork (leaf 22483107912) (leaf 25301680200)))) (.fork (.fork (leaf 25570115656) (leaf 26912292936)) (.fork (leaf 27449163848) (.fork (leaf 28925558856) (leaf 30133518408))))) (.fork (.fork (.fork (leaf 32281002056) (leaf 33354743880)) (.fork (leaf 19933020238) (.fork (leaf 20335673422) (leaf 21543632974)))) (.fork (.fork (leaf 22080503886) (leaf 22348939342)) (.fork (leaf 25301729358) (.fork (leaf 25570164814) (leaf 26912342094))))))) (.fork (.fork (.fork (.fork (.fork (leaf 27449213006) (leaf 29328261198)) (.fork (leaf 29462478926) (.fork (leaf 30133567566) (leaf 32281051214)))) (.fork (.fork (leaf 33354793038) (leaf 19933069396)) (.fork (leaf 21543682132) (.fork (leaf 22080553044) (leaf 22348988500))))) (.fork (.fork (.fork (leaf 26912391252) (leaf 27449262164)) (.fork (leaf 29462528084) (.fork (leaf 30133616724) (leaf 32281100372)))) (.fork (.fork (leaf 33354842196) (leaf 19933085782)) (.fork (leaf 21543698518) (.fork (leaf 22349004886) (leaf 25570230358)))))) (.fork (.fork (.fork (.fork (leaf 26912407638) (leaf 30133633110)) (.fork (leaf 33354858582) (.fork (leaf 18322686064) (leaf 19933298800)))) (.fork (.fork (leaf 20201734256) (leaf 20738605168)) (.fork (leaf 21543911536) (.fork (leaf 22080782448) (leaf 22349217904))))) (.fork (.fork (.fork (leaf 25302007920) (leaf 25570443376)) (.fork (leaf 26912620656) (.fork (leaf 27449491568) (leaf 28925886576)))) (.fork (.fork (leaf 29328539760) (leaf 29462757488)) (.fork (leaf 30133846128) (.fork (leaf 32281329776) (leaf 33355071600))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [290167876593017188353740800,43893531317140859200334999466348546,329669314667782341886561420658827857923,249914984625692740376979467474434691080,19959713518988996835090832587165707,149555675439302476629079998582422769683,15659842670925289361162544214577174,26611551472501694385986224773140506,2535586541190792238241093783586,43974660955555465882030788471492643,4476666847251496850742612987940,180786690887054981592196098807461842981,2795589178279578608743152335584827031729545696354209435689,43567507215594198805125342282715179,252573765135816230549585931142220648492,42512821916204311943080085215842349,38944762048520955777485351886524464,180786690887057399296261342489443831858,252573765106100831984798803976665862198,65041907921175605201674990179909239969990794612794,32886730854116157514563312765433374896712696565822,2177945403340812686520137377560824216293442,22068687851214777970012097658523718,204715716399240931661029344854877540424,43567269502090665129625028923592778,17525824332698954829484502415052878,196739373710084838569004015051107209295,4753999269073820604872522731600,3169205089899514502266808701009,139864739922,271180767299607057586199107654264819796,140940972118,145237708887,110339657817,297766625527204496884829708158133866587,252573765135816230549585931148931764316,319035490701483669729178003869753413725,271179793743935201530920368754601496670,24989711405599679413259709092335712,129130860642,42269670743487100654289191162679396,2951377208353343733151826251877,149531234406,129667010663,139865002088,149533528169,212692057483959033993285391561339703402,212692057414605377573633345066795798635,133428187245,129667797103,146311647344,142013272177,42918648374063510722972253082226803,159516447083345077272912675471578501236,3288099320137791868688260272245,3288099321908733349556975439990,3723878398533872701730916634745,3268289863133344097525284802682,28337441763843861024892,736386742517325494121224076043216367909198742914601115,2341300881777161219535163002824500014649500,1812531622711568168562252288219,2206991148294064896001969964121238533673771585601999573213,162180745131974368052331511499049046271,149555675439298849851621154694898651458,212692057483959033993285395959386706302,20528096407647412101169656234512768,51227231776594508606851364749975636992763261140056128842142084,220668398984603230484223859161219600774,170160738040838446568459869802175402375,160191122384636960750403366699757212044,25962752021863400093065534578921869,25962752094399687139706233443357070,19229546761166655046053559698624912,225985960004859882678661500509356691857,1393950782232452340210724097214164631982489,1644360053834124851057981014944967000494491,1290475696832765104652269197362967413690784,180786690887016294932716542378822078881,92450327201428104341735479749694762736957851996589,35537218124944732637011940046737839,196739374185455023761037313553412002225,24016036828635119678110564402598323,6253255345981935462115528870485532535650214844829493662133,51226667692513078738093933077536966926807620306021024337793472,6253255333558903935860471698276513028942537397415995281904,15543241074600196306924860304386002607393595238074144283401375123993149160162949599738,329669314667782341296265542130132849147,2177964678688214697677821434983189379027452,30831758551861236223853474155991549,169494825770567853381525518260601852415]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 46857394181500821551608305659603021066704359819404248768097118334505155045972673565971077794738730891196027998376111071090593450663205605353116882928663933319864122679756658097620628124448167564899572397330507355907942432177510230681754468489168679546621328283409216473738633198033437543920876697707671210535371676295023437343521843162575057980656296329956115188351667140589219391452713317862725332827034077208317195909472874600245379516837438816957665123152400862795654605900470827575019284574167907813372504512997038585152579959607256637551058400314529111912899650402522412801268554386206983316886194978633344941025631509567907122534307408334971864284412152199856431982516619318977797884422602763412336074412143501115168494242169219452164853935705144617038741185131971833277638141884024618015580609625420467865430779958382066337880667733224169908705722209542271599747201292087530842155508855650383548261761191768339115729026323726044498911521138729788355327486946397726869489259500729491004101086056029354817770267976196812301754878094634627052586916638277620984874491773165214151740099000497040927762594043283060523330449622581650924621489948517988295338325956943700826638610244735383664313263311604088707533246140547862576791718644832951497278733363638000317116336866450715225850595387182648634024413689297379267984572813919979463047436370101457554379835200827550162677939739796881270221929780626155657054666741483624185557798096844067036060296057613190694756059470766899687689175672252949007160430482107828558756288819443047186381905695189252537066353903475907057582436211387404142936519814725971842208393486744875221643513389201590909980341468482563043129606785931977973183661339809983668786262198400305559852734220887945716957872948510746382582214337586763377485318515136534904117395363937353341212137847977193727398267519099508131289069177717051208388803752784124701567795394236903731971876376663745937302563592015973702254387637304234496989218445527310019026892450953430599015823095802691434369245086657622035962387966519446251156126671679018215359568357639224846970867836705011598926256844788665823623725629489579485578189391234185988296572906451300808432636640883138269364320168653590572188845038136771458366930739648069808031280611049194289915840096610909060291760573707981036908235101194305304363672749652776933274955439219216232332526369950387761952108586213982227175452770594343926124433694419731889354337268332902268681981734501458269050507729590896645870797415103857383399465672361091526152607703729441778213089294129244032825004025712041302873728812008950680688944781174454097874825054041040733129156073306788960362798290477768801374010038205126093199911990517017320846594511181333235571590403871589535081328605808617497936246926932559081925190618050239146737560349451527528080757570900397706986576810280896183292362247493797345381582061365009896006878585774206323248755747793762685423716924866839197817468162044128982183282079418132978205607426873570462574274249919826458702002336214453217575368681399656257537929871315421208152506960769435536775394458149594875649390154916444318239248129067169161668236807790670660167288877341629797113695489819425029605998696965846568379542981459858910676562587393989838)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [212692057483930019773614647058216292921,209004190203027195483829063202642501465242642108880671530757198396,265862476172014914599720371987679810111,26936109646286007343011323707789895,43162096766047774152942870219264584,419648861761617007806698862044281122441525934053642336116050498126,24989711368122979023220606944547507,291381968131423621033005982,180786690887054981592196098807461843871,43242750948432238402841872903017378,180786690857339584946068513693184037795,51226667692513078738093933077536966926807620882508168142558116,51226667692513078738093933077536966926807620882516964235580330,28162468498567716392022475060615326018943125068951600186423309172942345152,28162468498567716392022475060615326018943449627130225367963306209095488486,28162468498567716392022475060615326018943125068951600186135078796790633460,232516966640323827648779806803600680334412322221591212426172936834585174250486,126832482784233864487962351938921412990224832127436994240767828127673013715397780945638399]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1081428210416402385601200681049227190819471731196021936500056473152104488833176180212554729109532082171586341233586401678746086778417170839658017951571667283795547413443997504855481622313983367252190484134616564119607664571499419578065456401262200570336183680732926208057776233008129283272646712486222433128975700842851847567766966682293003076409034590010266631726790482549282558884464775309892635547960528645570715891556144176659608613676110266908743835360892300108912610579727079715033966391501833547290561123476378193168714964108196003778026025034225862511649017848328796331635430080154065225582792237932496025113599428431605036781650582407564758552548413045066805549397816423066291061907547377487613024995619243478913838615717772776556032383756443915351777222116349830731130442321912893501559279942879735079506706529961450588348694915629067927821193869310864560949635402326757572544976158995789723243802321760699104694653913889607679213553359721899354399734459831590975172899401485072166811337789452097603584107295771012817452313118763909158499743343601814592559682439804624706068541666336802209143378414073274692792438668351303098714326432835686018649906401338269120638144918968096429095559575145597598841240169084203960411267627374893411774986773000436456558703964936807712189924179071395768662298735639340127243467708903786103882637034739717131403432675846262601629089284342160064566909632252524426310731905622935434039661318245723251188963638749893584121859169461345874990164369203451752247452388910951852575389519296638081962298811471602785875563948622428960521960755682078505094493470388704936919589764977599079887158100578289996436608247832944387773411725831474590261577570682677312646375146848095340858051009596874640077089220362252618355632621216790991761310255567968412653988586328605075284538175120120227667964598753769700882753888219990428502497251811053324347122775228111587531977061804869887700174368298580048431713779773094385779200782622616510390377086755502417787948232223374620133973205850285439912355550352561898907117022722139678059396823859681692711262880908674842551822048073909632127996739511271022822750215795793677242399281961974283318447422169864135205686262800719950079405443580943006341274321915987164138165516157407934412688516094554109948775188488281920198969089490455992300210852947412176482533132829334492208595836943364737638313612426382641877569938543251024855844458387800999889299717736912011540402173310849136569381474993797737696527633756585840899084421297780100624243082330696030045217953392141952721061967864313050440483158280673771461447185900221799708174477769613217381238340053146782561745579225243743406684262827018409746824629815399449430274379711445901617099739909271072742537156958354698803113383189820434678087150008762131741685357779496708924257901394372469632324360721324472104835915586576171056514772)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [33207904783999414309965,271180037251692689122488069898568995918,271179793743935201531046476141237638223,30830530399284353119650688324736080,38944762048520955705410162441327702,2911758290802637286683556648026,25962752089563983969351706162402398,271180767438245461506337321580575331424,289791500535351403257753963260164871266,1039008714361270012598255159102315678755129063545281627921270514933502206496751216931168883814,148459852903,25962682735907564155164629111149673,36348465030176330186136438178845803,126831086290850802873502489525917801235947638849692526377479260893645398789502660771091565,34888101785837554388561591848637550,140939269231,34887794776707811614253449079100531,25962752089563983807211123655054453,22068687848796335998934887491474552,41657524977320113908159717963498964063937754141820,2795589178279578608735842149644263346977369473755260228733,3961659608259324773984574608512,42594189297145527381072347183256706,35374632025900666463176820036080772,4575714140242945341170752361617,329669314529129430118844100839923422356,503904675480166926849653334157330399298716875372947615128011872603060848333973,329669314529127012267078770800868201622,44542568424457712653901311507502232,23447356888771741744569669006988445,41945152189828673927506035142104226,2733473160643470340087429076137,40242826342711010456606833787802795,218009618434841479800169116966624728237,496667669902834664635680147594287405057887501331345079875545773602566277731503,30830530399284353119650679734310065,38944762048520955687408959950427315,26611551472501694331934218119287989,3704068939758483449699226031287,35537218114064400044272287634625720,148460836025,382684832059851534765602459226360245764824860176105149649204714344776790742204,1644360053834124834132871930343378427253949,22392612138036380899976930207601858,24015571422417713554258430401975493,329669314667782341886543331485206189255,26936099741556029352577140663915723,1481004570367263352856031381048371540399308,38944454997077333451023074685097169,380176407275923842260080016913644009504578146004178130,180786690877146625427060612515202602195,180786690887057403723516010550748517594,289791419692923541869961864077247124700,30506011845625926320801136804271325,42837340469862738669863241236419814,5268800961895575607762986800361,5189572799381311270169442850026,43486615319706200879726026239841515,495763044205707624571156207028383791499358067760780947566709122599328473715952,499381546994373755678142800309905288619772754781582215192942172099575759017201,45434994447018386152554990564087028,138791064821,138792375542,138791195895,138791589112,138791982329,138792113402,138792244475,138793161980,41944676733798531495709248820712701,41944914447302065171209562179835134,139867362559,139863954689,139865527554,139865789699,42269195287456958222492404841288964,42269433000960491897992718200411397,145238496518,145240331527,145236661513,145237972234,145238758667,145238889740,489430664325502402421706961031244410817058127289742544623079674602071707129101,489430664325541895133929668785721171538632365474378729220801285973895724438798,146312959249,493049167114168533528693554312765907937472814310543812249312724102318992430354,44218049870799285927118155486926099,140937696533,140937762070,140938351895,140939400472,140939924761,42593713841115384949275560861865242,142012093724,42918232394773811676058716882441502,5239090400952726481165407819039,143087146272,143086884129,143085049122,143084786980,143085573413,143086753062,143087015207,143087277352,43242988661935772078342186262140201,144158790954,144159315243,144159577388,144160363822,147384472879,147385390384,147386438961,147386045746,147385914675,147387487540,147387094325,148459722038,148457952567,148461098296,148459984185,500286172691500795742666740875808902178302188352146347501778823102813563032890,44867086978116139380684467528078651,149531956540,149531694397,149534315838,150607009087,150605698368,150605436225,150606419266,507523178268833057956639927438851896419131562393748882754244922103308133635396,507523178268872550668862635193328657140705800578385067351966533475132150945093,42269848960903835281478738002482502,42594367514562262008261894023058759,42918886068220688735045050043635016,43243404621879115461828206064211273,41863963074673623860926996015355210,43162037289307330768059620097660235,42513000181990477314493308056507724,8762595218031459531729805416699213,8762595218031459531729811590747470,8762664557181212124314915003831631,42269611266746657269405941041075536,43567685481380364176538565123380561,95713178291731974308605838146675283282,132931562292566370073920231939003258195,127614650230198544068040666104337929556,43163225779453746131677400647472469,43487744333112172858460556668048726,151547569558994949788781544544769545559,44217594224227918884573400583509336,45515668438861625791706024665814361,130279922101853633253984182421229278554,43893095480028267547037878207059291,44217831937731452542039522345358684,26936753373896771997326899487872349,3453613975693117857172755741658646109839743446042333454151174950408211213856314718,36672854840490146402280107889759583,2931508511770125558515583161696,2931520601028285667213412930913,37159692081219339868212979138925922,26936753373896771997313700248065379,32291636424574613711617968346076516,3169281252668908119266956416357,3169281252668872081673844430182,2614616409171798506208734877031,2852329912262680086762054227304,2852329916837526664636671989097,2733434475017242671953838478698,4437086614293784211702045218155,4437086614293820249297304687980,3723878398533908730527935632749,3723878398533872701730916668782,3723878398533908756916214699375,4952064843050818288247934424432,3723869935610413541557664486769,3763492480381300689683561190770,3624840776211147409582807520627,4753961791930654664802058638709,4753999269073784576075503768950,4516285764802221305012859180407,4516285765982939033117443495288,4516285765982939033116906624377,3941850147122770305940413683066,3307908780684068547398021354875,3307889435804919377075756275068,3307908778618033211142551573885,3406927058127680724413459469694,3723878398533908756920509666687,2931567749578026538715247285632,2931509719957967308410813945217,3248480404358026903089242707330,3248480404358026903088705836419,2753243933792595895187973281156,3347527697054273456135469602181,3327718239459457803827758503302,5051104882929962842485103203719,4516285765982812925730270483848,4575714142308998702820923479433,4516266421989107470946063881610,215350837716757361801984392577199216011,3288099321908733349558586054028,3288099321908679299764377228685,4753999269073820613670764811662,4753999269073820613670763238799,4575714142308998702820921644432,4575714142308998702819847902609,4753999269073820613668615755154,4952064843050818288247933375891,280485769175762097949789580204547708308,4714380351523042100809141458325,4833217761362263787724288038294,4437086614293820240499064182167,4437086614293820249297305212312,4437086614293820249295157204377,3169281252668908119269104424346,3307908780684086572791647114651,3307908780684086572792722691484,3149471793893482829642153792925,2931567749577900431328611145118,2931567749578026538715785074079,2931567749578026538715784156576,2931567748397308810611199841697,3248480404358026903089244673442,3248461060364195340917863093667,3248480403177309174984658392484,3248480404357900795702069695909,4496476307207549781085215987110,4476666848432160529054062220711,3169272794910591342927906903464,4437085405367964597072870512041,25962722379003041012127721604519338,2931530272877618485211369182635,24015403004544226530929624579446188,26936277996459205673996728802874797,26936278003712760627722096963098030,38944762048520955777487549300512175,126831086201922478007838507034666045070337156111083330099237873775777262495489021239039408,5575692690974617825417313494770812951499969969,59459674890208201036099136939375703364598566099826459122177458,4549711394572603867728902718383357571207632308,26611551472501989533895802172478901,26611551472501989515868194491078070,35374939035030261663501614721930680,3114405128405215571334709015980356638424259097627136955834,3211666669366701461346791100682493295813825980,354244615838900883189965544579389298110,5620457541502900817219817707998975871757129152,2896563935180329289225474785376220488996289,2452289220652928045791645445810241340337485679537575531972,30506011845625926320801142173078981,1039013190027549266857549076257696070008086164711537888584172209396014919117956102228203050441,353584789282056866021444330250694628811,24015403025096113002293316307949005,252563705030931376126233574522846287312,249905249019560549562810733912290760145,495763044556198449173168762019629082632925546562367182121722953004078230443475,2814898823222011153470953464510555282019796,372203474579307724337596985681841821142,3288214172222996153545508918743,3479275619725248328983523385117586881175983577,329669314667782341886561352488838501850,38944762012251852933385782236812763,212690516020761455292052988652118087132,26611719851690145441419647567271389,30506011840787713996916018015606238,26611719851689850257485671195481567,2874788520043643710325391624171279861749216,25962752094399687247816819930994145,25962752094399687247816819124770274,25962752094407951443202838046873059,2700651025758472939899007879572004011415012,3961659608259324773984574412261,4068701551844115950611385869160441969625223250756590142494685732161710666716321254,38944762048520955687397962955101671,36348613619248818930129712503494124,4157629876378374788696688385647114282856534598979802095676989156679787950279792111,110356576607101797108096341828201692331500465591792,2880193821469335973430541766318724724397553,1677031144686099795064038543006562897466867,3288214172222996160144994604532,220661827315512460072524664324437186037,904041075565377921909525143115272847847696676619228662,25962752094399687139712835882325495,41378651200962255605644567039120888,30830530399283615249887734573471225,36348613619248819020208302120736252,26611551471292768566375994720818685,26611383109028836191610010159289855]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 91350369314858995835578571953506159112554091224889937903280780333128410119936770086085366994835611767267780001437583650739322328218756620956862954685686177329047745594306472037061012594627369313905669155637736833305426092401480047709936334188862530109669001559656926517194308402244533328441980050233022128590619371555755493009051758637991349489813865555660273071101638619332594307736124084941130456974369654666661223698659266025501030414805934219425480803866943299385269960085176484113997667863739455389634533073792909578298539791106003105505972000099212164671889771717412992307191375773906337763332729093307970855302436095197208696723493956502674447651884163415861570421673451289158791951948318971565053478377127118773905718253023795129576897489499168664521277763439529027065938400168443815531242099864041705374660490687537675700318279512469412190735435302413532452406309695881036203326646219267114189861166444895929323502597146157508868474669630075925395472027850353063928493930486914746320204061191910376743197899141284905212190174107608214936378030984249944862571517634392209175782847929762146243272682427643391298745040300341740308369128502287496951040517424940614944693515629093693452550817798515107378364369922207080083437496326144080680855985376476334050385616229154810261587164510901692345811927116614498086978919430575494157054886223975505718393540838929570776980646576460267157125069241967839497788292389980042710255686503673760678725740479706035879707470778409985799865480991696374296332739124333739222297059266335248390165371760146875303040915187615882168896418270194215017299361978032773610226333341294594844058713099207327723179725292044073280208221860717926417486818375205426705918605290413256707024314453725162703068691909765288388077945112807720294017495119899218423866593662636902367181342573730180082595588584535364055735616537624349739390183263152766402401768712102311106701065728385228428630694454386778424195409832858995419824114961878738878555398055089730210491745760020156843725868789677762199879385982847072720331152704709816942222280997782890390129717807561744761740342764119215783951844420448805584633159751729249518154922813941032517077930616729983396533319366776259609089549701664775238772689114922885439827369464539752557986961686870665315122151219015349295554779314008333346621013983121061264862946578737940290866874991952333279587454823034674125223355694329558905877330262046100845701802442362600696941869639322989514657732770056821337691397332445329016382901987497231740861069307849446293144995846250441696407910238688975738589329554505356699034829285955446221366752159554534834990364152793949076422817271329487960177075649089706298157040694517088413598870857967251956998926052292147889765748878459362349395448952489917886692218373104021263785010595120307207569552569194945254705017165597455287710468201543380543891900573658641895263234858819437535067474392436704924598867940400517493961143457213442603010952667600711614412397368180556287445491920823963010725470432745095634090894744030069133202713853694898483340319404837163859666436944330002589844317219652412610050321270600988164097749799495434656644074868381920613438719150515218258180269248483079697318609104974703849307541953599615080688975459257866610601612701801830970749693835722834937774390041197412135696488454147050520559975884555200357457077885992732768234228405833964865592171717421045122015954877470540297056228314090425834310431298610585965389530143779200928472537578838666348915375869121396904358750817267573607539703242591026669890960329417758074112236772274937864787764396846308140082306230337026682813900524173129497127808907303075029430593475700361166084924391494589795617212116864051351893719601046334912149170872103590359138431949083325943974208056164832049775696948988176609413355454808916368886642889805954183152917745819324712409893979744994236102953859910603906286946844647683593847542806608653654147389566960552163049486469157329937391579690385273155329255865274724431708221881287947953601272336744554528080929284800557790953895395322284270402342584750150177357408038364789036326067059922828664800380312753969019355007116673589366522815539344792292362392369395426337040123970557)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [348927703855761219698350316338267919874,26286993318060046824709804441835013,34888101785837554388288912159643142,34888101768912445249923409650324999,265862475865002155865607695309296113160,4516285765982921018718397142546,3288099320875715681430851163667,43486476661956663344217073532376596,27748455804794756830026510030837274,751327671079381300143742187551609514912241527158019611,4753999269073712500858944394781,36348613619248819020188510105638431,38944762048520955777469957113124395,24015571422418008684149211246237228,33330803112707660435057764934285934351732607491864675802639827783508904437262740395565,37484250253796350409202527539336750,25962752021863252519134941309998643,2931567749430542671314674816564,2931530272730134617810258925111,2931567750906282192812317611577,265862475864986437616253205729169937979,13471261792859106092296916727057369904702592572,3248480404210543035688134415933,180786690857339584945564070951157765696,22068687851214777970012093631698497,348928272010818129802198241841128773187,30343732754499725478461787961136708,329669314667782341886561350289278375493,23366871025125746707152700604683849,1595459959802725429652189596414422045134519129371416139,3248480404358008888690196354637,265862476172014912385984982352971142736,26611551472501694385977413647636053,1030085803425866628615685379672,138253991962742876746046859520825103965,496667669902834664635680147594287405096001785288129949688222945727989903824479,18324393548121210606157675760028356731155496736656777920270502327708724030779093272493660301694560,18458499774587215163161072613479099733010159106885381167394881998051520369267712781208538084546145,8511490120864970974328687994260411584307841008294715019514232813967162152104699576710728678413924,41378651200962255605637963526411877,109803247206,354245183993966258135752028319805183593,289791500535351403848500148974770361963,4282233123276535247531950838859133605558687340,2814898825899734948486219871193763530479213,218001829662727834747198721987784578670,289791500574969112473386983034631886450,289791500535351403996074101564446774900,36348603640774365979214356245157500,180786690877151461277913056608269047422,285803329829580036330057194135986017922,121319087369427989526499044688662689905019254314628,507523178268844578698326218951063755231505918785352309011252046436623289980550,200727545634048443732645679314963469960,36348613544293647100473241506715274,24015403000916416018380011912566413,180786690857339584946068513695331817104,2901971893925831704530549098773975979366036,24016086405474498940258565040117398,24015403015424706445376282910922391,30830530399283615249872344632399515,24015571422416532836517127920326302,11240925983341441521007394059237973753093756576,353584464743682867896637870471059150497,4437085412451604391172205090473,329669314667782341886993695853505943211,24015095995414188626730668753360556,252563705030939839788697532302248220334,25962752089563983933305310782461619,30505942512518736502702754286442167,329669314667782341887047811617607128760,360973815327854748123682899537231263042336738051297543891806417343293078935225,3288119872614595078127415236286,22554663466326436531393935880427199,26936099727048771907200412662765249,24015403004542750683297541253535427,24502874167286566609022247913330375,249905248999747460172139049569671026377,27098200556015585089220392424806091,348267877318712142683245419468543039187,351586159847331051444157930458828609236,1039013190027549266857549076257696070008086164711537888584172209396014919117956102228203050709,354245183993957793293813470082250151639,36997502145959058920225662143010521,24015403004542750683273349849847523,26611551472500956462171267321206500,709263690873132317247529811606655703830948386059535220911910459112,5810288155632699942891764216741616545431203810458948720195387042076397,2931567749135250637747737106159,3723874771756449886640411514609,329669314529127012267511177946068424435,22068687851210498055109441380161268,12163225639457431114179005162554064753025782209764799190774,38944762012252443247195142530569980,36348465030176330186136438178617085,2931588303825807262225699215103,40242836246231619959596413208762113,19983809010063978008470333803460376989959362313,481302395789063391247842778750925999636317164992543358926863378614856848611085,34888101768912445249659520416192272,36348613544294975410161736666748692,36348613619248819020206103096760085,4437086614293820249295156975383,29695695911199014045085832713803545,289791500822568000662839593871653607194,15482310327383114991191224003255132454875141126841226818754623263644685363218874668827,2901971893439053865579837921443282954589981,271179793743935201530920368754333062942,1039002746057437190753481898465716494578790707629132924451936453946140483688848309046484440864,38944762031595994230822947792099105,24014927624687332720740317417150243,24015571418791378817263514471896868,24989701541982181408923888724875046,38944762012252295673268945161787175,15482310327383667279193483659839523681675910372131575855507981227694025738791731631913,291121621264178891503251301274023040810,147921341859509855069545695861062099988864991127595584008861235030948766624801509855596509545220052780,3169277634155644630609611986735,2341300881777161219535163002560616954566448,329668097535028352350492895297073059633,271180036964461581656105927390750480179,38944762048520955543267370710374196,38944762012252738377101307678594869,196734181581587359190634474882099353398,329669314529127012267511116365095769912,2896650335486922270927977336381814061733689,2700651025758472944737219338763801766401852,271180767418438420582623331999615293245,38944762012252443103079945596606270,5051103672675887553964964517697,329669233399483760924209034749625669443,1595459957349382108992000183049648198050710214917855044,175401071305826091226102452473619578125120711563079,4753998062509238274873430644552,38944752108732128964166139625084748,4061290858133156855549996388666307130148515047803752274796417660444826725023782733,4061290858133156855549996388666306399353084001590262460855183164866775297182439246,3248500955949368384789242484560,271180036964489387983389212711083317073,10691910169163352806344408622477431478374183553507003209555,34888101777375073651259213396514644,2341300877396022094652780702639967132096341,265862475835275876673440246468148991831,271180036974392908297564157524103141208,271180036954558061341822885191557486427,33103021987555305858152680596969309,26611551471292030678585444024489822,30505982130226771129770626296584031,3723874771756197643273661880164,354244615838900884223001227105633671013,38944752128075679929761952311547750,4753998060147964961446329063272,5620277838513471104152997434859958932336875374,41378651200962255371417799433361263,35537218121317955232211248051066738,3383679019506195164679838232448158383390542095068301686511282872751989,4753999269073820598275452966775,319035490701515104604555226214753638264,297767842768886324823232579614715320191,30505942510100884917547477791119233,180786690887054981149402183444394678146,36348465030176330186129841108850563,42269383506330724898931301593290628,43834058120782575769477,2814868249030729350763914848906633212434310,200727545010051708318298544116743772041,23366286704125035495188702297233291,61070655648131842439688022843388175134864084095228126786673532565785450382,7454914019547343993933028435502079163156458703722867305962147998373787,359057019408000589192337310,4098344326688774518723925941254626526956900075373234183519930429160726011896436639,817866991656331916029757777662751996784818063525730909669486270368,421583737267226300924408659870440198955046807378214532977438348427498639103905,484814970777868088527394722,1426203646406363384273394833315,32291636405231357677767748917237668,23853123972658047252902510973786021,203386325559850936588295129537867519910,36835133924361464179372770690439079,36672854840491327065958419338991528,3169277634155644652601455581102,24016086405474351366305971874011055,3723874771756197649870732564400,5268813058533514346204580943793,5308427139790646515001352918962,5199430377267353556949168986035,5239044458524485725745940961204,5397655544949697129464526444469,5556111869978225804651614345142,5397684562711358952885683886008,5159816296010221388152397010873,24015403015424558907461287150884795,24015403025097441167866622859057084,24015571384942783979584009139951549,40242826342711010330503845198174142,197398795728060430382278419822793562047,26611719832346299201820073306658752,15578039514540277747539672810264513,15903310803448929840574241018222530,180786690887050145741343654714395563971,22124778550444591377269651226605962137548789700,41657524977319446616675792362226858838780171884486,1039008714361270011693408444304526945351502172308436101495477058573696271338490668967978637255,14274088619335996136739946431877354068587583432,110356576607101797108096330946540970069349691234250,32887310717063413337113088666322112093838343509964,2285681196533510132658626290855344513455258741542801986840692527153168387588671261901035411405,447606166683197760683615782468577704922341420401486074406953392079,48552154674371923908560,43829788191502278694865,55635704398676391729106,330041766593454182076880851,27422946905149825990960749471700948,37159692092101738298115086899845077,26773830569670458164952863059580886,8762595218031459423623622881810391,8762981469831269181649889574098904,43162017529416284924488251405866969,42918628614172464879400884390434778,4728297049178066305686955455784187424462182363,3683345478862422012055076707363593790402872564122640831384442161947930314739816412,993845969037969559076463646693601009167681156938831837,1676260545301552901382665167231589933876855180138911710,13046170502201543743410023302569245081415803335084165142495,41965017434389698994899431035885241410077246356043609283158967218520299488,2852999147688681965806855161370389514688481,43242939167307185580800907216590819,37484250253795317373506799905511397,147928250458873459977237196040558461090514411767203493205872522854838844299608731175841296030750775270,108524213413721982187621044777635611778373124200430,359572968685800409627670015769797957617,4009416002154515680640230632552381214978019729317723149386697320357939352811378674,24989711405600417246976269611571189,117856573430,36348613582981044467807019990554615,24096740695467087333124574486206457,388070205934956382462777340,26611551472500956498200064340236285,200727544980378624223521497811270539263]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 273815331836741074177696372685457981739994628886167585568681281919683643611833894655925001180449720765228965687610704916888122150192169516379814317794791542043985810171477716852905544623645420912640594478971620493991018877160912578444117998188154287383498659181905766537255209760642327533251645227532241019602926901312115099120878493675004625643763941896756901035738937506224460625607934601692528430074469908348802002661737573066134938674308838324173158263670283891098917764787984574423902645408495367926257673219784196988638439161894741720063364068363282204633725997908508431029858137764140206830425047904637449492642302969022488901405976541966348583945254666766026151424835371510218569489277160396799580651384789222849287473479737210007867323382449764897155840269023252137442259723994712759784637884924198358703380098841897316277942272797096937714087059227267908918704490396093820247266892977617888315703489307665146638652160254499125102069910097862398403213039042341647856792009716510013926714282949265460944397873273978374714581033377199171811361855133320482733337207862964881760936930001384036183682006530370040880352551156213124626030729275119230496859959537455565155994044141892558285274490279727669630607444895565350918125768959462355897375074871130522375882734370653534543708222657588230283775241731849785829193240624062854837707400385095913458194391928294390997531713258283775205999007540542234686952016326074870692711771711335885866594276832705410510677113912402204274222638861097680562008243361389436643496188913838660761611813831410922077107062956270019461532036512690592061282000257151421758250999133013195435891252028376563915270705930576009441842171878167063173243255083647746000520312995210772971315320024891012276780084944424610996863232051262597084529953966895134132805004638558083978771366057018063002175321229003429850640038991579065861109751851701165118575755517389855314745142347394897678006275004950251955139130474745967672695517233861147919485617926859071274279339976796071812166181321761678865845773626952226734355830848454388148243873331807390791723036172517638937283965008391793371504261453640081784936825989011295788981775829580467419246153506033181162999442718832343110475542370714504944847573108211970353508340066717480688780972708866009375071001112601915243191154332383074648601866701616191048287542631890361769187360687323697933970468253190160010073796987081124073465044486138265237469738491619739153199597474359481590825179555765019815086380634571787010946519556484826607370096283861299366526320936997340147286096437316767433298446579227819442786563797587667271924996394924931569056373365167545187600835664172938839866184741493606153579478184814081042592572230864944145094207867530632301255321932298859773442082917727802600978440775505726971333433866676435035065120200432968868522542261306997451803217571965417532500977431850742391169777458045469869221182599044318447049884119769892608821645473586331826153603897969461547123315323342081495150125440259603066511372637924023350778805227127165306826408187965167161761208098417350644048650267625092263186424280063300939387523861647896055744006427027070657843055520119532052348482622522059641537256818358797162830774724778962307251247229285921555436256615733255929097691819484483430292862056635634500118511086844737188604156691118545133192737137614959849242723439298673938533303419856202524668634746370307542274448526806425569798742158452580026171941849856832126171726990718280864030114622501224185884184145496748075194759506290995917828760205474023364571387324174233218571044090970423816334838894060866005272239791069698968081329517957695961393652426256412054379982263041865119330422993959324492735071492263871414729752884903296486785685747366173635705914466143052802106881842428870154354378503791213469265969321728736894446853815552578694026295120777875304898026568680542832830077956087126705643229333105799268872944365828784100410703469834151175062352693590100589616529694524903159199898596596093781984045497484011369996535713773137382495846)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [30506011840789337598651277476894722,271180036964489387983281088936362645507,329669314529127011234061102679575762950,4009416002154515680640230632552381214978030625664543114788223876043099156956616711,25962752021863399894898354881599497,271180036964461581656322210144965105677,180786690887057399443330880924664698894,38944762048520955777485337659217940,3723878398533872701730648234008,289786876145961771415217476801295685659,42270324387910902632477165697505309,4009416002154515680638623424767954213725588727150022230337627004642648728332965918,37159692092101738279995128829876255,4714380351523042100796253968416,36672854840491326939714692990801953,36672854840489556052283616873846818,2177945402042579981707936028535229224818725,303081509101033622453000683732127029286,338973829469026675722925510864167442471,166631347792662100779071171368931768274433159370794,102286268459,25962752089563983915312908680468527,289791500822561956329033541093208758320,4516266421989107470929955559473,329669233399488596627505512079257245746,3288119873500074831258585700404,350923493198474048044319940170211465270,9809162813379557668365207738423880430771185112591521814583,30830500683885788332508126117271610,24015403004543193477223899436587069,36348603698803543262541502466758718,2204275849756679461152444136186269724583595069635129331814881927216649128505249144753781217347,2700650360008570969491268022784478535915590,116933333969616434252208668891460359412122296522828,7847263242607742227210763747446380634049648053007063193699,107068917050387563242925899095298320969759679980099353473816677,343610791872621556206735088097146542184,329668097535028352202810854116779628650,38944762048520955777467745472911474,38944752108731538506212998047078515,2700651024622628262516547352407702521682036,1595404420867097256681728889255074673556724579534215289,297766625527204497327623638917856630908,89399793789,89397958784,285803329829580036327895253007712360579,32454083870705731396463146419361926,329669314667782341738987399898625218695,147926181221425945361308241019246323039530242621935764972635414040572125861784304188131324898623101068,265863855375867962913309200400767260814,1617090934604280949211939098245918508554388,38944762012251852897356972601284757,2836665593832969147565469073300193905350806,26611551472500808888218682208196760,489430664676032719735942223776966462672199844275964963775815116378645481167006,18056804426208970589512275409364290377385875249025542318864749206738368970384118644152510709012640,4516266421989107466531909114020,2373971310124390039708249346681830655826086,2373971310124390039708249346692825772103848,149024512430268896561314660318282477552452418608955612058850510237296977005533308496393295926268303536,19960139378827648578792758921861299,2357312293725581489278889859257,40288013329350044784826,44715231907040337172672,496667669902846185377366439106499263870261857722948506132552897935881434077378,38944762048520955687397951949019334,290171713678017475651082440,49585583561610315463287424109127444934406419679291128078546230824247007433,45600675622578395650253,36997254528935653899748888864331982,19473094141192966212037402241308881,341258444614200906684619427034428554374291904668997842,271180037251692689122488069902327093459,4753999269073784573876480514260,180786690887019920234345788377034660054,147921341806538464461166187923081992897145455696209049058226234036802862794038392080003585905337342170,108163253709872121097180694791625973284947055876316,126831086201922478007825008959978796629268303113273036422481489422641101491433604870609125,225985960004859883121437423467369732328,106874228760026838352913340404270346708700785802243222102415593,204715715834702797636837746145348458732,47371563053654512605434,3773350051625434138254670108924,41378651200962255371417797554313469,23366871025121762678820335533168895,213350911039757357404988684168257968388,2941454345225658593522458630406,10005052861550576072360632763586792032583479489544934529288,117293223019939310667490138593108784160215018871049,41378651200961074779814674208364816,203391599669690787708135267567518456089,38944752128075679929750955316222240,30505942510100884899528680966232355,904041075565377921905630841241999991822377204750489893,33103031854804450847416890883316006,298432375498543073614266046162669148455,2248360270018290800717692246314,348932491296809660466281005539713423660,4437085405367838472087873820973,33103031852386599208192030580414767,25962722379003040868005932969007410,159517501897453097896885473851262933299,2700651025758472939902402098495965078395189,388071239078751689385285943,2052652361666616801837239256099342342265149,205712778838913311648423129355998101982504283548446366685403912510,895967622998151075314461467603240000086715278036481536551453094211591837731616406140940922821963936176450,26123742508572972947780,738882772904914026006319256892688012920637631640939658452185422152,36348613619248819002176310619412810,15482310327383114991191224003255132454875141170403351310615778708384702246256467286347,38944752108731390950274806880147788,330042799611146500409760077,170161873429871682155510727352944040270,290170532924128617082427727,3179084428597937832759425866064,14117795170470465304391943615158609,12177252340817508617384373940791677836912236883,15577920661409089415911617509562710,15578613939272752863787444742396249,25962722379003040958084526076074333,20690395307020363406096616950208862,19473014841702500154664995919534432,25111423198109535113332885581654124277511383157483258131880297,7552964202039888681551870985883288603421395771230087879019,8438462922218652144573797151906158,2248356640289046589891889731952,4437068485128946540528741947761,3169281252668854067275066939762,36348603679460730058631039705061749,3723874771756449818464516479352,5358054767337447548324912798073,24502874143112625009266541457873274,329669233399488596626911032522881636731,36348613582981044467807019185248636,30830530399284352705286530546440573,2069001871613459173593639282677774916884862,24015571384941308276095706829724031,4753999269073694484289868011904,15482325165959750964821327846132715060279339657059127614603943642517373283319021869441,141578684861917544822378289598755248515,279013817936219498615554967145427797052643889348486569329630521103054176352924880498858372,8511596051710976398031488807390053418414109300129461300694113626993900647718513961196579173210503,107066489577462889866352630024235140246282740528980237018569097,1592550110132024382740481360176909799977499658362657162,413046755310814839438456815484394333870361783832884797891529513355,13462141313365143617471599815054015888952075427289453173133,1311161359242983126051279864466926465550610328681322894,2232809273122610206241069087215154872630968079658347194961224583622661283279111483496013797775,32689730862996526406186310037056497597284050798524079896047713572614150544,791538918739192619355278270734523229080085179341214214079340910993,2060145019929749903983484869010,54886124713158935218347900952507528396778683811859287912131828964689189267,5278679097571677947133996210580,1617136797513395282441248437478981676145045,181448059778648693757498328056246409622,181448059778641439907432735099429427607,14318200083846341834907335207573727594965735832,4415972265571236923769334239126186433024465305,4549891071638355204385111628441567045143861658,2204199758269480757902807221651624237248943955035845271892510389947652056092755051704892037531,528259996122553125861043972448402215669221564191593622248404130204,159522937622851845069989492104033245598,4415972265572616196957905085072841903035226527,2221506200551868619250304347985776010893730,41378651200962255659681159054858659,8028758316631221398439829035508165547103721894,9456006026617632002532508992797327201161812393,26936109663212002033449241367943594,350926333013140101358080030046031255979,27016823265510902063684071874206124,3010987878640466848169865664762251144763821,2444758020084025244966810281832833686608303,2700651024622568861946400533498435154123184,38944762031595994212804151236106673,170161873746808514122800793972367628724,170161873746808509400434311102721366456,26611719850481367213785215750379961,38944762048520955651366955906537915,36663613475681846271812945831373013539505639246025000904132392460279191999,2535573241235889011043306936769,367552231279353863301967535967615490498,36429743257668148554839500790962627,2901987845635574478656286654553290894023108,30506011840787713996916020431526341,2700650360008570969486398046258649544169926,696981374021346674534600306441713573304776,30831451426673580884069477260892619,2874788522477691342063081152862347763980748,26936109643867417779956117622102478,680645160573946205408298928809460843682255,8762912169371864912962428359252433,1747759363501921314341154154637757568358867,271180767438244252285369801768826575317,2221504869620140521690558314134778025875926,36429317319245481126933796980791769,159524641919735272673393884258544392666,271847815325297611346146098899958045147,36429743257668148644911480451045854,3763488853012987520906568309216,1436853423591922451833212962943371076692218440777636321,30830500683885788242392149883525602,159517501897453101881904655315403971044,58865210797936625514190305984052643893851411678786894580497790080563616235,137396497518780178539762849709140767549809039776236,3386917730415000422827012300180408729632274950030071831827242849203260427989195255,8032388858218151860399957738625529,43243335325048703648575686997055994,993845969037969559076382497242097159820704744145525243,343613469487408930241038062815040084477,36541956938209240966662420811063165305217582471678,41522631661300097719211146687530009850423231224564795628517873790341978623]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 75361768888903032093589542876876194250581389026883132967337982626098583650603080878269152000384613694943395421809523348493842488856350802447323898893423912261111291374757955530613459340867115179584371918200197872593464684538277334778272995054167793587183034901198307767350760863924154891467169540284123205633024226742897415602428542351324642718647606148968154865722690246345375134872783093533768287429342903014427602463215665329713940819080121283685244306487616309961700925259838248813668209513350018222674242831317847522725099471973208409663243857654043471871486980521809167747481517272428941517614004695206383646006003933280835817373177068012261068278952845762544320251459462846580911687729040369489175365065346935887775094981928592552796726188049829719070207874244558114840645113830088867126249405724806175244066746176612639149881128586182247087154998231661642543780612342675367115260116490301580397625342696882765863891050538621542893932326112779638905500170039872979954097168471836187588638481277463480062637598992697477111437108203506966502424939578537937515413320782908166175525777905218432639320013318041991943818637188884780695386742792661846176310949033882229150819582856675059098477157944060127964372841038061988345450247565484867425733819111921012516629029059916520561949463356283034334923208180500385782630642577183987799807880979947571457410937455936254594137697011795088685963724891097918937596764547335205487139723056532141861176557233675718430263497779090307294975021724059351373242103858589336567715373115378436187644822960937555044204413012604105429388724652799893240824936761639355286438598936349669480783227381516896893117481743231230607958254706059396879233039927205579993035993660270924748693198677402750944458217045065621622829435411894920222969434739894841083961063992065202385690429737731227565738364484969440675607577319621023934390729164647695032974673651849181826685564282810727613211320261169238052618766275009182424458538247158768404032060662993993432267611579995342971986635346314879991323574639786523545681626468484285023828448512954389683628027236745325783446550601929952213582205457951897486278815944821537878910752363993403419710935695395923279280804705907822497610118535673597105989272682479360758956834840876710280214238381174843300455733687558078225568497808913474218711074427306280915728816822198586566094579635213990419072106783922300526322468523780182992082757640169837793855552727437849346245247605019172118761498980639391424016409540352691724375065004240191503670760611771891021197869861764315235810290424633084870435282320945907745550814983017917242929739906154001237422788807672473892395468211317115325685244820631659553447348506746789569462129587016535311793419220569220008190535384163930636121813423068379043558486432700081448537608145745568933115166148839546215329370039380321108677897186268466328635016069190575038153976659993401773051033416091938803004977663876708733026266078185660243380171165985325914029194960353588143450031170253202418894175070275085675726479997611860307620955319497488536984641915381991169773637785503796549134843867161560397882207100842208103357995952028217267481666428171231496076911702721594418513499954751338240245497258598160802993069722081133720601147763394042564203755978974256248002914818429096085506110094015448647617922186909496245408564991870913009921607735455523927838098007938799942974036172802358846596314687943454173201031011571536745249535429771624333657240444396216595503720474795207143655413796512370689646743186862521312451631381206583491610841442008355063049737612038025027447987214056928798550416030304121305849704038788122833632622952801540178328486175117204591162048220271071313761305270070007936936328736822676162261976328968996735674725988070038824522708130733369755384768996720704935641461689638439748092763287463536132616424942723613707661791316459584979807238320813816617312547536493478422021586153531539800568767601615125087056)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [121319088017330268441941222807873188454673724578305,1069699889406013868998261840388,343615579006593158382684746884321712645,36348465030176330186134239155100168,1676260545301552901382421718863791123481600361447823882,19473014846539531868895199793551884,297767842590622960051455434775854488077,2204275849756679474721829593684261375783319875340743533369958255221402726879184770681101097489,3386917730415000391557403735420103337484179878321084161418681108509421075667098134,40323955961776457461724700957121070,83086567264701361609020360454845110834,4516266421989107334573065411124,2618982591947545738260058080837899010873910,526621118983038332557790622009090400477804920790271078684208470584,36429733317878731373643538887612990,252570520663333108910138647590993304127,169494825671578594733259420500797856320,147926448219806431153710203425000231596939982731897436676635718616704404896375579066561258058653899329,27098339224645602340967028900698691,26286993318060046824709805784013380,2967423758034506719988374662042834416605765,54886124713156123076764454831749151593490176577512431576528699476734679622,26611719828719521742976185782540871,159522208010750405368408703335570086472,1306833842055575701650287236786901236849226,30506011845625926320794541882088011,250567915559458273633900463311363873361,137394892148245466316869732586806952464659808131667,25111423254985698341095803805211146194404319159180538088331861,3169277634155644667994081368664,24015393153007870083274670648597082,180786690887019921709905163691634104923,290172598959535249886321244,41657524960963959850114272443703956408225908234845,205712779133158442172227599611125410046824341595508086884060469855,14318020388172696730525442357800960131483146852,4327468052277199648782350060486690446676647654106972682564546662079125,3831672420585703273945420019742591548696688969573855614466540440085778290398534298,177735384003760520365056612203318711447033788479850412985051880149,205712778838910306435324484989616602042626397501837071135600122603,1725642299476945756775521221357252782908120628587084174863259559631646,29202631731204206290728579131430185883110034015262791219939238033559527033001445432126,1388512247835225678711245106779026382822297,69726994908579254037237182163447657511621713619254146025886699129695988452748865968771952244001184696,4842112579807554875081137384242563826428244059734037817881874443795720169461956260428209072067715666200851408423653317631]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 203212901440664579229459041507132861040408007125366351410141322910174517834717022997420623488814961329268810370484190256528017209904556188098153865581189043676347205933517884445841082680850158485274924214172081748426358844720094502134579054664654884041351399261920742693065702973491813356741511053685055841688071791545181918780221252729259094426875451800647373815606517831183288734973583266306446820066074856482604691645533506861199636805781520353883959080658738643413240714296869602466270380676625785951796512960134952715518231058947175609732313499879164018509964797891143808087244779797249038289926655175006269393750038597281893040974117019735458528399816726211316152063408739774143662279614182302129552535909780624820619514409759228710382474700344636658724808265681503072146249847902132513605109927306073230227742403352139136851615940752882770608149287734380330509490666819653926142420574830553217837491025129609374868387598957015590084943716140471631285104531804186504134104726927898863769279192235964143676161284009029532419019945895058125317978772792283962380305585226027362914497619816340528221227965435872678508241765450204460641849859808771629262288650436334516675800634950707123234995860398244479556170199528282063839820379917192694872730455454781483402519825980981465074028818552354784409629094546136497035159986655397043987250873501786128002576505833301339964115901409711571906425248218068645634681337245306763351414075938155172160998284409122145133050710356869647855632121202583251808159673080916976025092021793751505038044366938587813730815102160980988120136199884456151770844077551522673576325981887016056927486861823962219401625306510161547602959061504391761483497218361315068723346782146575773497957552806601731079268612887559506134886190400194832851107916039250617616185494167969583446657177363235855184736663801892937234826274983808465587603239537072077455151030174015027952064562017485398490614385032961501013839019054179725792292483945094712021787194094456453495931467769070953216361340541502979368123777659211098168163129140685452098063486345301109020823106270567541194646731141939086052513097430512851266043650253727655953048165489821484375902437413940146004161349850408528216340433617484048794795312388951889261339506484797666215766050494904995655311473428344899018395254647416698331128238380038037089568079406280276422794989323750108413800730620632496469000023744599843289564953789196175437321272141290928795779256725337304634255338958987347473575006801851251055362913914918184139536473450067355561139783330684272256126251790960474278451607892915525217571475912243718105767564987612978035192880821580627193568189665878269603550443154015538397445345624832450889498180820962026650901647810958625190939263314034294226830576305206614035008593650198593858276169298568867895068306927963095104087482701678014418895746957569154743438957988424687102662909900997317466972157957662745031487039325203293054765774312062179211415860665423892185166108240291785549081277650732)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [8511596058176178471342429463311481629836634963287859622300622453897049334305408654618314009582685,26611551471291883068604057329114206,3288099321908715335158465961056,33103031854804450847416860818054241,43162116570670403235581058788498531,43162116570670403235581058788662372,149552267677538931963188110998585515110,36429733326342539663833956932295786,18324393548121210598753315643522007740681694891439834427330467465981001465715801855498521607150703,265864829109788672645582608886605028467,30830500683885788242436133570354292,1481058415947535167675331137665250783140983,354246563187936337726579457820912327801,3248459852176353591022632311931,271179793743935201531046476143653559421,356905019179506169472387071941473016959,204715715923878002532706965746575613062,30830530399282434243902862874025096,4753999269073784576075235335305,24015403004543045903271312713063567,14987908427791193491983169240438849715256564882,36348613582981044305651044321107091,169496042804321699804862659129668705428,27423036036831769076487460338375830,196739780002063761798353350045605305496,24015571418791378817272311907097753,22068687851214777970012095779478683,26611719850481367339888204340010141,1039000258894649777139732421174366648475078248082850954530545835529538244972571071575749860553,30506011840787713978870835596467430,1889953983908728375877549100831313045725356770989823330648698875292706052669283678,4549891071639085450359005602841166739734109535,26936753373896624423361110571654497,26936753373896624423361109497650531,166625995526688873270618456762505504704624628997476,271180767448148981820602349378037620069,3308016377443467717804030369128,26936109630568790988305223232167273,41378651200961074779814672329055594,37484250257424161011815332364721515,196734181541973276900448600354816367981,1383005126336948828372125906501576659367258981229043055,38944762048520955651369154661358961,6471137617292096751133777456745589411463418167251852678410321908866423,14987908500234443899661822215098082563570670968,40242836246230291163457577316523386,2700651025758472938690081951870983779818875,175401428183101427229613827673078337083423846735230,12163081967999850429120689927180798771620075045264288128385,43486684641930401233451228752944516,26611719851690145459447255248674181,135625565878324363296126444993647010977660831135962341187931202117358425715134451294372088388026408328,507523178268833057956639927438851896457245846350533752566922094228731759730058,289791501060241607873256039778228805004,26611551471292030678585439728967053,24015403000916268444427422236155278,121319354978374359577964099074269142554329829449104,22068856289640299525054743957773713,47488005385650867466456787960239077797790600794204690961947511642007018900,329669233399475295786528078589718863254,289786876145964189709578539635391995288,271180767448148981525418415401665830298,271180767418438420582623332003373391259,180786690857339584946068480707029900700,221990000338777760548180672711573609886,26936258217225494326579274665303456,15482503036180302976525102303933060338844707335830636461136139281463348433538489884144,1548334354250621674399268147596944152226225779989362613067407883750375420608479801149873036794,159521963978048299693053603245544054267,6972925709458935971560777368158907994758167345581005591967741723838366401101149518952994405272574674855894527]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 77111672063318059436641550637713512633557730193086113928564723168699175187894595194971280224235994701983037531212727655186076685027618756786644420543859760584097341355068923031423158072102779120052678379012320751457015851589602910825785747931075330195854631850068742023262605619838806478293569658849268739606396460703393158137294657895770706594916141416339811626111946239256050251360116440802595993273775748843266793244133244130064642362795669664928552024254182346126995075220057558076641089196705797101616955690996985006492613077247571082551771132398882215528491918579341950545079055671875610398556710500467639430719143810235537596386162460098976298961408365524042815312780964746335524333364202568580332314018950590849774117373356798095030621214366236009390124873051372737003135221350843328338742742666812612209723961439260187041118079522735730279167863569535715222065112974609269980748593019879624125473984640594114690454253550475346419447244131121993038674119665990170459449971478885114105453517026404019508141014436233398532442659055060437748194882278377988208646745887830011941193289679663011167292654037795709348740522916940801328926039385567483181700008287309118895320126510240900481784634030016539023618498438783366839508297309829891828692325916281836828116657169500751994799649104333717700118048027396563197388343959306585110091529346610969815150472869373965465939275354886747914172471948846004565676415368873284327935150595351904589178817841350436047096609852594976196375360869518304463023747597311317231488202447867987165041484447003681007891890706661245958090491923288215087904815430168913080241953989852712867739939659092914974592843755320418164182986051675270537948118149046090543380752425492219770824232047700656556212877676102786421393998343490395842249988564185787053459472465397796264696075922365460296405741570845193101311921541488777507073996890263743458275025760289581374717983919695482452225775316054658178587097174720172164777863679121994178804817683110382501389617695123273026117769115335962400884939808751293387863834688761157765816164231804626807316199270257956356812725729247067108988785937291603435112565964934104894169545394959100642148659086274080609003869261574227826220969033525620680139029620857718729047758234244947953186834716609368568321668917346018040737710706954474854722070936605142025078027893252125914689133083603844147825529221460615310175286304089393119916077567706790231193671412712331148287337357471457702733797696251842858186306924906044390651624372256215339805591397412727557265189141756474871414983037629558221264739271381675477027897844662857714037697349704027267616330331656329854536867337863822156478520803271039412320918520132726074500463048040248798697784037952136209783529100009687636361313535568245925217859865598169675702171383019025546113016560920322983304070532128785209664693323541228440930716666893911145060866127408315568035088870649344047829183321613472363557467779325726914239830317255590486263934876845261275964408275109445422024322143361194321138212075951079994357518364837380167393847467529866764)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [12775265998220678804257770508992953493184820728499219537453,343615579333458902830439810956124036654,1889953983908728390689099402335578654644129313455888239884782627131756400577977907,16227165769251272388461541633334836,26611551472499923282298785941790262,252563705030939839641123597313348869687,2874788520043643716374152882988929222254136,18725498154077328923466783921432179618465681046313003218338323798552066385716421175892846599216697,275037782020198443266207600551459770375403753012471621999657724488816056080784697204416064,2285681196533510138992220986221188977214452771916764241302472356206107071688174678767957450305,3268310416200443119517873315395,180786690857339584503274565343962734148,4575714141275981034693186756171,121319355060043456867103957465123348651404796468818,2177973983284185192088931761632634967268995,12132972043740226352335666283631421527484014214,268702105049302952333744095287891151870006955292857191622426264773647747096233,2940209146320842284436787560927086423482027,4090933632977950299097518716876908282840103930780543302305920322653252868984053420,7283092346521255515151902645849166235756872067066412244701,1617102234340368855650580028787683085098811,2177973983284185192088931905767614252425021,1210126202607460785268961967348100270039210370883791885278291729075186121162071161481979863025,93181479564185530218605220777394953939662098833403,44645795069734112186940895276395654548632795004340784362589791099447125024056393923931836399117600394435144818687]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 14425658782365882346489219429425303775725420897304291755784996127801812057550752136966877705714007408614450949173525100770840533633060917697954303530298496263064705947456229531595342520060494879293332273259711615796542328529829440062292581573458404090308534930026624559959474119404340578099051387833946243326720246122523497727627879643560348219321153524673832378408551154573023090227018196586201766963485241249718741743073953609244509730926447219047464095502106450309244974456099889614802017666195832711013397706611145347178083801942489694347391359314273170000885952363184116543978132467429709496006145976277844782712804541489525802406875495651708293888603409668169653266765680097827131389664469701632022155216122360542602780436985357297326702592960899416293310424801559514032272626730863144450564897461345909884939977181144426855108047336703781123823265081990684928740637592002059372012779374357218389007863456742590512288696410321526928781218632756439519111616191838371992590167106348953931241169513055564019305432885626644051786342773189926316627604839933206597722394620916629290049073759732323680119234683108496314591858046527291657776241568418406049443557065793291532406519112797399777759106292487709279624570597015565303296914318607344423737380340239470303705067482615268275738611071939885026585052883138064884227338807125152969221163553841276900615880342365890256597058722494547346654124117347065291854295707357238328069312816726200616810102125512404791157520812202414426120852911825783516052969596495429613334667504195237891652687099419524875997203588243258628184318954065166451638021460082653258961689184814309953713549277343862903851569675614609963886220760943611770795802512753336731922304001029532321516226315678299407999997343898791124877131085130007701027729219465209537103466093052213816605632906135368920257290621072280854653953237763297233414277030527566080979106840454970736824312615985801045565443088965823763975094628683820153687072064778225879697359328769406149245457876747821876566745248885680498274725321417007174891904087393622675325844278406339790508768179934710043016034137226912056529086518239419725560221439851769839766349977153780551467917115399610457244324611991441186481412912774557078703880904190054931578602101308626986610317641302677920925894569769569975095840207676726733399588771612860476421267458261469741162004229556613289410165012137872581416817697619249647241475839988939517936940636908890799326687985457412712342808991948681096028148321417091523550630765431024883329780954547714580622344840329473044489774147276128478748393913539992114794237888152579127691287964034651176333809313523400637950892957628230162591997631838579745791034212425155839749171609608775243620853143822235128822387633395042531631491407159637874683420947063776273270202538833985005153139909150013543625600389834373101)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [18032285609952521104623457989225961830379213453446009879257537795221939386209880088605,80356661767205336419247791762621884832238187176470805066391583,364890610667298150696040607894729400352,1210126202607460785266201093553272046812160451135791653727912337062378084709457887181785899056,33103031854803417523251070747975730,121319354978369705738495913740304025377330365046946,401546504414265233750728806486720291108759901489477426010223288488,3248500954916242623680628400364,2020887409007526928631187063453758877856254787630652599504031050630671068362782634252932587994,9913353851760318752900719468816346156134239014660499023771479727887809780691226305058770375516667,112548873942288208649601235703071967428072362385919]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 37799370817378035748156565496243960293008265615718174643458331274274353766055510068572391589141523038542612509405163635857894621138853905301140490817068195883827729275172973532028441543381957248008705773504242464330404509042837637237162543221102171553222155246108797476098090767133554002392241376964641616120651999564281601100259666647577896473073737632312848031251702881891267146279283041951281856193976984830898108660109306761066194965291520610201106146907652671499541150364795601038360128176735025153598001000564741604850319989343877800451248505325248365236370037022450613582423356863644872014386275645180513964277736491968296516137308854481915855040617665213486190517206980768502109454819089896802590364896989546742298175646225073723544904038383187215838726183136361945211835219694475258515129986362785723115774815015422048471540609435604716814831117793075236798191620279399601189703978769571719638053443520730928509845892834990608957458110501336606594003029023835363742601884427968100982684613444089780407779635035567901886794644220659812399974340834067977190209697429851388223996232007790633288755424203982787131883020264913240325039920656133390246550093491549056439645542738451007015767986651859673717103606409260222906664115833999715271224179861554532606121887090404368162560353281460289679739057786218840902560643722592858405945296528817602198377882381187382784434285425039529449253548907616641746260456239352348571006604322146187664084862553841601780756964353761024278008889878893450496792175538168806060144877668114990295117613923126180855369277161426496023600017618111177990015208503915754925660937030253483980313426197535200852169420351724922347460936178290192771614441021762569832126706859438114294448519991281871738930061733361345094362961700797931487999128142765931361181509335999378626365427723845352051346389065888385381732198823480267175827668874424306512965975788488148648307325016551281112824064207858281835861465159209095529447955408713193096302753780298899167323010531994374285138468025813297092780037383666240972840606537848094386797631469499980807553549127114265655884499914181110198650266456321863886695674614897251084920093658880680857844359482049127081897430826518984376515836395655259265622583923985461678278304509825672184891252985846515288229156926581124200785602884699024421555375423829497269250983315694733783947361080206498598084401939230180281131106790266841868819491538988230496301144655814503546366475328867111159361341293091042100464755079476065813031248584715907732820439469746451483798125955740812725924421593809391708592544574027546574075641962072538698742675753151379713635462305268114531299778559309803790209304266552527205750643668653026969880601340959607542919196981146014457545261040634796820973746711524029789809)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [30505982130226771093715440998556265,271180036964453118732646767208907842155,298433754543887803641989694055389635182,353595011656118440685056017081438380655,153394308033383475172298782136729882344970034543493244272520714788745816328570946279202159363556385395,279013817936219498615554967145427797052643889348486570658858516887970049256731940779205236,45200404917056930686588801336308369681757757053463446166119037,348267877170094058631378020885573542530,69726994851541249503571704287291359464668184044788324906530711294774704846347328661886781348433207939,69726994851541249503571704287291359464668184044788323078672317502218268826517377122417053505702437508,69726994851541249503571704287291359464668184044788324906530711294774704846347328957196835908265026181,8511596051213531433541467808507246028401877935154824817691737218600398122291793881704462452630150,69726994851541249503571704287291359464668184044788324906530711289457549434674713315635453056000303751,8511596051213531433541467808507246028401877935154824594564497864526632743056445825475136284893832,8511596051213531433541467808507246028401877935154824817691737218357038922445062686059978744242825,45397310339267269410551206734177572620841346901791907283947241824338521605102029497237403443345524281489104151178,69726994851541249503571704287291359464668184044788324906530711300756798754660229406440089506197643915,5541663859773836597967676603293160720317547229222644932122466043010073438123536581088300141406446701691118220,8511596051213531433541467808507246028401877935154824817691737219330644101021914281620442770940558,8511596051213531433541467808507246028401877935154824817691737218519288295753961928558738040529552,1039013189845401786320979957093169681201401115131204174141174704765456040370887935192029307537,9780049302123488751424473556969620206373287675577245617574713110732820386525177838540983257531879560589714066,69726994851541249503571704287291359464668184044788324906530711300756879864486767238717533991567729299,8511596051213531433541467808507246028401877935154824817691737218519268483875563850501389719544468,8511596051213531433541467808507246028401877935154824817691737217707932479603610803301559706952341,69726994851541249503571704287291359464668184044788324906530711294774461417811957627409849937081508502,8511596051213531433541467808507246028401877935154824817691737218357009207046350487109814393610904,69726994851541249503571704287291359464668184044788324906530711306073791847626430730170612854626034329,69726994851541249503571704287291359464668184044788324906530711294774461417801076999759310103345472154,5871927660476406895639634751374864059255940934034494582725861728417498367134947437251482806505657867176092315,69726994851541249503571704287291359464668184044788324906530711306074522014372161895157985169750729372,69726994851541249503571704287291359464668184044788323078672317501553654828622500006124318612837737117,8511596051213531433541467808507246028401877935154824594564503182412171543694922473163061962318494,3228147302994125894716648688885154317056692060755178359668227344647573801689073752712623015826360991475298610252928361119,8511596051213531433541467808507246028401877935154824594564503181600894971425925370495641946530464,40888108580341509613003403489926043037087367999141678454974239717318713294469723443965537103475670366829240492705,69726994851541249503571704287291359464668184044788324906530711294774704846347327333685179243521221282,371894766299277471011235485566382674909932313819479304470095805010007353027047205311660903986468377835091436024996515,48102831394622725289079887883262886373424999442398465053018812548639315212737341783567025541008191607791755043492,69726994851541249503571704287291359464668184044788324541155301962048975295426120482816026434450072229,8511596051213531433541467808507246028401877935154824773090246821539171651097131902808423554720422,656327998529500117824874802206270494561156895853189497643412556238165167077762363513024275486389017399536319174124199,8511596051213531433541467808507246028401877935154824683887266027416688988474573095257176723792552,69726994851541249503571704287291359464668184044788324906530711303415335885771996073212441614151164585,69726994851541249503571704287291359464668184044788324906530711294774623716708914055205085559428063914,69726994851541249503571704287291359464668184044788324906530711292780781723031538917647772864900866732,19535299220393714509292171540172308217179396496182899570724672245953289561890017118692667050018622468385677360555243346433549282062738093,354246563187936337726579473214343553716,200727545010089185166370624409654502069,30506011840789484884316310222447287,8511596051213531433541467808507246028401877935154824594564503182412250776693878083884902237971129,69726994851541249503571704287291359464668184044788324906530711306073548488426583998974983764348871356,26286993318060046824709813300208317,656327998529500117824874802206270494561156895853189497643412556238165167300780707192771337602149189568912650982761165,91328798701759759326877519149963096857544398389641090252050098287804911178299350683442903436434186964,303082807343626236128874308040336614101,2923872924840597328651607569360796778832687,38332820804573445352040538253427120297488629499404874019894379716884961185349309262478094736812649406956633695027,8141586158628819130934744450660123121291832237798642000692,329669233399480131637884917059992167254,8511596051213531433541467808507246028401877935154824773090246821539171651097132064957804033712989,126832664776050022744260248668600133376812572626389901181971215615324074571203151766070240,4753998062509238268276360881123,96427464760771940617442738043359719856657160984399343071667176,169496042804309609070566608798129497065,980516218044207988565208048618,172635677491536965158365894976163655601007753130815154349592617436176359474576944342392167200849835289777705827338900820170220526,8587902662904860114013376820908343510373477494252494639241856938366374249813036153689276369683375624650269679,20027463154350233555297480116223740588742452209,49585583518818760352044276987057790095868957439207560495871986022508438514,406205100186192905493112756354311747727562556955014543336032835975490405409784,69726994851541249503571704287291534714194949651452089871518522411533984271819009884515197143843185660,86382679573866544906689458837721991191118934764774899409200127]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 1266330124092418220313318241035558864539435043517113420641768855237006270654096428197294313104361258173785119664806343869392436627260641903480135279580584069361879649937874161930308773452025086550635750551392668810927949847589659285492494154516975759639891081536027869608221282126579036600689882837044777851468447171277306266712785673440718864546400443362511108617055803834039587774452483085926115219398808289489078829294863581482143663135570905913426700656603274505755364734347579662524148334544234684314816440691218442195278712714632340184900457997587289687809346912821817851700591452608618913131703133090679048005072376929523641718162543195727754230070746249325118107046334257372039978722120002387873408386193396010276712495965246277838667601262293730188963789164263966373402537698419604903887188909316156057081155304158910174819116361626816868209811745639865841315083690238740028479671309960225099008782022853299553761684888860947054340835512026808976248977612037751220075454098471494774950048234862346637257158800857592599327493676172312722611771445350460991202363467568678626232515838421927735204757511694602353394848817535565966915233035457924736639971954404943008857986503904904342892637112747833219677874642784685292969038231461688879421314543950487650242910438050674991377587191276441777670384989801097132012806106144356402018814018297459509990973682937989023963243743670776410629105121795098558863352080169628876952412376033391274856973548996427373723450004374936115317853676416593680061832724370404869477472728614520975327756483964997694309125368655153794042977350713482166037267225109925827642790541153624564543763659913044586028210466027730454137538923673187337343760980671741054252518541411165202328395836842567284794989224974041518943429449821895829676970760701182593806430949982379932230066291612007612479944744860155851679217353919638437460578939144769496477857946326086570302093572497877909804326277302498602923814113831125172755750944026224230260107679427904987359916257922393144240952637363588031975560521898873577357698838922205741203760628902108555414333634665368362061717968627977077106462342096875558415459293211630035704425217774780881766680892509321499126882832899073167528552033879172767238285369592129967121644886168454338456948050868594385241308923253492850798486656657345296028365905855010888559037737832156536217534525065428581965395518627056184052109926306551545646278467831750332714969844364540337636567752574686616812066384443420748740580303280198051949531145978427004484149229763713342890649283914019444378139305837735484744288612392176020448030766850171069856929147887061769564127319979324191688096088142742829592345736380700149449977265150087352586361934497824065649430598276859900392971958709845872254536699028714780362496667981058019513094991848847067786641598780287172328467940040917078323891721507119052479655135794239465915207740820785690946926993187974948041315371145854897342172672366843268827136460314572832972648537450175127978918408925377289055282266142253728368898263429582568300261515650801083218465423218720007785336668535252754060658428549085896698266489340320)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [303958742797618925706172146654349595346212133746481580242217694258270261230672478997914300561762005063269414429538273462321259537,122767958524497757787025505356140940365966552244022406812863883842061690238164099192650440297114870908,20027882308442280041808995000557334135373407390,223313615651023145846466544473912031685964613237484212909818175027097312237138401642521886,74375036238673618960098617189807633689428927026059097361165594963501317101921722654123569962878608671,23418227116108110272189457388782311002565879098,37104338720410813106172309331192562039753927467196672026157474122530162945424836442549441227026537541941869142588164302546265,8238818232178160695634435603476535743090951248534553112257252367702983802684610746074735010596149918259324252,656357158107653547871941297107707423093742606323603271188964108431336822425537179555345551050096123303471721727763809,1005715116232758973045332969794723247678518648346525454928583458620218593463005169967307806291255065945509,8238818232178627987625770534358871638125859708971233277356110270345053287266462214156063062593044141804987855,36429614485307989721255931746231765,8238818232178627987625770595082118524017829215275968973841511993372703566763600683861998316355439618500437482,8238818232178627950955143281384319256837023297833317060497009791703040025956936107000632399442610238238336497,1005715116232685631789795163106495967125791370362708635290726720076221471033600793037134930259536324437490,24942249250197432992090529436297816812518559170267315636862911105717057915301284143937917552237370994586195019760918614867732536875066879]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 43581598320238030574329362334172132694776300253952694720334333569258551965509622404482896798139680430950487666744051544876183206679958163890933393583789795811586962429301189436664499973776405462029512432417835647174220884709692937506615713180622961960393320170498810509277630174937440837979900965470036921354447068699926336938751669094935206924718573887578713184393211150127285633344362042572061538942608329113337857798211838099926492651532554210072719407918034755370923569733251192680193942681349407410059692991832873609131305437825880549058614058900330767200203351711138264773340510417128982329063089301346381364603638407927574986766587806076180519699552046346374012706655047156676756255286857168075062354464379585299359501478932963814881185915887939950808104081066734059166497274006351151955140422277367015913768338641027165554324489559919662404992456660012079966311235613527685015028349794581784102812930014038360138074742398140314746040363756657274434708767621890806386671455988135613051526953950214424752266110523653936447523774701210151065653747686472268782388886177758142475521712471373556558936160358895317846267705986086300722456718365843065879364040003247300463043881550245515696729375182419818565583322863766560997114221442763085193389920801163430335647067792591630471863696692948666774549198785352904796951101205544792786866551940992430718517916946215854159024472435950979457752230896407779516367491839986954355878349486776306584364399826739472107034497543966683418957550042680315293597609037535203789900536308339813557732098890336237258528772994514065743268076549534848462563105385436393457782460489388246488241835987833130300873056590421800956916237582686677658200250680591117560393168221278818813132063003665177868161451054616980188122745842601665742192232050008304695023987044719915815073408000576233032395709689349443730067822928787706893631938220905433483708384191126825639981748675181693597754238033342486846998420620753286068243689599025799555762334824952519487113420179794502023229813610336572615264666807854030065038365610924505791275845617869243810433279048432353128588911297977151037294703062216275934643852224539396755529066641037743505767768549799961404577499288703827200433121015682959842919260873664214377343447550838124560404573844974092497153237517238098046853749211482083932394370856092219850335206655145709525669944504641381670546044753898986800207050912366514056338021276300557679347715775867489886731363270593213789923095952983428001701289461056723723229229609607389182080975807660183378112680519129457170228594454537342526471901210442365052976420992149699661983932653647199369530515466774870565730326947997128039412327717834345158065217864898774304852535782244081569303621985827970627522696036471743892943416190428712533794092401702276825861)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [8238820473017095676655243501700098725334371319348012863381079029321425944895806643811358760851223422195508755,8511596051213531433541467808507246028401877935154824817691737218600398122290170406085394310473414,223313615651018622496693469566055847009735851531826565981828492022351502000364659610330832,223313615651018622496558653375264113532313609493386699116443512569096838311486318820042479,223313615651018622496558653374058860932323660899003557491752452970684781648199165686163375,4446988934242293590981405943732,14986323062073330212608071412524219220864774942215664724117224273675166132626863859239402963314620,223313615651022241220769377941135285037644232863204109238062974710190753974763339821197248,552897732263995969328171517685496358215106492634646547615680163503934204089564742081125050850276212292361330368817149,36430456261562897868401441893558271]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 26264527702498304904397240933156166440156361570647578446813110651679924692467944124483368841230493252821622608254901575114355722500131776216067862138497854344458130196305882433910286521531173348815647253130573331058747791797099520164928254093463951855826062829749718012919954106121368264919487869793102583091743673136474643111107543516063768239781552929729310815167996022411010255296756502614844110501595482920668031668289370901161378639112697484744341722462853720271509082916437442524193214606202860397852074696574625607533591523554987759644544511728869477052275902368399195894222170377472206820695517060627950720810144013970029875538735496164399441598852596909490140614138486744824972153227227495559361808854189179873937624378572533204980774072833592965546746184157145641812254189242100978141155719976688004537733526053877518234390328511477947792565271726216767040128682544056782939460471877919557008718422273599730599367186029949814050946647880669538523778270443969469308432693951461755732380579487092360232543210958642745905082178138348034902553653930294670780243597605011946076783971617510252790804465861092825959178721213316494293030784914685140423114700332379938464367348403647106433214607552596149264017504641601205681486459519090559444890606007928875572571123476102217361121059306754737583722704303352882464694861918156784694963985687138500044204976498006344227338927785222503891774507358282207715738982549283506952289026419513343210070157613090136222553018841412178926699826588375536294679099577750131548286138848459630021600476259234272098075650747538547403046699864174895983831669901176110697420193291040301564046995941531152153969554548077595103616568874673669925636033267606098307946275020174558326761858172947959831691972424092582456260613055789253951802253707478780906845540013174716678724476366409570466442000403697438757100220647724916987683129393648335559789635088539113259660441470527807230634401373966150557529525673320086827824873194591594789591696722538347504601696023709248671256701351982084931373109584646487368234982489132307736098884363477537996852630401586464768180396223901068388656671303534040514452957001831522882282935033413641824726879885798526229301539494761216968703989398941223039922750423305000114873196186875468907241443885679973630609796187841747684412255588933243004809180955552921278833012658952318437165499725622508939084510406044307392937168741894653855501603388536131678924276616846401363051116247471018606909473037535916111080539565698153663814372874869824577631357518060239288854905597706555835296120133221581358211412672386532698255962882515789408288757649731961660789548086097173655717541681255544035126648688673472693969771943122901183281346693574380668498519479248691677985516727197972034042737310286836851103542808304)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [27259962848024734191474444991950544542652642695927212650228930128488676891908397705279,696981374021534847465200782327642183870530,2700641054682186112321750837532250424649795,1889930459885634154198147461334853939780058757827895811100555811300442154749700164,895967623865973225473998268126937501195297636252883126678200793612288237566638263745681722826837182228549,9078983915853713251965163231177689659354117068610729658345409541443031872793179125018978429282374,74375036238673618960098617189807633689428927026059097361165594964830869636072175351796177732412483655,74375036238673618960098617189807633689428927026059097361165594964830869636072175351886269518853548104,74375036238673618960098617189807633689428927026059097361165594964830869636072175351796193128259627081,3763492480380742175149576857674,1747805223165612392653747998189517231204427,7339766774710052663082993812518115851611672796422307885105227951515716931213144142410407555215165962856802380,7339766774710052663082993812518115851611672796422709717696007314501489356670439170680825857562915480816166989,4991224191936219435181079527578862675425704101457724420773220794018521104470572354043371220269603503112038478,4991224191936219435181079527578862675425704101457724420773220793884558740266970698384394840185991454448003151,4991224191936219435181079527578862675425704101457724420773220794018532012780282061863318965570039778113595472,609280296867214286521127872018904135183801770197476125582668553951894484139832898897259001594240139634769,30830500683885788242436133569865811,609280296867214286521127872018904135183801770197476125582668553941002789942371298234685206557697232709716,4575714142751846661379519195221,9078983915853713251965163231258572792172807707230342138004870045302361530402137507842228677093462,609280296867214286521127872018904135183801770197476125582668553941002789942371298233947174640970325141591,289791419692917496797961727574533384280,766340951198792188951352001432167355594716574649722970,126831389899589500824399645808803283029634979835234409890978139160080471691384805066582107,45397310339267269410551206734177572620841346901791907283947241822510663211308808528349319446852808729034508839004,4460688102808745235149595802857950492928092253,126831086290850802873502492819136553768930450205426141909980233197402236795581676668627038,80118163882995619851669287378695128730609972638328796099049384306416646355460951203168130347388377878744927414369,270789598507585867264605467154364666754174422181538955270788393813607110049572699633184068348351581428609107027193051294541654117,172635677663016965064133487897865340526743295154287328163712587165319510811786178505786242240875283290626762291142738169200486503,1039013189845401809844340443258552301947124187812109403637470566254006934112756174725583054953,5308433183386240469683058157674,413442105763549850275445761007987066506130291254191819626483438673935205148779,74559475516588111207387283848088275680823954457151388118728801626727424270833866446935631746808053297946747316333,2648463604698016819374578202661668431648409930377264736367,3065359284055871379528296362861556567109854061060004358256,546330414350060317990332125799216692402529003939438540164006258801,18191468802523058632625271789281859895947203182904273440367366910637375447703793235384762375645299,7339766774710052663082993812518115851611672796422307860585299297661495197479591708005460617315340007919167605,139213606577682076026877718164925830325994923632759,69726994851541249503571704287291359464668184044788324906530711306073791946666470019001351129599682680,25962752094399687247799226938992763,343611360027686931152521571837562431613,609280296867214286521127872018904135183801770197476125582668553951894484139832898896520969679713060628619,159656241390565932300669725611265793360553523253826424913659057099705688773765517627467918,10714348990231509966298585275449583180335404737892692905361570131125339600264247078306553375336915,15482503024420168926840148133289804631039823817440851060166397322887841737173995989460,3238213283662943789412566315358773683015709681142627643146760846308892847943916505613842453231362125954077653779108440551,87771946927976529643918010576482985413307635612816940280721982517503474587595293881380718684965808635,12357672544495327810157082067507721816678586587198054662529767964878838464675896581360001185705896215376513732946200508383502078482426367]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 3197441710000872953878736153205806424775928093553472387103705877961203148417211167989256425043755403201605768662245377473598441246293902719956016336076866433836429500824896832377569183284672963817290950710212188861584520597688766773679537143267712296334716677926454931942951138381148499246651702481580249596020904624396818933616677367387824356649582772998683514030988323182407793009078313358394805428010694920358434194313263144848527380935958020524770696688367747417067441174904240578152391203714061412910782243570145079339017005908127296803969481170810793931004243285775327949297006753193886514935583523670947679762319129884513237899769641712604548650029245794931715682040688297612960752580278868327289304340340578941859468269477806319542372328960993030324750063741657956038281126352948473902361989933271443831568285270299605594511632181377490867586211361914384711177094375607380765488998760498842435724327986531248804486238067724035774414435170360019334471278176672326858425190433810842889745756948423483441468849598913374262515380868289256306929259528603833945611072121204079848451709376771672907914155980322233109576330616936209339109538589401107152421178693369967916714037170969675226371410387309795261273409697171884978851245583285205752556345475582586889293347106574634518834285100565608826805928837820335651838691138787232386553886436602448623188395368096601568531091711484709650848721739602612344057306951144322218057787418331246727275171039411476154176432823032370905744324832087143962222665387811949668697164094979981500880021001226699558138234450921988700933094445484679746869564712983376594968026971711404580357480927095518491793185122398454062083230435410321028715405026790587127910101619927412413358200015051620098353141691060321071236796529433931499975300548020699898395859954977249339899789476523322340999249239641844213542268040920731625339878132650452636102594291275843078131099197834161955409779567954587509230120890878012659805636066096996508150933634503809096226608868064234274153604631070426245743954852805525609362600885111335238020833465660451757803277417144414635293496776373810160314288118651952273519933483923187725131988875885109879183276341408204302392459105395142762011781804822632527363686741953222014895192157076767442630354930011254144597915814908994473176857753376384934661726454814836582919500003548860829958191231724557518369180082424320563278401365142558023790168506711728135073691218646346485968996987423021340933278235747379524739700645322324294847519162882468667144245916923901258644859481431009210617666708975541182033362493480704479527956438704899194701049213490813035890266092410878061392592478384358846041943649478772721829939991234086662007948684992332217369150200331496995997439243009220811722371430508217646816773967335251737527202331844904935577127069992641273716899386498756842923688085828814747022389966293705271940437341228187017800205890168964506411033446082856591901149220712025783126761856032374278201991079301682190107545060)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [4600125158752581660888205966683085744291869072291387272725758389406916389311993108342874152640915405913641130776540064388,29202631740250242177351263532995573556186289311269806853840585421910255317377191553671,30830530399283614961624373072931464,18724300362002515103088436586266879117325630670775622787949040792540031212376587036949338814687881,351589567648702632738011704351084685962,26936109630568790988305232090540757,19489287279121817907796597364656468916083015339718654565221680489533059751087563713248,26936109645076196025618161952008929,573444380992369419152815990745272693379569555608976865503193904171345465790929453397425004215831179143906,70000534789107595111427735054523939906687165193079397933827005401827757226614932500684792873407851235,573444380992369419152816005570278618544708700933049539896767606510318190013722918074228806728959058356964,70000534789107595111427733245162009792286294076624622411221664708722334533848703036987517947743415013,70000534789107595111427735054965651677820886221760761294675398266856734105011143416980831052134197990,1039013190695334286053647019404133991168351238839166054058336233951226797224189296089405434599,1039013189845401795368341558686205524479371963738057273149423448231702443800272826574504569576,15482503024420168926840148133289804631039823817440851060166397322887841737173995989737,8511596058176178471351476935125333345563387025051951599316466892849008736422511872988372361390826,3564774379483518051272962998983045465004762050360748723911022894675273143825476332,69726994851541249503571704287291359464668184044788324906530711306073061680880698974887445571542559472,26694136973138362909997292354874103,69726994851541249503571704287291359464668184044788324906530711294774623716708912726877360675254020869,1340496505092867894787381523222039429786465983441747967490620350274694965430588172060802001918,48555289432614476491775]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 90500625766392293329326164380025868663675081812644626691801414031157395285871929846817864575665893886288180165637965044882691787584480866103311452956283447076239526120827892118026945553544181549808981795822966125335652404558348762719115715095284315139051227887119741528045401731858131339534304915085135701336645593206365054081631500077004155102986963401178002360613519971858380947487286825004072241255411774421640043911178037821552836040267073527410475573025874790113571241947132511061399278720862546694823572719074814608392089879382392208543113148833458291390658008122181077672404114308742929895443994163158327113820519310136541557836812056736473089635667406923705543923135744078130125489076411362887717881882703232068230899879650696045882504743967414238663117477990012343025677290215303184186459240607281921400889356847156622253959366609213778382162467309906584272724180226828364801104436110678018756032958273676422993406358776077047993185764264770347597028344463701170045770955055014482064151638351250811434403588002528819242510549483028076201979223798328108886838878259175894230239439615731604760909779728105364625228623484319552651319079508437640451999764213127610071937122968669109745810597367721130938025318556459137794316607168191643713985954430655823458141741039958721590411214610716993925296570626003003008187469314646417329938599750021012476239904885455170582299607827371718406044962140436636874793529392872404714517485470509504659605446518852403317349647939904822186050313982739581051581918839066083428028325474668675906164255472421645986291364796885378132607301347613490999166891138907180082265849875818968041785209426503941348391105602620266703716973687180069231981865991231816448678483763570830345105492599597298182200125729007561622420788573461537859172075859051636527743831702750486533992590134054178774924126850438703265016197159742124315740621522332264337882683552005170668914003036762319055033286969468884869253048348785881810675998824925947879715573564111691280430642387477810582760793386146257035732877743411989989833930819651981460681337080074316881177414579004937458850691515223149625178832932082941567455903223745442923634396571878059425223525682258824067560551765249202641669073087055205660191300169020822950978260160602608512636708580201278043993425692046138613160963480304411260116191254740926268529436452678885162634912151606194688056830557981494613138198045591320612039536607850296860486388153705661267692640416107774934906264898563196832617758771166383949568020493826768789084131113252982099890728982361850607476854131862014454301715896400736734248464593477192520488072944377823262959911971064726009187759748258375374379670708605977187341011570483879716424226545080269080951209633080167471174073926954792305250968356053472712512454637232602604213141367149530888797922703303854259555289767370144835888682657792647388599158598125993469740349261792)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [11770924739927883088588951477190821762804332264911628512273,571203541823825915933259401521490816775004975106701774106259502455305116167133976484256431323837636914196,59181208705353994873880,2776874275948733436689018589625110306499610,106067228877151385419309299435674035805658289848732960367651868,27748455837436639403337035805305886,895967623865973225473998268129652813917440526906921910823424746600005431017106830901871798570886262533179,17201464199093058415306137727839512,7339766774710052663082496489281707875656542390532440188991731701929399622474693974954182329879271935504919833,6471137617292096751133777456745589411463160673301549999291447904611611,30505982130226771129706851936808220,571203541823825915933259401521490816775004975106701774106259502455305116816200799199526989982730666749213,571203541823825915933259401521490816734561763694905942660484026467818852395349126019253820576999235759390,4952060006904763897976054525215,571203541823825915933259401521490816734561763694905957634300077673876454750482770014571335251855899995424,4714342874379803979978128141601,571203541823825915933259401521490816775004975106701774106259502455306446368794369563708801694373326728482,571203541823825915933259401521490816734561763694905957634300077673876454750482797820455734420058650291491,571203541823825915933259401521490816734561763694905957634300077657540242438877431652134935309245063736612,69726994851541249503571704287291359464668184044788323079564461656334434165583638985687258030323903781,69726994851541249503571704287291359469605099500329806409455505670813775122168904891550263502274932006,8511596051213531433541467808507246028401877935154824594564497864770051373697354810097173048438055,4679299414620781903325261017264052770910412814525451912888509621528146052932885189936324979821523505401408808,1158017758700776318107701230758172983148355390254358603857434918038190304254625112227952007335537388137769,1166976737669487534949930999880446760260841972243297201997034874442045471739345756009475517308623816600874,1191613929833443381266062864966699647320180072712878346880934754552647182322327526408665169734611494874411,69726994851541249503571704287291359469605099500329806409455505670813775151875838466392514483013659948,1175935716638198751792160769002720537373328554232235800136634830845900639224066399790999027281710245063981,146827716497110888954937753463078841395359899926642039619674416439839368081535379912611985115981131054,144640465772327877030565251235961220030006730495748827183248645833429415082336003989388471938958077231,143546840409936371068379000122402409347330145780302220965035760530224438582736316027776715350446550320,145734091134719382992751502349520030712683315211195433401461531136634391581935691951000228527469604145,141359589685153359144006497895284787981976976349409008528609989923814485583536940104553202173423496498,142453215047544865106192749008843598664653561064855614746822875227019462083136628066164958761935023411,145460684794121506502204939571130328042014169032333783674365333778529546553540073675711805870626155828,69726994851541249503571704287291359464668184044788324906530754864876592923172632478041196380140186933,571203541823825915933259401521490816761525001773126454211119228665904635225874536285550237151003320364342,69726994851541249503571704287291359464668184044788324906530765759229733471124952777764555452452023607,69726994851541249503571704287291359469605099500329806409455505670813288294817188312128093939463990584,571203541823825915933259401521490816734561763694905951648355237175870371334807151167914954302811969531193,571203541823825915933259401521490816734561763694955021439408864536497809940876496110685088938005228531002,571203541823825915933259401521490816775004975106701774106259502455304452202272235011158436158427692641595,145734091134719382992751502349520030712683315211195433401461531155243908110811278607408605618587675964,1193853674575621185476620307247268091598301718210112990426600721524993847958449916053973992720864435612989,145734091134719382992751502349520030712683315211195433401461531136634391581935691951126338114471177534,1039013189845401786320979957093169681201401115131204174141174055748158182588187714266039692607,126832664776050022744260248668599814599780409561914572038717536089979946773892333918334272,1191613929833443381266062864966699647320180072712878361846711520810203362587522367566377627434273652976961,11062503686205093260427672151650747020260322626,69726994851541249503571704287291359469605099500329806409455505670813288265101789599839051988672294211,69726994851541249503571704287291359469605099500329806409455505670813612783655448026565835144692870468,69726994851541249503571704287291359469605099500329806409455505670813775151879465834399390099853913413,38332820804573445352040538253427120297488629499401580399113021688556848053338307700389814812029097213048647691590,144640465772327877030565251235961220030006730495748827183248645833429415082336003989514581525959650631,571203541823825915933259401521490816734561763694905957634300033072387387241780536078377269687342615080264,8511596051213531433541467808507246028401877935154824594618952349777342016977202375510442832407881,4679299414620781903325261017264052770689529968188669506860467600999606739806652246982755464442445110079237450,69726994851541249503571704287291359469605099500329806409455505670813612783655448026565835144692870475,69726994851541249503571704287291359469605099500329806409455505670813531762963013088534688103663775052,571203541823825915933259401521490816734561763694905957634300077668431936879500161753530915654397790891341,571203541823825915933259401521490816734561763694905942660849937007914086501093084531118402236812523318606,8511596051213531433541467808507246028401877935154824594564497864120984550982526973296049047842127,38332820804573445352040538253427120297488629499401580399113015695303428927480279974983694596418424397503173602640,8511596051213531433541467808507246028401877935154824594564497864526662458453534765009806033005905,38332820804573445352040538253427120297488629499401581001960047435323228831537071573955045831873623286662199094610,571203541823825915933259401521490816734561763694905954641144724420188607821880281746866190713319931882835,145734091134719382992751502349520030712683315211195433401461531136634391581935692984162020640715550036,69726994851541249503571704287291359464668184044788323079118490317812763004811715213175559485562924373,42724575324255068993270961610554859791736580292863648139956299872274221676840404382735123533507525089521470064345644072545622,126832664776050022744260248668599814599780409561914572038717536110532276165280975179328855,571203541823825915933259401521490816734561763694905957634300033072387387241780536078377269671946767936856,175401428183083481921464366653289968014589962923353,69726994851541249503571704287291359464668184044788324906530765755241887184845444175060347944052043098,4679299414620781903325261017264052770689529968188669604940185870928997476284666151554066593278710703984848219,69726994851541249503571704287291359469605099500329806409455505670813531753060701700071260533645487452,17756431249282410461694938912491495122316182743204807354375273381570731782638042478162858284789085,1175935716638198751792160769002720537373328554232235794145572950416047760274324706788844403384287490059614,69726994851541249503571704287291359464668184044788323078806236324902116456365640408510228458306121055,141359589685153359144006497895284787981976976349409008528743919654808773028526135261450885879916768608,38332820804573445352040538253427120297488629499401580398794241652276499011092560778449401175812839032734091423073,21073691100041133442183336789082477490357391739601459271190505058126996952296416247162575098473530276688042076054191425564002,1356792792903543783477529088729314455074877730591075457495708256608032681533929252133653294435,9835093268907250467703133258456870292952405235317284413608220352155661790479635482227876472189666483270430052,239227959023436568016268271004931012070995244100077054110315026361347169101385434405547368,2971919790527115911181183628573761718242699500652704695718662005002109513777851760,109644487566905346194903040542075473646409217349653758305133767226004220487017746556453432525626387923,696981374021346674534600306441713573473767,898207642148088596028645982325397286651483743160961630839707949309336042065406011894121117719948813250045,2183392574718126186063868605069086234815999]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 2108700544568504390233618105199926587177505856896091273442216172865453228286308828427172348484446592903443834734547672143579467587090526128317272831201480184257387759339441866132507484546686526611606923384669684724054332986682321238440466314448205772343000710966203770212515582293996247927977313008410305796648245785826081507560535442213668863309916349042675154160116281449151334395118421007829016459281695421616012642385292559341404203546906646567400861604781598159559747348416106047967251053414617423113480718754220955801242926719591020652084546637250979980849682825971082363918249900877472814497940349031673619014444004138068264857333615354414733787401333494160482454252359817418901112800259094386467936028109876800295798829415755054072137628489469778849958271439007977213496959547713786034541530804244523732261207625179210090362290783411061125468110441874828799254608514112221248302333572979443861998593314366845708295835090821606218408638283711693736557686896161573934172634785463660876908851113088912523588845170591406881825648386069743748235037250437886638522580474296591583959780521197433891839826098224698390705538641320777448817441609087344757048124500219516909514579274463940205336065807482356749401224261650559564686984119409919811004381588385079541612434466768475080705695205296818431733402503517423658013730812131021207039483893951649231195372629303247511725749325892662489893424695600238026706441446199006192308273258377724835297642982644187296813918541744201558926726644266192837444365549036219763814226950400393873145573063913312813218695686567040739894448597559335446231659993280012144828501567145420772929748729281240537656796333651985521322768813934496096728048146998948910140762438478931786656441939856564574575246800887837794420521250004323007602230576792621256783791536412498591444589544718145843957875769616205322016296655585258573821972348657450013117026878423535682775913991130424216366750041013356389923387782132799750373546746357182707433127526358687127218807219275301890854488239456515600882209971791312411816087702396749041469093216070661200140778321620518387219412275341535878616773545381203446239920453978235006718545383139886700246316106593538010568188516915711586891842993610145074640068304642414356690559456540437380564870244834761901398937312311067530740521332745207248097102565717820713114554984039694490621444564596241806902379677409193013869793700898828278291016924415534358440418163776458927141269775397494159244554092394173034038846601812457509098403347931967138167318974838008893770386006750250223617361401198669805700725081095567642883761198546376582733739920509941859046996156676999730810325775270796656911803011474585268036260566481163786274138678336368336552200016263521330524471443033132140040495382918671095061607245492231685988447770024341633160120815306449083324176857377088822450136407045058792591563864874109019886622284250573181326004588479733305141701812185553702258702463087346265132264601313115424853153153469018090756644538479909727022651068573984798401607833721029618590884338632041118407272452254272881681716445580893224855869757775500269098017459095408511449786199872256219278788067781679982494579894823844)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [69726994851541249503571704287291359464668184044788324906530711294774704846347327333559056463722294902,69726994851541249503571704287291359464668184044788324906530711306073791877341827819020055734711856759,571203541823825915933259401521490816734561763694905942660849937100470890303588346593156295458253476835175,24345959509686140585095252131715266182689032437349003368351211513880320464100584959852,69726994851541249503571704287291359464668184044788324906530711294774623716708912727003483455052951405,571203541823825915933259401521490816734561763694905957634300077711990074012169819515648222904557691318133,4679299414620781903325261017264052770689529968188669604940186236304406809010395702475274772349465617699549047,106067228877151385419309278831504256482633162117932760737066872,8511596051213531433541467808507246028401877935154824773090246821539151839218733860777675913801662,8511596051213531433541467808507246028401877935154824817691737219330644101021914281620442502508491,8511596051213531433541467808507246028401877935154824817691737218519288295753961766409357561540557,1039013190695334286053647019390967343435459669642728544909477375522135811719255760144259198926,1039013189845401786320979957093169681201401115131204174141174704884298284142284441579124010988,16575283940783224301417404504421190556119405081140445283343961874924703323279750967277,38332820804573445352040538253427120297488629499401580399113015695303428927480279974983694596418550507090175176686,291097237868835848964963630905221054146831277715510083134189745916057127071924746822829209026944845845993001930112785257062313971,271179793743933992605226861514478858228,175401428183083482408301623105602656685133379579893,371894766299277471011235485566382674909932313819479304470095805010007353428455173037788841463516021171253075087831031,314022468031065670613163156737975982657573550138126873870825977111076960743514058188956963573631257934630171946627071]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 190926743631561844749765629713968418945126392204522122120664540340549889146089294115019721763868773413245930267623751223483861418207739826388480640469117541683361096172691977161413528911951025135562043865633366584266060435225757163535660816878317350484873917295459124844817617345849125584472024345244333528657992912018194940155452835982788459247159773103634429596538541233051350326571875248340637679671858305273752591296466775868820062291269904071946490456615274186038742550132197394705006261012180869755992153893521137511627089630723160534680378534822654186032102592336931853317469901785565543751237824305677054199883030495722011774912889035660563859924330445536937841219630265122208835394115931552092470100731411784155314043059541994864072041877377358139498229054672610950308047003987772926184232084818780342593519459776129958916950804926620335518254150115909026307101883717872445703573953006383142506230935429873504654064987152138274786602736636416517840096680628890004549529537135807234187247339106315121935599547123909593799653572339968417625777013552260243010018564514067488767260546826584615653902619852552710669568869094617715841368400160852532087302373217849447636579033502068475049284343485940118957673255282101591454899144757753295702761204966298419526198437745901509705703006837038399755170303594336334978194938345848019404726859735230191871354760763093964485377455350962898651277591648570843684039735312608863913450133391578515948937931086597810740634990191095310829329929518741806577087267353571753005300819312464617765078917021846518828996879922729195329041990398916796019851040090078104487916602672723343408937657637494160733023983228250635938506767598025121622419482995671590809357533605348787820152875510965554622569286653939706695088425099723022639364273596360546641176196306536592538757722655784781609539502498385916183301369877274616433430989069653531834553021409647827475577069934314831042189307230906150910624897665285327846167763635768237172453736826938281209071150576147625565814084203093848757217950932189741254826694997816897596128858212991194038202372585670000099123474908509448899746943760343378477678761105098085849009358729938027779845205349751146191131685916933941008446862925394777078751839628896682772150821320445381390308821505148848571195029323085634472263833832461087849412607417722032085824701480839020980446272746836247301412221613694925195593736529895853749700442737718850561427651102798730474514475874176145723788059518837473486764492793267259086927349778928538843914487409888966587956183477433909055861649935382327552337626894333853613074261719456374863620907609978013690147264393462950142639498940785419323645020224631003123716469753244038209866066631442223571449719131401534758281507361024715259800689970774183038309284088426934096629052521529029223679266862553260526218822339349559500401206038605412722175122351743740546068)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [7387815280415060154270841510026186832458262745965438868915103176962116,571203541823825928366947551437641062664831083808289144943665477563727729992756586348185262763765882007734,69726994851541251021355899559789946639437359023312718205153226771489094573885593330725518194335920311,571203541823825928366947551437641062664831084210121735723028463336153187287784856766487610513283841372344,571203541823825915933259401521492252378685027544695520227479512576926102029411683010848701970009169178809,571203541823825915933259401521492252378685027544695520227479378614561898427756024034468618357960505143482,571203541823825915933259401521492252378685027544695520227479512587834411739119502958594002406284170735803,1039013189845401786320979957093172292622848594955386070482708198598038225456787421389559804092,571203541823825928366947551437640510498150229859454323117260009859752169591959445396000988923635089649853,4679299414620782005182034341377155585350296246785830931006667298114674457933585338882680671626671154280902846,69726994851541249503571704287291534714194949651452089871518489743095178829121753660323424363004145855,8511596051213531433541467808507267421166375689874522689394346892467663293393962196729713628655808,4679299414620782005193970524032054480960054239676023353554849800495265296271367563182831884361064272699175105,8511596051213531433541467808507267421166375689874522689394346892467663293393962286821500069720258,4679299414620782005182034159155603397593299203134666761459643995091651256019860893764668864260425429251371203,21073691100041133900956984141648840459864039369367851796247269210497959179572383186567752244200755035746581743483733118398660,8511596051213531433541467808507267421166375689874522689394346892467663293393962196745109475799237,69726994851541249503571704287291534714194949651452089871518478851400981367521091086528387820097220806,8511596051213531626244836911174060457550841346556800234598158878752824804252436615248910657630407,1039013189845401786320980037976305111313487214567865729943212057927695834415170244639807615176,9101175952629596184528894055153086580819386517363382899587494637630134364571973956568516330744165428277391561,69726994851541251021355902275102668782328013282782209816842387342804301397543945078582572558611230922,69726994851541249503571704287291534714194949651452089871518478851400981367521090348496471093189652683,571203541823825928366947551437641062664831084812625428594037447954704557490428659597678816754731355058380,8511596051213531433541467808507267421166375689874522689394345562915129142941264524121944094781645,69726994851541249503571704287291534714194949651452089871518489743095178829121752922291509835925139662,571203541823825928366947551437641062664831083808264625015011623341993996440322181401247362937810944372943,571203541823825927869624315029665107534425193940593031447415891246418991542589130122959926869738530123984,69726994851541251021355902275102668782328013062096863429106214488682545042452749520801262243416223954,126832664776050025284237733640347347323907456066096745994713803022744134043476479466123477,9633265390700124174681381019670286642162307516270475625655507425012002873289123473315600311610324241484984536,408834147108397295273581492264314554886257484557811344136201904338583988151131457130896313222868358874790490340962521,2572472058110489922141520604136038150077235607583504604856090561102504552214637158492423217618816058808578997137658982623,21073691100041133442183336789082424524437946192871012528441134443034953240122674232984335833699994610353973051917323556991203,69726994851541249503571704287291359464668184044788324906530771198430205375811724346574334642616381669,38944762048523317050809772762214643,8511596051213531433541467808507246028401877935154824594618956337623628296485805079733344663613685,8511596051213531603996471410538295046932290865205485719698134194531262875862268249687308659437863,247185130998688381320017001285106261260138711490529937105375870398959385129056117559767428,99835439910046244498319848297443735324319995361105010961265030,612000741558567527982986336418134828451029650243962207609363823127744167389779558168991504389232215999218650919842213,2024940593141255219773579274527590491899759363713502547704362324194346201427808132854681022944,2024940593141255219773579274527590491899759363713502547704362324194344991911638664671272219135]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 4544854450359084795132248475403673330703445947036753050672935526107506548070030002054527142737949256929783515342459684507790226779534634025053566446348131231053149294091201975840789747806891368727748022875310459390421972573220240315635448488966279372451531815675611797664452634142403307346291169869618582524644200772997643741764574225290922153297131467473159149036341968680293517820981367726042929423541945203956717541950649333451210664415454326497154553441128829565880986337506514165594575721466128473360222969490987171050527663462808909962130312482727379832852331156474569642033025731872896714877452828507858636006766899439982871036389745348476041621173463153891677575333176522012167374289876124035364280330636111270877183177421824905845787756049467661102222265959236099654415545498797156665746505477848670766051904133523344075696579187859886661705427800075763804165811578646511096349591183874521383003949994460946352494555186226034136496219449026606646450738075380062847480291256341458699322135948122536999759548644225135282552427653543013025281460054596570680715859131904430713927119826575393625205043247175758073816145598893107588332156620592673369266250657273399077966968475980771848315597314408497488678566675846972910998057853303152639207815207333278183892300011291023198779815289667956505723755820065479804439418028434366400904792302124577988764421187607749651684319068882961258733443322769232950504994134417435224632576249331503219885617649173946264691797438588920871953242832365731480823796638527589367361695169031769041047062591278097060307700300133460211092386368536696461416530485957873291630372697755550148363564569130915374301046343024700256923430242399690375162549822542451436338953154181731548301170122454330526476340641025584055353149757406674378707033133667891876978600215545235603408003764319518283073622798713704000882042291405666446353246749266012415270029661086971876392942067845648913990103844665433665096405795341452667175168645511394430403124360217269499141212005676030013169077017371095626718961483158712299872385350891973305706687541694744415920571934677726142082362168457174476064236925102176112624215544392349399349642303977238854384562092696371355314699368480705599620440566886763330030870333566435926815821738051085322480664664312107009328462451198406193789964697787315233857210025169348719648648069639342459275714601762240413122087169516458148885865390103168139918080194914349029076374741819926824081974863144732672603780751477617222536134280604474431886517982437225358132557766590738563177708730292995580278268215311351421121026761593371597165449668002296167941042651703571381692041412035984218518582212604625970715586389743303411114007568038575667619593732794713228255151983907089523748354203282928837795417807279478993821054764299407691656731198455151237152201833656679412842356951163811000223825835111877853786578219271015476238751034408328350475594191213589034641642906757364925928160971806346720)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [49906512098193029208099008981597097210449192329172169282491538461045050772335245445372011364226567788507670098478,69726994851541249503579131265148843796592818062565986064984016689325315839059081749610228290863346223,1075147476780029195331033836478263905049318967101842343047594001300154653313444379227103672908038947058230,70000534789114558426235760064631569323968199211553513699355836308548892879513769549007788022035493431,573444380992426461633076873629888531591187931776736372933983116016400991919424654867651409837952107393592,573444380992426462627966180060990032035817360808730992998225718465977944240509085205187766898669509521977,573444380992426461633076873629887758595592151104260553237921421639607058622047858784346801189656457228859,69726994908583730371649804366796392046684484666091999585906169670272897303452850146771560420685754940,70000534789114558304781899020728126912233050839930072416715296968504090865066550242010662473975312957,70000534789114558304818954300523165379004454193516500359277067661947948297108325258101617494792974910,8511596058176724861827752964243225871758382974277856209987506644368062599520709288686391822234175,1039013190695371341334988372571942870958337202820404480293110501781803016901976723787138314816,70000534789114558304818954300523165375709829419210702996312686901246525630178061113304751775556940353,8511596058176482028216224858537300842164493312164577550595849808795144694959811174671265403351618,573444380992426462627966180060989259040226520265586800305569143439127269716304202121893588695956444000835,8511596058176724861827750313864783977383954413149531915911711121674496795402099385907092857664068,70000534789114558244073496138784521392488644603921066083055865598622721741415138632982949531477979717,8511596058176724861827753074671165774902846252027907851450731326235301171511028537706916054413894,70000534789114557879823078845687324999308864598691575025910206482413264129904228502329747759851221575,8511596058176482028216222097730919044645601473286201615056829604234340318850882022871442206601800,573444380992426457156742594405599738616640343643400596742122942824392252866238146682712003186704028643913,1039013190695334286055193010572649434060122716824800812337134137158528554684483279815912305226,70000534789114558001239884610568630178594442507987797050975578171682797854117541340207302856759423563,69726994908580248805438084683198913144869569055741216054831512463222449257551363653197086479121232460,9780049302123488751424473556969620206373287675577245617574713110732858500144277276225638949256285201398608464,646496285394509398821337177136356097930148020026503940809383223485259414376757459918691501629597012374551658571608659,33103031854803417739423852861370964,30830530399284352993549892046992113,2107453726481108076556416706875521688799038050726452477520425345837198736536772487372525379347686989949088788951636375205981471224699,7890206442548036956797989591221484915711166358952870116081969475330998869996568703384499354367668141307311022,571203541823825915933259401521492252540454580976726864096938717292295615004156570953629361034158944662447,38944762012251852897356971795592112,1039013189845401808034978620983938099433228590957564411022888325105565015582441627193811514290,4418382173257699847059352334229276992523367667107161875742974211000692514912133712172797360548784090810068389174043587510,571203541823825927869624307617160709321212329557359621663667563257762235874260757293868859662857482122167,69726994908579254037429865627692734660005807639646004810982117347744288224831058391827578588361765816,1039013189845401786320979957093169681201401115131204185044832278727484063298297379213767979962,126832664776050024621670084348453223730170893287502302559407331784822081366758808914867132,571203541823825928368040354567089326307021721946672659729281280497533762340573491308593007256787310719934,131243588474137588948081516319228988286938087276463935994315369557420149357796815849341048045074232255,69726994851541250596397082100724367115536437113245659474373407504677508240809522356323108396774568898,571203541823825915933684501162940872136699272341075033320237015152846327319265606243452770822385549030375,1039013190695334286053647019390966339050076298855984636681653150050504609397417010271950582761,2661936219285555916165135242017290007877631797897163274367375767893220235040030622485674158244879726554917844886158778946241882600432,173312929573668210340015667007493910408399273605595318013599763527466966954496490027865970693169707549214613529281875040687731711]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 335227962015073066992861105419721345572847909970507942420062849977402166636721898374705886703183261890468721170878269601035121768529043897410056974013314006571627908989683588268197669881243469749935266165996161138284490933274598531701303255720700721429113352609705411558694332327403939501014464965860246451740601370856246254712067564879293790555392757601483493837953648346311795212542635059786312199802381395147148271689710136670576937240701313408505294381675237967073713866918954423248637181013517252243142125995137922560366349113762537107261654666572329385668150634068467194876349304593400287931083239622734867767926876279710974810462785329866073060207418736082293567446830967342848485185512840274191705116461263807170737567560135965767076325195954240186124957636580588132563987641846793689351077357508352193372075379683996332896553874480154878609217271546665622459148631947027643685256271553530554862139856698253000267295455122111254610894544775710737904009975321125040118438079948438077820268971613922645619781081776178061092616091381186761831585745395426726790889697488567114866424352767344410381563327787039917029570543002374469491137669515507996803313711162302980003243883517726033788624928419479116470805035405677526476722720383325518046611161001095054102086745023584211687972439077258568400827549763949357901997802739020527264718235337668157336505746416274439712454898656506122201542085035043196749143526215649498576050534207473482229075531792343774737369383112631757450373646573454304157820555809354345866303331352020508639449656059159871982804652809071935254566121861379930157611845568820930897252098774559092800821774459416859750442658710943739011838433923931797381267549526370911548094937687246325564828579948074567137592407231139651351258457902988201585042282050955035863207322306995962217054077182895485487616105989762138804401791503172085447399301572986646716222910015253595205644113494141446124846430406576838984865192830112328776690209080282603378838433604555301463644858063954869141260044996660232990379551596386886815511844714836782679821655231472910846162033227005699607584963724789519771913834482633742479150545681970099487388383851834623928723026888940865246181929319555058656421019486221883121321303293345270999004423125972621917468388450148877354931421896823463324084909765094949544558951112115683838190473188452122799730642618093376542383873598135235053572886650984233878179229018922513847457679678281340460106047741665201659022873483590175578159235614391262979166802881796025511143827864396536451345680773934541400041003497428078115962784895195487681988353582657605648747345861313527201470509725511586037719957543993825774208912514386870167900059360400724278309422909773924297345966661549848934635590429796324316899929454241804488847449369836387593844726120076376375303981256794521563227793031713135488030708988838610649541693846760292473377873801322349896573455583530076976233618922060938571984117247794014480595123715224898)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [324943386143256337422501851638287773398350198918705355232844280831378279565644776361048210072647775645493993312458599183696376844,69726994851541249503571704287291359464668184044788324906530711294774704846347327333559076254931596387,131243555083038891640821503195954076056323124072172867025271736896692561304812497232904135694925018244,314022468031065664323916089372074969491850049753845776959971673500151389561202398047870796617557059645046284592723132,172635677632756224305119032298076700149882070673928730728652807532995735814718951694632969236675272757096352657421581508136776899,70000534789114558304781899018077721485712654629862043726046157929548611770302669749533218837325001956,126832664776050022744354638101419147588225298225520850046695235613664611111537981131961678,36541956938209240966414832804239251042351003579729,103082702001450650467487709827339841198853943090492689704373734506467639238912926189082730425707771220,69726694535407301195489071589955432780084486909614339879176659976599894449292011181324319289182041436,271179793743935201826572683689021158749,91601059746020720202099003817708104476584762132545955321460066,35534330794535626094355911975734991961283114955506601945091521718268692269522063821146143680046958444434547684691211563677027,8511596058176178471342429021424475781904416705758965757202428773398961357265586994070432258307434,19807769468527033881746061983839205218511304283488370953779288932869306326793624707181831869610090895307609181864390434945861193690101101,141579090510109617855786768543780975982,5215402261261605101717646680975935033170969274031207048334509261752224325786182175618205827900882718980449103883955975535,15482414096095634748881903033533878539135451744352239474085299556571185518090262984048,362234345463195411871219212359812167025,109485920247027846831139769272137231551908702872393849461192050,1039013189845401786320979957093172292622848594955386070482708198598038225456697329604729353588,8511596051213531433542374422015239721263771736153074470823244224771156718635141815126969787987317,8511596051213531433541467808507267421166375689874522689394352873993901817043561622958663639610746,751328036544107941889818901627442394320472415477773691,26936277996459205673998927826138492,141359589685153359144006497895284787981976976349409008528609989942424002112412526760961579264541570430,4679299418448537592406400872133233378307571374341323704675721930281354542175337200864215807329660891721479559,1463471478248156025361611295066067161720638825939106699352418153016252661862056239486180616221282360336771525924728880941494494653594912176584078,571203542524761869131430172360116046772563674058771080519622708224100760297285260784101551298756185535948,8511596058176178471351476382850796249498568337189043062393165482020045774181832357483254101685710,4679299418448537592411872459850710534774919289087011632735276958915988618757076703782601638995421817221527039]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 53074647571029995953414525723174462073972142514285615846031796981010956302362778841788836600630240019626981979623846484357714793791140027367168191067488754457037810645993580745828426325126419801905309642628997118798657036946252822373834341043151842085963299047468906400520943982276017153592867403028262987378640279496728055344768824990295232596240012707473228621090597547345847277406485180316692140343827669573972514084985266393915310546855578677972268241806743458471608963643834222980386521699123636225233859403342923573074506644719708668077640378494237785868968458677369828057610547255568998830369718555691334843245152552250642910684726402170202240798263311360799533006063384330928119324156812227717353700456309270062245420966916145509505856133371347007736245716380056064653238320032817751827218330378964371015073667223716460812812098125248894743172928807380586729796264649083070159731838676632366751355372174797724608618175062231004542207685721096083051326293914676359335216525655126476366667236592749513183007395823880195148517845490440044760921340048003629281424438687553011642374080718251332180970229713380303343427029855379220322378011756412025635761721788037031668710607153331462957249886939884095919050011228737582775016061036185169633905754778964483660679756928373975663324398908677711728554398885116564274138148695433725149607211901029270092286014112016546989536645952805858015689743507599898413291570852692539844655126703577825964266106318009660694783421110926766936027134993991408592490555188064748305689293580320855765511443323671223287672598812792954377186725221783774604584221554581708475440797475255843934349531392545597055196986854207779964204288450142521235782079525079826126926151557853281801499676691102133260396565472254541789176634206933269522848278924641164672618657525925726575458487811444422831602823197582353763153127939990830825567926710332665939806764845325415754865242098721400850734426462321561169669234143596001947786739204093904407390054768660176796732614330917860190448609417491630631503100386656480075150582052979875662837343983087285435189092179800180458884386280927397059910803116313607426028013137101411231132007596971427385076020707726278868259703499440633932115370418378830654603488709084041909987588811519437706893621904243179042628492832146790909157457765100575494166955762276088536014054704778134926040464965036313240514124185894001847607808850327264065936995443344452781882028995054599669337074189100545544159971161265440091903339368159057240281715893181045350906517915786051199407897170600526896063733664902018632452734588502595492162260100755464170684177616384224676885337611981998500306257987660432527926418802750325456257051885521960529744691383161858120256188068937114558748344785794105040282146496591051169964984584562479686232251898863508908898361515949469204871402382413577007098689262722077834412925067191073368976594207273271466009132316345182059278457446260553881475531181953)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [39665930599475130757981281516099846839891691890203378487864786934174156956163787752327757450831997959911965974228309563782666,69726994937104720352957784711928228365791464118502329164993006375012299840977204685559271397162858079,197324131149008613939504771429780394496320998913822,39667958171318604430005816723284544046191143442592077279825628568192344003426144229254972342184351107599962815497448395487112,7486550686133417239830064935686479343790692341137718112588020729600608193044292886787877456049328323922343818,8511596061658291058710667079092801314183185037817299434451497471706119784612264685939867613509609,8511596051213531433541467808507246028401877935154824773090246821539171651097131902808424896903146,1158584938632920108883363079037233151530282299346634445640380850812488961020325919724188325916566175917712716209435979677119487568081338073462769,17263833933490674321365017770751752420011283223747815120289701223447346509934165099328376371312891125887350199006173374836013318350682101,2868517368893374029112004892988336786696738334538844105205246920825874938297573988258316344901217789991291958780248097226076989675538042334264008104280927310429906589038591]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 8888201003900639297569986506195636855543583840176182375534063821190995849717145362787870299897199228783647626728906414371708665000726524073277487479272598902438240476311147823837581569886809946209804588535608485731295565821072602480878609223765410661726708281991132856045613878841197752416007567478847642491472745136352083499646789870755000906314940939082461082817967523246472001596935116161269641152777231120920494768835310237328469415733709519533643451494888619070167125049767670189628458573195409637828053019695217101962744677666299544043639178818549443168830344833276589465273505418519055608454155148380986641859980017225709215100988914750938446441702441487193380511398458066810986655385707551954887214701865219223424486734664664248094382494651279681946387343103740363736066141583003120973330399948512872981883527200941911770648383304765997923151012860993919228528781394414397591395408533829299063471992095966215243352895065693291490276355573805294366812340312776835981208259126035500446094045559090447833721894870755435363329604863107408299681926743197704933244925322272950769264004167936169361118139205062257294660463982134322192972473667253964655450562979619021154725454117615535155377738007392181658867098716704574052849174204373374188773029705011676327703781142699170732080603441092633949517669493015861932940429546192354644877347722301694434832748654288164977568621137748731617898695931538972955515844623186428340383903467465783148902994439465883180586109658330582079458991286665996120919208610671049983121955819059773032310837114652577730074927815913309180355858519372262033986703029273054874182377843249073175516449278659556668306796863248114814734969403617339487840922912638089469338463867003070625101494587196995730019201413316114944643848625278425280765397457376409552208920210540701120053854012761521667444409560281396484846555811945444183926753277136008154059304935222948009867260718561592984386630415564878296008446532945316055426752622202312875384832931548294535377016568661376825681909604263482202123320430670961383850914953525362448342283299531224862380170521665961748349997060224341949387934100602414646233112849176795464151852738913601027733462356456900458048018365777135794538827016025912533758599362814822863535287388758727897024244204074126368388439971599918533902961485636059380561558063369080415384432573199776166113335658068045200232182460698058650827183822300049596979282307502305909190453572951301112531717599747225839955536064722218960920714487917793838973640513223918835183428782061703166821460015556313087290584883377790376221317653163308772188208460026845354234455589912435899253210283334960340988429126503286595385266161595120461987261793025434280746403745418272579671078708437401556706978715959208889634476254259398432184468251346975946066369996)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [350160811632491946913086534788615330407316691227886243311187368264875124519791266106213574690557892175081495845317027677812478623476932755036258069611957306648302827520,851193783746783342469072272206825539839691526166953502803371372306285053252673803035468972162406145964034,314022468287942000288456315129349477534377589879662242572687351727602620266258173692012843719876277576084431267018866,1419779519067489964328453217969215828758736196145961158721270784630721355196362807098372641593908505166248608595963269160512061028539,8511596061658291058710667079092801314183528334778116353148560348512243618423644756210623885457671,8511596061658291058710668956502636994036594168207783160039227992395925350333125974313608794978644,1841225312573712603725225384165983742303498413704754190415587727347689512299586151029534580010882477130716110234616769750143735019869,66690994190037801913490770088073266058442424639198151212906850,3298128575378935338987744049509,11374692329613059329789350539428828340695087541,8511596061658291058710667079092801314183185037817299434451497471706000935114938371745702249347565,21073691117279812537261653835185312593862898699756210246375244846796220672283246711220964497143580096618929479453888661797375]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 1533072646228143806750692810759068442486474880480222396753930204874453878060698155063117334314228178676021395370603974202109349035238354926494587777009809333108983246931416821129727409915662204062251828650776192187471972735470636556600097270173987617451984454862712572657009510435876607610176891787562795546148851490193397901483788756678247263464123685771835376902518143308078047002987564080605016457366307559516965724234439911306325436018124046983152969692773900267556501267499425147366731238003647672118902965772198183931729752166581669418725904382859671535364558106074808077088024889511308118154192602019863978927806108278321622257009987847369031311894124149675743031092301568425480964656172040625862115562369082305159694453510673551031714672937222590084492410839828791625657906321082485649579763291061842350206806989433371489292181209462390043919853100560862175826621063551220227424407002933754337562390092563397111398110180372803506208664081653719754071599423277421709966651456414415726052769584576688652256443366224296385908172702467347735553084663380257430723273930422784514969847228676991123148565493545593462965398826728849213671967016093508067875658756458935288493087747709132085389499217744063679692770937358068563231614793917770862801769567402386224754229010608354537608316504558989162268636183332968014396703208666876358573959609784563883962393623926130618968625524999916547362354531045515325715141394105965345663318999676796314939074489140029701432947686368980438097503865294320450732656528056499072441187047990730052863318512842851585771711736493942245763917840666065767026009141493957598677915873197535268860567887444865250809145176332402651101231757247213646526615278862868143192973502507200548896568762288058025861098215738757251658199315489963613580535022141476804092308580072561036742786552012516030404523886980037080908205616632542356795396371610817711327355636725597831338653672021436992148882429539266684479376921672916911106784471408015930731306130040329011970787146563026558050890935904806473667818913111822238909443657364823449455898882096778882795035197893268203511460950816873136593597929150096497087273389205812811021689814731414780521621421874310036202391816811452598738688804705367914694305494320005110813593204273434754502827433351241403426655336294220730104573994830427636149780672375523878745366219900578880143792352459971358315199286747389832909229829023226696183450031552244351833812432159657438952402933601755469908433319739133592136562495921550698111988235828288262348930439029842780009974440166043945540965535955296556883662689913465378753076172553169304097732871861688402801571798554938024657720252207820981394578938592885814886061518446457917777847606188906777188140136634145534532473445939683652382601911911181844656676564271372614603926347939182902043351388867744198134337448)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [15482503024420168792023956136303688305637257026600899907069996013698225220245600189270,8511596051213531433541467808507246028401877935154824817691737218600398122290170406094189598194519,8511596058176178471365950394005460773926171413354312132177761353296958642566970478253751176117080,84217664500197172619774883546204539921879517228928654722625593165943536777107040087532486600811461465,8511596051213531566943003186123579970158133856966635749243604172871185409448504095218154617289562,3564774379483410239459871870884369513578873741094299739645683874477483965452663647,1580432800146198529830725433074623290863464470886562656,314022468287964399650423445889431263097665282875608240502902060333500691703638607454608679767752600217903610994998114,38332820804573445352040538253427120297488629499401580399113015697861636633967245983535203109556414843383344905059,4679299414620781903325261017264052770689529968188669482274685144735147274640101494943844523230447437443349349,38483200975584932143333668434911972147837334449569036816723897211381965145314522324327370151084816076339018840939,69726994908579254037303883834602602042544447204498242483145400225973340449521472139600010110411324415]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 1315669532680418314409461446540424116661713912985454664437283957977165749900819188540485822810272015624211589255677851791714021864180616447481702617734993584033712036278933417184266603411370230399568712027539608868665657140402291486222808415619632548935109518362188365105798333973179775351584021269954886517081217961517452768136925348261144731986877338957090244312605212217085151684699329907030658267550007800828611313570722913327679140180214110526652303992744526562407878413428269954251696276844006076552197012538214614379743827364437865596964584151322274439254819621604801339680304376872959117945570752614985681355909606487965026231690563837323369596349960054085774453125198547597479051153974064310959859493416781624812238935512735668110560293654516328581053982083930203363194788252709431411954168480119154084946484250672553839891312475268794859147873316657439654802509081327341452376803622508896382837307191853092022261197526835810141963927067933539678221126326214651468066009298095778173657178506947567716285646214691170656143321370334151225057984311743954746161281749903038973219502446786217205543396298862279423015171637713443410588269483569484718530243470890888001849423469585022158601438237824822883159369812950504747214895920645283317838349834480922847684844643343268831247810772745593741254255017714727497274983052826817320993979901109683052585450448187370454438034743093041239590752197652532695885867374702224900641290310810301130709201405408092555337605405201550344286045169738766443614643508370568696529540315582293841420485851547464684406463517886516311206159911703525256463393367513159347208226729581156522119030775626036443204619424078670869360013674632014359609578599942036513690395066911755498116469046604967584142149092541532166297577730239040836647378243448799088544034978206001325119095838069887720600061780650172588066847465566695249421407112035293967611377603044170787765978179906264707727253656750951051664817057584179037823380250266623182323790940937026145199541318682718866113574881843702220313375825023365977777073276816499600313060942215920802545211395763034797858483446566350394013206823873684898461809349479106679372879223833227352983239350144735206442114021433219082544385854024590242774470178024519986737768863199984006022879235093718634510752438435310342731969308288087020022795063799161479297746695408774833305614622069218797841588844121168784912840207510411974431485533292231402578571488164991393985780689790598753237357920169903197087540937447456297068641336631786054335804923440919553511752119268707720994625668948755181072326912812422922006597719616117736429043129172616041385198324474534674362532176813114400233786242969834131071031095610734951177415368239320088505763790621810950597269806149451899258906773252051012214590524248214793458236327178782414657667381931526461723778584984483244575691287358631162966388)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [1889953982473165135745111833044883826371735476879992664437254339676140122815970746]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 443 s22 15360 (Replay.Compact.unpack 443 15360 159739897483049645453488669937227315374465667932169315560349411872591865521638956078240598836933797990183775711136652162868123480803829334765135527166554380094131904160200953054165931636836433167413637562260086078426902571813338979345574096471294188339034269562633759403075876396819379439696427164700755779634448304531633439751805787292675683972680825600476168081553741663436403035334195969614727737291448528326764825379759315089118602296732213278065361468570325076989984320863525094268763477738033591001099535231876748210015056380049245179464335783883409199179487346468313539295341732185778128431473703976929093362427286091860387440571243120677411059068782382797943001876771564563430101055386830790568271117401054108124067140452768611311704742552253150121083412264783283508351344995572588717029251082431806376970682904723362545537437266979025793988241064547138165720766739482152367565989193816675666565687948073701320913542234938367837953880700950374197609440218134604155206597487865890080588615935646206284073007063829319100762528985849338735216432298723030577097203741909956314632841283472552520409354166886179447752771924409469461527861884706750653436154843837412911089618008956666169765157221258293390242693501647077065557412058248944540699074629882707282816808992122229637996110953936289760275495165415061704129196040051020420337798966866481625139464035320176265556849226109144467667227090912230765685347047718646456061486041521411580161713907939745822179706235142316386666923325935027392459260664214694836712525780334738403858824088915328332695325745038714832561535195068673716570007357381227795054064401009512669146475618555514518150078126797909580439361817044254625601766292080274277341799735612787452336360639418269356834355997913090309260341527154144698889001068107599323258829089827774316005264146277657082027221613155013720879801192518999002941332230986959279662697383518978171409581794783636654881383737375004655826470406490783146748968606598181400373002437559920389537432521801257776362971972672566781295114915920806868941573935915975922524242573973292803068604828439517809550526976966917248320270331252445372637510206977388297766563330997405033113093673366012007061020203272116804335747169712447974813872837553898286816490319528829427793318345497577787822656946407689630601557704581538690787599655423887021435581514683703632087521545815353060372506619120924951689515142695412330316439501)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 61514547676923695490290755669541031953355888890159835555831420531514901004296 := by
  have h := step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))))))))) 15802
  rw [show get s23 15802 = 61514547676923695490290755669541031953355888890159835555831420531514901004296 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 61514547676923695490290755669541031953355888890159835555831420531514901004296)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = true)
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
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 61514547676923695490290755669541031953355888890159835555831420531514901004296 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (61514547676923695490290755669541031953355888890159835555831420531514901004296 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=41 ∨ z.val=45 ∨ z.val=77 ∨ z.val=99 ∨ z.val=112 ∨ z.val=121 ∨ z.val=123 ∨ z.val=125 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=173 ∨ z.val=183 ∨ z.val=225 ∨ z.val=227 ∨ z.val=251 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b38,b49,b56,b60,b61,b62,b65,b76,b77,b86,b91,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1.H2 := by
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
  have b20 : total t p u 20 = true := by
    have eq : total t p u 20 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact eq.mpr (j9.mpr trivial)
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
