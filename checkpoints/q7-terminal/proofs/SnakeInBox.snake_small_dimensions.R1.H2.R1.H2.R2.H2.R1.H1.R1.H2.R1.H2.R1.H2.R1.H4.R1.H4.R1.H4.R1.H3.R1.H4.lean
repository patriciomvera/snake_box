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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (leaf 4334095)))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (leaf 4399639))) (.fork (.fork (leaf 11545476112387) (leaf 37933755179011)) (.fork (leaf 37934560485379) (leaf 37935634227203))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 18, 34] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 8246941245443) (leaf 21441080778755)) (.fork (leaf 39033266823171) (leaf 21441483431939))) (.fork (.fork (leaf 39033669476355) (leaf 39035280089091)) (.fork (leaf 22541129293831) (leaf 40133315338247)))) (.fork (.fork (.fork (leaf 22541666164743) (leaf 40133852209159)) (.fork (leaf 40134925950983) (leaf 22541129293829))) (.fork (.fork (leaf 40133315338245) (leaf 22541666164741)) (.fork (leaf 40133852209157) (leaf 40134925950981))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22541666230281) (.fork (leaf 40134926016521) (leaf 40134926082057))) (.fork (.fork (leaf 653673446876986924340606976004) (leaf 18143619719177)) (.fork (leaf 57729259741193) (leaf 4227337)))) (.fork (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (leaf 41233498071043))) (.fork (.fork (leaf 24740152582149) (leaf 42334217707533)) (.fork (leaf 42334217674757) (leaf 42334217805837))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 8, 12, 36, 68] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 17043571204103) (leaf 25839664226311)) (.fork (leaf 43431850270727) (leaf 43433863553039))) (.fork (.fork (leaf 668530540958600925356459376646) (leaf 4210959)) (.fork (leaf 4260111) (leaf 673482905652448238364382035976)))) (.fork (.fork (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)) (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128))) (.fork (.fork (leaf 673482904471784551806394269704) (leaf 4227345)) (.fork (leaf 4260113) (leaf 4292881))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4374801))) (.fork (.fork (leaf 683387635040034771392100712452) (leaf 4276501)) (.fork (leaf 4342037) (leaf 48929945329673)))) (.fork (.fork (.fork (leaf 84118612418581) (leaf 48930482233353)) (.fork (leaf 84114854322185) (leaf 84118612484121))) (.fork (.fork (leaf 84118612418569) (leaf 35737953378329)) (.fork (leaf 85214231765019) (leaf 85216110813211))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 4, 44] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 44, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 44] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 44, 76] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [4, 44, 76] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 85218258296859) (leaf 85218258313243)) (.fork (leaf 85218258542619) (leaf 698225385127853240133640929290))) (.fork (.fork (leaf 4210971) (leaf 4292891)) (.fork (leaf 4325659) (leaf 4342043)))) (.fork (.fork (.fork (leaf 4374811) (leaf 18143888236565)) (.fork (leaf 51129505521691) (leaf 51129237069845))) (.fork (.fork (leaf 34636831121435) (leaf 18144022437905)) (.fork (leaf 35736342749209) (leaf 35736342749201))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [29, 45, 77] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35736342732825) (leaf 53330676293661)) (.fork (leaf 35736342700049) (leaf 53330676293657))) (.fork (.fork (leaf 713101823203226734181090525200) (leaf 713101823203226734181224742928)) (.fork (leaf 713101823203087120943374598160) (leaf 4227361)))) (.fork (.fork (.fork (leaf 4260129) (leaf 4292897)) (.fork (leaf 4342049) (leaf 54428308889603))) (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 54429248413699) (leaf 29140078370853))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8, 32, 48, 80] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8, 32, 48, 80] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29140078338053) (leaf 55528894341157))) (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 56628003282983) (leaf 30239321546759)))) (.fork (.fork (.fork (leaf 56628540153895) (leaf 56627600613383)) (.fork (leaf 727958917284696619459446849542) (leaf 4210983))) (.fork (.fork (leaf 4260135) (leaf 4358439)) (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 732911281978543928618877485064) (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284))) (.fork (.fork (leaf 732911280207620468745741565960) (leaf 66527500378153)) (.fork (leaf 4227369) (leaf 4260137)))) (.fork (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (leaf 4374825))) (.fork (.fork (leaf 737863646672391243276268879882) (leaf 4210987)) (.fork (leaf 4374827) (leaf 95110776053797))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [20, 28, 52, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 95111849844781)) (.fork (leaf 95111044505613) (leaf 95115071070253))) (.fork (.fork (leaf 95111849812005) (leaf 95110776004621)) (.fork (leaf 95115071037477) (leaf 95115071168557)))) (.fork (.fork (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052)) (.fork (leaf 4243757) (leaf 34637770743847))) (.fork (.fork (leaf 61027123585063) (leaf 61026049777679)) (.fork (leaf 96214716899367) (leaf 96214717030447))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 747768376060022817247728025614) (.fork (leaf 4210991) (leaf 26941189365801))) (.fork (.fork (leaf 35737416622125) (leaf 26941189365777)) (.fork (leaf 62125695688749) (leaf 35737416605737)))) (.fork (.fork (.fork (leaf 26941055115281) (leaf 62125695672361)) (.fork (leaf 35737416605713) (leaf 62126769446957))) (.fork (.fork (leaf 62125695672337) (leaf 99513654485029)) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141573763470884896788))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 762625470141591779518863261716) (leaf 762625470141591779518863261732)) (.fork (leaf 4227381) (leaf 4243765))) (.fork (.fork (leaf 4276533) (leaf 4325685)) (.fork (leaf 4358453) (leaf 65425170161715)))) (.fork (.fork (.fork (leaf 65424633258023) (leaf 65425170161703)) (.fork (leaf 100609542250535) (leaf 100613300412471))) (.fork (.fork (leaf 100613300346919) (leaf 35738356228151)) (.fork (leaf 66524279136309) (leaf 35737953558569))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 59] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 59] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 59, 91] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [19, 59, 91] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 31339772715033))) (.fork (.fork (leaf 66524279136297) (leaf 35737953542185)) (.fork (leaf 66524816023605) (leaf 31339638497305)))) (.fork (.fork (.fork (leaf 66524279119913) (leaf 66524279119897)) (.fork (leaf 35737953443865) (leaf 66524816023593))) (.fork (.fork (leaf 66524816023577) (leaf 66524279021593)) (.fork (leaf 34638576050203) (leaf 67624193450011))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [20, 12, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 21, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 67623924949019) (leaf 35738222026797)) (.fork (leaf 35738221977645) (leaf 35738221912093))) (.fork (.fork (leaf 68723839311917) (leaf 68723570810925)) (.fork (leaf 68723570745373) (leaf 35738356244527)))) (.fork (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 69823350956087) (leaf 35738356146207))) (.fork (.fork (leaf 69823350956079) (leaf 787387293610796814962434359326)) (.fork (leaf 4211007) (leaf 4358463))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35738356260897) (leaf 35738356228129)) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432))) (.fork (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)) (.fork (leaf 792339658304644129070137147440) (leaf 4227393)))) (.fork (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (leaf 4358465))) (.fork (.fork (leaf 4374849) (leaf 4399639)) (.fork (leaf 54430456635395) (leaf 54430590853123))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 46734412161093) (leaf 42336097181701))) (.fork (.fork (leaf 46734143692805) (leaf 55531042086981)) (.fork (leaf 46734412128261) (leaf 802244386511814691661852196868)))) (.fork (.fork (.fork (leaf 44535388905541) (leaf 48933972287557)) (.fork (leaf 51132995575877) (leaf 4227397))) (.fork (.fork (leaf 4342085) (leaf 4391237)) (.fork (leaf 47834058006599) (leaf 43435608825863))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 56630687883271) (.fork (leaf 807196751205662006868798095366) (leaf 807196751205662003570263212038))) (.fork (.fork (leaf 48934106505287) (leaf 4211015)) (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)))) (.fork (.fork (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)) (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140))) (.fork (.fork (leaf 62129454063689) (leaf 66527500640329)) (.fork (leaf 4227401) (leaf 4260169))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [43, 51, 3] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4276553) (leaf 4342089)) (.fork (leaf 4391241) (leaf 58829174317131))) (.fork (.fork (leaf 817101480593356630685620125706) (leaf 44535523156043)) (.fork (leaf 4211019) (leaf 4292939)))) (.fork (.fork (.fork (leaf 4342091) (leaf 822053845287203943693542785036)) (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188))) (.fork (.fork (leaf 822053845287149898848545570828) (leaf 822053844696854088489839919116)) (.fork (leaf 822053845287203943693542834244) (leaf 4227405))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4292941) (.fork (leaf 4309325) (leaf 4342093))) (.fork (.fork (leaf 4391245) (leaf 61028197556295)) (.fork (leaf 61028197556239) (leaf 827006209981051255601953816590)))) (.fork (.fork (.fork (leaf 827006209980988204657079271438) (leaf 62129856716879)) (.fork (leaf 4211023) (leaf 44535523156041))) (.fork (.fork (leaf 62127843434573) (leaf 44535523155985)) (.fork (leaf 62127843434513) (leaf 62127843418185))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 55, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62128917192781) (leaf 62127843418129)) (.fork (leaf 62127843385361) (leaf 836910939368709853920291733522))) (.fork (.fork (leaf 4391251) (leaf 51133264076821)) (.fork (leaf 841863304062557166928214392852) (leaf 841863304062539150880236142612)))) (.fork (.fork (.fork (leaf 66528305946709) (leaf 4391253)) (.fork (leaf 65426781003847) (leaf 66528440164439))) (.fork (.fork (leaf 48934106603593) (leaf 66526426882133)) (.fork (leaf 66526963769431) (leaf 66526426882121))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 10] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 35, 59] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66526426882073) (.fork (leaf 66526963769429) (leaf 66526426865737))) (.fork (.fork (leaf 66526426865689) (leaf 66526963769417)) (.fork (leaf 66526963769369) (leaf 66526426767385)))) (.fork (.fork (.fork (leaf 51133398278171) (leaf 51133398212635)) (.fork (leaf 67626206978075) (leaf 67626072629275))) (.fork (.fork (leaf 53332555817037) (leaf 68725718605901)) (.fork (leaf 68725987057749) (leaf 68725987057741))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 41, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 38, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68725718556749) (leaf 68725718556701)) (.fork (leaf 68725718491165) (leaf 53332555800657))) (.fork (.fork (leaf 53332555800609) (leaf 53332555735073)) (.fork (leaf 4366867) (leaf 124801751244899)))) (.fork (.fork (.fork (leaf 124802288148579) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (leaf 4243811))) (.fork (.fork (leaf 4276579) (leaf 4358499)) (.fork (leaf 4391267) (leaf 59930430972003))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 16] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 64328477483107) (leaf 64328209031237)) (.fork (leaf 55531981545509) (leaf 881482221023039860632889884708))) (.fork (.fork (leaf 4243813) (leaf 4276581)) (.fork (leaf 61029942616163) (leaf 65428391780451)))) (.fork (.fork (.fork (leaf 61029808365607) (leaf 65427854876711)) (.fork (leaf 886434585716887172541300916262) (leaf 4276583))) (.fork (.fork (leaf 66528037642343) (leaf 62129454243881)) (.fork (leaf 66527500754985) (leaf 66528037642341))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 34, 18] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 50 0 2 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62129454227497) (leaf 66527500738601)) (.fork (leaf 66528037642313) (leaf 66528037642281))) (.fork (.fork (leaf 62129453998121) (leaf 66527500509225)) (.fork (leaf 70926621089897) (leaf 67627415068771)))) (.fork (.fork (.fork (leaf 61030076801099) (leaf 67627146567755)) (.fork (leaf 58830516477995) (leaf 59930564993069))) (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 59930162339885) (leaf 68726792233005))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 37, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69826572574827) (.fork (leaf 62129856929871) (leaf 62129856929839))) (.fork (.fork (leaf 69826572574823) (leaf 62129856897103)) (.fork (leaf 62129856897071) (leaf 69826572574767)))) (.fork (.fork (.fork (leaf 62129856700463) (leaf 906244044492244896076461097006)) (.fork (leaf 70927023743087) (leaf 4211055))) (.fork (.fork (leaf 4260207) (leaf 62129856913489)) (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 55 [53, 51, 63, 39, 23, 119] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 40] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368)) (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208))) (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (leaf 4309361)))) (.fork (.fork (.fork (leaf 4334095) (leaf 4358513)) (.fork (leaf 4391281) (leaf 65428794531939))) (.fork (.fork (leaf 67627817787491) (leaf 67627952005219)) (.fork (leaf 65428660183123) (leaf 65428660183091))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide))⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 25] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68727597867123) (.fork (leaf 66528306159701) (leaf 66528306159669))) (.fork (.fork (leaf 68727597867109) (leaf 68727597867093)) (.fork (leaf 68727597867061) (leaf 66528306045013)))) (.fork (.fork (.fork (leaf 66528306044981) (leaf 66528305913909)) (.fork (leaf 70926889590901) (leaf 66528440377431))) (.fork (.fork (leaf 66528440377399) (leaf 69827109511255)) (.fork (leaf 66528440279127) (leaf 66528440279095))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [58, 60, 62, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 43] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66528440148023) (leaf 926053502972486242928262037558)) (.fork (leaf 4211063) (leaf 4358519))) (.fork (.fork (leaf 70926621139001) (leaf 66528440164409)) (.fork (leaf 66528306077785) (leaf 66528305946681)))) (.fork (.fork (.fork (leaf 70926620893241) (leaf 931005867666333555936184696888)) (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776))) (.fork (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104)) (.fork (leaf 931005867666333557036501762136) (leaf 4227449))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 51, 43, 27, 123] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 28] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 44, 28] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 44, 28] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [64, 44, 28] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4301323))) (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4391289) (leaf 69827377979483)))) (.fork (.fork (.fork (leaf 137997098901619) (leaf 68727732002907)) (.fork (leaf 137997098901611) (leaf 137997098901595))) (.fork (.fork (leaf 137997098901563) (leaf 137997233119347)) (.fork (leaf 137997233119323) (leaf 137997233119291))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4227453)) (.fork (leaf 4243837) (leaf 4268551))) (.fork (.fork (leaf 4292989) (leaf 4325757)) (.fork (leaf 4358525) (leaf 69827243663423)))) (.fork (.fork (.fork (leaf 4235779) (leaf 70927023841393)) (.fork (leaf 70927023808625) (leaf 70927023808577))) (.fork (.fork (leaf 70927023743041) (leaf 70926889590897)) (.fork (leaf 70926889590849) (leaf 70926889525313))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide))⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70926621089889) (leaf 70926621089857)) (.fork (leaf 70926620958785) (leaf 74225961426947))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4407683)) (.fork (leaf 4440451) (leaf 4473219)))) (.fork (.fork (.fork (leaf 4505987) (leaf 4571523)) (.fork (leaf 108311895646339) (leaf 960700713901814876047806603268))) (.fork (.fork (leaf 4440453) (leaf 4473221)) (.fork (leaf 4505989) (leaf 4538757))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4571525) (leaf 83022725570691)) (.fork (leaf 109411004637315) (leaf 965653078595662189055595044870))) (.fork (.fork (leaf 4407687) (leaf 4473223)) (.fork (leaf 84122371432583) (leaf 110510650499207)))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 84122371432581)) (.fork (leaf 110510650499205) (leaf 110511187370117))) (.fork (.fork (leaf 110511187435657) (leaf 88520954880137)) (.fork (leaf 101716168220809) (leaf 85221748859011))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 84, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 111610833232003) (.fork (leaf 95117487743109) (leaf 95118293082253))) (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (leaf 113810124972175)))) (.fork (.fork (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062)) (.fork (leaf 131405532487823) (leaf 4456847))) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)) (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)) (.fork (leaf 123709085196433) (leaf 4424081))) (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (leaf 4571537)))) (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (leaf 116008879808643))) (.fork (.fork (leaf 99516339658901) (leaf 99516071190661)) (.fork (leaf 117108257235077) (leaf 117110136316053))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 117110136283269) (.fork (leaf 101716973527189) (leaf 87421443301511))) (.fork (.fork (leaf 100615985504407) (leaf 100615582834823)) (.fork (leaf 118207768879239) (leaf 118209782161559)))) (.fork (.fork (.fork (leaf 118209782145159) (leaf 101717107744919)) (.fork (leaf 119311441272983) (leaf 1010224360840251973481186525208))) (.fork (.fork (leaf 1010224360840251973481320742936) (leaf 1010224360840220446634527490072)) (.fork (leaf 1010224360840251973481320841240) (leaf 1010224359954776731096469012504))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 90, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 91, 92] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 1010224360840251973481320841352)) (.fork (leaf 106115288539289) (leaf 4424089))) (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4522393) (leaf 4571545)))) (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)) (.fork (leaf 4489627) (leaf 4522395))) (.fork (.fork (leaf 1025081454921766890906921844766) (leaf 4489631)) (.fork (leaf 123705863954585) (leaf 123705863954577))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 108] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 92, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123705863938201) (.fork (leaf 106113677861009) (leaf 123705863905425))) (.fork (.fork (leaf 123708011454617) (leaf 123708011454609)) (.fork (leaf 141302345244833) (leaf 99517413531813)))) (.fork (.fork (.fork (leaf 99517413499013) (leaf 127005875364007)) (.fork (leaf 97318390292525) (leaf 95119232573485))) (.fork (.fork (leaf 97318390243373) (leaf 103915728511021)) (.fork (leaf 97318390046765) (leaf 103915460010029))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95118829920301) (leaf 103915459813421)) (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622))) (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)) (.fork (leaf 4407727) (leaf 4489647)))) (.fork (.fork (.fork (leaf 106114751783085) (leaf 97318524526737)) (.fork (leaf 97318390276241) (leaf 106114751766673))) (.fork (.fork (leaf 132504104607917) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1079557465668652625655669882932) (leaf 1079540540559590555808458506292)) (.fork (leaf 4440501) (leaf 4473269))) (.fork (.fork (leaf 1084509830362486425114991837238) (leaf 1084509830362490931463398277174)) (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542)))) (.fork (.fork (.fork (leaf 106115691389111) (leaf 4407735)) (.fork (leaf 106115288719541) (leaf 101717107974313))) (.fork (.fork (leaf 101717107974297) (leaf 106115288719513)) (.fork (leaf 106115288703129) (leaf 101716973658265))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106115557187757) (leaf 106115557138605)) (.fork (leaf 106115557073053) (leaf 139101174472877))) (.fork (.fork (leaf 140200686117051) (leaf 106115691372719)) (.fork (leaf 140200686117047) (leaf 140200686117039)))) (.fork (.fork (.fork (leaf 140200551833775) (leaf 141304358510783)) (.fork (leaf 106115288670369) (leaf 1109271653573446052925511303232))) (.fork (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776)) (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 88, 80] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1109252612881106658073752371264) (.fork (leaf 4424129) (leaf 4489665))) (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4596271) (leaf 124807791796355)))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 117111478853765) (leaf 1119166712108040132263515553860))) (.fork (.fork (leaf 4473285) (leaf 118211393167559)) (.fork (leaf 113812943986823) (leaf 118210990497927))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1124119076801887445271303995462) (leaf 4587975)) (.fork (leaf 128106595147973) (leaf 1129071441495734758279226654792))) (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 1129066605497276867736515969096)) (.fork (leaf 4424137) (leaf 4473289)))) (.fork (.fork (.fork (leaf 4587977) (leaf 1134023806189555049689116655690)) (.fork (leaf 4407755) (leaf 4587979))) (.fork (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806)) (.fork (leaf 1143928535060736335292688089166) (leaf 1143923699357457876775989264462))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1143928535577249675705230868558) (.fork (leaf 140203773386959) (leaf 4407759))) (.fork (.fork (leaf 4587983) (leaf 123709085573321)) (.fork (leaf 114912858284177) (leaf 123709085573265)))) (.fork (.fork (.fork (leaf 123709085524113) (leaf 121510330671253)) (.fork (leaf 123709890961621) (leaf 1163737994057491022556762914902))) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 1163737994057491022557568221270)) (.fork (leaf 4407767) (leaf 4587991))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 111, 119, 127] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 74] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 119311441764505) (leaf 123709622509769)) (.fork (leaf 123709622509721) (leaf 119311441666201))) (.fork (.fork (leaf 123709622493385) (leaf 123709622493337)) (.fork (leaf 119311307448473) (leaf 123709622395033)))) (.fork (.fork (.fork (leaf 136904298930329) (leaf 122610379350171)) (.fork (leaf 121510733373595) (leaf 123709890978005))) (.fork (.fork (leaf 123709890928797) (leaf 1178595087880760525202285363292)) (.fork (leaf 4587997) (leaf 140202833862875))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 127] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123710025162959) (.fork (leaf 140202833862871) (leaf 140202833862863))) (.fork (.fork (leaf 123710025097375) (leaf 140202833862815)) (.fork (leaf 140202699579599) (leaf 141304358772959)))) (.fork (.fork (.fork (leaf 141302345490653) (leaf 141302345474265)) (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952))) (.fork (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416)) (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [111, 112, 127, 128] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 128] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4424161) (leaf 4489697)) (.fork (leaf 4522465) (leaf 4538849))) (.fork (.fork (leaf 4563499) (leaf 4588001)) (.fork (leaf 1193447346517305449837751713954) (leaf 4473315)))) (.fork (.fork (.fork (leaf 128108474425541) (leaf 128108608643271)) (.fork (leaf 131407411962059) (leaf 138004481728715))) (.fork (.fork (leaf 140203773485263) (leaf 140203773255855)) (.fork (leaf 4530727) (leaf 140204310192311))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 127, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4497955) (leaf 140204578857083)) (.fork (leaf 140204578791547) (leaf 140204578660475))) (.fork (.fork (leaf 140204578398331) (leaf 4465183)) (.fork (leaf 1262776220732490710621275799678) (leaf 4407807)))) (.fork (.fork (.fork (leaf 4432411) (leaf 141304358904033)) (.fork (leaf 141304358772929) (leaf 1089541))) (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1155085) (leaf 1171471))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide))⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1220629) (leaf 1286173)) (.fork (leaf 1302559) (leaf 1318945))) (.fork (.fork (leaf 1351717) (leaf 1368103)) (.fork (leaf 1384489) (leaf 1400875)))) (.fork (.fork (.fork (leaf 1450033) (leaf 1515577)) (.fork (leaf 1548349) (leaf 1564735))) (.fork (.fork (leaf 1581121) (leaf 1613893)) (.fork (leaf 1630279) (leaf 1646665))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 13 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 14 (by decide)),(Wedge.Fifth.gone h fit 15 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 19 (by decide)),(Wedge.Fifth.gone h fit 20 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 23 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 29 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 35 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1663051) (.fork (leaf 1679437) (leaf 1695823))) (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1777753) (leaf 1810525)))) (.fork (.fork (.fork (leaf 1826911) (leaf 1843297)) (.fork (leaf 1876069) (leaf 1892455))) (.fork (.fork (leaf 1908841) (leaf 1957999)) (.fork (leaf 1974385) (leaf 2007157))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 36 (by decide)),⟨(Wedge.Fifth.gone h fit 37 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 47 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 50 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 55 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2023543) (leaf 2039929)) (.fork (leaf 2072701) (leaf 2089087))) (.fork (.fork (leaf 2105473) (leaf 137998441078801)) (.fork (leaf 99516070404121) (leaf 100617461096501)))) (.fork (.fork (.fork (leaf 138000991215671) (leaf 9663807499)) (.fork (leaf 9664815120) (leaf 11677319179))) (.fork (.fork (leaf 12080021515) (leaf 12080734260)) (.fork (leaf 12885426187) (leaf 12886040640))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 59 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 61 (by decide)),(Wedge.Fifth.gone h fit 62 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 7 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 11 25 (by decide)),(uniqueC h sub rfl (by decide) 25 26 (by decide))⟩⟩⟩,⟨⟨⟨(uniqueC h sub rfl (by decide) 26 60 (by decide)),(jointC h 4 0 7 0 (by decide))⟩,⟨(jointC h 4 1 7 0 (by decide)),(jointC h 4 0 22 0 (by decide))⟩⟩,⟨⟨(jointC h 4 0 25 0 (by decide)),(jointC h 4 1 25 0 (by decide))⟩,⟨(jointC h 4 0 31 0 (by decide)),(jointC h 4 1 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13825064971))) (.fork (.fork (leaf 13825564750) (leaf 14227767307)) (.fork (leaf 9866182672) (leaf 9663963152)))) (.fork (.fork (.fork (leaf 10939924496) (leaf 98965710602256)) (.fork (leaf 105562780467216) (leaf 9664225296))) (.fork (.fork (leaf 13087408144) (leaf 109960827043856)) (.fork (leaf 113259361976336) (leaf 116557896908816))))) :=
  ⟨⟨⟨(jointC h 4 0 35 0 (by decide)),⟨(jointC h 4 1 35 0 (by decide)),(jointC h 4 0 38 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 38 0 (by decide)),(jointC h 4 0 41 0 (by decide))⟩,⟨(jointC h 7 0 8 1 (by decide)),(jointC h 7 0 16 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 7 0 16 1 (by decide)),(jointC h 7 0 25 0 (by decide))⟩,⟨(jointC h 7 0 31 0 (by decide)),(jointC h 7 0 32 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 32 1 (by decide)),(jointC h 7 0 35 0 (by decide))⟩,⟨(jointC h 7 0 38 0 (by decide)),(jointC h 7 0 41 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 11678146606) (leaf 12080799796)) (.fork (leaf 12886106176) (leaf 13422977096))) (.fork (.fork (leaf 13825630286) (leaf 14228283476)) (.fork (leaf 14362501206) (leaf 11678277678)))) (.fork (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 12885426211) (leaf 12886237248))) (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 13825064995) (leaf 13825761358))))) :=
  ⟨⟨⟨⟨(jointC h 8 1 22 0 (by decide)),(jointC h 8 1 25 0 (by decide))⟩,⟨(jointC h 8 1 31 0 (by decide)),(jointC h 8 1 35 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 38 0 (by decide)),(jointC h 8 1 41 0 (by decide))⟩,⟨(jointC h 8 1 42 0 (by decide)),(jointC h 16 1 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 16 0 25 0 (by decide)),(jointC h 16 1 25 0 (by decide))⟩,⟨(jointC h 16 0 31 0 (by decide)),(jointC h 16 1 31 0 (by decide))⟩⟩,⟨⟨(jointC h 16 0 35 0 (by decide)),(jointC h 16 1 35 0 (by decide))⟩,⟨(jointC h 16 0 38 0 (by decide)),(jointC h 16 1 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 98967723868206) (.fork (leaf 105564793733166) (leaf 11677491246))) (.fork (.fork (leaf 109962840309806) (leaf 113261375242286)) (.fork (leaf 116559910174766) (leaf 105565196386356)))) (.fork (.fork (.fork (leaf 12080144436) (leaf 13087703092)) (.fork (leaf 109963242962996) (leaf 113261777895476))) (.fork (.fork (leaf 116560312827956) (leaf 12885450816)) (.fork (leaf 13087801408) (leaf 109964048269376))))) :=
  ⟨⟨⟨(jointC h 22 0 25 0 (by decide)),⟨(jointC h 22 0 31 0 (by decide)),(jointC h 22 0 32 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 35 0 (by decide)),(jointC h 22 0 38 0 (by decide))⟩,⟨(jointC h 22 0 41 0 (by decide)),(jointC h 25 0 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 25 0 32 0 (by decide)),(jointC h 25 0 32 1 (by decide))⟩,⟨(jointC h 25 0 35 0 (by decide)),(jointC h 25 0 38 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 41 0 (by decide)),(jointC h 31 0 32 0 (by decide))⟩,⟨(jointC h 31 0 32 1 (by decide)),(jointC h 31 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 113262583201856) (leaf 116561118134336)) (.fork (leaf 117660629778496) (leaf 13422362691))) (.fork (.fork (leaf 13423370312) (leaf 13825065027)) (.fork (leaf 13826023502) (leaf 14227767363)))) (.fork (.fork (.fork (leaf 113263120072776) (leaf 116561655005256)) (.fork (leaf 117661166649416) (leaf 116562057658446))) (.fork (.fork (leaf 117661569302606) (leaf 2236427)) (.fork (leaf 2236555) (leaf 2433035))))) :=
  ⟨⟨⟨⟨(jointC h 31 0 38 0 (by decide)),(jointC h 31 0 41 0 (by decide))⟩,⟨(jointC h 31 0 42 0 (by decide)),(jointC h 32 0 35 0 (by decide))⟩⟩,⟨⟨(jointC h 32 1 35 0 (by decide)),(jointC h 32 0 38 0 (by decide))⟩,⟨(jointC h 32 1 38 0 (by decide)),(jointC h 32 0 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 35 0 38 0 (by decide)),(jointC h 35 0 41 0 (by decide))⟩,⟨(jointC h 35 0 42 0 (by decide)),(jointC h 38 0 41 0 (by decide))⟩⟩,⟨⟨(jointC h 38 0 42 0 (by decide)),(endpointC h 4 0 7 0 (by decide))⟩,⟨(endpointC h 4 1 7 0 (by decide)),(endpointC h 4 0 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2433163) (leaf 2531339)) (.fork (leaf 2629643) (leaf 2629771))) (.fork (.fork (leaf 2695179) (leaf 2695307)) (.fork (leaf 2727947) (leaf 3022859)))) (.fork (.fork (.fork (leaf 3088395) (leaf 3121163)) (.fork (leaf 3285003) (leaf 3285131))) (.fork (.fork (leaf 3350667) (leaf 3530891)) (.fork (leaf 3678219) (leaf 3678347))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 19 0 (by decide)),(endpointC h 4 0 25 0 (by decide))⟩,⟨(endpointC h 4 0 31 0 (by decide)),(endpointC h 4 1 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 35 0 (by decide)),(endpointC h 4 1 35 0 (by decide))⟩,⟨(endpointC h 4 0 37 0 (by decide)),(endpointC h 4 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 4 0 59 0 (by decide)),(endpointC h 4 0 61 0 (by decide))⟩,⟨(endpointC h 4 0 7 1 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 11 1 (by decide)),(endpointC h 4 1 22 1 (by decide))⟩,⟨(endpointC h 4 0 31 1 (by decide)),(endpointC h 4 1 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3743883) (leaf 3793035)) (.fork (leaf 3940363) (leaf 3940491))) (.fork (.fork (leaf 19932512272) (leaf 21543125008)) (.fork (leaf 24764350480) (leaf 25301221392)))) (.fork (.fork (.fork (leaf 25569656848) (leaf 27448705040)) (.fork (leaf 30133059600) (leaf 32280543248))) (.fork (.fork (leaf 2433171) (leaf 2531475)) (.fork (leaf 2629779) (leaf 3022995))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 35 1 (by decide)),(endpointC h 4 1 38 1 (by decide))⟩,⟨(endpointC h 4 0 47 1 (by decide)),(endpointC h 4 1 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 19 0 (by decide)),(endpointC h 7 0 31 0 (by decide))⟩,⟨(endpointC h 7 0 55 0 (by decide)),(endpointC h 7 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 61 0 (by decide)),(endpointC h 7 0 11 1 (by decide))⟩,⟨(endpointC h 7 0 31 1 (by decide)),(endpointC h 7 0 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 19 0 (by decide)),(endpointC h 8 1 25 0 (by decide))⟩,⟨(endpointC h 8 1 31 0 (by decide)),(endpointC h 8 1 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3088531) (.fork (leaf 3350675) (leaf 3530899))) (.fork (.fork (leaf 3580051) (leaf 3596435)) (.fork (leaf 3678355) (leaf 3858579)))) (.fork (.fork (.fork (leaf 3940499) (leaf 2236451)) (.fork (leaf 2236579) (leaf 2433059))) (.fork (.fork (leaf 2433187) (leaf 2531363)) (.fork (leaf 2629667) (leaf 2629795))))) :=
  ⟨⟨⟨(endpointC h 8 1 59 0 (by decide)),⟨(endpointC h 8 1 11 1 (by decide)),(endpointC h 8 1 22 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 8 1 26 1 (by decide))⟩,⟨(endpointC h 8 1 31 1 (by decide)),(endpointC h 8 1 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 47 1 (by decide)),(endpointC h 16 0 7 0 (by decide))⟩,⟨(endpointC h 16 1 7 0 (by decide)),(endpointC h 16 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 19 0 (by decide)),(endpointC h 16 0 25 0 (by decide))⟩,⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 1 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2695203) (leaf 2695331)) (.fork (leaf 2727971) (leaf 3022883))) (.fork (.fork (leaf 3088419) (leaf 3121187)) (.fork (leaf 3285027) (leaf 3285155)))) (.fork (.fork (.fork (leaf 3350691) (leaf 3530915)) (.fork (leaf 3678243) (leaf 3678371))) (.fork (.fork (leaf 3743907) (leaf 3940387)) (.fork (leaf 3940515) (leaf 18322145326))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 35 0 (by decide)),(endpointC h 16 1 35 0 (by decide))⟩,⟨(endpointC h 16 0 37 0 (by decide)),(endpointC h 16 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 59 0 (by decide)),(endpointC h 16 0 61 0 (by decide))⟩,⟨(endpointC h 16 0 7 1 (by decide)),(endpointC h 16 1 7 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 11 1 (by decide)),(endpointC h 16 1 22 1 (by decide))⟩,⟨(endpointC h 16 0 31 1 (by decide)),(endpointC h 16 1 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 35 1 (by decide)),(endpointC h 16 0 47 1 (by decide))⟩,⟨(endpointC h 16 1 47 1 (by decide)),(endpointC h 22 0 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 19932758062) (.fork (leaf 21543370798) (leaf 22080241710))) (.fork (.fork (leaf 24764596270) (leaf 25301467182)) (.fork (leaf 25569902638) (leaf 26912079918)))) (.fork (.fork (.fork (leaf 27448950830) (leaf 30133305390)) (.fork (leaf 32280789038) (leaf 18322194484))) (.fork (.fork (leaf 19932807220) (leaf 21543419956)) (.fork (leaf 22348726324) (leaf 24764645428))))) :=
  ⟨⟨⟨(endpointC h 22 0 19 0 (by decide)),⟨(endpointC h 22 0 31 0 (by decide)),(endpointC h 22 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 55 0 (by decide)),(endpointC h 22 0 59 0 (by decide))⟩,⟨(endpointC h 22 0 61 0 (by decide)),(endpointC h 22 0 7 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 11 1 (by decide)),(endpointC h 22 0 31 1 (by decide))⟩,⟨(endpointC h 22 0 47 1 (by decide)),(endpointC h 25 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 19 0 (by decide)),(endpointC h 25 0 31 0 (by decide))⟩,⟨(endpointC h 25 0 37 0 (by decide)),(endpointC h 25 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25301516340) (leaf 25569951796)) (.fork (leaf 26912129076) (leaf 27448999988))) (.fork (.fork (leaf 27851653172) (leaf 30133354548)) (.fork (leaf 18322292800) (leaf 19932905536)))) (.fork (.fork (.fork (leaf 21543518272) (leaf 22080389184)) (.fork (leaf 22348824640) (leaf 24764743744))) (.fork (.fork (leaf 25301614656) (leaf 25570050112)) (.fork (leaf 26912227392) (leaf 27449098304))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 59 0 (by decide)),(endpointC h 25 0 61 0 (by decide))⟩,⟨(endpointC h 25 0 7 1 (by decide)),(endpointC h 25 0 11 1 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 14 1 (by decide)),(endpointC h 25 0 31 1 (by decide))⟩,⟨(endpointC h 31 0 7 0 (by decide)),(endpointC h 31 0 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 31 0 (by decide)),(endpointC h 31 0 35 0 (by decide))⟩,⟨(endpointC h 31 0 37 0 (by decide)),(endpointC h 31 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 59 0 (by decide)),(endpointC h 31 0 61 0 (by decide))⟩,⟨(endpointC h 31 0 7 1 (by decide)),(endpointC h 31 0 11 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 28925493312) (.fork (leaf 30133452864) (leaf 31072976960))) (.fork (.fork (leaf 32280936512) (leaf 2236483)) (.fork (leaf 2236611) (leaf 2433091)))) (.fork (.fork (.fork (leaf 2433219) (leaf 2629699)) (.fork (leaf 2629827) (leaf 2695235))) (.fork (.fork (leaf 2695363) (leaf 2728003)) (.fork (leaf 3022915) (leaf 3088451))))) :=
  ⟨⟨⟨(endpointC h 31 0 22 1 (by decide)),⟨(endpointC h 31 0 31 1 (by decide)),(endpointC h 31 0 38 1 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 47 1 (by decide)),(endpointC h 32 0 7 0 (by decide))⟩,⟨(endpointC h 32 1 7 0 (by decide)),(endpointC h 32 0 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 19 0 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩,⟨(endpointC h 32 1 31 0 (by decide)),(endpointC h 32 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 35 0 (by decide)),(endpointC h 32 0 37 0 (by decide))⟩,⟨(endpointC h 32 0 55 0 (by decide)),(endpointC h 32 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3121219) (leaf 3285059)) (.fork (leaf 3285187) (leaf 3350595))) (.fork (.fork (leaf 3350723) (leaf 3530819)) (.fork (leaf 3530947) (leaf 3678275)))) (.fork (.fork (.fork (leaf 3678403) (leaf 3743939)) (.fork (leaf 3793091) (leaf 3940419))) (.fork (.fork (leaf 3940547) (leaf 18322358344)) (.fork (leaf 19932971080) (leaf 21543583816))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 61 0 (by decide)),(endpointC h 32 0 7 1 (by decide))⟩,⟨(endpointC h 32 1 7 1 (by decide)),(endpointC h 32 0 11 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 11 1 (by decide)),(endpointC h 32 0 22 1 (by decide))⟩,⟨(endpointC h 32 1 22 1 (by decide)),(endpointC h 32 0 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 31 1 (by decide)),(endpointC h 32 1 35 1 (by decide))⟩,⟨(endpointC h 32 1 38 1 (by decide)),(endpointC h 32 0 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 47 1 (by decide)),(endpointC h 35 0 7 0 (by decide))⟩,⟨(endpointC h 35 0 19 0 (by decide)),(endpointC h 35 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 24764809288) (leaf 25301680200)) (.fork (leaf 25570115656) (leaf 26912292936))) (.fork (.fork (leaf 27449163848) (leaf 28925558856)) (.fork (leaf 30133518408) (leaf 32281002056)))) (.fork (.fork (.fork (leaf 18322407502) (leaf 19933020238)) (.fork (leaf 21543632974) (leaf 22080503886))) (.fork (.fork (leaf 22348939342) (leaf 24764858446)) (.fork (leaf 25301729358) (leaf 25570164814))))) :=
  ⟨⟨⟨⟨(endpointC h 35 0 55 0 (by decide)),(endpointC h 35 0 59 0 (by decide))⟩,⟨(endpointC h 35 0 61 0 (by decide)),(endpointC h 35 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 11 1 (by decide)),(endpointC h 35 0 22 1 (by decide))⟩,⟨(endpointC h 35 0 31 1 (by decide)),(endpointC h 35 0 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 38 0 7 0 (by decide)),(endpointC h 38 0 19 0 (by decide))⟩,⟨(endpointC h 38 0 31 0 (by decide)),(endpointC h 38 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 37 0 (by decide)),(endpointC h 38 0 55 0 (by decide))⟩,⟨(endpointC h 38 0 59 0 (by decide)),(endpointC h 38 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26912342094) (leaf 27449213006)) (.fork (leaf 30133567566) (leaf 32281051214))) (.fork (.fork (leaf 18322456660) (leaf 19933069396)) (.fork (leaf 21543682132) (leaf 24764907604)))) (.fork (.fork (.fork (leaf 26912391252) (leaf 28925657172)) (.fork (leaf 30133616724) (leaf 18322473046))) (.fork (.fork (leaf 24764923990) (leaf 25570230358)) (.fork (leaf 26912407638) (leaf 30133633110))))) :=
  ⟨⟨⟨⟨(endpointC h 38 0 7 1 (by decide)),(endpointC h 38 0 11 1 (by decide))⟩,⟨(endpointC h 38 0 31 1 (by decide)),(endpointC h 38 0 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 7 0 (by decide)),(endpointC h 41 0 19 0 (by decide))⟩,⟨(endpointC h 41 0 31 0 (by decide)),(endpointC h 41 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 7 1 (by decide)),(endpointC h 41 0 22 1 (by decide))⟩,⟨(endpointC h 41 0 31 1 (by decide)),(endpointC h 42 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 42 0 55 0 (by decide)),(endpointC h 42 0 61 0 (by decide))⟩,⟨(endpointC h 42 0 7 1 (by decide)),(endpointC h 42 0 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (leaf 4334095)))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (leaf 4399639))) (.fork (.fork (leaf 11545476112387) (leaf 37933755179011)) (.fork (leaf 37934560485379) (leaf 37935634227203))))) (.fork (.fork (.fork (.fork (leaf 8246941245443) (leaf 21441080778755)) (.fork (leaf 39033266823171) (leaf 21441483431939))) (.fork (.fork (leaf 39033669476355) (leaf 39035280089091)) (.fork (leaf 22541129293831) (leaf 40133315338247)))) (.fork (.fork (.fork (leaf 22541666164743) (leaf 40133852209159)) (.fork (leaf 40134925950983) (leaf 22541129293829))) (.fork (.fork (leaf 40133315338245) (leaf 22541666164741)) (.fork (leaf 40133852209157) (leaf 40134925950981)))))) (.fork (.fork (.fork (.fork (leaf 22541666230281) (.fork (leaf 40134926016521) (leaf 40134926082057))) (.fork (.fork (leaf 653673446876986924340606976004) (leaf 18143619719177)) (.fork (leaf 57729259741193) (leaf 4227337)))) (.fork (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (leaf 41233498071043))) (.fork (.fork (leaf 24740152582149) (leaf 42334217707533)) (.fork (leaf 42334217674757) (leaf 42334217805837))))) (.fork (.fork (.fork (.fork (leaf 17043571204103) (leaf 25839664226311)) (.fork (leaf 43431850270727) (leaf 43433863553039))) (.fork (.fork (leaf 668530540958600925356459376646) (leaf 4210959)) (.fork (leaf 4260111) (leaf 673482905652448238364382035976)))) (.fork (.fork (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)) (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128))) (.fork (.fork (leaf 673482904471784551806394269704) (leaf 4227345)) (.fork (leaf 4260113) (leaf 4292881))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4374801))) (.fork (.fork (leaf 683387635040034771392100712452) (leaf 4276501)) (.fork (leaf 4342037) (leaf 48929945329673)))) (.fork (.fork (.fork (leaf 84118612418581) (leaf 48930482233353)) (.fork (leaf 84114854322185) (leaf 84118612484121))) (.fork (.fork (leaf 84118612418569) (leaf 35737953378329)) (.fork (leaf 85214231765019) (leaf 85216110813211))))) (.fork (.fork (.fork (.fork (leaf 85218258296859) (leaf 85218258313243)) (.fork (leaf 85218258542619) (leaf 698225385127853240133640929290))) (.fork (.fork (leaf 4210971) (leaf 4292891)) (.fork (leaf 4325659) (leaf 4342043)))) (.fork (.fork (.fork (leaf 4374811) (leaf 18143888236565)) (.fork (leaf 51129505521691) (leaf 51129237069845))) (.fork (.fork (leaf 34636831121435) (leaf 18144022437905)) (.fork (leaf 35736342749209) (leaf 35736342749201)))))) (.fork (.fork (.fork (.fork (.fork (leaf 35736342732825) (leaf 53330676293661)) (.fork (leaf 35736342700049) (leaf 53330676293657))) (.fork (.fork (leaf 713101823203226734181090525200) (leaf 713101823203226734181224742928)) (.fork (leaf 713101823203087120943374598160) (leaf 4227361)))) (.fork (.fork (.fork (leaf 4260129) (leaf 4292897)) (.fork (leaf 4342049) (leaf 54428308889603))) (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 54429248413699) (leaf 29140078370853))))) (.fork (.fork (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29140078338053) (leaf 55528894341157))) (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 56628003282983) (leaf 30239321546759)))) (.fork (.fork (.fork (leaf 56628540153895) (leaf 56627600613383)) (.fork (leaf 727958917284696619459446849542) (leaf 4210983))) (.fork (.fork (leaf 4260135) (leaf 4358439)) (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 732911281978543928618877485064) (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284))) (.fork (.fork (leaf 732911280207620468745741565960) (leaf 66527500378153)) (.fork (leaf 4227369) (leaf 4260137)))) (.fork (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (leaf 4374825))) (.fork (.fork (leaf 737863646672391243276268879882) (leaf 4210987)) (.fork (leaf 4374827) (leaf 95110776053797))))) (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 95111849844781)) (.fork (leaf 95111044505613) (leaf 95115071070253))) (.fork (.fork (leaf 95111849812005) (leaf 95110776004621)) (.fork (leaf 95115071037477) (leaf 95115071168557)))) (.fork (.fork (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052)) (.fork (leaf 4243757) (leaf 34637770743847))) (.fork (.fork (leaf 61027123585063) (leaf 61026049777679)) (.fork (leaf 96214716899367) (leaf 96214717030447)))))) (.fork (.fork (.fork (.fork (leaf 747768376060022817247728025614) (.fork (leaf 4210991) (leaf 26941189365801))) (.fork (.fork (leaf 35737416622125) (leaf 26941189365777)) (.fork (leaf 62125695688749) (leaf 35737416605737)))) (.fork (.fork (.fork (leaf 26941055115281) (leaf 62125695672361)) (.fork (leaf 35737416605713) (leaf 62126769446957))) (.fork (.fork (leaf 62125695672337) (leaf 99513654485029)) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141573763470884896788))))) (.fork (.fork (.fork (.fork (leaf 762625470141591779518863261716) (leaf 762625470141591779518863261732)) (.fork (leaf 4227381) (leaf 4243765))) (.fork (.fork (leaf 4276533) (leaf 4325685)) (.fork (leaf 4358453) (leaf 65425170161715)))) (.fork (.fork (.fork (leaf 65424633258023) (leaf 65425170161703)) (.fork (leaf 100609542250535) (leaf 100613300412471))) (.fork (.fork (leaf 100613300346919) (leaf 35738356228151)) (.fork (leaf 66524279136309) (leaf 35737953558569))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 31339772715033))) (.fork (.fork (leaf 66524279136297) (leaf 35737953542185)) (.fork (leaf 66524816023605) (leaf 31339638497305)))) (.fork (.fork (.fork (leaf 66524279119913) (leaf 66524279119897)) (.fork (leaf 35737953443865) (leaf 66524816023593))) (.fork (.fork (leaf 66524816023577) (leaf 66524279021593)) (.fork (leaf 34638576050203) (leaf 67624193450011))))) (.fork (.fork (.fork (.fork (leaf 67623924949019) (leaf 35738222026797)) (.fork (leaf 35738221977645) (leaf 35738221912093))) (.fork (.fork (leaf 68723839311917) (leaf 68723570810925)) (.fork (leaf 68723570745373) (leaf 35738356244527)))) (.fork (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 69823350956087) (leaf 35738356146207))) (.fork (.fork (leaf 69823350956079) (leaf 787387293610796814962434359326)) (.fork (leaf 4211007) (leaf 4358463)))))) (.fork (.fork (.fork (.fork (.fork (leaf 35738356260897) (leaf 35738356228129)) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432))) (.fork (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)) (.fork (leaf 792339658304644129070137147440) (leaf 4227393)))) (.fork (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (leaf 4358465))) (.fork (.fork (leaf 4374849) (leaf 4399639)) (.fork (leaf 54430456635395) (leaf 54430590853123))))) (.fork (.fork (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 46734412161093) (leaf 42336097181701))) (.fork (.fork (leaf 46734143692805) (leaf 55531042086981)) (.fork (leaf 46734412128261) (leaf 802244386511814691661852196868)))) (.fork (.fork (.fork (leaf 44535388905541) (leaf 48933972287557)) (.fork (leaf 51132995575877) (leaf 4227397))) (.fork (.fork (leaf 4342085) (leaf 4391237)) (.fork (leaf 47834058006599) (leaf 43435608825863))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56630687883271) (.fork (leaf 807196751205662006868798095366) (leaf 807196751205662003570263212038))) (.fork (.fork (leaf 48934106505287) (leaf 4211015)) (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)))) (.fork (.fork (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)) (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140))) (.fork (.fork (leaf 62129454063689) (leaf 66527500640329)) (.fork (leaf 4227401) (leaf 4260169))))) (.fork (.fork (.fork (.fork (leaf 4276553) (leaf 4342089)) (.fork (leaf 4391241) (leaf 58829174317131))) (.fork (.fork (leaf 817101480593356630685620125706) (leaf 44535523156043)) (.fork (leaf 4211019) (leaf 4292939)))) (.fork (.fork (.fork (leaf 4342091) (leaf 822053845287203943693542785036)) (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188))) (.fork (.fork (leaf 822053845287149898848545570828) (leaf 822053844696854088489839919116)) (.fork (leaf 822053845287203943693542834244) (leaf 4227405)))))) (.fork (.fork (.fork (.fork (leaf 4292941) (.fork (leaf 4309325) (leaf 4342093))) (.fork (.fork (leaf 4391245) (leaf 61028197556295)) (.fork (leaf 61028197556239) (leaf 827006209981051255601953816590)))) (.fork (.fork (.fork (leaf 827006209980988204657079271438) (leaf 62129856716879)) (.fork (leaf 4211023) (leaf 44535523156041))) (.fork (.fork (leaf 62127843434573) (leaf 44535523155985)) (.fork (leaf 62127843434513) (leaf 62127843418185))))) (.fork (.fork (.fork (.fork (leaf 62128917192781) (leaf 62127843418129)) (.fork (leaf 62127843385361) (leaf 836910939368709853920291733522))) (.fork (.fork (leaf 4391251) (leaf 51133264076821)) (.fork (leaf 841863304062557166928214392852) (leaf 841863304062539150880236142612)))) (.fork (.fork (.fork (leaf 66528305946709) (leaf 4391253)) (.fork (leaf 65426781003847) (leaf 66528440164439))) (.fork (.fork (leaf 48934106603593) (leaf 66526426882133)) (.fork (leaf 66526963769431) (leaf 66526426882121))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526426882073) (.fork (leaf 66526963769429) (leaf 66526426865737))) (.fork (.fork (leaf 66526426865689) (leaf 66526963769417)) (.fork (leaf 66526963769369) (leaf 66526426767385)))) (.fork (.fork (.fork (leaf 51133398278171) (leaf 51133398212635)) (.fork (leaf 67626206978075) (leaf 67626072629275))) (.fork (.fork (leaf 53332555817037) (leaf 68725718605901)) (.fork (leaf 68725987057749) (leaf 68725987057741))))) (.fork (.fork (.fork (.fork (leaf 68725718556749) (leaf 68725718556701)) (.fork (leaf 68725718491165) (leaf 53332555800657))) (.fork (.fork (leaf 53332555800609) (leaf 53332555735073)) (.fork (leaf 4366867) (leaf 124801751244899)))) (.fork (.fork (.fork (leaf 124802288148579) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (leaf 4243811))) (.fork (.fork (leaf 4276579) (leaf 4358499)) (.fork (leaf 4391267) (leaf 59930430972003)))))) (.fork (.fork (.fork (.fork (.fork (leaf 64328477483107) (leaf 64328209031237)) (.fork (leaf 55531981545509) (leaf 881482221023039860632889884708))) (.fork (.fork (leaf 4243813) (leaf 4276581)) (.fork (leaf 61029942616163) (leaf 65428391780451)))) (.fork (.fork (.fork (leaf 61029808365607) (leaf 65427854876711)) (.fork (leaf 886434585716887172541300916262) (leaf 4276583))) (.fork (.fork (leaf 66528037642343) (leaf 62129454243881)) (.fork (leaf 66527500754985) (leaf 66528037642341))))) (.fork (.fork (.fork (.fork (leaf 62129454227497) (leaf 66527500738601)) (.fork (leaf 66528037642313) (leaf 66528037642281))) (.fork (.fork (leaf 62129453998121) (leaf 66527500509225)) (.fork (leaf 70926621089897) (leaf 67627415068771)))) (.fork (.fork (.fork (leaf 61030076801099) (leaf 67627146567755)) (.fork (leaf 58830516477995) (leaf 59930564993069))) (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 59930162339885) (leaf 68726792233005)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69826572574827) (.fork (leaf 62129856929871) (leaf 62129856929839))) (.fork (.fork (leaf 69826572574823) (leaf 62129856897103)) (.fork (leaf 62129856897071) (leaf 69826572574767)))) (.fork (.fork (.fork (leaf 62129856700463) (leaf 906244044492244896076461097006)) (.fork (leaf 70927023743087) (leaf 4211055))) (.fork (.fork (leaf 4260207) (leaf 62129856913489)) (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112))))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368)) (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208))) (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (leaf 4309361)))) (.fork (.fork (.fork (leaf 4334095) (leaf 4358513)) (.fork (leaf 4391281) (leaf 65428794531939))) (.fork (.fork (leaf 67627817787491) (leaf 67627952005219)) (.fork (leaf 65428660183123) (leaf 65428660183091)))))) (.fork (.fork (.fork (.fork (leaf 68727597867123) (.fork (leaf 66528306159701) (leaf 66528306159669))) (.fork (.fork (leaf 68727597867109) (leaf 68727597867093)) (.fork (leaf 68727597867061) (leaf 66528306045013)))) (.fork (.fork (.fork (leaf 66528306044981) (leaf 66528305913909)) (.fork (leaf 70926889590901) (leaf 66528440377431))) (.fork (.fork (leaf 66528440377399) (leaf 69827109511255)) (.fork (leaf 66528440279127) (leaf 66528440279095))))) (.fork (.fork (.fork (.fork (leaf 66528440148023) (leaf 926053502972486242928262037558)) (.fork (leaf 4211063) (leaf 4358519))) (.fork (.fork (leaf 70926621139001) (leaf 66528440164409)) (.fork (leaf 66528306077785) (leaf 66528305946681)))) (.fork (.fork (.fork (leaf 70926620893241) (leaf 931005867666333555936184696888)) (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776))) (.fork (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104)) (.fork (leaf 931005867666333557036501762136) (leaf 4227449))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4301323))) (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4391289) (leaf 69827377979483)))) (.fork (.fork (.fork (leaf 137997098901619) (leaf 68727732002907)) (.fork (leaf 137997098901611) (leaf 137997098901595))) (.fork (.fork (leaf 137997098901563) (leaf 137997233119347)) (.fork (leaf 137997233119323) (leaf 137997233119291))))) (.fork (.fork (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4227453)) (.fork (leaf 4243837) (leaf 4268551))) (.fork (.fork (leaf 4292989) (leaf 4325757)) (.fork (leaf 4358525) (leaf 69827243663423)))) (.fork (.fork (.fork (leaf 4235779) (leaf 70927023841393)) (.fork (leaf 70927023808625) (leaf 70927023808577))) (.fork (.fork (leaf 70927023743041) (leaf 70926889590897)) (.fork (leaf 70926889590849) (leaf 70926889525313)))))) (.fork (.fork (.fork (.fork (.fork (leaf 70926621089889) (leaf 70926621089857)) (.fork (leaf 70926620958785) (leaf 74225961426947))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4407683)) (.fork (leaf 4440451) (leaf 4473219)))) (.fork (.fork (.fork (leaf 4505987) (leaf 4571523)) (.fork (leaf 108311895646339) (leaf 960700713901814876047806603268))) (.fork (.fork (leaf 4440453) (leaf 4473221)) (.fork (leaf 4505989) (leaf 4538757))))) (.fork (.fork (.fork (.fork (leaf 4571525) (leaf 83022725570691)) (.fork (leaf 109411004637315) (leaf 965653078595662189055595044870))) (.fork (.fork (leaf 4407687) (leaf 4473223)) (.fork (leaf 84122371432583) (leaf 110510650499207)))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 84122371432581)) (.fork (leaf 110510650499205) (leaf 110511187370117))) (.fork (.fork (leaf 110511187435657) (leaf 88520954880137)) (.fork (leaf 101716168220809) (leaf 85221748859011)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 111610833232003) (.fork (leaf 95117487743109) (leaf 95118293082253))) (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (leaf 113810124972175)))) (.fork (.fork (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062)) (.fork (leaf 131405532487823) (leaf 4456847))) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)) (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288))))) (.fork (.fork (.fork (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)) (.fork (leaf 123709085196433) (leaf 4424081))) (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (leaf 4571537)))) (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (leaf 116008879808643))) (.fork (.fork (leaf 99516339658901) (leaf 99516071190661)) (.fork (leaf 117108257235077) (leaf 117110136316053)))))) (.fork (.fork (.fork (.fork (leaf 117110136283269) (.fork (leaf 101716973527189) (leaf 87421443301511))) (.fork (.fork (leaf 100615985504407) (leaf 100615582834823)) (.fork (leaf 118207768879239) (leaf 118209782161559)))) (.fork (.fork (.fork (leaf 118209782145159) (leaf 101717107744919)) (.fork (leaf 119311441272983) (leaf 1010224360840251973481186525208))) (.fork (.fork (leaf 1010224360840251973481320742936) (leaf 1010224360840220446634527490072)) (.fork (leaf 1010224360840251973481320841240) (leaf 1010224359954776731096469012504))))) (.fork (.fork (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 1010224360840251973481320841352)) (.fork (leaf 106115288539289) (leaf 4424089))) (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4522393) (leaf 4571545)))) (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)) (.fork (leaf 4489627) (leaf 4522395))) (.fork (.fork (leaf 1025081454921766890906921844766) (leaf 4489631)) (.fork (leaf 123705863954585) (leaf 123705863954577))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123705863938201) (.fork (leaf 106113677861009) (leaf 123705863905425))) (.fork (.fork (leaf 123708011454617) (leaf 123708011454609)) (.fork (leaf 141302345244833) (leaf 99517413531813)))) (.fork (.fork (.fork (leaf 99517413499013) (leaf 127005875364007)) (.fork (leaf 97318390292525) (leaf 95119232573485))) (.fork (.fork (leaf 97318390243373) (leaf 103915728511021)) (.fork (leaf 97318390046765) (leaf 103915460010029))))) (.fork (.fork (.fork (.fork (leaf 95118829920301) (leaf 103915459813421)) (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622))) (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)) (.fork (leaf 4407727) (leaf 4489647)))) (.fork (.fork (.fork (leaf 106114751783085) (leaf 97318524526737)) (.fork (leaf 97318390276241) (leaf 106114751766673))) (.fork (.fork (leaf 132504104607917) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756)))))) (.fork (.fork (.fork (.fork (.fork (leaf 1079557465668652625655669882932) (leaf 1079540540559590555808458506292)) (.fork (leaf 4440501) (leaf 4473269))) (.fork (.fork (leaf 1084509830362486425114991837238) (leaf 1084509830362490931463398277174)) (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542)))) (.fork (.fork (.fork (leaf 106115691389111) (leaf 4407735)) (.fork (leaf 106115288719541) (leaf 101717107974313))) (.fork (.fork (leaf 101717107974297) (leaf 106115288719513)) (.fork (leaf 106115288703129) (leaf 101716973658265))))) (.fork (.fork (.fork (.fork (leaf 106115557187757) (leaf 106115557138605)) (.fork (leaf 106115557073053) (leaf 139101174472877))) (.fork (.fork (leaf 140200686117051) (leaf 106115691372719)) (.fork (leaf 140200686117047) (leaf 140200686117039)))) (.fork (.fork (.fork (leaf 140200551833775) (leaf 141304358510783)) (.fork (leaf 106115288670369) (leaf 1109271653573446052925511303232))) (.fork (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776)) (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1109252612881106658073752371264) (.fork (leaf 4424129) (leaf 4489665))) (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4596271) (leaf 124807791796355)))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 117111478853765) (leaf 1119166712108040132263515553860))) (.fork (.fork (leaf 4473285) (leaf 118211393167559)) (.fork (leaf 113812943986823) (leaf 118210990497927))))) (.fork (.fork (.fork (.fork (leaf 1124119076801887445271303995462) (leaf 4587975)) (.fork (leaf 128106595147973) (leaf 1129071441495734758279226654792))) (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 1129066605497276867736515969096)) (.fork (leaf 4424137) (leaf 4473289)))) (.fork (.fork (.fork (leaf 4587977) (leaf 1134023806189555049689116655690)) (.fork (leaf 4407755) (leaf 4587979))) (.fork (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806)) (.fork (leaf 1143928535060736335292688089166) (leaf 1143923699357457876775989264462)))))) (.fork (.fork (.fork (.fork (leaf 1143928535577249675705230868558) (.fork (leaf 140203773386959) (leaf 4407759))) (.fork (.fork (leaf 4587983) (leaf 123709085573321)) (.fork (leaf 114912858284177) (leaf 123709085573265)))) (.fork (.fork (.fork (leaf 123709085524113) (leaf 121510330671253)) (.fork (leaf 123709890961621) (leaf 1163737994057491022556762914902))) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 1163737994057491022557568221270)) (.fork (leaf 4407767) (leaf 4587991))))) (.fork (.fork (.fork (.fork (leaf 119311441764505) (leaf 123709622509769)) (.fork (leaf 123709622509721) (leaf 119311441666201))) (.fork (.fork (leaf 123709622493385) (leaf 123709622493337)) (.fork (leaf 119311307448473) (leaf 123709622395033)))) (.fork (.fork (.fork (leaf 136904298930329) (leaf 122610379350171)) (.fork (leaf 121510733373595) (leaf 123709890978005))) (.fork (.fork (leaf 123709890928797) (leaf 1178595087880760525202285363292)) (.fork (leaf 4587997) (leaf 140202833862875))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123710025162959) (.fork (leaf 140202833862871) (leaf 140202833862863))) (.fork (.fork (leaf 123710025097375) (leaf 140202833862815)) (.fork (leaf 140202699579599) (leaf 141304358772959)))) (.fork (.fork (.fork (leaf 141302345490653) (leaf 141302345474265)) (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952))) (.fork (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416)) (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632))))) (.fork (.fork (.fork (.fork (leaf 4424161) (leaf 4489697)) (.fork (leaf 4522465) (leaf 4538849))) (.fork (.fork (leaf 4563499) (leaf 4588001)) (.fork (leaf 1193447346517305449837751713954) (leaf 4473315)))) (.fork (.fork (.fork (leaf 128108474425541) (leaf 128108608643271)) (.fork (leaf 131407411962059) (leaf 138004481728715))) (.fork (.fork (leaf 140203773485263) (leaf 140203773255855)) (.fork (leaf 4530727) (leaf 140204310192311)))))) (.fork (.fork (.fork (.fork (.fork (leaf 4497955) (leaf 140204578857083)) (.fork (leaf 140204578791547) (leaf 140204578660475))) (.fork (.fork (leaf 140204578398331) (leaf 4465183)) (.fork (leaf 1262776220732490710621275799678) (leaf 4407807)))) (.fork (.fork (.fork (leaf 4432411) (leaf 141304358904033)) (.fork (leaf 141304358772929) (leaf 1089541))) (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1155085) (leaf 1171471))))) (.fork (.fork (.fork (.fork (leaf 1220629) (leaf 1286173)) (.fork (leaf 1302559) (leaf 1318945))) (.fork (.fork (leaf 1351717) (leaf 1368103)) (.fork (leaf 1384489) (leaf 1400875)))) (.fork (.fork (.fork (leaf 1450033) (leaf 1515577)) (.fork (leaf 1548349) (leaf 1564735))) (.fork (.fork (leaf 1581121) (leaf 1613893)) (.fork (leaf 1630279) (leaf 1646665))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1663051) (.fork (leaf 1679437) (leaf 1695823))) (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1777753) (leaf 1810525)))) (.fork (.fork (.fork (leaf 1826911) (leaf 1843297)) (.fork (leaf 1876069) (leaf 1892455))) (.fork (.fork (leaf 1908841) (leaf 1957999)) (.fork (leaf 1974385) (leaf 2007157))))) (.fork (.fork (.fork (.fork (leaf 2023543) (leaf 2039929)) (.fork (leaf 2072701) (leaf 2089087))) (.fork (.fork (leaf 2105473) (leaf 137998441078801)) (.fork (leaf 99516070404121) (leaf 100617461096501)))) (.fork (.fork (.fork (leaf 138000991215671) (leaf 9663807499)) (.fork (leaf 9664815120) (leaf 11677319179))) (.fork (.fork (leaf 12080021515) (leaf 12080734260)) (.fork (leaf 12885426187) (leaf 12886040640)))))) (.fork (.fork (.fork (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13825064971))) (.fork (.fork (leaf 13825564750) (leaf 14227767307)) (.fork (leaf 9866182672) (leaf 9663963152)))) (.fork (.fork (.fork (leaf 10939924496) (leaf 98965710602256)) (.fork (leaf 105562780467216) (leaf 9664225296))) (.fork (.fork (leaf 13087408144) (leaf 109960827043856)) (.fork (leaf 113259361976336) (leaf 116557896908816))))) (.fork (.fork (.fork (.fork (leaf 11678146606) (leaf 12080799796)) (.fork (leaf 12886106176) (leaf 13422977096))) (.fork (.fork (leaf 13825630286) (leaf 14228283476)) (.fork (leaf 14362501206) (leaf 11678277678)))) (.fork (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 12885426211) (leaf 12886237248))) (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 13825064995) (leaf 13825761358))))))) (.fork (.fork (.fork (.fork (.fork (leaf 98967723868206) (.fork (leaf 105564793733166) (leaf 11677491246))) (.fork (.fork (leaf 109962840309806) (leaf 113261375242286)) (.fork (leaf 116559910174766) (leaf 105565196386356)))) (.fork (.fork (.fork (leaf 12080144436) (leaf 13087703092)) (.fork (leaf 109963242962996) (leaf 113261777895476))) (.fork (.fork (leaf 116560312827956) (leaf 12885450816)) (.fork (leaf 13087801408) (leaf 109964048269376))))) (.fork (.fork (.fork (.fork (leaf 113262583201856) (leaf 116561118134336)) (.fork (leaf 117660629778496) (leaf 13422362691))) (.fork (.fork (leaf 13423370312) (leaf 13825065027)) (.fork (leaf 13826023502) (leaf 14227767363)))) (.fork (.fork (.fork (leaf 113263120072776) (leaf 116561655005256)) (.fork (leaf 117661166649416) (leaf 116562057658446))) (.fork (.fork (leaf 117661569302606) (leaf 2236427)) (.fork (leaf 2236555) (leaf 2433035)))))) (.fork (.fork (.fork (.fork (.fork (leaf 2433163) (leaf 2531339)) (.fork (leaf 2629643) (leaf 2629771))) (.fork (.fork (leaf 2695179) (leaf 2695307)) (.fork (leaf 2727947) (leaf 3022859)))) (.fork (.fork (.fork (leaf 3088395) (leaf 3121163)) (.fork (leaf 3285003) (leaf 3285131))) (.fork (.fork (leaf 3350667) (leaf 3530891)) (.fork (leaf 3678219) (leaf 3678347))))) (.fork (.fork (.fork (.fork (leaf 3743883) (leaf 3793035)) (.fork (leaf 3940363) (leaf 3940491))) (.fork (.fork (leaf 19932512272) (leaf 21543125008)) (.fork (leaf 24764350480) (leaf 25301221392)))) (.fork (.fork (.fork (leaf 25569656848) (leaf 27448705040)) (.fork (leaf 30133059600) (leaf 32280543248))) (.fork (.fork (leaf 2433171) (leaf 2531475)) (.fork (leaf 2629779) (leaf 3022995)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3088531) (.fork (leaf 3350675) (leaf 3530899))) (.fork (.fork (leaf 3580051) (leaf 3596435)) (.fork (leaf 3678355) (leaf 3858579)))) (.fork (.fork (.fork (leaf 3940499) (leaf 2236451)) (.fork (leaf 2236579) (leaf 2433059))) (.fork (.fork (leaf 2433187) (leaf 2531363)) (.fork (leaf 2629667) (leaf 2629795))))) (.fork (.fork (.fork (.fork (leaf 2695203) (leaf 2695331)) (.fork (leaf 2727971) (leaf 3022883))) (.fork (.fork (leaf 3088419) (leaf 3121187)) (.fork (leaf 3285027) (leaf 3285155)))) (.fork (.fork (.fork (leaf 3350691) (leaf 3530915)) (.fork (leaf 3678243) (leaf 3678371))) (.fork (.fork (leaf 3743907) (leaf 3940387)) (.fork (leaf 3940515) (leaf 18322145326)))))) (.fork (.fork (.fork (.fork (leaf 19932758062) (.fork (leaf 21543370798) (leaf 22080241710))) (.fork (.fork (leaf 24764596270) (leaf 25301467182)) (.fork (leaf 25569902638) (leaf 26912079918)))) (.fork (.fork (.fork (leaf 27448950830) (leaf 30133305390)) (.fork (leaf 32280789038) (leaf 18322194484))) (.fork (.fork (leaf 19932807220) (leaf 21543419956)) (.fork (leaf 22348726324) (leaf 24764645428))))) (.fork (.fork (.fork (.fork (leaf 25301516340) (leaf 25569951796)) (.fork (leaf 26912129076) (leaf 27448999988))) (.fork (.fork (leaf 27851653172) (leaf 30133354548)) (.fork (leaf 18322292800) (leaf 19932905536)))) (.fork (.fork (.fork (leaf 21543518272) (leaf 22080389184)) (.fork (leaf 22348824640) (leaf 24764743744))) (.fork (.fork (leaf 25301614656) (leaf 25570050112)) (.fork (leaf 26912227392) (leaf 27449098304))))))) (.fork (.fork (.fork (.fork (.fork (leaf 28925493312) (.fork (leaf 30133452864) (leaf 31072976960))) (.fork (.fork (leaf 32280936512) (leaf 2236483)) (.fork (leaf 2236611) (leaf 2433091)))) (.fork (.fork (.fork (leaf 2433219) (leaf 2629699)) (.fork (leaf 2629827) (leaf 2695235))) (.fork (.fork (leaf 2695363) (leaf 2728003)) (.fork (leaf 3022915) (leaf 3088451))))) (.fork (.fork (.fork (.fork (leaf 3121219) (leaf 3285059)) (.fork (leaf 3285187) (leaf 3350595))) (.fork (.fork (leaf 3350723) (leaf 3530819)) (.fork (leaf 3530947) (leaf 3678275)))) (.fork (.fork (.fork (leaf 3678403) (leaf 3743939)) (.fork (leaf 3793091) (leaf 3940419))) (.fork (.fork (leaf 3940547) (leaf 18322358344)) (.fork (leaf 19932971080) (leaf 21543583816)))))) (.fork (.fork (.fork (.fork (.fork (leaf 24764809288) (leaf 25301680200)) (.fork (leaf 25570115656) (leaf 26912292936))) (.fork (.fork (leaf 27449163848) (leaf 28925558856)) (.fork (leaf 30133518408) (leaf 32281002056)))) (.fork (.fork (.fork (leaf 18322407502) (leaf 19933020238)) (.fork (leaf 21543632974) (leaf 22080503886))) (.fork (.fork (leaf 22348939342) (leaf 24764858446)) (.fork (leaf 25301729358) (leaf 25570164814))))) (.fork (.fork (.fork (.fork (leaf 26912342094) (leaf 27449213006)) (.fork (leaf 30133567566) (leaf 32281051214))) (.fork (.fork (leaf 18322456660) (leaf 19933069396)) (.fork (leaf 21543682132) (leaf 24764907604)))) (.fork (.fork (.fork (leaf 26912391252) (leaf 28925657172)) (.fork (leaf 30133616724) (leaf 18322473046))) (.fork (.fork (leaf 24764923990) (leaf 25570230358)) (.fork (leaf 26912407638) (leaf 30133633110)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [29856974738307892275596510602104833,249914984625692740376979467474434691078,19959713518988996835090832587165705,149555675439302476629079998582422769681,29858083935002714665165517558812694,15659842670925289361162544214577177,26611551472501694385986224773140507,3644649027684030516660369002529,180786690887054981592196098807461842978,2795589178279578608743152335584827031729545696354209435686,43567507215594198805125342282715176,252573765135816230549585931142220648489,42512821916204311943080085215842346,180786690887057399296261342489443831852,2177945403340812686520137377560824216293424,204715716399240931661029344854877540402,43567269502090665129625028923592756,17525824332698954829484502415052855,4753999269073820604872522731576,139864739897,140940972090,145237708859,110339657789,3644650234838908657026756775998,249067055363634347733618751,3644650234838908665822849798209,252573765135816230549585931148931764290,319035490701483669729178003869753413699,42269670743487100654289191162679365,29856974738307892383682901658996806,2951377208353343733151826251847,139865002056,212692057483959033993285391561339703369,140938743882,3347527697054309484932488564811,146311647308,142013272141,3644632100508856551023087980624,3288099320137791868688260272209,3288099321908733349556975439954,3268289863133344097525284802643,28337441763843861024853,212692057929625910616795628322530791574,162180745131974368052331511499049046200,149555675439298849851621154694898651387,3169281252668872079474821173549,26611640623527778859129845882032430,196739374274607258476056057037340283184,25962752021863400093065534578921781,25962752094399687139706233443356982,3624840776063483376198047174968,35537218124944732637011940046737726,196739374185455023761037313553412002112,6253255345981935462115528870485532535650214847028516917570,51226667692513078738093933077536966926807767879973614014206284,24015571433298488652639064568369499,196735561181581219780415100482062913958,6253255333558903935860471698276513028942537399615018537432,51226667692513078738093933077536966926808654548699040265310686,164836198801978249236536777690477924832,231612340943130958362421483795996727291347030961798050759649049391077091709434,11927294933276084880582441578303996,212692057483930019773614647058216292861,285803329829581244222516873671405408767]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1418353703492706271200629535404089102564940568710125318696063170175487932940748198031009384219361102511576472973858505134621490936966936896825763094621441850051504114100691396034065453018482161249807394160026492238343244177634681678667326653741017936218932379672012373818648221091952427928598121089139971894321580853192241031663508144879307284293492678545187331408832647109058373009008429265204029492615689473051172911580932107044649494512726033104300747776887870099550492903262891906529790205888957247521270335321599536749460081662128441664348077434531359853074946991452963299570386967300403372989914023041438717331380498990446336365047328414145868669629825490822287699888605089296926510153805870188595053749948600565963955185649365879589371124855746647482873152021650879256901560389294225217765651883863605749237181628460002273764926938028359473625188044494553057295857582958643314858415435173963452582660511883933547921453750086030555121897694450066897633552516225760712420910367712409316037381136807582067433564868584334677446355598173269548123961102446469172039861162342694036167401501784758539912553310627000406712585276642358684658681234394773213695835035237061875742839887450440917675169341255353631664903654082371747367021534113163942792940424587036867767197245387736941608252632940407931978928834977601062376614746574900494448940650559468611994753928069657741769037287881909406884986769982046348901949630474345951572059084857315964844298442772503932615954713019144240979641711564878998171206478083351204331257109026851103770762379914492486850976336018562869586968981964411350686545802941940985272211920890014704628821360812891197275580083643656430181250483697471254060861223720180643276029983636880373514298933143813189073599086707604020662105907369118501531578045721843255011437492686832334170263512863001406959955534792571096669619448239013238023766905626701252007922489590635356158785612849767626317332627618395211823938208997786849595767297939385520294906192368455987938701866857014620530437767632528999776262177523109629284530379516191826092259833065798638691468481399284038414396843587541587664504756242649575605928049122431864866872056501454419799690582879773501086814401535680021701951053445897013225854581118432847095987620599737923066782915706496157752002766149901448338280659995076034434631604869979051296809277681535270970962784850239304885274457484327827402959393912310513691586002879482981494572625491341965884249624611744514753647061694940812196795684595451630099654077099204863098583918648160017926370402159844399874131437569916359010789882297906655079365952962340179016664328840316611735750284987369480797239738282358185894539976214784342672854412698490819750845116098191906805074916970610806665961315024072259936858545683294057699977532670329002298773168012863457049571764364451772225757814998511257974807380937837666250720889840669074239224727723271298251598308958233969306846131640072078717040952784647601719808070607376208372920768975199424167990752439328747597111422934997095174083456915678471631226121916554917079184078159946563868246339853011216002757992842457000752455593590450635310745825094947277622216474)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [265862476172014914599720371987679810072,26936109646286007343011323707789856,43162096766047774152942870219264545,220668398865760987745790957904384791178,43242750948432238402841872903017100,271180037251692689122488069898568995580,271179793743935201531046476141237637885,30830530399284353119650688324735742,3723878398533908730527130325763,265862476172014914599720371986606068484,297767842154862020708585894520412967686,38944762048520955705410162441327368,2911758290802637286683556647692,4575694797429831507103958143759,38944454997077333360948870497735442,2003742094175831478059071972453712238383894,25962752089563983969351706162402075,271180767438245461506337321580575331101,289791500535351403257753963260164870943,25962752089568706389893164498195233,297767761025218770251015761027040023332,15482310338238623397644346865956762846185014508019107223813386339556323096612144714534,180786691213871151963536491380830638887,36348603640774365979220955191317289,25962752089563983807211123655054123,41657524977320113908159717963498964063937754141488,285803329997958016003047179914728379185,42594189297145527381072347183256371,4575714140242945341170752361268,38944762012252738377101318684676917,244587769029903480873579303445681705784,244597423605440923147914468705386664762,212692057454238801643915383324452229948,44542568424457712653901311507501886,212692057454248473050364196373801210688,23447356888771741744569669006988099,45676208416060176035548359264218801572232045073223,41945152189828673927506035142103880,24016036850396227171037260188619596,2733473160643470340087429075789,30830530399281991810323858977592146,218009618434841479800169116966624727892,60628377673685872147910174266880786750230407877361459945745335882152710998,30830530399284353119650679734309720,3704068939758483449699226030937,29856974723799453788243500499112794,1644360053834124834132871930343378427253595,22392612138036380899976930207601500,1101580559825538042718301262144090851154053824177017697,30506011845625926320801133582652259,24015571422417713554258430401975142,126831086201922478007838507034666045070337156111105109500029998686728315846670868975915884,180786690887057403723516010550748517229,30506011845625926320801136804270958,42837340469862738669863241236419443,43486615319706200879726026239841143,60517949732142044015033716678269505798261482880954705513514299382734033787,60959661498336640097429541053455235427218353855173610253044700933057188732,138791064445,138790015870,138790802303,138791588736,138791850881,138791981954,138792113027,138793161604,138793423749,41944676733798531495709248820712326,41944914447302065171209562179834759,5120248157181329974775091893128,139867362185,42269195287456958222492404841288587,145239020428,145240331149,145237971855,145238627216,145238758289,59744954141296679983118525516509327492316665928923650466684532781506401170,59744954141301500870841024021694478947586958676071622219336096669668512659,140937696149,140938351510,140939400087,42593713841115384949275560861864858,142011306907,142012093340,142014452637,143086883742,143085048735,143085179808,143085573025,143086752674,143086949283,143087014820,43242988661935772078342186262139813,144158790566,144159576999,144160363432,5318318563466990818758951769001,147384472490,147385389995,147386045356,147385914285,148457952176,61070089439880468230305998642066516379187278851580364685275737432475866034,149534315443,150605697973,150605435830,61953512972269660395097647392437975637101020800018174164336540533122175928,42269611266746657269405941041075129,42270799756893072633023721590887354,42595318310551499359806877611463611,42595338120010274713030112283136956,44217594224227918884573400583508925,44542112777886345611356556604085182,44866631331544772338139712624661439,45191149885203199064922868645237696,45515668438861625791706024665813953,43893095480028267547037878207058882,44542132587345121000604190248211395,44461240662433752828473741698601924,147559723946251545330891653935021364165,25963197756440607443559670334100422,23366871025121762210432779341534151,26936753373896771997326899487871944,37159692081219339868212979138925513,3644646609242095408873055228874,3169281252668908119266956415947,3169281252668872081673844429772,2614616409171798506208734876621,2852329912262680086762054226894,4437086614293784211702045217743,4437010451524426632295009489872,4437086614293820249297304687569,3723878398533908730527935632338,3723878398533872701730916668371,3723878398533908756916214698964,3723869935610413541557664486357,3763492480381300689683561190358,3723878398533908756920510714839,3644650234838872628229737812952,2674044787859293618926168249305,216680227991626147812073671582868935642,4753961791930654664802058638299,4753999269073784576075503768540,4516285765982939033117443494877,4516285765982939033116906623966,3307908778618033211142551573471,216680227991626147811965585191812043744,3723878398533908756920509666273,2931567749578026538715247285218,3248480404358026903089242706915,3248480404358026903088705836004,5051104882929962842485103203301,4575694797429831507103957062630,4575714142308998702820923479015,4516266421989107470946063881192,215350837716757361801984392577199215593,3288099321908733349558586053610,3288099321908679299764377228267,4753999269073820613670763238380,4575714142308998702820921644013,4575714142308998702819847902190,4753999269073820613668615754735,4714380351523042100809141457904,4437086614293820240499064181745,4437086614293820249295157203954,3169281252668908119269104423923,3644650234838908665829293298676,3644650234838908665829292250101,3307908780684086572791647114230,3149471793893482829642153792503,2931567749577900431328611144696,2931567749578026538715785073657,2931567749578026538715784156154,2931567748397308810611199841275,3248480404358026903089244673020,3248461060364195340917863093245,3248480403177309174984658392062,3248480404357900795702069695487]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1750023338052030513971147783421064636936349697153798342947571659334491705904209697130995078247224354079682680306150095480928480094872477125037275107976740412934973921618881997167740053763345527674207256718814404242417903626682119067435106828211196070329140939600638590340737124143059980237450801412651031932532662009066876500596807790628187331517268926170695342447644746811318726206041676452246253668829451647485958526256375559842095873067794510163444015278011573462916564196190360398707300243146754061368770006297789314233803243650483655566676905868669136602729098231841276560764692844231551387086677352057366921240872809025222817500836233418032616746667655663835577773148798886885220745018652924652065731170468208421033739495768272376305490419591309208670551059704215007752654636204323384468586439189096677097560335053843662396541919601518693853888125967043924422842550280377807275890125357868659221845507628933512183737648464176539063187612632640562083961462843630857305189170682972376583067489894847312155242534553307788171228343502154660674978278387829164232409762572811770280914891397289287832684207797747445997707467660174952899343893001053516108840542747159642125948199089204858729123079167133986491478622448582209381331302881280323347903959998024950457505852277274338645657484267513574374273069110943971625419419428484447174131650309409008711341750350521742538534151173098672242182448133734526700590089605551112313239656036804893867978688938292215773755824142255815423720016640523785006504744557898405275463085363109763895512919252462655839739557041289896766744099339964796793073176348408134854623819311649338272854145786028012111517237429089757508346068417052302125079182427583357004637894677025207948273188066282363598888910524353445491165960521823192933215457183551268090066289552406318472511634687803928550169276001778135162819650591014582190969002591290876509857889912079431953536174103803006202043331707070087590527348617972776537814870101212718488288078954282062172823490567421246075912557641471834813553725480722225267946962765068970858139687349415627688918359119419854925749514677548806848414939024940161749152923312112827021466896901719916985317349553080882124978635425417135384154725066001829554251656245432406191945101265366254860704080948355634718690593979877349750402281890108935538628308661037230253415768355413273178899793463276681363441062129965465740515808735101187902770802250713452519248299927442584153679101558076510549738597932368138151977054760132006009545954443540426819949559871858746253648743435223475186216313139644316743146438632708033711097194498592263963519272539376372510987179672047604757934968564814325390829752468318904898441797516775433345662711931304052901222191495838566674633259050126690944535817603665095951850457036149777067345590363623586162608607081587323446725518681686387453118221204678302822068142191641570651132114615762305775580024412654421853735007887090451831683580063954268275921284892381735663078425826329866066352541214538201393766543024401960463665290161997818339179779506789668229057229870512177140345194696202921080419293687013146232612496741654931938681765958792454659638209561508378216139170733799453563107857689788744022755568469710633853763382681189958309410673007120270255600256024144682594102987891433532977046334238803827623230549983087493999446606170680622383448533252541772138701588358836809421214232586916114743245617386808672983669378791985657749717531977676798820152751705958473689638672486101188967319551702600128693668985868734962727391219831068589264560633172585518261028421279742538890474501492100927297864061025115303478121734763209083374690968718890056324594451147205421792959288838472)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [24015492156778941549673108507726850,24015571433298488598595869039924229,3169272794910591342927906903047,36348603640773628055414814773613577,4437085405367964597072870511626,25962722379003041012127721604518923,5575692690974617825417313494770812951499969554,23933897005755848159244089678730259,34888101768912445249870628528559124,3211666669366701461346791100682493295813825558,22392701337419202919728546404504599,354244615838900883189965544579389297689,38944454997077481061004461380473882,353584789282056866021444330250694628382,36997254537398282319101285043016735,24015403025096113002293316307948577,30830976061325863755319075576910888,252563705030931376126233574522846286890,249905249019560549562810733912290759736,60517949774926568502584077394974253251089544258101462661343136102063838266,30830530399283615249872336041448508,26937050577430962818858707144053822,3479275619725248328983523385117586881175983168,38944762012251852933385782236812354,29856974733472188510733840984478787,29856974733472188510733840178254917,212690516020761455292052988652118086726,2874788520043643710325391624171279861748808,25962752094399687247816819930993738,496667669902846185377366439106499263870266510102122820128745816916461754815563,38944762048520955687397962955101260,25962752094399687139712835882325071,3644650234838800511252675728468,41378651200962255605644567039120469,30830530399283615249887734573470806,212686865177187307444816908431369081946,26611383109028836191610010159289437,5620408538847735341439116704470729969573631077,3644650234838314113696827479143,3288206923538307164594506208363,26286993318060046824709804441834605,265862475865002155865607695309296112750,96427611856398621942648690879728451308285640972216541248885874,3288099320875715681430851163251,265862476172013705378482625205320029305,751327671079381300143742187551609514912241527158019194,36348613619248819020188510105638013,34887794776707664004217072038155394,29856826164950110498593756398720135,29856826164950110480508988338771081,38944762048520955777469957113123978,16414829489969283978913743081716961676645405836,24015571422418008684149211246236815,4068701551844196830451387321079825970670484312971762182939432102479116501622494352,45191318289781158529746954191279251,26449272401930183902095359579624597,14808299225092788278620647887978696838375117976,2931567750906282192812317611161,3248480404210543035688134415514,22068687851214777970012093631698075,3248480403915305045320213468317,1742442458415276322546730454003616658527394,30506011845625926320798943149823140,23366871025125746707152700604683430,1595459959802725429652189596414422045134519129371415720,4437086614293658086717048525998,353583896776798888393265819896591226036,1030085803425866628615685379255,59746922266774745584381221060577480505184178595033345434083957567749657787,60628377673685872147910174266880786754883030430679925499050654745119462589,4575734691981878789866722366656,1039000258894649777139732421174366648475078248082850954530545997798725848645593212238129566913,354245183993966258135752028319805183172,4282233123276535247531950838859133605558686919,26449272401930184010181749831210184,289791500574969112473386983034631886028,446104400660633770826765517,285803329829580036330057194135986017489,121319087369427989526499044688662689905019254314195,271179793743946081863423007803809993941,993845963730354090201080174089524756296421469681980633,22068687852419423748623281525495009,24016086405474498940258565040116964,24015403015424706445376282910921957,3704068939758213198527815980266,30830530399283615249872344632399083,3723869935610413561348873786605,3763488853013491957046961411310,24015571422416532836517127920325873,3644650234838872628229469377779,289791500624483086086589599843102627064,29856974738307892383735677411693817,24015095995414188626730668753360122,252563705030939839788697532302248219899,25962752089563983933305310782461180,350936555684355638941192705867319153918,26936099727048771907200412662764800,354245183993957794326849152608494523652,180789044280397931634582743388680099078,25962742176372263093370273354126600,25962752079892577412450068075025673,3723869935315211557992236619020,29856826167367962083766625080087824,29856974733472189069193388112516369,32689002921395632641715080909346901385372881898038893614646134302807528724,29856826167367962137818616701555989,212690515951494842859830994535776785687,126832664798284822614446908722863289795908955653263902415060084154786977431393316193473816,24015403004542750683273349849847070,709263690873132317247529811613966863455957496393932642091871278371,312388539099347892855931011531362997540,163706025371166080703984609698564168187927975171368,29857420400348812579478538015905065,36997412994932974555168432090944810,38944762012252443247195142530569516,2931588303825807262225699214637,23907019602972479931723722499198583628280960308,30505942510102213083120784878834997,196739780002075849433127916062397175096,30506011840789780536695022758958394,24015571418791378817263514471896379,1889930459885701572167173298320254355673328902848092755799314114708745566750545213,291121621264178891503251301274023040318,3169277634155644630609611986239,38944762048520955543267370710373696,2896650335486922270927977336381814061733185,271180767418438420582623331999615292738,3644646608061341673967591003459,38944752108732128964166139625084229,265862394982954168886372903193915430222,265862475835275876673440246468148991312,271180036974392908297564157524103140689,33103021987555305858152680596968787,271179956003212031039557772898600752468,30505982130226771129770626296583510,30505942510100885079679265815663959,16414960158396883624308122157462081696673568090,354244615838900884223001227105633670491,4753998060147964961446329062749,5620277838513471104152997434859958932336874851,3248607357655079649977697572197,4753999269073820598275452966247,30506011848043777960030401059362152,37484418617267437644061476641084779,3248491284690277327364642051437,30505982130228837633523022038734190,297767842768886324823232579614715319663,30505942510100884917547477791118704,2814891514334511264904423498508034680886641,22068687892318255800852101250422150,54455112777958980425095,27422946905149826026989546490664328,1426203646406363384273394832777,23853123972658047252902510973785483,2931588309728765365812755436942,3644641772357937108058887198095,3169277632975053047279622985104,4437086614293694133112160032147,3644646608061449760358647895444,3644649027684030448490648081813,24016086405474351366305971874010518,3644646608061449813135206028695,3644632100508784434046025897368,23853846944154740722340325673244057,3723874771756197649870732563867,5199488416333533050810229986716,5437272044353652465894066197917,5427397541800995218319548552606,5397655544949697129464526443935,5556111869978225804651614344608,5159874335076400882013458011553,5199490834480320189646515672482,5358043881839388128300522247587,5476883707463961467058070394277,22068687852418981315028874801878438,25962752021863695313028312264906151,24015571384941455814010702051972520,29856905399157844589160423312758185,4575714142308980675212971578794,26611719832346299201820073306658219,265863855375866753692341680591165986220,18012661614532659342149860099495341,15482347399852234256990790687021320255926246418564516572586102853360929187554611467695,180786690887050145741343654714395563440,500290811069496053265924292119079060098751761443505423573822355936595374544305,41657524977319446616675792362226858838780171883954,15482310338240059068729204494441358583750547266224455256512973795595423487861959464371,1611651070329456825902275018425158424860084,110356576607101797108096330946540970069349691233717,279013817936219498615554967145427797052643889348486570659264224506002000456014251090777528,55635704398676391728570,330041766593454182076880315,26773830569670458164952863059580349,41945072953197184699051416328705470,43567665721489318332967196431586751,3644641772358171295239509677504,36348603713315375554471914755364289,1742442454764274234044086929946928127186370,16415090908576953839179075725307866783522526659,107872386159347065404812297706829627713147262336835170689193412,44542112798441774127815972010235334,21905774932368840270103697900541383,24989711405600417246976269611570635,36348613582981044467807019990554060,388070205934956382462776783,33103021952493062383989320865027537,26611551472500956498200064340235730,30506011840789337598651277476894164,2901971893439123215611988925883110001841621,489430664325502402421903153387741847531497879109441298191921859870732810753494,25962752021863399894898354881598935,3723878398533908756912188167641,38944762048520955777485337659217371,25962752089563983933311912147686876,2177945404801116451703865372547618703939037,2896563935017990779398043879188531699062238,37159692092101738279995128829875679,4714380351523042100796253967840,36672854840491326939714692990801377,319035490701483668695998192959147775459,102286267876,9048371541767018642498961886928035963296181382348410033643,1481004571746467187767210688394810408146412,13202983128245516506623520665225158532456879598,4437010450491282843585693619695,1481004571746467196229691425695015607834096,30830500683885788332508126117271027,36348603640773775629360802011059700,30343732759337937568186120579782133,24015403004543193477223899436586487,364890367446768142612498218911770252794,269076641816000910785210465843050503489208382523819498512558829005938614337432449681462782,66696020751470984332238641286424865389959195665997090630243839]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 36718783362990921103346017893134650940635907574906758298971826509007836172011564084414352896170190570428819365447467511868310028117788881451708275471027326563379611658058381234955339715811023338912344330671276633519475191496448249704987260729880839458124852799851991620738840500947459373181253100631293250563710731733218729106586864458403920785229662078754983797054205925704054189327459931118061017925171561900782407026452157863792526577929083114732144988832684935380656640797132947028397948029133245321513070720372737797134372585004355100900970567883327452315268723472002397839347185035450670884403358971557755146395876784448799792282549133255799529750179432397099982592931537328052247472164247663516281319247223317453216981831762387099688517386613421141575366171602267676421071916947682296766832023038636660748145994647676580510755703625519568279215756808506109749705683568293094822662573095182576399027193578263432156115718605969682942887526253315244537016858527332534995230469345067242290171243997568598324207475822059991513561798254050368574044573176996918926764147212409807183417098466184164363398014703866600236992066011477348188700546613016677988874406243016022157793581532843745550381268382235375157375958858876977172879103779223222659296002264746385550995671751246511966607764220866056942386089165583986462950432071873000726880860377437109770354318098646017972534680469897573111072606047020570210313210079880442839004957139697683048554238622664151574014224013628415042043448166551101625257527307280267815982019466532230237037702428651890954568298166982849326976395351669071229222483758509509857359146569434783176432074380166269753952366231020696475731853515398451552977323508076349415719391165080466694753884265513855647273809455658588449421063336723137697742512949865367160200006727188601782895555737904000085741093945154340013272524064779345134690428986072794328248347649331908129483114872832501632373654201005291701689756140442415045938028876683456264940610285705219625376801623480062271704751815554637768266379716544292965269137962443483386850681321181378779545009077551593186479626356760144970424112825705014847092485567988239733983290975204586283317286620859252955406465716499696713409763950624833221389679347711223673526926128520847132511230597706520609008805040607106106463776707715606308037658440876173625602780296285253430795278800877944538367295073663433322177401821656021345490815548623981079955173842021375103260426138667744631515759512134213135422396170178306959687730489422228864463885581609607617175920238401764094079123060170588155032766962317155025578644212279473203501774300367961001934730914709825538035267891176086620742406827407817164789963774367724528682574943778072824713333578979935789859958764128738495133537331476075314228054995009051331785771386596534509061116949088698039755238574528011954416708911221856074754755569857518989825646352112677880849887401984834587186331204476546324129198532564348231836214777338422225819313472545733802650805830956162212939391927238063836606654972503990747108780055410218589248134264338214621674301501008500712133565684015421851375925293102197555549910193123028042368316752290249345788841449995183012258454299954478194415573808609207545204944547429720054327250649926819290101387366164064256534493317859884506911730715378464486807256542367975586331289326278743910070713042224787221379107316659987408386072990196274021029248590502018332385485036994915237847050772047576409961001902324669279413952236014508368587436468355971666642858404994898786865510496823996942159624366396044352053331585143741791758428016347972744485057973495606968559448963525674936362053607275109847365746024601241568062583748952515652762718194674782943389364347709633022764642336016712074651297494376087412758211729458154908029843023899999696946535142275904383857486030371917768330176112184745522130657638775054027185497907726530412930667933285470108824135696362197652406785038536942992076525481895893238289822677949522635345668309836877238136349361382414527490189771272422141358174228677953815350987294976228261071069731311050314223947652525375867386674675862)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [116933333969616434252208668891460359412122296522240,23853123972658047252902511779091969,25800473008111698387069222691640837,29856974723800044570458016686970374,38944762048520955777467745472910855,38944752108731538506212998047077896,271180036954583449817358817478283367948,32454083870705731396463146419361295,99063469585,265863855375867962913309200400767260179,59744954184086025358391384738399226400415020053218379367164933388998317592,2357306247030429951114795390505,2357312293725581489278889858604,40288013329350044784173,60628377673687278488448051648742585921662824429070862565008900864246847026,44461240662437147047417496931341878,16714488301824730090027308998465086,297767842768886324675622598228019942975,250574081738822964200127396881602025029,36348603679460730148707435671459399,16227710467711493222587046312842825,196739780002075849433127916062397470283,47371563053654512604756,2941594590952405942802891413079,29938936276057447385418354583803488,2941454345225658593522458629730,29937381323014864230424498669721188,29856945022911246148011396324300389,312389269266093624316066273632409294446,15482369631933367821700312012650441924004554246401572375574398429217058706875502335600,33103031854804450847416890883315317,2248360270018290800717692245624,348932491296809660466281005539713422970,4437085405367838472087873820283,16714607144068501486533702535616125,348932653486757012514218377358037030527,126446507648,30505982130228099601593103407552130,33103031852386599208192030580414084,18255951471602712281840619870492300,15578613941691196005921510479271566,3773490297352181487535102891673,136926062179771098634704032333793105564,298441542800985743238490800279943419550,25962722379003040868005932969006753,2036333434998774209896703548330847412983462,3723874771756359772853804766887,3010956639023573810262206411540587285583528,4960816150466908984929111419850951446739444165147353205981175636661931,17201523623840541539299230637102764,2009110840776696811857920514226550019823281,136922167501574935201461389091970487988,90195650989369387940224518663658204702226273393671582334097080,36348613619248819002176310619412154,38944752108731390950274806880147131,13167719555614527817531649824205329782929833043260092815036,2341312180296284739086411122333524329666237,2703769857682865580741826778819,30830500683886526202271074499335876,312388539099347892855931011526531159749,15578613939272752863787444742395590,3723878398533908756916214208199,1677031144117637725396971433747280679769800,6052927680860634211827078138321221305469533652257217783027853375608530,8438462922218652144573797151905491,138253748573827632040485981406441772756,446099678294150901181552341,3169277632975053034082530236118,3169281252668854067275066939095,1486468365370321746775119793369729260951256,36348603679460730058631039705061081,30830530399284352705286530546439899,3723874771756359777255073027805,4753999269073694484289868011230,4753961791635416667837070055135,1889932271235321162697915996842372443881755329230850538892082964174486233807099616,25962752089563983933305315077920481,25962722379003040994113323095037666,38944752108731095784355229017347811,691536856313148263529648024295028159682276,1225131512200401033347616665294446916802277,2003779316210487748726800763223324309591782,34059303947292419264594112200369604132402818523985176920120913220587685955860341200615,1592405421380752873125748561815830251067470930804250345,96623403166405349042392367033022855112315085368802753675302635,82160960768074436562514708201952391689615258424757618157590252,2009142084206554078047524597867788462298861,134831242885694185532614019599237824513960719783662,41525058341184281106693884767106244652430010817888936249022916517259482863,14604483842678171126063670352778994,8921299992337240414333398960455116248431990519,350926333013140101358080030046031255288,980554908393378670689491457787,4575734694490635975088954447612,271180767438244252285369801768826574592,36429317319245481126933796980791043,44217594235110612588481478073161476,3763488853012987520906568308486,13045727514478868266923455939478730256575489459261344388872,13045727514478734424337981042334009654762817746528887707401,30830500683886525986080696978282250,30505942510100884899464909291296523,1069699889406013868998261839632,269076641816000912441629589072785812473549789470305607100824982326831387576438263393294098,413442105763549852485034635671399333188986801552866718923178864197620130912023,15482310333716268055683877708392032880603331165202722857628959281069912809371861784345,36429733317878731373643538887612187,252570520663333108910138647590993303324,169494825671578594733259420500797855518,18057427761206839740443140066528348583610837735827323813065883620203174425827097071967619762624287,42269690548109729736927379731912481,36429148956981105958248067685848867,3169277634155644667994081367846,41657524960963959850114272443703956408225908234023,285804709201811064316636008327815829288,14318020388172696730525442357800960131483146029,3831672420585703273945420019742591548696688969573855614466540440085778290398533426,1725642299476945756775521221357252782908120628587084174863259559630646,30506011840787714267134203002623799,3288099321908715335158465959737,25962722369331634527283676212893498,7185372117009398029274453119819309335642628121213823821926423788099388,750430433181945815379398576720712732711729806218020373497479960382,2236864446792139965668129351015870085532433458427714163492488704343383967982903912717475125059,121319087369427323371008308165183199401885728610117,30830500683885788242436133570352966,3248459852176353591022632310600,271179793743935201531046476143653558090,204715715923878002532706965746575611725,24015403004543045903271312713062222,1075199975636895933491994680446294529046848754785255617609560325755161906707744594432225077264813212047192,4437049137593286079607744141146,196739780002063761798353350045605304156,24015571418791378817272311907096413,1229744545258425415767199789364622032368640573467800721700560295145963839314240194273871972466133849904994,126831086290850802873502492819136553768930450205426141910467020938664336544505495068907364,25962752060549764190503218990454630,3248480404210452950499029423977,137395427066677095457646972267588914289944867280748,26936753373896624423361110571652974,24015571433296865213048790492387183,30506001937267399713873821238073200,196734181541973276900448600354816366450,38944762048520955651369154661357428,29856826164950110480574959842727797,187011507859498682932409341121978395363427060115940178845625106263296956187131318785644411,37159692092102181001852897859114879,13070103765463135331502226614322835946057890073998031689601,11770990589345520778158051133832090484099959744360519997314,61953512972269660395097647392437975641753643353336639717641859396088928132,353584464723875827563219691251489118085,29856826167367962137818615896119174,27098418457641015708441358163711879,265862394982954168886102676221156923272,121319354978374359577964099074269142554329829447562,271180767448148981525418415401665828748,271180767418438420582623332003373389709,2430953611362396511362986670682583159193576028837797529155672148739315208894388112,33207904660844987029394,112906711155229565046484294556570112137234322364311,30505982130228099583510535177148313,3307912409379988781548408608666,175391571084922353105999312336005791158009292396445,93180765760651473930714965117742967924375852193707,51226667719454034455887021499923704515534000855776112541210560,1128465245589449590860622746032873566993175355786336205,251787308693399508686817379562502014551384293899197616393203881970,5123010286257392351081295381430668209757274504693401901044652067854328,41525220087694824185103487647485529895696905492062395472833315599681067007]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 197368307488206240216222943136102861675685070178021798774403585036771410559675946904920549002002586992472977675354050338508897937154554167332501584081625400387221399924282782881160704405952876209820492639978343950591083153645882623461225029404767829450907664994101942053647148166354215381471585012050003116759036652017879683852792346438533297121582495740500917519010269273552171780417966504593764546686044403647368108542908488660407343406005570348280143411859742404261274600836522297022694642481808354089671276766202906511273646152504111306408120191701573354218019849411726476203200090349919412429854872482952494080038683794526352216314170264069940186221866725896389109324256642226703092176330840002733439138138922369300569481727338899052118903058956306351728934906855886955004256349193479458980334988123938156723333374964212948013541388102552386907559880599602081024114114644883132359598835156955629654140702705834189002193853354493611310224708072353727806056672798897079373845800256309258753252919311407957681532898485822741305801464637589208035610363892339839530653901448471510556684784698736623383459494505756106357279866656574553767775923442131223398709749819361090878763630606139922701433020910979493509243643549630721103830520803254984400838938659062870757020907546780800754521667368413881493627583470484615183422752662723575179876392738073193560383245751154170521363052043633836251933411061506993895359088009769907298286830027590115732573185648753219812467502211185766014026975907308352696518580750356177151793627993504106866324479038888466911834775774817929811338906196102904086795364887854109960447827995336619371937675821326873269653851679213692477523645844966552539383836080715781941066772413598620381647556869376040975001538324595266016974564202233870700534493251690062636589616553925489686287756270705178640176511273703272731251774537321089687115667361671148130381624213894789374409712826687027624375536931181666658220527294352462038544881281363275662251190576751030324352280963071794352423786196868241432785830011552464407865557351121481276948840911164257974929950268049844355811735522388499238071906639592981071032701747924415289577489375673191086066959172167400553040857836444862713185953580129222339219653504116703651898111614732330222329033694096513629479808373884790105950645804618308215693591541802363028586462168152356783297774167696181376083634442381822993647793612020376469293883699676914620139313969353488769198241264621844426871145870745942563553409148374349648686477161076955647125594503722774579123362699398869223909008907208350762067696150334895226591061329637004083533235603976529991379466330117652083128454961814968420900512284139206764950055634086606138068245503110147686521642268456832589343939328410044110953924512078738807768969492946118655724490872634202547479499067825558127257761718092209339134462151209195562397905713110969552440115491015089489778333503673152523575874706559699079050769675433791687219956215202257802191608221883581348873056391390340749767494207261451104543043159111505795567391478654131464383623261083680014879577026434476108695448372936906391134421563602488190074277587104187242295264063357427834224577008767945751961703210492608642710832052212412660027959121144584499321370700403701983075100840478505308558797554162359627726599701277967572209818769656561832629552362577456620384917135115429459878615152837312248752533130122190176050908365913012933647220065577019561648539268799622551474001519530209482492483212384299133928516167656789611344345692219406927263064332654107963355937200198059298421017699367101582357772485207681434556306416769012159284766162309002)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [15482503022607273275631307312691579847722252645148788025657425639977109724941095377094,659898554153496135982880736132593806942223745509357579794392586447,312389269266093624316066273627577456848,134831242885694185532614019599237824513959914477777,285804709201802601688288669552189085906,1225158100005779633317918252070759031118045,2971918884024143753130713680369526628322629031462566313873209424626112170376337632,26611551472499923282298785941788945,252563705030939839641123597313348868455,2285827411386392690852878896659201613582236455848755275676064916815437791225167013351548000624,180786690887019920381739585985157634419,3268310416200443119517873314165,993845963730354090202053799078769309551193163611347318,2177973983284185192088931761632634967267703,499381546994378698620302577743763218120129874362859289832265664388573840054648,274537969739270493292508086991705946415632595218568790125350524767405799641405727706487167,2177973983284185192088931905767614252423552,5516518345920857878089835911556,2177973983284353555562970637712553850804613,401546504414265233750728806486720291108759901489477426010223286667,10348721929557946407712505632402277769360349584,353595011656118440685056017081438378385,18724891117356381246618503678800034465938724919860015169985438816985573282296258108666948534933909,34059303947292419264594112200369604132402818523985177082380190049801049347438351489430,29856974733472189105285957611198871,29856974733472189105285956805892504,1039013189723673722372757282618052330715678048498759469676345858022604078959458105467829590426,8511596050216335133677627659207084693222834573301837575588625269164601147787735436092512604887451,8511596050216335133677627659207084693222834573301837575588625269164601147788030746147072436705692,1039013189723673722372757282618052330715678048498759469676345858022604078959295956087350598045,1039013189723673722372757282618052330715678048498536342442308939629279750627752137189966846366,15482503022606279289316494503886287372047872073926573133900996553983942007272469797279,126832664761190639938080722975836466151816168029606487113160352685481601296388324788902304,5541663859773769677257306092786769369024081510469593875044965530682988096417668411510385771764535118444730785,716788044491740719595796616907686393477176651987683639362262858224442909015321453995338157831618333612450,87498540587370693310033766712364061703756915525840288007776490140609677034513273176289300406882900387,1039013189723673722372757282618052330715678048498759469676345776912777541127342810362938497444,126832664761190639938080722975836466151816168029606487114539635771528870297775798917110181,1193853674575613016444531822668765024676643931486892690755113412886354565528968075042670731274294130743718,8511596050216335133677627659207084693222834573301837575588631251339619287226312266845155739408807,1039013189723673722372757282618052330715678048498759469676345776892965662729264753014617512360,1039013189723673722372757282618052330715678048498759469676344965556961390776217553184604920233,8511596050216335133677627659207084693222834573300009717287394834092166159983997714919588444084650,126832664761190639938080722975836466151816168029606487112267887045211565005119857329543595,8511596050216335133677627659207084693222834573301837575588636568251602426889803719924018797713836,8511596050216335133677627659207084693222834573301837575588625268921172601536073308621267517151661,1039013189723673722372757282618052330715678048498536342442308939629279750627752137192382765486,12283229286402751806057226553796229636825090095138867656002385483571617074493851662160912713882031,56520980463662864089042278690573785955030460119336512665614916692517377887797508550460071970211397791667959470512,126832664761190639938080722975836466151816168029606487112267887045211565005119859745462705,1499385311246942950133514107392278163000032553906158686956643462993776983567140688154098506162,8511596050216335133677627659207084693222834573301837575588625269164601147786407234490407692900787,5871927660476339974928765885707766935365031133083104373634703419243515693857769683313319966826173627170396596,1039013189723673722372757282618052330715678048498714868185948796796132884297317060048452688309,1039013189723673722372757282618052330715678048498625665205154674313470261738509508801621760438,8511596050216335133677627659207084693222834573301837575588633909795640572455146761752778322844087,126832664761190639938080722975836466151816168029606487112267887042793713365890598980131257,15482503022606279289316494503886287372047872073926573133900996553983942007272201361854,993848156205877428237341806108847068824440280237316545,463028890361844034137029414111216517079769544859801461498064075788166240306556454854043299421144679549665863562009034,3644632099622890358545768159691,26286993318060046824709813300206028,993845963730354090202053799078769309551248141340219853,763336833512474266761105241177156199592998192338704859,80118163882995071637205849631150269088981541574579199366478963329966349852783629690019326065234472772997677685213,2923872924840597328651607569360796778830302,4679299414072567439887513472404411142258466220239249446195034295693142887200747633573328183357758865099823586,220665883797433188340466011341791074787,10190533672236848257709033267683869167955991456158908415356397728706401905058260726720887306723701638928185988615435251804727245874448858104989850111]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 6355533810349497262935304607624372266611323772730740661113840222611663742283415704802641850592346310422527322045663254433022731872622532897959302183162045413466621167480280061057590495484045670844671342252424851197463824591497383048362415697933152675626473882134550628291610142021684700073560916043433732481187187901018879245070852962146447619615503337553787639429321831361344570865519598882827221583117380407513181621120739767080954358907400977304107644411736164700516519969509171994415742623846338585585064024554833935547883104944371946753542969634114034976748384605060785581597951816147385553722856581893885517583395032395135518790335815904401884342003606679089458490366197252384793573605212516637430840009889392358922273793899915560919142301380618782134668832021530754352385260622988520733345290213724191841367368603343376844195858826480870492300516090393317811164741057014090209864752693946977994488353319951193320289747490403299945563187372287520945797979333644450281460040411546952316548705786676189335888967236692818981652807929935003531428975786548337971558352400197173131039404457188048632780071224813653232449584935947388483287488478039540828955207433440160556161489786731872144290398735420893797920993520437310739040779481716305031592556823030147098137205179081099721611046091382529893030759491531070105214782809591819573091647908585649671042141243406314115519209198477187898508189999397386204268180202823774386407106481598086458373744474928127738004575469302316576469107795313174215368214783379700690290482871500999151156156717909165451653507782195560293830963292669688922487671805737783099057697060565513338853906127158499515650892526763703744869591485737928255995499569876425823934575895562864088098409485996167433734200131592653689443975816446976046771259060483845777331528053142831236981634048405522615556333141671546714375222164342564696664757560270259310958180525270120603641702309327578812575362924982227046492108408244157189888627991466009417981606515797940753619130880246303892279064323002710481906772977379895269426196849189160695633061236474066795694617213541826705487925103219831366419374606301305334905163995967102788830083237516141684434448123931693613242321541894272987137305211576265205980235323967392271544059733816254721837862765526848606076417130382102808026600750377012179712812285486262325498873200311054553183748554739674535999443696853064255745188110567381090922129375989279768454475395424540222953385602371152539895301730274591264004630858502527412710611361200028797312972346970941120890255436373433096572311797485898344471815108527832179403152695977526669417322088414939955362090629466791436654513492518747012020987767825902895129650359943004275992279068318700546641679229048993722858037782474858259617813030860118386446186088612417463477827329024088954082383264066518536342458002586276108854595855443500776109741043918873898811161861724942742078462482732384994340616629532302697206419701184747174897655603306818201927711418619923734883075890325259230636292515151855746179736668307882859843853556302164189585506754630582607782499257)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [1039013189723673722372757282618052330715678048498714868185948796796132884297479209428931680791,145734091134718385796451638509370730551348136167833578586584215929289940505233116252738155021540104733,29856905399153269238152997855599137,15482503022606279289316494504205064404210936543811863130962241184405684100888923314724,3169277632975053031883506981414,30506011840789042432707510090340903,212686865177187307444816906229660817960,69726994843372217415087125785660081930145310589534312928371186181643818930980949388747074546440444478,21696115886713367581569410883856090192613504910596813965335107,6423050210509410666701735927300016079986858564,36429733317878731265539546783619653,1503459383199611922306050998769096919322135490693490559456586191289015489038489391559843355550,36429733279186757736288703329311692,27259962848024512769416009022512993590390241647959356897449026451658799287289885334478,74125583746306014296586458856075011195848450563143961476701152,6052927675637055707036654905646702892562128593653266662095938726960097,877076629774086410166747934271788569830662515753605264844727098338,298426614699912528694222894028328573929,4446936935968379466118737992684,4679299414072567468414969080922450724101434505276376377348534084780839021389824288048841129571037266160229375]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 43723944429729516821922677022122757044896666761037875263990343154326442875188298341213174309525607864257746662920268072299814650696959227367059599465226150987817841727548199704480415074862528635214739871993230996300149012790663601044070431664520008456179227236681232623510916464040149432569803403310082405907296941626507201133811681739062294585774898307818916275487153095875539825920724678954378568719364891232882589604009472246755119107398557611726482267126938063570602160250707129807676567629593912781269887627738313962798571522847145172966932767444461635239553307807844214868746300553145996153595250196453285641387874521694444472357769128401359006812395971982409161493486188544712449671830304629197018938217923555011998234367869086503141605570380756814160699785804527971987834201447000677456946162227546410917837834231601585630128367287599730097668814928850289912324732141585880737681617786229953145486886042715367657779670123669351485986432166510331030439248027839692430331452139260997502677742714392207994554792504531513929898751659987184607958687465010523921396375614489369159668800564803444594120928836673812277166480759940499058513897758017074782416230518850582626182228699430842578433491361761163496169182196168404382818830274178126436437965717207209801822834236312279983476854026723868662229821924841974960863627483665341434522744622038441272127156065566614010235688703872907923550115555079321957886785941093812423458363596558139749228637410580905249077187518025438976888873580431787167494700160012672775875214595494335202547877674890544789240293441929239389491741580157573936515561724730210645391668108080369421423616891391652106735265721649573128991815223708289840658770708406666032509713577371015479823102290058134606690912040865722317615468000073060859556808841432144835438194190260278759448270371144669274461408242582340397424797247570703558424427504646366999874581814105278519597669149256373233258033284705704570461387319826203887851295093231520050765428426556336011762454517053215494316110202985500821559060523622667069931752138868541933186263549846768202030014077161551819748519289184973956558476489367403672749487243921465877106479190776938265019412974871754829001081054440856796874846882723932074247979213376927182291964591550115070059478398691542673912496767571168451299959758830247855080924668537583540955837276886573619084304979492991425624786328930835502326099372998251599906334350481218904755148634891193717549521084615124785078315923093857796591150110662036199994513547176035607323845891921696713371407577838716502980322707457420730993496163375923893858909344931318362274488890649380886560137375457200286783810840922456515095798445858658816699322680548983515255196775790288444287443367172339529198194763839092557241249897217041599094043951406183189847883809430120715673896713382841322441008922402593888871539301400)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [223313615651018622496558653374058860893410448965035726695289512385967165722623381038275836,223313615651018622496693469566055847009735851531826565981909621660766108682060448615472611,223313615651018622496558653374058860893410448965035726695289393505037177550417127815618038,1829441337181870331373546200882895754997063891012761203632836735361360345605393590537573998076,3327770591770120556755591914259537848740492447877137724687316973555513333990039039]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1213534570773127856121338673028858978877861273799108910813700023331400798185657084327448341082803401157300077831268320097596176767892344177223153922996265676247779692476839719842090723612235983773029782629978282580298100028746092646100692152347085778478703316679899004623481764038662732519991568139340694825956181354437541232712825965657671852310326662631025532351737101125306957117646760634593959276920823942245863848615068698686229833309438549054751620192588258249989301875307698269697115874603171120376390803831690397942889319070105901086902333430159116142106311899756300272251547206489914299254971777018896256412998722900238532404999272829938683052670827486653093762160558965418333386609179364104931517420304337064167487867225191765334683950610007163802837742870791213225454657759403157817181999611055313848946404895443840726611808721340308727123020825137562102280568893370011506903068383428366587116673282705779880458445983880094120322384695081736300487762143456087098762619264169399711019424399395319828999159813344222842246896541239517136466369145349834127678063420282851924578522912287440970378572410107710658462135909888501563850850792039235432281559510022945574709365481734053017146873958073779236456300039196320461513551561537074508409383043764309331947666209669638245041900079379786124242103855944518968879187708034994417023920267708504950977495029337018740186586034285403018423071669202808451591852957913738368788538600570776811290596244112176666400739144267576227307173629891355745971729851354179889821960739808274973845322792474674343940338398899300586161057296546370631642018583182779957530608588535707394782385587367343366053242760936684498998103452670724658538382456258266220856876363353209851026282470124746544088204647079103457540644690739201085242457317904006875265454636757319099796061220816126459124903872185477640793820258040500704874888718266042575289515901418671044626330568584260847402275348155826808269275957090953611529467176497140768533496423458060218060040454485410827567394982438095456900664594471620456069257914704576367515366401101762550672526687431698760569205998074350764561985269293246757715725496390790362317339479051045120897343005874454676047574446723101795592287469956538225131820563793567114496693324955034988591891145841303738651707562302763167588125821061281551258380399975521047841624291745901071663032566286700238404527072422767455040187928291790590389189744636420893827738660789742090385645163105876445403205388280385306646585663361981608622611522905512447465468300281505569691337546794493312189340676432004515795665380754255139465469837545820346759558908450728852578593306493313498141734906724826379986241346017433683078035186488075197840258545820869655183449964468773915229133978016310810662717370267822898017862832)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [27259962848024734191474444991950544542652642695927212731358568543095358587697402846884,2836665594076476906262281590506753528045221,1039013189723673722372757282618052330715678048498759469676345858022604077335820337019208441511,80554022723815446286972746109611229087093055430974825322290856,15482503022606279289316494504205064404210936543811863131001893951879591969548870459049,109371047835200814071542984256038862527120869357755323802133380733969337140009903554278136389952446122,1108274403790721621569972535217680167499598102146436227128829247128566079173441547157863767723,9078983915853591523901215008503235932156707652783605572639370524301416971612107423120736424926892,1747805223165612392653747998189517231201965,895967623865965068874080149269312181616734400468042969994126898818922023837709812742050769206878348091054,609280296867206117489039387440402503731017720558414207803897682162443548230452953340973061626175632285359,609280296867206117489039387440402503731017720558414207803897682162443548230452959386930397334621751713456,109371047835200814010834583184671854037245562061656182813136874627111672369141015381750746465353965233,895967623865965068377849715988069177406376257682638290060430967726598309865481570886549603214541254139570,895967623865965068875537202815148143695152744648722976136271524394665712026688206979872581521026526060211,30830500683885788242436133569863348,609280296867206117489039387440402503731017720558414207803897682162443548230452959386930397330222363025077,362783066897478485489589072310733230996414676692148379654778726183487839444662,25962742176372263093368073793347255,824300440157670622106902558002537152857521770731442632140047273994354160184967147182107210261790833352376,10293792992105197951176672876537454347321736996325037434172762733029684499607814338071704065096053541165964985,716788044491740719595796616907686393477176651987683639359705007231874474347842560397108620512752841105082,285804709201811064169026026941120454331,571203541757027441149724465884403565158757284835227398124656036179723595437512859548408090740655321620156,15482310338238623397644347267961005098746392847342058338620633935229765236026087087806,10293792992105197951176672876537454347321736996325037483212620040738127967074919206881597940895705451041234623,676050796176311208189664801540762597593422984772627263490555996340470138460028558599139810653478516472211783238655681,9780049302123421830713604691302523082151067086740624922665889078365027491843214522344527703697252969825279682,21073691120973449839579937487746091780735774532539708876251265169997118335516993844459004650788172850916679079603963233935045,56522081342998539323367848402248109995089055769018733093025384906688750308774865690172621599583675063840368860870,126832664761214163298566888358457211874888848890234493677953875931809112072622139599068872,50469007051214581332451875123045296204361607819115212356766410663692869321,132937729244489079927405699498282622666,194385115160649109284937266895939258811567102303948,18323802793763023045020467643599368678140078312918930276719988387752118736388549413416490627276493,2528945556999394814614771008348795237944980208940216343800928814514669172636980869842388202759130376098590813307805119472685098835662,39667877557264978302877897169597698595858247814682455702015944661558954589131178467827039437737216964812071388496994001592015,25962752094399687247799226938990291,183527756738233877234625366060681095061472530580765119598662169714760260171817488788594391,12316339267171220867531169781916463355851431694480407427090354131604434593046431116042852280409817,30830530399283614961624373072928489,24831626732742351767782474242642656016240873923403822402468131199723317166477050945260,2971918882588418718757856500437714343333937140704679255182490005061738785303469806,1307903929471516117410620463822377633516432725104392200238023770745211744744863774540715630461,10714348990230963590672646789148387082678496006570986472346314541191568951914091190137739163049937,7339914598957462763847466764719638893392188752495331344551278603829047630211598681895503453354238692777107447,368960295160515607868163333111601715152380844230886632345159814179042512335925177246455896421302514853279019396550449665795006463]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1919370171233616073819213092211928911640143345911410429518119118461237213056402782595608463856927084556851951456250691061813466962094970017086009561695373555405969272117948628508243056251076870379790046359949519095773249689564324070336149366194679632854874160096493033699992568491559067803692859664890920716180775459435565804521132793471632275936222868158628094328781918383802988070884186888553264757946563832571559854039014668181863212779091605049538338532359099823165853067272462360955354603034730829394255375855593347609898783981919630992495263074344977896448184631586627054395438903538449620835044430935574377131805035085047033007399195253619933799672982476019244448335664781985211066888496091904515043304726716047188501378628171602934286055822654911777129764800694366487225394636797737749573223509511776129461874242445405283055526521094548610540188742969817810631857202226520638273774016990770311381603893207080072595812808104369687844832423360450211466546867009758162374308461098830302395252879354569741104102311014163868560343560113103262885598425189380071563046735443199498890147933186408461314987900333232773252136679023592853026326064504200281976077457206465409095706189727489975571885210819448900470776864214665292155090932515787217756523536134488325383879096663700814639720824355464897230268010979311408071209864740666303674969327187313492736563132348313065373733000751462305512783189606538866385886564617284476315823405242503120472507198266625911570366017395634541651248421461070856202865917703561100779354040747297189021843775885904217646895576149396892114354248855587749863853080862832411448125676309393738882381918506646439926613098927148673943668877712606265372206184547532712886806987141775361511257895469593623939889371880874072735371413765236645245698485899946550221465898890790270953290614800643393650911925043314945015438876382157195106179532368671170054558808270740022211320084754528290608819477000350957327359582491558473324487041097558418012657660786473889261916437660392133603785101152081718005769050682311019086657515221518468864658975381267085992477375550496581595928487705195331051113795332565528907016299959310253667025544428407206431497311988756405834053537235950015777993603906746280793521676429612880303803799788005145289514362672137665252338183388263913630484363443610838054011852145895409816082189544511011234869458017299608773646705351388612121986389381476404725044487997213451833165405413693855781392941843554810681690812182294341040900445371444808974034363100557065933497645370182777873797163530931907818333759171447618892622707993779588078676237880741213982743018344839988870160042608677413073490002052603982066060102924098054414436588129554160900430948397374986992846245934507543088009144766057960698752089388877999166000566765347640917601835616943872186394602240142763359615532873514967580658387774361576718275002773807533475877630080644573756884476158674227069550212471626673624544718797507931286940399046907441452903159081406554964412)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [4842287456722573536579696084081337872423545382867395534003035434261867246594383392635749163077450907149181305366933250070,26936159180811654735048595537797341,1039013189723673722372757282618052330715678048498536342442309669796025480759559674406302228717,19489287279121817907796597364656468916083015339718654646351318904139741446876568854767,30830500677841897014108343892353264,573444380992369419152816005570278618544708700933049539896767606510318190094852556488835488424748063498481,8511596051213531507657454048797865197024088922207689640283480582045018985314209725956539547754738,1039013189845401795368341558686205524479371963738057273149423529361340858406954522363509711092,15482503024420168926840148133289804631039823817440851141296035737494523432963001131253,8511596051213531507661977398126100984872288041824445597005303603919689107088100516792072010834167,70000534789107595111427732340536326105726850905296199364354928114865997281742422355693079226732355833,1039013189845401795368341558689500149253677761101021653910124952028271122551751388082745745658,39667393206871894762851928382713477641045670972299030845637735248592021905607854125206689247511973115134254461315108036518139,8511596050216335133677627659207084693222834573301837575588625269083471509371800426671839425700096,19974954502178250175526462841362348642743617049481689526664272006574467518177870979443,126831086253799143348099770124876683643945074899348454547046925114681074988762208743989623,571203541823825915933259401521490816775004975106701777099414855708994292648280513887204055579187484926330,3654487257295893940274334900639,29856905399157844589162622336016814,402582038136814802204467633,1039013189845401812556229696980922129757339802375710229255243795129992768055198758617120612829,119640662023906832406928683107534283231,1039013189845401795368341450816799371571021715148598907285480446323971543448213632442515431924,15482503022606279289326367933504182063096123240001332291192466603104829700708138852857,15578158362824693240987328277946874,1503459381621104519048995535998964390048720876933052187391425531451659717554576075488913793535]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 117068577607856264907727600315659705260696752069522921414168896193129952069701861035927551165399390942421539317731035133488010646557596454003916484144432461862628823751075193803560571110107223599035413691414484693051328667459870909119601440760527015017158295884029085355999174683753370969763978275606332015868168023456064138431263168361988932867554084940156100329193162323560472765163883068546097383265074493181715577063657892614636346655329366656097603099956970684481766252591701714339816669366087760488263914783824807799050565671196953672573327536283787083246587676874053275454354899443905259900428453897064267609916652076224506879953939126406032091313562685966184949058757701686309362150764110718478919065611521161713782254952005087634753461588684072048770843146268511360380151154548127484315761946135851298090347919199401835017580877560457046438838195892900633205783158873581112218404086443242337914106948136486297530849302012933941735992086398005501355413627298384593769999297104015723795785126732985321501301619087721127499223509241744231593203796567977746559387488758442143000822382515101285119575790049598592855658576181956203951413538553416645281367167641226540604324667247699818664501085043544134397294573160404086879970799951011310348991322831995287201828977544111231695642875213051045935562813680659187057106885727113205671924659910602061837501183958358234981298551192394124454794439032756912682965625813291537744237857325297547300725600244288993019660959292004007099291394687866318342706705064921690273418644191000457518000310163249801382536594099749384029704057359358800946656155193586573919013451910477337330899627828750046062274131588092458109535748133216981930245485955777276982429325614525554932856443835651509188412004148706561542529273878139596501963843877059450661958227132580453500537067894623001948371954553897839113806869443340418228994653791438739428628007237626187596939647408740111243547731165776754233197745364398115943901674920327283903556683801852979447898675289195187861521585342435983780747754372383725723419603994986363200628288930109967867110853736533711974689876876760458678240869920396949797036844127719607661090193815224153222730113416104164526589003503165896316904666008488837287306221135820135526801488661128534927073393606306854155447388118341162246259559696263366457939450975710553933252362974012706688458540759673705538379539426030360678222995770736888479975483502675616202056740693638846203247366091023878815347562458622691536243486475625652201223351701241173989163752381389882795342358864020676469933153367762999224139850318677624462152648512563563081345648929681299491204213916928236322127551563456179612434956258877508077247883131426114915267697120448960055682161303078015342987422308185333915601700916723252539499858764653029135348536627940345534648539518430748809948460626113732094529245563046417113499568418278787706667578354797348858204635656514045657471840031924191517009)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [126832664776050022744260248668599814599780409561920016556588350342020946227191185267597851,126832664761190639938080722975836466151816168029633724325725812746899911928292736610968093,15482503024420168792023956136303688305637257026601564521067913859076889030988409184807,183527756738235691124128073522313193685373956901247909300052275353584417789429851204198987,38332820800091222605388182949850580409622314714389250284446419224533497753880359079150140944610136160030217577107,1503459383199626781688857178294789682670583454935022872986028239894649675508944572013420323791,1503459383199611922306050998769096919322135490693490559456584812075258920410617520945146995666,1503459383199626781688857178294789682670583454935022872986028239894638794586200172398104388587,137334724692437800766184453430156092401780940120050721798534996573479383427654405608547963866140810509871434525868919576865650490777459074047]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 400797852979056749003617474673497919257497653891467562731752342699647445776678190506844237131091393975357553737116558237537791606404381816355687105605234600119312530046342254220042863781634190497510507321514665363619032214124833359077322329937631153620314715107445702553891364458322137197341505314198036379397787646848969666450099239613410850834072393327001917577536267228759686622364508047411745948927529393804078555013286242403086421657013209862058261521195615554248459546004774771749897227176968945271961725832788908979139445222760079730765784583983800990940858624725738661061291366189776969023113236196390628201863650964587346014170809291649144644585766019745291523989052124907951954733149481514542178604722489603337646802549565336565791183803050348944843513814131224943437890775742594837123524535675679850908876561728633805633264860832291194684828378103389809083621315139277627524675257240357725035333605997738440656984098154000283952735451162454763744526595776858655988154662881338207421791430136178416383037978942090506435401426345554005577290525959655119965747399952419634364772485162035777287579059427388508740995346756681783178747543419711501889091444364199777980255681058231725464680104667516105422655164367703913183150556792145921537050301452540201473346818444155423053855496420308306749618288072504924457766320892190698574403769740569064942234328853266517597202106028848286942795537875513042296970938061067927702615824763376719792561659897913526101433010267067594090201108215018828727244442583683256113698949199996673208617574311118974510138112734187243245893804304502137617855473920160510008122509975046345251860554944778674818069278247685747323592556340435334767082803503009954010503890003580871830087626168336101658547912983673260052350952101246333754022320732808331127971115633444871409546108540036190584821775660834694690948871545279918100454739398548216714242315959354922473158467534649351523839610001167301278202129050369396518564664390276522857266374847864398111672083626263556541687688887391720186120839414816198442162434259189754037007262616736016124640797770992571830767847397138340508279294564391612368429561921937565667338992088235430942366730378408400590241632181868850366064625798509447260445107147525265337052449868428617709233555913723459861971574079248582121849109666801689863332372703856883458847598618186759665958959711277956261313223547936457302365540442504264358736328658593816823501569797790261121547580789884491772886109071410465577855908941624826280874689294738251065623306550151420505596547258123664911095271871348809271999587149475514887502958408477108139298317408436144405555125545668555160212540014739213422651957915745528748404809769579900836431608959189002052568448591574496888734461997283525752192641029502096652241160114120)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [188911932360644897778795822586231234469331730768948,3031204432277857220821084115891571887120820750422769046430396123148178434998936630,22403290617460411514175790224891747276046625598296863928229037518748097874684381602872,895967623865965068376756905448831828273115646217015366999513567626021595509516016667456674670810144810087,17201464199093058415306137727837375,272548616055585690487586885568301624748177662929935841862221936604179983900976674478793921,895967623865965068376756912861336226486328510600346856497877312501613285387542356516825433312850996208834,69726994851541249503571704287291359464668184044791316234917715345510915312121041933311513380171916483,1039013189845401786320979957093169681201401115131248775631571117063776776557090838045974963396,1158017758700776318107701230758172983148355390254358603857800293447523029984176033436131078090451371271365,1191613929833443381266062864966699647320180072712878346881300129961979908051878447616844240489525478008006,143546840409936371068379000122402409347330145780302221330411169862950168133657524206847470264429683911,141359589685153359144006497895284787981976976349409008893985399256540215134458148283623957087406630088,145460684794121506502204939571130328042014169032333783674409935268926607799823145112257102593638114505,571203541823825915933259401521490816775004975106701777103800565046352629478778995689879302753764576961738,571203541823825915933259401521490816734561763694930471577009091397604104887241556114852854128766907163851,571203541823825915933259401521490816734561763694955024432564217790186986422023033513632713193355076543692,1191613929833443381266062864966699647320180072712878346881300352958542191217492788954487039058459911890125,126832664776050022744260248668599814599780409561920016556588271105395360767611242209715406,69726994851541249503571704287291359469605099500329806774830915003539017816022997778909806902655427791,69726994851541249503571704287291359469605099500329806774830915003539342334576656205636590058676004048,69726994851541249503571704287291359469605099500329806774830915003539342334576656205636590058676004051,1039013189845401786320979957093169681201401115131248775631571117004342355896918883984604243156,69726994851541249503571704287291359469605099500329806774830915003539261313884221267605443017646908629,8511596051213531433541467808507246028401877935155189969973830589850535472190706044050963030975702,143546840409936371068379000122402409347330145780302222792537385988317898925523691179436528563742942423,79967857157698094525084360620500611160857928955198663828363087558497862325063169890489439251671091774970082206937,314022468031065664323916089372074969484439356042657543746685220506712412182455073881504046444289723272240737464460506,145734091134719382992751502349520030712683315211195433766836940469360121132856901163232775554698683611,38332820804573445352040538253427120300202727473759035048094666360646668725188223410222629378972428479577511273692,42724575324255068993270961610554859791736580292863648139956301517778778998046446537704306090858030072257335697925507421152477,126832664776050022744260248668599814599780409561920016556588271125947690158999883470709982,17756431249282410461694938912491495122316182743204807398976763778631978065709479023459581296747743,145734091134719382992751502349520030712683315211195433766836940470689673716528580438855987130947183840,69726994851541249503571704287291359467959594943008600732675945820981991928633961252183271149876126945,1039013189845401786320979957093169681201401115131248775631571116994438835582635841785411249379,56522081342998539390288559271113777092212946719262895895030310499909579472025358316474015243077609372158275986660,571203541823825915933259401521490816775004975106701777099415747804139772041082645305855650273895422993637,69726994851541249503571704287291359469605099500329806774830915003539504623568884131198947196884067558,1356792792903543783477529088729314455074877730591075462940226127343048096947922971041944675559,8511596051213531507661977398139580958205863361721779104548813419256507679299370803032623815959785,29202631716728096681673372925406617684447661633310187269325564741522402357232248825211,571203541823825924886231324069928480029326139444875941564109518378823188180890473153910406942275846383003,33055370911572193811549941230959514319260889790954563057065165203591137305661832653696468181344271807622838657386457491154333,199442100303348863673235121655008446684913956293553875544767350769894452825458846589887932,1039013189845401786320979957093169681201401115131248802868782952277846165677466993665918477757,126832664776050022744260248668599814599780409561920016556831778887062059059437528326186430,126832664776050022744260248668599814599780409561920016556588271105395360677519458184570303,1633830183251281770987854011983804011987415044918685928854573612831555618796891578676327589322,126832664776050022744260248668599814599780409561920016556750649248647452377741739321042379,1633829685685033891210037702361217810038450917135738989918943035320930416741233936845057926646,53010817832307156235187019237009975568936810719890601380594068192193062399]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 18364503668404359514160122918250572529353494574622688427952479336258399199062616251167444005197630162400710607558970107728003588972757020469027829626121475076515818401485971866241224069744693616577988800099586742023545780207023339736840140976073633124153818152124895099290476036661528545981223960983532390933698418970530752846223217128491719403758696600593805423598627996394074426636547856747523964425023986097748267523888331147368842562341419684769885751600974805189902621508472227782460018598164713868744018582693800473565632293350976627517389115152811750007516216846188403886671630635091949957135355664884707364625893770868992728426477120365455399884987815042676784558718492571449570726852599372340834590842333354911226050266136099543726457023013711796586199835395449684418355220371071223509400807533802674350487761373656347949874654646551728367484917158500582452748729961894725313137370068761125234354545513151432289194780632322437130424431917524014841633398841023355073406773491036195437366542349043146542818913807968330199219881442217566391429012989897836574081793355972858325307329569913436350509421721721601775378174494498039442199035334474169001670344609159053497057875214580810297557175462921606576738963248035217815822110939723764838273596976285276784760249417648160576378415299853069483098717201393738723417748547106083274486613798877368255879929722141957200884097595020868544799028583702462132001280470514052824776048610648571681957880766742670132195979995825810481817351539798027161226329435774696662293437266438014700283126773394223530350662257634311363661188809429006010337868287093110154019004918979441615060281205302476391200376376117504375587995526200821062732332748293543698957875242906823842141302155814108493230459331304768074992655097341950888557822756080704622994430892689518119577846525755413027538761840800208771547613664014282182552105384803908020341880941988860055622528044052562728488554213018972981343556582393099209741368003620208388407980133299432857385506496764351023957580456522352342463853459060037955523894945609681667116607716738754207254183934507172489206997163451037666282778044802509777991857184652033019740326501535949759089721433929138946630357994317854119816032325032203112431404313066368211538769934000373822761498269014918393827831617721682391997584003265680805169147098486967449135122882017386255707565539786254975939093717895077290810059159976597650061792093079878676379375877008833177874449243898057598778503529745828199788385597327952307294839653532086631687233334823940227670324378553764098925525945450503935130282437721853749596917300765170414562002301808347298933494127947074290017757883174728613005980954041761911916047826791069455288941277730535298058027792296430900209993287890622717454189424638824207705217193008161270944468734977747178147749473596083738556910508395289385063105984447584057438223341182419258647608209390602096299968116184407739508607037300086441005099806070521597351066270912969429168307436815727854892576954119277722083699746444)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [8511596050216335133677627659207084693222834573301837575588625269083471509371800552794619224630882,1039013189845401786320979957093169681201401115131248775631571116895398795408271311579100849780,3644646609242095424266218808974,69726994851541251021355899559789946639437359023312718205153226772153708571778051267177421724476090271,571203541823825915933259401521492252378685027544695523220634865830615278510558226459753661933805136619424,69726994851541250960647498488422938149562051727213577216156720665296043800909163094650031799877609377,571203541823825927870717118156398058454472941022884465009969546471404680634526236950620548674958928226210,824295792116283490734642330953474785883479737932002480933433106170094903804386105344591685757957725857699,1039013189845401786320979957093172292622848594955386075927226069055750235039321835110219753380,571203541823825927869624315029665107534425193940593031447415891246419656156587022580896378773268670293925,571203541823825927869624307617160709321212329557261541949052146370827966278560682731527620131227818895270,21073691113585874456336232940547682440287035708993036441772498644147114263565812352646825158684543157464771897201219944425383,126832664776050025284237733640347347323907456066096746659327800915202070495380009606293467,9633265390700124174681381019670286642162307516270475650175436078866224607022675907720547249510150196422617054,126832664776050022744260248668600133376812572626389901846585213531961117963430994984937441,1039013189845401786320979957093169681201401115131248775631571117063763477782527060789168285667,1039013189723962770189074516068930506935848376866669820323036308513573137819618354356735485925,29856974738309073029344614770059238,571203541823825924388361697212815929196259968878634488889032922280865709261620177689731304171175319545855]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 2965568848676861420851223395368867852941751007606459116088889159057635311610535947409361537232667048337300792215603222646666394901812204059336955743933346571252897848202660863437511687595876997111437235990381917630233550137789062204079520946289077480390706599355731551042506676364640303224283080373233808631864183104960265036636049726298436165159703118616045700738080722500587392026157476396624894313094226741556501090744840805413599695597600031459488304463222697272376713614782955093328111243051323662059198759468254364737655989888176414814116470022442838069820365752250139349734051728987962603911441796409892569191280797901497686880545196368515900347263416984301164958081495867178559753021280628568066652641602443731398790619565908713934815749915960110742610697537522827185235277916554047407300997101301152018721365347958199246096713242104754018979823405859230867064476534936875816863355531019991626230029186359650063290519204887557867191889739086442660266126243480126831336017185695338219081946429530763923664187039473230547485308786501145696360744475248677029212229372291774228583214957756883143623651369181919941951988895801330008282383492909283223099495804010901001254510347776399103028028456936615242639330061136882279776981846324439073043766384726989830644453739984897242821156816990329796431762139279941068677836952306276807456414851370614699143485041597939420682113502152367090302807635156324537391590164188781687200307414638803150656207785703812847851144647174576786488834686314214491127264571830517628363234150828938599335459792231197436784438951297608565656487441953564622623567041734119357084411638858684051260874432274061675812383709847608822771014317147548248805090500227722993321475695700402970589748165803228869033134199926263769051908313130316661711435236124173790561194963304491637292066343318308371830015349613126233848708325963899707351363228845281448230791186854032359911119518986973782933067894968418453899345465023864830204810178932738005769695963763593472472280778417057576166883440976267138001316410004771756281678809560968560783062529521069264185478766211914232003537489239367733982203930727726570982258669730317724847457920420649843565357782881027787037663672374164113876850513894019542139261176938627333886112385054872266156939106858348919266565862374031175757187109721482612881604861886310796728376816795118318076959414361048578910362131802876019812253308891824052105040181749060396300011274743679932864102064320955994329459320675665339172268287347658760372463096407323999436968359538394927287310935992497582458879285322248844718512779823079777404721090748401919181390267318794186396698138823191724281284986607237740290949887390601085044003265317480601959130415447278637272253509552206804065968860254112728456047067123576596571913256321590823403174077525124271004486312424817738230929274439833366494384853966698770011851567085927938160697814315195976)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [1889953982473165135745111833044883826371735476880073794075668946357835911821109712]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 465 s12 10240 (Replay.Compact.unpack 465 10240 13961654674133932728300531681520351836032612213622213902563970694060788849993214546789439422021906896442504354347677876257111388927178416241319446688794050972138072301261123875688599493760043838076773212747593987624689906044636868030325639957547346996566463961185172369382396735744145855244633108228876557016799764604795187310532276484051209971205029991569161881572653497213349012333365733935202241766214426423773231450994672870993201247532327583727737990800960083341492075793167932351778478898022055479366737920025998998986715303975278674212277717284891936968017185125181330139588734109365131754265153469291895051427803973124026686843249956203759530895113272266323521185623637007241852273778549054109329629929996730143660156793475955121324568731917692776595377726545710075538982993402320718461399224720082933078783981031292103445128478926162034193600382356819053289041167086598595209252402311593382121137262665508705119522389062328883495254995442268953690440957903026990881796224115870656626093465758512222163230477024827641279386388571745197214292336094384688627476547048594722758935511882078633579301630522760362685457970787233942730285405645042035307554582865913296371924727464521856633840939093625092767474426515378488332966916262616774051305004079957927960749699862232816259250279216909312617771567453887912722411153806170920273186402987033686743249017122385766231437775530061342948288288497691462202129868743171444632615999902222705881114735872026644703372086729003069231741420632665309289046289435691089015264225491540954102935060217854094957806501394971482060865258128505721224960734679654793465522260154002412800503743274882247101471369166903535191889701182592590904171110578739852667887388467327479297461153014273148725196216181031791449906619289011083971931569889132804251333790618361377428118373118499051129724031473146375471938488079013907145276088999516451840338242697167209502179076016554098005471014965052985206498021967953099506060233682699034461916939480816826562890539218145159211227175600455583774671644761322664589366289553761567337672042695890673591498111246471492159621238438164376474057614961390561400542634773669120006983609006099045322121383541464470101659899468519767592074986102141405940835667529537903682913835585854204965142909786825918564843811862501386368075405375599682598353467254335516119779993275106440844682743926667070180430531613867757931402425360773569284597579941351522683371786330984524068426085708776717879766803681228484852107395332105344033073804124946650881511495329210950450060940778743220516327296042943841136746224617642416299414175373197270418844696325797323946673462568516453014065655312392726457549058684774327030674)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 61514547676923695490290755669541031953355894082456694090659049062011230224392 := by
  have h := step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))) 10704
  rw [show get s13 10704 = 61514547676923695490290755669541031953355894082456694090659049062011230224392 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 61514547676923695490290755669541031953355894082456694090659049062011230224392)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = true)
    (b22 : f 22 = true)
    (b38 : f 38 = true)
    (b49 : f 49 = true)
    (b56 : f 56 = true)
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
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 61514547676923695490290755669541031953355894082456694090659049062011230224392 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (61514547676923695490290755669541031953355894082456694090659049062011230224392 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=41 ∨ z.val=45 ∨ z.val=77 ∨ z.val=99 ∨ z.val=113 ∨ z.val=121 ∨ z.val=123 ∨ z.val=125 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=173 ∨ z.val=183 ∨ z.val=225 ∨ z.val=227 ∨ z.val=251 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b38,b49,b56,b60,b61,b62,b65,b76,b77,b86,b91,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1.H4 := by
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
  have b56 : total t p u 56 = true := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact eq.mpr (j8.mpr trivial)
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
