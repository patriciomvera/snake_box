import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 4210947) (leaf 4243715))) (.fork (leaf 4276483) (.fork (leaf 4309251) (leaf 4342019)))) (.fork (.fork (leaf 4366867) (.fork (leaf 4374787) (leaf 4399639))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4374789)) (.fork (leaf 8246941245443) (leaf 21441483431939))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 648721082183211673325238550535) (.fork (leaf 4374791) (leaf 13745036271623))) (.fork (leaf 40133315338247) (.fork (leaf 22541666164743) (leaf 40133852209159)))) (.fork (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 22541666164741))) (.fork (.fork (leaf 40133852209157) (leaf 22541666230281)) (.fork (leaf 40133852274697) (leaf 40134926016521))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 40134926082057) (.fork (leaf 14844279480323) (leaf 14844413698051))) (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 25839664226311)))) (.fork (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215))) (.fork (.fork (leaf 43433863553039) (leaf 43433863536647)) (.fork (leaf 668530540958528860065840054278) (leaf 61028197326863))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4292879) (.fork (leaf 18143082831885) (leaf 44531361898509))) (.fork (leaf 79716807745545) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)))) (.fork (.fork (leaf 673482905652448238364382052364) (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128))) (.fork (.fork (leaf 673482904471784551806394269704) (leaf 4309265)) (.fork (leaf 4342033) (leaf 29139004497941))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 40] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117))) (.fork (leaf 46732801155093) (.fork (leaf 31339638366229) (leaf 30238650343447)))) (.fork (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279))) (.fork (.fork (leaf 47832447000599) (leaf 47832446984199)) (.fork (leaf 31339772583959) (leaf 48934106112023))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [3, 27, 43] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 65426780774423) (.fork (leaf 48929945346069) (leaf 693292364427837485998026162184))) (.fork (leaf 693292364427837485998026178568) (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580)))) (.fork (.fork (leaf 693292364427729395758477246472) (.fork (leaf 693292363247137775041065943048) (leaf 35737953378329))) (.fork (.fork (leaf 4260121) (leaf 4325657)) (.fork (leaf 4342041) (leaf 698225385127853240133640929290))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 44] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4210971) (.fork (leaf 4292891) (leaf 4325659))) (.fork (leaf 4342043) (.fork (leaf 4374811) (leaf 51129505521691)))) (.fork (.fork (leaf 703197093815532109814848192524) (.fork (leaf 34636831121435) (leaf 708149458509379421723259224078))) (.fork (.fork (leaf 4292895) (leaf 18144022437905)) (.fork (leaf 35736342749209) (leaf 18143888220177))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 14 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35736342732825) (.fork (leaf 35736342700049) (leaf 54428308889603))) (.fork (leaf 54428443107331) (.fork (leaf 54429248413699) (leaf 29140078370853)))) (.fork (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29140078338053))) (.fork (.fork (leaf 55528894341157) (leaf 30239724216359)) (.fork (leaf 56628003282983) (leaf 30239724199943))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 57728185999397) (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256))) (.fork (leaf 732911281978543928618877485064) (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)))) (.fork (.fork (leaf 732911280207620468745741565960) (.fork (leaf 4276521) (leaf 58827026571307))) (.fork (.fork (leaf 95111044505643) (leaf 95110776053797)) (.fork (leaf 95111849812011) (leaf 95110776053773))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [18, 28, 52] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95111044505637) (.fork (leaf 95111044505613) (leaf 95115071070253))) (.fork (leaf 95111849812005) (.fork (leaf 95110776004621) (leaf 95111849811981)))) (.fork (.fork (leaf 95115071037453) (.fork (leaf 61027123585063) (leaf 61026049777679))) (.fork (.fork (leaf 96214716899367) (leaf 61027123585039)) (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 55] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 747768376060022817247728025614) (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478))) (.fork (leaf 26941189365801) (.fork (leaf 35737416622125) (leaf 26941189365777)))) (.fork (.fork (leaf 62125695688749) (.fork (leaf 35737416605737) (leaf 26941055115281))) (.fork (.fork (leaf 62125695672361) (leaf 35737416605713)) (.fork (leaf 62126769446957) (leaf 62125695672337))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 32439284441139) (.fork (leaf 63225610018867) (leaf 98410250559539))) (.fork (leaf 98414008655923) (.fork (leaf 757673105447744466510940487698) (leaf 31339772813363)))) (.fork (.fork (leaf 4276531) (.fork (leaf 99509359501333) (leaf 762625470141591779518863147028))) (.fork (.fork (leaf 762625470141591777869394378772) (leaf 762625470141573763470884896788)) (.fork (leaf 762625470141591779518863261716) (leaf 762625470141591779518863261732))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 89] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [27, 57, 89] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4243765) (.fork (leaf 65424767508531) (leaf 34638441930775))) (.fork (leaf 34638307680279) (.fork (leaf 30239992635415) (leaf 100609005346839)))) (.fork (.fork (leaf 767577834835439091427274178582) (.fork (leaf 767577834835412069279418597398) (leaf 767577834835439091427274276902))) (.fork (.fork (leaf 767577832769376733023948816406) (leaf 35738356228151)) (.fork (leaf 35737953558581) (leaf 31339772813353))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 11] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 11] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 91] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 31339772813337) (.fork (leaf 35737953558553) (leaf 31339772715033))) (.fork (leaf 35737953542169) (.fork (leaf 31339638497305) (leaf 35737953443865)))) (.fork (.fork (leaf 67624193450011) (.fork (leaf 35738221977645) (leaf 68723839311917))) (.fork (.fork (leaf 68723570810925) (leaf 68723570745373)) (.fork (leaf 35738356244535) (leaf 35738356244527))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35738356211759) (.fork (leaf 35738356146207) (leaf 35738356228129))) (.fork (leaf 792339658304644127970357018656) (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147440)))) (.fork (.fork (leaf 4227393) (.fork (leaf 4292929) (leaf 4358465))) (.fork (.fork (leaf 4399639) (leaf 54430456635395)) (.fork (leaf 54430590853123) (leaf 54431396159491))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 802244386511814693860875452420))) (.fork (leaf 48933972287557) (.fork (leaf 4227397) (leaf 47834058006599)))) (.fork (.fork (leaf 43435608825863) (.fork (leaf 47833655336967) (leaf 807196751205662006868798095366))) (.fork (.fork (leaf 4260167) (leaf 4391239)) (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 38, 42, 50, 2, 98] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 812149115899509316028228730888) (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208))) (.fork (leaf 62129454063689) (.fork (leaf 62129856716879) (leaf 62127843434569)))) (.fork (.fork (leaf 44535523123217) (.fork (leaf 62127843434513) (leaf 62127843385361))) (.fork (.fork (leaf 50033618231379) (leaf 836910939368709853920291733522)) (.fork (leaf 4325715) (leaf 4342099))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 45] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 46734814781461) (.fork (leaf 51132995510293) (leaf 64327135043605))) (.fork (leaf 841863304062557166928214392852) (.fork (leaf 841863304062539150880236142612) (leaf 841863304062557166928214507540)))) (.fork (.fork (leaf 841863303177095435342177665044) (.fork (leaf 68727329235029) (leaf 846815668756377456688769843222))) (.fork (.fork (leaf 846815668756404478836625522710) (leaf 846815667870933741150711365654)) (.fork (leaf 846815668756404478836625522758) (leaf 48934106603593))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 34, 10] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [46, 34, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [34, 58, 10] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 46, 58, 62] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 48934106603545) (.fork (leaf 48934106505241) (leaf 48933972287513))) (.fork (leaf 67626206978075) (.fork (leaf 67626072694811) (leaf 68725718556701)))) (.fork (.fork (leaf 861672761804897222335639683100) (.fork (leaf 4391261) (leaf 52232909938767))) (.fork (.fork (leaf 4366867) (leaf 876496006111077417330701516834)) (.fork (leaf 4276579) (leaf 4309347))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39] (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 881482221023039860632889884708))) (.fork (leaf 57731273482279) (.fork (leaf 62129454243913) (leaf 62129454243881)))) (.fork (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 62129453998121))) (.fork (.fork (leaf 62129722712109) (leaf 68727060930605)) (.fork (leaf 62129856929871) (leaf 62129856929839))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 62129856897071) (.fork (leaf 62129856700463) (leaf 70926084202601))) (.fork (leaf 62129856913489) (.fork (leaf 70926084202577) (leaf 70926084153425)))) (.fork (.fork (leaf 911196409186092209084383756336) (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568))) (.fork (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176)) (.fork (leaf 911196409186092210184164016208) (leaf 4227441))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 40] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 64, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 40] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4334095) (.fork (leaf 4358513) (leaf 65428794531939))) (.fork (leaf 67627817787491) (.fork (leaf 64329148555347) (leaf 67627683438675)))) (.fork (.fork (leaf 67627683438643) (.fork (leaf 63228563054643) (leaf 68727329415221))) (.fork (.fork (leaf 68727329300533) (leaf 68727329169461)) (.fork (leaf 65428660084791) (leaf 926053502972490749277473914966))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [49, 41, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 26] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 43, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 51, 43, 123] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4358519) (.fork (leaf 4301323) (leaf 137997233135739))) (.fork (leaf 68727732068443) (.fork (leaf 68727732068411) (leaf 137997098901619)))) (.fork (.fork (leaf 68727732002907) (.fork (leaf 68727732002875) (leaf 137997098901611))) (.fork (.fork (leaf 137997098901595) (leaf 137997098901563)) (.fork (leaf 70926889607261) (leaf 940910596906454227163330347068))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4268551) (.fork (leaf 4235779) (leaf 70926889525313))) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4407683) (leaf 4432411)))) (.fork (.fork (leaf 4440451) (.fork (leaf 4473219) (leaf 4505987))) (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4571523) (leaf 81922811273347))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 108311090339971) (.fork (leaf 960700713901814876047806603268) (leaf 4571525))) (.fork (leaf 78624276406403) (.fork (leaf 91818415939715) (leaf 109410601984131)))) (.fork (.fork (leaf 91818818592899) (.fork (leaf 109412615250051) (leaf 92918464454791))) (.fork (.fork (leaf 110510650499207) (leaf 110512261111943)) (.fork (leaf 92918464454789) (leaf 110510650499205))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 110512261111941) (.fork (leaf 110512261177481) (leaf 970605443289509498214958530568))) (.fork (leaf 970605442699177659059233914888) (.fork (leaf 970595771292620742025836265480) (leaf 114912455172233)))) (.fork (.fork (leaf 128106594902153) (.fork (leaf 4424073) (leaf 4456841))) (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 94018647187587) (leaf 111610833232003))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95117487743109) (.fork (leaf 112711552868493) (leaf 112711552835717))) (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 96217938927759)))) (.fork (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 113811198697607))) (.fork (.fork (leaf 985452865374135659451705769998) (leaf 114912857825423)) (.fork (leaf 131405532487823) (leaf 4456847))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 88520417992841) (.fork (leaf 79724190703633) (leaf 88520417992721))) (.fork (leaf 97317584773257) (.fork (leaf 114909770817673) (leaf 88520417943569)))) (.fork (.fork (leaf 114909770817553) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120))) (.fork (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)) (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 8] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 88] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 8] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [80, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 99516339626117) (.fork (leaf 117110136348821) (leaf 117110136283269))) (.fork (leaf 1000319630567095617528907464724) (.fork (leaf 1000309959160538700495509815316) (leaf 134704470073493)))) (.fork (.fork (leaf 4424085) (.fork (leaf 4473237) (leaf 4522389))) (.fork (.fork (leaf 1005271995260933923337441165334) (leaf 4456855)) (.fork (leaf 4473239) (leaf 87421711769627))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 66, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 90, 10] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 102814874558491) (.fork (leaf 120407060602907) (leaf 120407194820635))) (.fork (leaf 102814740209691) (.fork (leaf 120409073868827) (leaf 1015176725534081272640691126410)))) (.fork (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))) (.fork (.fork (leaf 4522395) (leaf 4571547)) (.fork (leaf 88521223397525) (leaf 88521223397517))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [69, 93, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 103914654638235) (.fork (leaf 121506840682651) (leaf 88521357615255))) (.fork (leaf 88521357615247) (.fork (leaf 105014166282395) (leaf 122606352326811)))) (.fork (.fork (leaf 106113677910161) (.fork (leaf 106113677893777) (leaf 1030033818471898054197563752480))) (.fork (.fork (leaf 4424097) (leaf 4456865)) (.fork (leaf 4489633) (leaf 124805644050563))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 94] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659))) (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437)))) (.fork (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 1039938548413022026771641434148))) (.fork (.fork (leaf 4555173) (leaf 100617059377319)) (.fork (leaf 100616656707719) (leaf 127005875314855))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 82 [81, 84, 90, 66, 114, 18] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 17 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 127004935774343) (.fork (leaf 100617059360903) (leaf 1044890913106887354177939357734))) (.fork (leaf 1044890913106860332580175134758) (.fork (leaf 1044890912811712427400822308902) (leaf 101717107876007)))) (.fork (.fork (leaf 105015642808487) (.fork (leaf 4456871) (leaf 4473255))) (.fork (.fork (leaf 4506023) (leaf 4571559)) (.fork (leaf 128104447402121) (leaf 1049843277800734667185862017064))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 67, 115, 19] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1049843277800734667185996234792) (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072))) (.fork (leaf 1049843277800734667185996464168) (.fork (leaf 1049828770395719859609753681960) (leaf 136904835539113)))) (.fork (.fork (leaf 4424105) (.fork (leaf 4473257) (leaf 4571561))) (.fork (.fork (leaf 102816082665643) (leaf 129204361732267)) (.fork (leaf 1054795642494563965795006758954) (leaf 4489643))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [84, 92, 116, 124] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 97318390292525) (.fork (leaf 95119232770093) (leaf 103915460059181))) (.fork (leaf 95119232573485) (.fork (leaf 130303739125805) (leaf 97318390243373)))) (.fork (.fork (leaf 103915728511021) (.fork (leaf 97318390046765) (leaf 130304007577645))) (.fork (.fork (leaf 103915460010029) (leaf 95118829920301)) (.fork (leaf 130303739076653) (leaf 103915459813421))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 130304812884013) (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172))) (.fork (leaf 4424109) (.fork (leaf 4555181) (leaf 105015105871919)))) (.fork (.fork (leaf 1064700371882245078263190896686) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078))) (.fork (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)) (.fork (leaf 1064685864255900868649226977326) (leaf 140203773124783))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [87, 95, 119, 127] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4407727) (.fork (leaf 97318524526761) (leaf 106114751783085))) (.fork (leaf 97318524526737) (.fork (leaf 106114751766697) (leaf 97318390276241)))) (.fork (.fork (leaf 106114751766673) (.fork (leaf 102816619602099) (leaf 133602945179827))) (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 101717107974323)) (.fork (leaf 4522419) (leaf 4555187))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1079557465668652625654730358836) (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756))) (.fork (leaf 1079557465668652625655669882932) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)))) (.fork (.fork (leaf 4424117) (.fork (leaf 4473269) (leaf 1084509830362490931463398277174))) (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 1084509830362490931464203714614)) (.fork (leaf 4522423) (leaf 106115288719541))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 101717107974313) (.fork (leaf 136901614297269) (leaf 106115288719529))) (.fork (leaf 136902151184567) (.fork (leaf 136901614297257) (leaf 106115288703145)))) (.fork (.fork (leaf 136902151184565) (.fork (leaf 136901614280873) (leaf 136902151184553))) (.fork (.fork (leaf 138001260109979) (leaf 106115557187757)) (.fork (leaf 103916399665325) (leaf 106115557138605))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106115557073053) (.fork (leaf 103915996946589) (leaf 106115691405495))) (.fork (leaf 106115691405487) (.fork (leaf 140200686117051) (leaf 106115691372719)))) (.fork (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167))) (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 140200551833775) (leaf 140200551768223))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 141304358510783) (.fork (leaf 141300197744801) (leaf 106115557171361))) (.fork (leaf 141300197728417) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)))) (.fork (.fork (leaf 1109271653573455062323789299776) (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760))) (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 4489665)) (.fork (leaf 4571585) (leaf 4596271))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 80] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 80, 128] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539))) (.fork (leaf 124808731320451) (.fork (leaf 117111747322053) (leaf 125907840344261)))) (.fork (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765))) (.fork (.fork (leaf 125908377247941) (leaf 117111747289221)) (.fork (leaf 121510330736837) (leaf 118211393167559))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 127008023060679))) (.fork (leaf 127007083520135) (.fork (leaf 1124119076801887445271303995462) (leaf 1124119076801860423673539772486)))) (.fork (.fork (leaf 4473287) (.fork (leaf 4587975) (leaf 128106595147973))) (.fork (.fork (leaf 119310502125705) (leaf 128106595147913)) (.fork (leaf 119310502109321) (leaf 1129071441495734758279226654792))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 116, 68] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096))) (.fork (leaf 1129071441495734758279361364040) (.fork (leaf 136904835801289) (leaf 4424137)))) (.fork (.fork (leaf 4538825) (.fork (leaf 120410416455883) (leaf 129206509478091))) (.fork (.fork (leaf 1134023806189564056888371396682) (leaf 114912858317003)) (.fork (leaf 4489675) (leaf 4506059))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4587979) (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860))) (.fork (leaf 1138976170883411369896696709196) (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372)))) (.fork (.fork (leaf 1138976170883411369896697167948) (.fork (leaf 131405666967751) (leaf 122609439695047))) (.fork (.fork (leaf 131405532717255) (leaf 113813078204559)) (.fork (leaf 122609439694991) (leaf 131405532717199))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 119, 71] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1143928535577245169356555534414) (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806))) (.fork (leaf 1143928535060736335292688089166) (.fork (leaf 1143923699357457876775989264462) (leaf 140203773386959)))) (.fork (.fork (leaf 114912858317001) (.fork (leaf 114912858316945) (leaf 114912858284177))) (.fork (.fork (leaf 114912724066449) (leaf 1153833264669805403740172337234)) (.fork (leaf 1153833264669796396540917596242) (leaf 4522451))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 111, 119, 127] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4587987) (.fork (leaf 121510330671189) (leaf 1158785629216065251710269030484))) (.fork (leaf 136905641107669) (.fork (leaf 4587989) (leaf 1163737994057491022557568614486)))) (.fork (.fork (leaf 119311441764553) (.fork (leaf 136903762043093) (leaf 136903762043081))) (.fork (.fork (leaf 136903762026697) (leaf 1168683104938148213610415063128)) (.fork (leaf 4522457) (leaf 121510733373595))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138003542139035) (.fork (leaf 122610245001371) (leaf 138003407790235))) (.fork (leaf 121510733455565) (.fork (leaf 121510330736797) (leaf 1178595087991454503742496538716)))) (.fork (.fork (leaf 4424157) (.fork (leaf 4538845) (leaf 4587997))) (.fork (.fork (leaf 140202699612367) (leaf 140202699579599)) (.fork (leaf 140202699579551) (leaf 140202699514015))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 103, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4563499) (.fork (leaf 127008962797667) (leaf 129207986053219))) (.fork (leaf 133606166782051) (.fork (leaf 127008828317795) (leaf 127008828055651)))) (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4407779) (leaf 4440547))) (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (leaf 4588003))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 128108474425541) (.fork (leaf 1198399711211152762293703704676) (leaf 4588005))) (.fork (leaf 131407277777123) (.fork (leaf 131407143526567) (leaf 127008828350631)))) (.fork (.fork (leaf 1203352075904991068102371623014) (.fork (leaf 136904835915977) (leaf 136904835915945))) (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 136904835670185) (leaf 138004481728715))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138004481728683) (.fork (leaf 129207851638955) (leaf 130307900154029))) (.fork (leaf 130307497500845) (.fork (leaf 140203773485263) (leaf 140203773485231)))) (.fork (.fork (leaf 140203773452495) (.fork (leaf 140203773255855) (leaf 4530727))) (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 138005018599603) (leaf 136905641320661))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 101, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 127, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 127, 87] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136905641320629) (.fork (leaf 134706483601589) (leaf 139104933028021))) (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869)))) (.fork (.fork (leaf 134705544077493) (.fork (leaf 1238016210652010589123188785268) (leaf 4588021))) (.fork (.fork (leaf 140204444672243) (leaf 136905775538359)) (.fork (leaf 140204444672231) (leaf 140204444672215))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 114, 106, 90, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140204444672183) (.fork (leaf 136905775440055) (leaf 136905775308983))) (.fork (leaf 140204310421687) (.fork (leaf 140204310192311) (leaf 141304358969591)))) (.fork (.fork (leaf 141303956283625) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928))) (.fork (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584)) (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [123, 124, 127, 128] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4424185) (.fork (leaf 4497955) (leaf 4555257))) (.fork (leaf 4588025) (.fork (leaf 140204713140347) (leaf 140204578857179)))) (.fork (.fork (leaf 140204578857147) (.fork (leaf 140204578857083) (leaf 140204578791643))) (.fork (.fork (leaf 140204578791611) (leaf 140204578791547)) (.fork (leaf 140204578660475) (leaf 140204578398331))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 109] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 109] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4465183) (.fork (leaf 1262776220732490710621275799678) (leaf 4432411))) (.fork (leaf 141304359002361) (.fork (leaf 141304358969537) (leaf 1089541)))) (.fork (.fork (leaf 1105927) (.fork (leaf 1122313) (leaf 1171471))) (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (leaf 1302559))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 2 (by decide)),⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 13 (by decide)),(Wedge.Fifth.gone h fit 14 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1318945) (.fork (leaf 1351717) (leaf 1368103))) (.fork (leaf 1384489) (.fork (leaf 1400875) (leaf 1515577)))) (.fork (.fork (leaf 1548349) (.fork (leaf 1564735) (leaf 1581121))) (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1646665) (leaf 1663051))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 15 (by decide)),⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 19 (by decide)),⟨(Wedge.Fifth.gone h fit 20 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 29 (by decide)),⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 31 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 35 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1695823) (.fork (leaf 1712209) (leaf 1728595))) (.fork (leaf 1777753) (.fork (leaf 1810525) (leaf 1826911)))) (.fork (.fork (leaf 1876069) (.fork (leaf 1892455) (leaf 1908841))) (.fork (.fork (leaf 1957999) (leaf 2007157)) (.fork (leaf 2023543) (leaf 2072701))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 38 (by decide)),⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 43 (by decide)),⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 49 (by decide)),⟨(Wedge.Fifth.gone h fit 50 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2089087) (.fork (leaf 2105473) (leaf 96216998600721))) (.fork (leaf 137998441078801) (.fork (leaf 138000722780211) (leaf 138000856997941)))) (.fork (.fork (leaf 138000991215671) (.fork (leaf 138003004481621) (leaf 138003138699351))) (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 123154966773776) (leaf 15033589856))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 62 (by decide)),⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 7 22 (by decide))⟩⟩,⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 24 60 (by decide)),(uniqueC h sub rfl (by decide) 25 60 (by decide))⟩⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 26 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 41 60 (by decide)),(uniqueC h sub rfl (by decide) 42 60 (by decide))⟩⟩,⟨⟨(jointC h 4 0 47 0 (by decide)),(jointC h 4 1 47 0 (by decide))⟩,⟨(jointC h 7 0 47 0 (by decide)),(jointC h 8 1 47 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123155503644696) (.fork (leaf 12080930868) (leaf 12215148598))) (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 123156577386536)))) (.fork (.fork (leaf 123156980039726) (.fork (leaf 123157382692916) (leaf 123157516910646))) (.fork (.fork (leaf 123158187999296) (leaf 15033172035)) (.fork (leaf 15033983072) (leaf 123158724870216))))) :=
  ⟨⟨⟨(jointC h 11 0 47 0 (by decide)),⟨(jointC h 16 1 25 0 (by decide)),(jointC h 16 1 26 0 (by decide))⟩⟩,⟨(jointC h 16 0 47 0 (by decide)),⟨(jointC h 16 1 47 0 (by decide)),(jointC h 19 0 47 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 47 0 (by decide)),⟨(jointC h 25 0 47 0 (by decide)),(jointC h 26 0 47 0 (by decide))⟩⟩,⟨⟨(jointC h 31 0 47 0 (by decide)),(jointC h 32 0 47 0 (by decide))⟩,⟨(jointC h 32 1 47 0 (by decide)),(jointC h 35 0 47 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123158993305676) (.fork (leaf 123159127523406) (leaf 123159530176596))) (.fork (leaf 123159664394326) (.fork (leaf 131956428636256) (leaf 2629643)))) (.fork (.fork (leaf 3022859) (.fork (leaf 3022987) (leaf 3580043))) (.fork (.fork (leaf 3596427) (leaf 3793035)) (.fork (leaf 4137099) (leaf 24764350480))))) :=
  ⟨⟨⟨(jointC h 37 0 47 0 (by decide)),⟨(jointC h 38 0 47 0 (by decide)),(jointC h 41 0 47 0 (by decide))⟩⟩,⟨(jointC h 42 0 47 0 (by decide)),⟨(jointC h 47 0 55 0 (by decide)),(endpointC h 4 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 55 0 (by decide)),⟨(endpointC h 4 1 55 0 (by decide)),(endpointC h 4 1 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 26 1 (by decide)),(endpointC h 4 1 38 1 (by decide))⟩,⟨(endpointC h 4 1 59 1 (by decide)),(endpointC h 7 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2433059) (.fork (leaf 3022883) (leaf 3481763))) (.fork (leaf 3580067) (.fork (leaf 3596451) (leaf 3743907)))) (.fork (.fork (leaf 4137123) (.fork (leaf 28522692654) (leaf 28522758198))) (.fork (.fork (leaf 2629699) (leaf 3022915)) (.fork (leaf 3023043) (leaf 3580099))))) :=
  ⟨⟨⟨(endpointC h 16 0 19 0 (by decide)),⟨(endpointC h 16 0 55 0 (by decide)),(endpointC h 16 1 19 1 (by decide))⟩⟩,⟨(endpointC h 16 1 25 1 (by decide)),⟨(endpointC h 16 1 26 1 (by decide)),(endpointC h 16 1 35 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 59 1 (by decide)),⟨(endpointC h 22 0 19 1 (by decide)),(endpointC h 26 0 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 31 0 (by decide)),(endpointC h 32 0 55 0 (by decide))⟩,⟨(endpointC h 32 1 55 0 (by decide)),(endpointC h 32 1 25 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3596483) (.fork (leaf 3743939) (leaf 3776707))) (.fork (leaf 3793091) (.fork (leaf 4137155) (leaf 33891614792)))) (.fork (.fork (leaf 28522954830) (.fork (leaf 17651466336) (leaf 18322554976))) (.fork (.fork (leaf 18859425888) (leaf 19127861344)) (.fork (leaf 19262079072) (leaf 19933167712))))) :=
  ⟨⟨⟨(endpointC h 32 1 26 1 (by decide)),⟨(endpointC h 32 1 35 1 (by decide)),(endpointC h 32 1 37 1 (by decide))⟩⟩,⟨(endpointC h 32 1 38 1 (by decide)),⟨(endpointC h 32 1 59 1 (by decide)),(endpointC h 35 0 59 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 19 1 (by decide)),⟨(endpointC h 47 0 2 0 (by decide)),(endpointC h 47 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 47 0 11 0 (by decide)),(endpointC h 47 0 13 0 (by decide))⟩,⟨(endpointC h 47 0 14 0 (by decide)),(endpointC h 47 0 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 20335820896) (.fork (leaf 20738474080) (leaf 20872691808))) (.fork (leaf 21543780448) (.fork (leaf 22080651360) (leaf 22885957728)))) (.fork (.fork (leaf 23020175456) (.fork (leaf 23959699552) (leaf 24765005920))) (.fork (.fork (leaf 25570312288) (leaf 26107183200)) (.fork (leaf 26912489568) (leaf 28523102304))))) :=
  ⟨⟨⟨(endpointC h 47 0 22 0 (by decide)),⟨(endpointC h 47 0 25 0 (by decide)),(endpointC h 47 0 26 0 (by decide))⟩⟩,⟨(endpointC h 47 0 31 0 (by decide)),⟨(endpointC h 47 0 35 0 (by decide)),(endpointC h 47 0 41 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 47 0 42 0 (by decide)),⟨(endpointC h 47 0 49 0 (by decide)),(endpointC h 47 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 47 0 61 0 (by decide)),(endpointC h 47 0 1 1 (by decide))⟩,⟨(endpointC h 47 0 7 1 (by decide)),(endpointC h 47 0 19 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 28791537760) (.fork (leaf 28925755488) (leaf 29328408672))) (.fork (leaf 29462626400) (.fork (leaf 30133715040) (leaf 30670585952)))) (.fork (.fork (leaf 30939021408) (.fork (leaf 31073239136) (leaf 31610110048))) (.fork (.fork (leaf 32549634144) (leaf 32683851872)) (.fork (leaf 33891811424) (leaf 34294464608))))) :=
  ⟨⟨⟨(endpointC h 47 0 21 1 (by decide)),⟨(endpointC h 47 0 22 1 (by decide)),(endpointC h 47 0 25 1 (by decide))⟩⟩,⟨(endpointC h 47 0 26 1 (by decide)),⟨(endpointC h 47 0 31 1 (by decide)),(endpointC h 47 0 35 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 47 0 37 1 (by decide)),⟨(endpointC h 47 0 38 1 (by decide)),(endpointC h 47 0 42 1 (by decide))⟩⟩,⟨⟨(endpointC h 47 0 49 1 (by decide)),(endpointC h 47 0 50 1 (by decide))⟩,⟨(endpointC h 47 0 59 1 (by decide)),(endpointC h 47 0 62 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 4210947) (leaf 4243715))) (.fork (leaf 4276483) (.fork (leaf 4309251) (leaf 4342019)))) (.fork (.fork (leaf 4366867) (.fork (leaf 4374787) (leaf 4399639))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4374789)) (.fork (leaf 8246941245443) (leaf 21441483431939))))) (.fork (.fork (.fork (leaf 648721082183211673325238550535) (.fork (leaf 4374791) (leaf 13745036271623))) (.fork (leaf 40133315338247) (.fork (leaf 22541666164743) (leaf 40133852209159)))) (.fork (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 22541666164741))) (.fork (.fork (leaf 40133852209157) (leaf 22541666230281)) (.fork (leaf 40133852274697) (leaf 40134926016521)))))) (.fork (.fork (.fork (.fork (leaf 40134926082057) (.fork (leaf 14844279480323) (leaf 14844413698051))) (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 25839664226311)))) (.fork (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215))) (.fork (.fork (leaf 43433863553039) (leaf 43433863536647)) (.fork (leaf 668530540958528860065840054278) (leaf 61028197326863))))) (.fork (.fork (.fork (leaf 4292879) (.fork (leaf 18143082831885) (leaf 44531361898509))) (.fork (leaf 79716807745545) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)))) (.fork (.fork (leaf 673482905652448238364382052364) (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128))) (.fork (.fork (leaf 673482904471784551806394269704) (leaf 4309265)) (.fork (leaf 4342033) (leaf 29139004497941))))))) (.fork (.fork (.fork (.fork (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117))) (.fork (leaf 46732801155093) (.fork (leaf 31339638366229) (leaf 30238650343447)))) (.fork (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279))) (.fork (.fork (leaf 47832447000599) (leaf 47832446984199)) (.fork (leaf 31339772583959) (leaf 48934106112023))))) (.fork (.fork (.fork (leaf 65426780774423) (.fork (leaf 48929945346069) (leaf 693292364427837485998026162184))) (.fork (leaf 693292364427837485998026178568) (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580)))) (.fork (.fork (leaf 693292364427729395758477246472) (.fork (leaf 693292363247137775041065943048) (leaf 35737953378329))) (.fork (.fork (leaf 4260121) (leaf 4325657)) (.fork (leaf 4342041) (leaf 698225385127853240133640929290)))))) (.fork (.fork (.fork (.fork (leaf 4210971) (.fork (leaf 4292891) (leaf 4325659))) (.fork (leaf 4342043) (.fork (leaf 4374811) (leaf 51129505521691)))) (.fork (.fork (leaf 703197093815532109814848192524) (.fork (leaf 34636831121435) (leaf 708149458509379421723259224078))) (.fork (.fork (leaf 4292895) (leaf 18144022437905)) (.fork (leaf 35736342749209) (leaf 18143888220177))))) (.fork (.fork (.fork (leaf 35736342732825) (.fork (leaf 35736342700049) (leaf 54428308889603))) (.fork (leaf 54428443107331) (.fork (leaf 54429248413699) (leaf 29140078370853)))) (.fork (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29140078338053))) (.fork (.fork (leaf 55528894341157) (leaf 30239724216359)) (.fork (leaf 56628003282983) (leaf 30239724199943)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57728185999397) (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256))) (.fork (leaf 732911281978543928618877485064) (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)))) (.fork (.fork (leaf 732911280207620468745741565960) (.fork (leaf 4276521) (leaf 58827026571307))) (.fork (.fork (leaf 95111044505643) (leaf 95110776053797)) (.fork (leaf 95111849812011) (leaf 95110776053773))))) (.fork (.fork (.fork (leaf 95111044505637) (.fork (leaf 95111044505613) (leaf 95115071070253))) (.fork (leaf 95111849812005) (.fork (leaf 95110776004621) (leaf 95111849811981)))) (.fork (.fork (leaf 95115071037453) (.fork (leaf 61027123585063) (leaf 61026049777679))) (.fork (.fork (leaf 96214716899367) (leaf 61027123585039)) (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766)))))) (.fork (.fork (.fork (.fork (leaf 747768376060022817247728025614) (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478))) (.fork (leaf 26941189365801) (.fork (leaf 35737416622125) (leaf 26941189365777)))) (.fork (.fork (leaf 62125695688749) (.fork (leaf 35737416605737) (leaf 26941055115281))) (.fork (.fork (leaf 62125695672361) (leaf 35737416605713)) (.fork (leaf 62126769446957) (leaf 62125695672337))))) (.fork (.fork (.fork (leaf 32439284441139) (.fork (leaf 63225610018867) (leaf 98410250559539))) (.fork (leaf 98414008655923) (.fork (leaf 757673105447744466510940487698) (leaf 31339772813363)))) (.fork (.fork (leaf 4276531) (.fork (leaf 99509359501333) (leaf 762625470141591779518863147028))) (.fork (.fork (leaf 762625470141591777869394378772) (leaf 762625470141573763470884896788)) (.fork (leaf 762625470141591779518863261716) (leaf 762625470141591779518863261732))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (.fork (leaf 65424767508531) (leaf 34638441930775))) (.fork (leaf 34638307680279) (.fork (leaf 30239992635415) (leaf 100609005346839)))) (.fork (.fork (leaf 767577834835439091427274178582) (.fork (leaf 767577834835412069279418597398) (leaf 767577834835439091427274276902))) (.fork (.fork (leaf 767577832769376733023948816406) (leaf 35738356228151)) (.fork (leaf 35737953558581) (leaf 31339772813353))))) (.fork (.fork (.fork (leaf 31339772813337) (.fork (leaf 35737953558553) (leaf 31339772715033))) (.fork (leaf 35737953542169) (.fork (leaf 31339638497305) (leaf 35737953443865)))) (.fork (.fork (leaf 67624193450011) (.fork (leaf 35738221977645) (leaf 68723839311917))) (.fork (.fork (leaf 68723570810925) (leaf 68723570745373)) (.fork (leaf 35738356244535) (leaf 35738356244527)))))) (.fork (.fork (.fork (.fork (leaf 35738356211759) (.fork (leaf 35738356146207) (leaf 35738356228129))) (.fork (leaf 792339658304644127970357018656) (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147440)))) (.fork (.fork (leaf 4227393) (.fork (leaf 4292929) (leaf 4358465))) (.fork (.fork (leaf 4399639) (leaf 54430456635395)) (.fork (leaf 54430590853123) (leaf 54431396159491))))) (.fork (.fork (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 802244386511814693860875452420))) (.fork (leaf 48933972287557) (.fork (leaf 4227397) (leaf 47834058006599)))) (.fork (.fork (leaf 43435608825863) (.fork (leaf 47833655336967) (leaf 807196751205662006868798095366))) (.fork (.fork (leaf 4260167) (leaf 4391239)) (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 812149115899509316028228730888) (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208))) (.fork (leaf 62129454063689) (.fork (leaf 62129856716879) (leaf 62127843434569)))) (.fork (.fork (leaf 44535523123217) (.fork (leaf 62127843434513) (leaf 62127843385361))) (.fork (.fork (leaf 50033618231379) (leaf 836910939368709853920291733522)) (.fork (leaf 4325715) (leaf 4342099))))) (.fork (.fork (.fork (leaf 46734814781461) (.fork (leaf 51132995510293) (leaf 64327135043605))) (.fork (leaf 841863304062557166928214392852) (.fork (leaf 841863304062539150880236142612) (leaf 841863304062557166928214507540)))) (.fork (.fork (leaf 841863303177095435342177665044) (.fork (leaf 68727329235029) (leaf 846815668756377456688769843222))) (.fork (.fork (leaf 846815668756404478836625522710) (leaf 846815667870933741150711365654)) (.fork (leaf 846815668756404478836625522758) (leaf 48934106603593)))))) (.fork (.fork (.fork (.fork (leaf 48934106603545) (.fork (leaf 48934106505241) (leaf 48933972287513))) (.fork (leaf 67626206978075) (.fork (leaf 67626072694811) (leaf 68725718556701)))) (.fork (.fork (leaf 861672761804897222335639683100) (.fork (leaf 4391261) (leaf 52232909938767))) (.fork (.fork (leaf 4366867) (leaf 876496006111077417330701516834)) (.fork (leaf 4276579) (leaf 4309347))))) (.fork (.fork (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 881482221023039860632889884708))) (.fork (leaf 57731273482279) (.fork (leaf 62129454243913) (leaf 62129454243881)))) (.fork (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 62129453998121))) (.fork (.fork (leaf 62129722712109) (leaf 68727060930605)) (.fork (leaf 62129856929871) (leaf 62129856929839))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129856897071) (.fork (leaf 62129856700463) (leaf 70926084202601))) (.fork (leaf 62129856913489) (.fork (leaf 70926084202577) (leaf 70926084153425)))) (.fork (.fork (leaf 911196409186092209084383756336) (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568))) (.fork (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176)) (.fork (leaf 911196409186092210184164016208) (leaf 4227441))))) (.fork (.fork (.fork (leaf 4334095) (.fork (leaf 4358513) (leaf 65428794531939))) (.fork (leaf 67627817787491) (.fork (leaf 64329148555347) (leaf 67627683438675)))) (.fork (.fork (leaf 67627683438643) (.fork (leaf 63228563054643) (leaf 68727329415221))) (.fork (.fork (leaf 68727329300533) (leaf 68727329169461)) (.fork (leaf 65428660084791) (leaf 926053502972490749277473914966)))))) (.fork (.fork (.fork (.fork (leaf 4358519) (.fork (leaf 4301323) (leaf 137997233135739))) (.fork (leaf 68727732068443) (.fork (leaf 68727732068411) (leaf 137997098901619)))) (.fork (.fork (leaf 68727732002907) (.fork (leaf 68727732002875) (leaf 137997098901611))) (.fork (.fork (leaf 137997098901595) (leaf 137997098901563)) (.fork (leaf 70926889607261) (leaf 940910596906454227163330347068))))) (.fork (.fork (.fork (leaf 4268551) (.fork (leaf 4235779) (leaf 70926889525313))) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4407683) (leaf 4432411)))) (.fork (.fork (leaf 4440451) (.fork (leaf 4473219) (leaf 4505987))) (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4571523) (leaf 81922811273347)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 108311090339971) (.fork (leaf 960700713901814876047806603268) (leaf 4571525))) (.fork (leaf 78624276406403) (.fork (leaf 91818415939715) (leaf 109410601984131)))) (.fork (.fork (leaf 91818818592899) (.fork (leaf 109412615250051) (leaf 92918464454791))) (.fork (.fork (leaf 110510650499207) (leaf 110512261111943)) (.fork (leaf 92918464454789) (leaf 110510650499205))))) (.fork (.fork (.fork (leaf 110512261111941) (.fork (leaf 110512261177481) (leaf 970605443289509498214958530568))) (.fork (leaf 970605442699177659059233914888) (.fork (leaf 970595771292620742025836265480) (leaf 114912455172233)))) (.fork (.fork (leaf 128106594902153) (.fork (leaf 4424073) (leaf 4456841))) (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 94018647187587) (leaf 111610833232003)))))) (.fork (.fork (.fork (.fork (leaf 95117487743109) (.fork (leaf 112711552868493) (leaf 112711552835717))) (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 96217938927759)))) (.fork (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 113811198697607))) (.fork (.fork (leaf 985452865374135659451705769998) (leaf 114912857825423)) (.fork (leaf 131405532487823) (leaf 4456847))))) (.fork (.fork (.fork (leaf 88520417992841) (.fork (leaf 79724190703633) (leaf 88520417992721))) (.fork (leaf 97317584773257) (.fork (leaf 114909770817673) (leaf 88520417943569)))) (.fork (.fork (leaf 114909770817553) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120))) (.fork (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)) (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99516339626117) (.fork (leaf 117110136348821) (leaf 117110136283269))) (.fork (leaf 1000319630567095617528907464724) (.fork (leaf 1000309959160538700495509815316) (leaf 134704470073493)))) (.fork (.fork (leaf 4424085) (.fork (leaf 4473237) (leaf 4522389))) (.fork (.fork (leaf 1005271995260933923337441165334) (leaf 4456855)) (.fork (leaf 4473239) (leaf 87421711769627))))) (.fork (.fork (.fork (leaf 102814874558491) (.fork (leaf 120407060602907) (leaf 120407194820635))) (.fork (leaf 102814740209691) (.fork (leaf 120409073868827) (leaf 1015176725534081272640691126410)))) (.fork (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))) (.fork (.fork (leaf 4522395) (leaf 4571547)) (.fork (leaf 88521223397525) (leaf 88521223397517)))))) (.fork (.fork (.fork (.fork (leaf 103914654638235) (.fork (leaf 121506840682651) (leaf 88521357615255))) (.fork (leaf 88521357615247) (.fork (leaf 105014166282395) (leaf 122606352326811)))) (.fork (.fork (leaf 106113677910161) (.fork (leaf 106113677893777) (leaf 1030033818471898054197563752480))) (.fork (.fork (leaf 4424097) (leaf 4456865)) (.fork (leaf 4489633) (leaf 124805644050563))))) (.fork (.fork (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659))) (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437)))) (.fork (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 1039938548413022026771641434148))) (.fork (.fork (leaf 4555173) (leaf 100617059377319)) (.fork (leaf 100616656707719) (leaf 127005875314855)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127004935774343) (.fork (leaf 100617059360903) (leaf 1044890913106887354177939357734))) (.fork (leaf 1044890913106860332580175134758) (.fork (leaf 1044890912811712427400822308902) (leaf 101717107876007)))) (.fork (.fork (leaf 105015642808487) (.fork (leaf 4456871) (leaf 4473255))) (.fork (.fork (leaf 4506023) (leaf 4571559)) (.fork (leaf 128104447402121) (leaf 1049843277800734667185862017064))))) (.fork (.fork (.fork (leaf 1049843277800734667185996234792) (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072))) (.fork (leaf 1049843277800734667185996464168) (.fork (leaf 1049828770395719859609753681960) (leaf 136904835539113)))) (.fork (.fork (leaf 4424105) (.fork (leaf 4473257) (leaf 4571561))) (.fork (.fork (leaf 102816082665643) (leaf 129204361732267)) (.fork (leaf 1054795642494563965795006758954) (leaf 4489643)))))) (.fork (.fork (.fork (.fork (leaf 97318390292525) (.fork (leaf 95119232770093) (leaf 103915460059181))) (.fork (leaf 95119232573485) (.fork (leaf 130303739125805) (leaf 97318390243373)))) (.fork (.fork (leaf 103915728511021) (.fork (leaf 97318390046765) (leaf 130304007577645))) (.fork (.fork (leaf 103915460010029) (leaf 95118829920301)) (.fork (leaf 130303739076653) (leaf 103915459813421))))) (.fork (.fork (.fork (leaf 130304812884013) (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172))) (.fork (leaf 4424109) (.fork (leaf 4555181) (leaf 105015105871919)))) (.fork (.fork (leaf 1064700371882245078263190896686) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078))) (.fork (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)) (.fork (leaf 1064685864255900868649226977326) (leaf 140203773124783))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407727) (.fork (leaf 97318524526761) (leaf 106114751783085))) (.fork (leaf 97318524526737) (.fork (leaf 106114751766697) (leaf 97318390276241)))) (.fork (.fork (leaf 106114751766673) (.fork (leaf 102816619602099) (leaf 133602945179827))) (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 101717107974323)) (.fork (leaf 4522419) (leaf 4555187))))) (.fork (.fork (.fork (leaf 1079557465668652625654730358836) (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756))) (.fork (leaf 1079557465668652625655669882932) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)))) (.fork (.fork (leaf 4424117) (.fork (leaf 4473269) (leaf 1084509830362490931463398277174))) (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 1084509830362490931464203714614)) (.fork (leaf 4522423) (leaf 106115288719541)))))) (.fork (.fork (.fork (.fork (leaf 101717107974313) (.fork (leaf 136901614297269) (leaf 106115288719529))) (.fork (leaf 136902151184567) (.fork (leaf 136901614297257) (leaf 106115288703145)))) (.fork (.fork (leaf 136902151184565) (.fork (leaf 136901614280873) (leaf 136902151184553))) (.fork (.fork (leaf 138001260109979) (leaf 106115557187757)) (.fork (leaf 103916399665325) (leaf 106115557138605))))) (.fork (.fork (.fork (leaf 106115557073053) (.fork (leaf 103915996946589) (leaf 106115691405495))) (.fork (leaf 106115691405487) (.fork (leaf 140200686117051) (leaf 106115691372719)))) (.fork (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167))) (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 140200551833775) (leaf 140200551768223)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304358510783) (.fork (leaf 141300197744801) (leaf 106115557171361))) (.fork (leaf 141300197728417) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)))) (.fork (.fork (leaf 1109271653573455062323789299776) (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760))) (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 4489665)) (.fork (leaf 4571585) (leaf 4596271))))) (.fork (.fork (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539))) (.fork (leaf 124808731320451) (.fork (leaf 117111747322053) (leaf 125907840344261)))) (.fork (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765))) (.fork (.fork (leaf 125908377247941) (leaf 117111747289221)) (.fork (leaf 121510330736837) (leaf 118211393167559)))))) (.fork (.fork (.fork (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 127008023060679))) (.fork (leaf 127007083520135) (.fork (leaf 1124119076801887445271303995462) (leaf 1124119076801860423673539772486)))) (.fork (.fork (leaf 4473287) (.fork (leaf 4587975) (leaf 128106595147973))) (.fork (.fork (leaf 119310502125705) (leaf 128106595147913)) (.fork (leaf 119310502109321) (leaf 1129071441495734758279226654792))))) (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096))) (.fork (leaf 1129071441495734758279361364040) (.fork (leaf 136904835801289) (leaf 4424137)))) (.fork (.fork (leaf 4538825) (.fork (leaf 120410416455883) (leaf 129206509478091))) (.fork (.fork (leaf 1134023806189564056888371396682) (leaf 114912858317003)) (.fork (leaf 4489675) (leaf 4506059))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4587979) (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860))) (.fork (leaf 1138976170883411369896696709196) (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372)))) (.fork (.fork (leaf 1138976170883411369896697167948) (.fork (leaf 131405666967751) (leaf 122609439695047))) (.fork (.fork (leaf 131405532717255) (leaf 113813078204559)) (.fork (leaf 122609439694991) (leaf 131405532717199))))) (.fork (.fork (.fork (leaf 1143928535577245169356555534414) (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806))) (.fork (leaf 1143928535060736335292688089166) (.fork (leaf 1143923699357457876775989264462) (leaf 140203773386959)))) (.fork (.fork (leaf 114912858317001) (.fork (leaf 114912858316945) (leaf 114912858284177))) (.fork (.fork (leaf 114912724066449) (leaf 1153833264669805403740172337234)) (.fork (leaf 1153833264669796396540917596242) (leaf 4522451)))))) (.fork (.fork (.fork (.fork (leaf 4587987) (.fork (leaf 121510330671189) (leaf 1158785629216065251710269030484))) (.fork (leaf 136905641107669) (.fork (leaf 4587989) (leaf 1163737994057491022557568614486)))) (.fork (.fork (leaf 119311441764553) (.fork (leaf 136903762043093) (leaf 136903762043081))) (.fork (.fork (leaf 136903762026697) (leaf 1168683104938148213610415063128)) (.fork (leaf 4522457) (leaf 121510733373595))))) (.fork (.fork (.fork (leaf 138003542139035) (.fork (leaf 122610245001371) (leaf 138003407790235))) (.fork (leaf 121510733455565) (.fork (leaf 121510330736797) (leaf 1178595087991454503742496538716)))) (.fork (.fork (leaf 4424157) (.fork (leaf 4538845) (leaf 4587997))) (.fork (.fork (leaf 140202699612367) (leaf 140202699579599)) (.fork (leaf 140202699579551) (leaf 140202699514015))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4563499) (.fork (leaf 127008962797667) (leaf 129207986053219))) (.fork (leaf 133606166782051) (.fork (leaf 127008828317795) (leaf 127008828055651)))) (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4407779) (leaf 4440547))) (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (leaf 4588003))))) (.fork (.fork (.fork (leaf 128108474425541) (.fork (leaf 1198399711211152762293703704676) (leaf 4588005))) (.fork (leaf 131407277777123) (.fork (leaf 131407143526567) (leaf 127008828350631)))) (.fork (.fork (leaf 1203352075904991068102371623014) (.fork (leaf 136904835915977) (leaf 136904835915945))) (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 136904835670185) (leaf 138004481728715)))))) (.fork (.fork (.fork (.fork (leaf 138004481728683) (.fork (leaf 129207851638955) (leaf 130307900154029))) (.fork (leaf 130307497500845) (.fork (leaf 140203773485263) (leaf 140203773485231)))) (.fork (.fork (leaf 140203773452495) (.fork (leaf 140203773255855) (leaf 4530727))) (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 138005018599603) (leaf 136905641320661))))) (.fork (.fork (.fork (leaf 136905641320629) (.fork (leaf 134706483601589) (leaf 139104933028021))) (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869)))) (.fork (.fork (leaf 134705544077493) (.fork (leaf 1238016210652010589123188785268) (leaf 4588021))) (.fork (.fork (leaf 140204444672243) (leaf 136905775538359)) (.fork (leaf 140204444672231) (leaf 140204444672215))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140204444672183) (.fork (leaf 136905775440055) (leaf 136905775308983))) (.fork (leaf 140204310421687) (.fork (leaf 140204310192311) (leaf 141304358969591)))) (.fork (.fork (leaf 141303956283625) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928))) (.fork (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584)) (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552))))) (.fork (.fork (.fork (leaf 4424185) (.fork (leaf 4497955) (leaf 4555257))) (.fork (leaf 4588025) (.fork (leaf 140204713140347) (leaf 140204578857179)))) (.fork (.fork (leaf 140204578857147) (.fork (leaf 140204578857083) (leaf 140204578791643))) (.fork (.fork (leaf 140204578791611) (leaf 140204578791547)) (.fork (leaf 140204578660475) (leaf 140204578398331)))))) (.fork (.fork (.fork (.fork (leaf 4465183) (.fork (leaf 1262776220732490710621275799678) (leaf 4432411))) (.fork (leaf 141304359002361) (.fork (leaf 141304358969537) (leaf 1089541)))) (.fork (.fork (leaf 1105927) (.fork (leaf 1122313) (leaf 1171471))) (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (leaf 1302559))))) (.fork (.fork (.fork (leaf 1318945) (.fork (leaf 1351717) (leaf 1368103))) (.fork (leaf 1384489) (.fork (leaf 1400875) (leaf 1515577)))) (.fork (.fork (leaf 1548349) (.fork (leaf 1564735) (leaf 1581121))) (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1646665) (leaf 1663051)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1695823) (.fork (leaf 1712209) (leaf 1728595))) (.fork (leaf 1777753) (.fork (leaf 1810525) (leaf 1826911)))) (.fork (.fork (leaf 1876069) (.fork (leaf 1892455) (leaf 1908841))) (.fork (.fork (leaf 1957999) (leaf 2007157)) (.fork (leaf 2023543) (leaf 2072701))))) (.fork (.fork (.fork (leaf 2089087) (.fork (leaf 2105473) (leaf 96216998600721))) (.fork (leaf 137998441078801) (.fork (leaf 138000722780211) (leaf 138000856997941)))) (.fork (.fork (leaf 138000991215671) (.fork (leaf 138003004481621) (leaf 138003138699351))) (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 123154966773776) (leaf 15033589856)))))) (.fork (.fork (.fork (.fork (leaf 123155503644696) (.fork (leaf 12080930868) (leaf 12215148598))) (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 123156577386536)))) (.fork (.fork (leaf 123156980039726) (.fork (leaf 123157382692916) (leaf 123157516910646))) (.fork (.fork (leaf 123158187999296) (leaf 15033172035)) (.fork (leaf 15033983072) (leaf 123158724870216))))) (.fork (.fork (.fork (leaf 123158993305676) (.fork (leaf 123159127523406) (leaf 123159530176596))) (.fork (leaf 123159664394326) (.fork (leaf 131956428636256) (leaf 2629643)))) (.fork (.fork (leaf 3022859) (.fork (leaf 3022987) (leaf 3580043))) (.fork (.fork (leaf 3596427) (leaf 3793035)) (.fork (leaf 4137099) (leaf 24764350480))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2433059) (.fork (leaf 3022883) (leaf 3481763))) (.fork (leaf 3580067) (.fork (leaf 3596451) (leaf 3743907)))) (.fork (.fork (leaf 4137123) (.fork (leaf 28522692654) (leaf 28522758198))) (.fork (.fork (leaf 2629699) (leaf 3022915)) (.fork (leaf 3023043) (leaf 3580099))))) (.fork (.fork (.fork (leaf 3596483) (.fork (leaf 3743939) (leaf 3776707))) (.fork (leaf 3793091) (.fork (leaf 4137155) (leaf 33891614792)))) (.fork (.fork (leaf 28522954830) (.fork (leaf 17651466336) (leaf 18322554976))) (.fork (.fork (leaf 18859425888) (leaf 19127861344)) (.fork (leaf 19262079072) (leaf 19933167712)))))) (.fork (.fork (.fork (.fork (leaf 20335820896) (.fork (leaf 20738474080) (leaf 20872691808))) (.fork (leaf 21543780448) (.fork (leaf 22080651360) (leaf 22885957728)))) (.fork (.fork (leaf 23020175456) (.fork (leaf 23959699552) (leaf 24765005920))) (.fork (.fork (leaf 25570312288) (leaf 26107183200)) (.fork (leaf 26912489568) (leaf 28523102304))))) (.fork (.fork (.fork (leaf 28791537760) (.fork (leaf 28925755488) (leaf 29328408672))) (.fork (leaf 29462626400) (.fork (leaf 30133715040) (leaf 30670585952)))) (.fork (.fork (leaf 30939021408) (.fork (leaf 31073239136) (leaf 31610110048))) (.fork (.fork (leaf 32549634144) (leaf 32683851872)) (.fork (leaf 33891811424) (leaf 34294464608)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348545,244597423605445758851319034609527066626,186104251986539797038821883895200616452,204715715923834479875035254791665913864,22717804197570936019325552790081546,2795589178279578608743152335584827031729545696354209435662,43567507215594198805125342282715152,42512821916204311943080085215842321,180786690887057399296261342489443831827,65041907921175605201674990179909239969990794612759,180786690887057399296261375476134842393,32886730854116157514563312765433374896712696565790,244597423605445758850886686846007808033,22717804196366732980586534314741797,281815159094122286975633414628268478505,334986226591506927531424742891830644778,36348613619248819020206102291976238,204715716399240931661029344854877540400,43567269502090665129625028923592754,186104251986542214742670987781759832116,34400878286054996355003299541553209,145237708858,24989711405599679413259709092335680,139865002052,149533528133,308312834365974307799765062,18174821778778030903185250628276296,3347527697054309484932488564809,285803329829589708031888176537700601939,1677031148742581720629928332301936687190101,2991094064391856910206391095383,3169281252668872079474821173337,25962752021863400093065534578921566,25962752094399687139706233443356767,1644360053834124851057981014944967000494179,265862232723678548598829126245079847015,43162096766047774152942870219264108,186104251986539797038821883895201075309,43242750948432238402841872903016559,285803329997958015855437189731939979377,4199373111202938668743448072306,724429103592760930813319088307002816201993649027813506,148459851907,37321971159045143031472553543995525,670546459621762834774945103569035456607885044357271687,40891863459700451058728490971697289,27586176758401615272575240493469835,34887794776707811614253449079099535,1481023850744702943302068360190755915174034,41657524977320113908159717963498964063937754140822,42594189297145527381072347183255704,34401314102605517420796239815282843,35374632025900666463176820036079773,32778592564366796839973015209906334,4575714140242945341170752360607,370208171786582749821717556676824928419,44542568424457712653901311507501221,200727545010123037155373195676716568742,4199313873395037688543783948461,364891259803443086330102328435703550127,81853013044954122392045846492896426665356710383794,291121621541477460303176515840265359540,2674044785497858175912212893877,24502874109260193320881697697501367,1481023850745307100354381416260042962178237,24487437928938496957433785124207487356878459074,265862475865002157194043504385235357892,7405832655303098032860189064814283114467291228867678965958,289791419692923541869961864077247123656,362232804049586759298633897336118448330,4199373112531194322840518398159,42837340469862738669863241236418773,43486615319706200879726026239840472,364226646043264133107989607926538965213,366885102034833964853797222047099654366,45110337178784414483880451213758688,44461359499843887198057040104984801,45434994447018386152554990564085988,41944676733798531495709248820711653,41944914447302065171209562179834086,42269195287456958222492404841287911,359574347820303422838487100194582171880,359574348058016927552826283215557759209,362232803811873254584294714315142861034,44218049870799285927118155486925035,140938350828,42593713841115384949275560861864173,142011306222,42918232394773811676058716882440431,42918707850803954107855503203832048,143085310193,143085048050,143087210739,43242988661935772078342186262139124,147385979127,147384930552,147385389305,147384996090,147384340731,147384406268,367549715795012918075909942556264239358,44867086978116139380684467528077567,149534183680,150606156033,150607008002,150606221571,372866627778152581567525170797385617669,372866628015866086281864353818361204998,43567923175537542188611362084786439,148884407850280715647325247606230323465,148886192702352436609161210752733155594,42513495399111735134625541478879499,148886354961631683969311741167029129484,151550165707424217202595871366659051789,45515668438861625791706024665813262,148889438561396113901364264429764612367,43812342201985809133755960339599632,45110416416619516040888584421904657,156867078403699560462169804471293448466,45435014256477161523720047385776403,162184964378319173657598770715233882388,163514354633383336595541231807476273429,34401264526974030852492955592593686,32940851843614156990503429505814807,2363081610905133198663474913614994398056728,32778592525681170612304881619308825,37159692081219635016118158491750682,2537306182768653730647071883231815262605595,2537306182768653730646776735326635909779740,2931508511770125558515583160605,2931578632419250345192301826334,3169281252668908119266956415263,3169281252668872081673844429088,4437086614293784211702045217057,4437010451524426632295009489186,4437086614293820249297304686883,3763492480381300689683561189668,216680227991626147812073671582868934949,4516285764802221305012859179302,4516285765982939033116906623272,3941811461496542637806823084329,4674732419752592854441660256554,3704068939906147500674024935723,4952064842608042356492755145004,2931567749578026538715247284525,2931509719957967308410813944110,3248480404358026903089242706223,3248480404358026903088705835312,4714380351965818014969986158897,3446541139975180761164048896306,3882383085170482968103345066291,5051104882929962842485103202612,4516285765982939033117445460277,4575694797429831507103957061942,4516266421989107470946063880503,215350837716757361802056450171237142840,4575714142308998702820921643321,4575714142308998702819847901498,4199315081582879438439014732092,4199373111202938668743985860925,280485769175762097949789580204547707199,4120135273887592216790255014208,3882421773158037992859834126657,4437086614293820240499064181058,4437086614293820249297305211203,4437086614293820249295157203268,2931567749577900431328611144006,2931567749578026538715785072967,2931567749578026538715784155464,2931567748397308810611199840585,3248461060364195340917863092554,3248480403177309174984658391371,3248480404357900795702069694796,4496476307207441694694159094094,34400878289681773813847194585010512,24014927634359034497631122274652497,36348613544294680262278551577203026,4437085405367964597072870510932,25962722369331634563314672255537493,4199373111055364716153771659606,37484418610013882726389100929552727,244597423605431251003163463579737821528,40891863459698679883016460899717465,26611551472501989533895802172477786,35374939035030261663501614721929564,2341300877963929563555027906908830953804126,34401264525766285750615235419705696,2003742094175692808218062955834783149035873,372202987712335879953086845153663127906,34238985495089327314007140776120675,285803330275256584802972368094839116134,281815159054502161532197105648929247592,1481023850745019859579198114395175669469545,36347989610424589072672802137444714,252563705030931376126233574522846286188,2945633057912150058926022740840524278665582,36997412993724048735567014506140016,305740289611161948329642283204863234418,50423419490439868750449153423804985707529554498070504102957433,2983765290098008846070644128708255267426683,30830530399283615249872336041447805,305740289611161949215212099532488085887,2504635087292160627064355110713220795863425,2003742097826675095729135023214598039179650,212690516020761455292052988652118086022,36348613544293942248382821322199432,19983776343617473274592404213491803012799566220,36348613544294680244246560344674701,19983809010724697684683687476414479662195315088,36348613544294975356125141701792146,25962752094399687247816819930993043,2341268975356205881830385713793776831861140,3961659608259324773984574411157,2989189200878030173784345196095361887768982,36348613619248818930129712503493017,3054523415326850358769313120722261384368539,904041075565377921909525143115272847847696676619227548,25962752094399687139712835882324381,1287211731689061390534399006215223190654449637381280161,82950209735965688486403332673114287395184848146852,84046335936733300304299871718119728368425121092005,334986226650931676194563843172215820711,24443005238538229879584701428998630005852344745,3054523414758695301859209272796758523515307,204715715923870747649659740058528387504,24015403003335005581428613681811889,32453885830526723783090145503744435,34401432944849288871359028661457334,34238985495089327422093531833012663,37159860451945310204367207345000889,3010967271792815178535897323045492192448955,285803329859305104825625751834766807484,84046336045639610483457954430527132965417652326846,281815159470450015765102546134716813759,369546073282943220349425811689477050818,36997581374121130480728698708562371,372204042546194121397460360335843201477,25962752021863400093087530986475977,32453905642403350847595833979310538,265862476172013705378482625205320028619,27748455804794756830026510030836173,751327671079381300143742187551609514912241527158018511,227315350190570389639691804869464363472,2373971972710146969380657909356829996650961,36348613619248819002193903611187667,34401264547527393225536329593557460,36997412994932236667391094057832918,180786690887019922300633359198328099288,36348613619248819020208301852234201,36348613619248819020188510105637338,196210475538831934647383962920441103879534943506912,269408099156990343750078204944663368059641247310123489,3666789717468756055520180534594975302442822852179804280407148453794277,200728924837970407901520284693911998950,4575714142308980684023291908584,41378651200962255605622576806564329,40891873363221060705815666282467819,34887794776707664004217072038154732,305741587804222453913786439643521487341,341258444614200906683808091031364788934652587824746991,24015403004543931401038843735183856,24285021345444293336302395915082260023146462997190546523586583072341520919162740281842,268522230287298844784932952103011226099,285803329839493228493781202322612228596,48615614190648504690464448728945274927518570569562229331464693,24487437933592823252986549785327950883309228534,36348603708474949747400941826478583,244597423456872401069542031855323681272,244597423456872401069523947087263732218,46205035466796854595094109174281389251749308375442198826586620,134470283546630348015554250201823607279547966853630,196734749796055718592924009640063406591]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 3483747408531239441925577731610075823374922097314729805316752015543314701549773253603819045561079803602005116489036072358703806499786718269034971853463200153740847010622759084336719336561810659370585444193536446800767475718396917966691096849185294577585436773686479282677805425258930657408932027070768017009652498022480489692140892916823456754878952756057048712981511096999001664701485091421607936605073289826374960932696119664336830565240444664802449889007421466655542071802921219215601355376352326952266261973880584561468667106099831823918895911900735803893300981327340824348000303725509795279239620074521530280222481424140257138836318500111417193064486256657522114190932353535607484788857004774413799016087481146172210581075246953203810208244103488418473905208702118255303797449157751214535241324231816097228324976622116160506276893579493647875645366839099327288536715617114960216835625627594449578341704010821938691678633026279752393577007456104972661478468975492091799166393398835157785751073170675610349584476913144570612607925850199370936085471031292673130876846947916223744006163659844237323582454490867008927860593863613821361096362655625811256779354930279369614411604971443340444067016370124595054812627486735438728286634961532153008637491727108945109740074798184621592395335632882073296768984014315985287587932915620794835009503652162654861567769609937046651604620335884617363681502698742298296286453846737106418005490196417052645905310043855359659789517564530388479994806169040628258566810775795567243389871395203203437630546554763380193005684818275416222368693555569830489619710812416768280544171600173716893671059453331867575117479951916197274192401373664113962749872916746534405131837302298208463744989481498679719481152525313213350065909044317506279001854980541965754361848195242494456453547087499584204304039360332910945515220597034376269851747645597670257035298586516794957742659471366303878239365858326873492618576479489652884261886546725340150116165244391847481489672042712782588545488606520933681717674007458825030984682968192748373493405141897725363874628065557809533637235073131316065536093088609746186494977589465709375393294557742518770365588508437168817973436476232780156016934624847665488462829609586627579522649453958508002754215407071261921432404866461796746273693375092206276107762244652393472786823415344040933460764345170753313895110275312258301831676634393747951561691805022708718152451948926485341583601292800807102899587287151890601879583790072620234380068456664673617662628361010266492070755840044165072993493043829729125401639277223566202179862483376799446579051540162241725583389848891213684399171056225691232847669137506191289160172588196458306578963951874425958352780824337586626012616134488033688687501673560537523588961757689558027640123938268197669272916800004355102601556325474905792055002328084049658234260953408747418200170107431816934227934471806621242739388171669015729271244425100935718267042756266666588433469184523744124771675893375547499806157160010611211236186903927507710318403968404079269945775154033084777708476587530957003651575728588016453409104675931076654480875922966508547128517214200820760297795766336929087477334286321127879219801205388112659307813553322222393789234690224327933972384734792444894173102508960830568324993480568661762996063364307684889341858338777218437009302850175060087111225172493043746378309183540480008478603034912311446223130543329088702029309369469475003086084254341008825100938090767127067591707933340711197180625238515887562401507189644233554736720537698604325009785216676280863582039855852258563516868029615858180522693381755490808162119844613670575463923500937383571062961762026709535953666343536675335038397654648935058499068952570631099020863410972611107016689376014521669258108818788726715183021828047951007526959070085905878227002046099263480838753134829900506673791958333113203349523040710496637802953676493873951212556158092207182666597833721906932798683933425629033905344897422200176856452994188007371845616680356531332087243651715139283581502248588809838622131941553178537022027515135211688261741776319992002954411899163047890578868531495398141585193518149235136554329042723986726954772407649920217700912515193897230)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [41378651200962255605637966211027463,134470283546630348015702813886870229444198434116112,36348613544294532688325962169225746,2439425823195878592472441344927449115693590,244597423605431250855607595758121292312,2931567749430542671314674815515,36348613611995263976402144514282019,3248480403915305045320213467685,353583896776798888393265819896591225394,11240795298959860601965833106436535297797788213,4575734691981878789866722366010,44999611164438374099007414796159526145790207688803851952984636,26449272401930184010181749831209535,289791500574969112473386972039515607616,289791500535351403996074101564446773826,34238985495088146722386423364817475,269408099157023010857464874322448136472502234062623301,285803329829580036330057194135986016839,158196306419287889152658631197619294793,244597423456872401069524004262406165069,269415772397458143863466829732639541073837354066743887,4437085413632196007489959268944,200727545634048443732645679314963468893,29858083936209869543314678160560735,334986226591506925170187458264700818019,186110093954344251592881015846999429738,24015403000916416018380011912565355,19797969284462789753124849940697710,244597423605445758851427173776335868532,24014917728420868575359661779751541,904032306555553959085484315401121974477038676600951415,186110093954344251740454968437212713597,91719219157009589476279920526799323927938349994624,24016086405474498940258565040116356,1101598100833398757870815965617958307343295824754348677,289786957275600183955413390601866613382,34401432907372293315395946845311631,29858083936209869507277086659187345,244597423605431251003613893911219835538,244597423605445758851427173776336654995,252563705030939839788697532302248219284,334986226650931677965451300636611842711,186110093954344251740436954038166360730,5715890495492698201140196020509697202575608186553060660575691030401702,24503042582760059558288850816504487,186110093954344251740022600882215719592,309729758638751676104342863199052239532,24989711416483701102559725712347822,36348613611995264102518327780741808,4437086614293820233901189403315,180789044280397931634582743388680098487,180789044448835153395172324861439906488,1524613889673988109051390453416383717053115,334985658654325046490110490913550373566,24014897915335315691232747059417794,4437085413632196022885269639875,41378651200962255605622568215614148,24014917721167018437698118224188101,348267877318712142683245419468543038158,148888140011755679100726041102244254416,289786957275600183955413245449687634642,2983744684386489142961387411484078729335508,6253333172773007740477246332549391412392475647319926117083,34401432944848993723449451261203164,87584989722549807870795175296264085439459441039107937941066463,4199373111202938668743443911396,5001548587761939192702011708136,87584989722549807870795175296264085439459883436699936729862890,25962752021862366931282220647486193,196739779833645886687998519554443842292,1524613889673988110262087160462089009173238,186110093954344251593403483990168441591,2931567749135250637747737105144,1481023850745346713226269772736274752606969,206045106109574001498440136028421133050,204715715834672573900997489475398570748,36347989616469661018706706166715133,244597424051107799771622916636940866302,289791906470754029510015972626568712960,334986226591490000208748862462601466626,81852745294454275385457747263513318193403062653700,37484250250168539914656309943145222,334985658654323837564344945868183180041,36348613544294975410161736666747659,5493116604163970862405031146274764092436334167386978521871,334986226650931673685770576366206194448,180786690877146625427060645504041390865,41378651200961074599653096927499026,180786691213873569667601768049503638291,29858084070418344448892475129991957,87588030133835394224304382019524343708961414098546819763671831,87588030190709730441036470410892123674275260757351861969359641,40891873363221060489669272447750939,34400957517844730800042557158232860,2744202515696111915630671513183692372316957,40891863464536891648431033685906207,244597423605431251003613880717884822306,34888270128757788061640817137619749,2896650335486922270927977336381814061732646,119857585710319015125355296985217002404918193132327,4282249478101933452294198662470003727112934187,34888101777375073651259213396513580,48615614190648504690464440086691375309288132347248421555409709,34401264525766285696563237355787054,265862475835275876673440246468148990768,372204529363633854591404245344308794161,354244615838900884223001227105633669938,2341300879343272075559443289259857728181043,30830530399282434243885272566240053,1287211732179710479923571814735222447685150040179249974,334986226650931677965757481639330190135,34401264547527393171484336630305592,351586728002387962581041538487933834042,204715716399240931513455381269547979580,3005522755869429198575167643293204398215998,3005522755869429204621862794738994483565377,36997581370494795833821169830859587,186104251986504738041974677508349727556,1524613889673988106633538814187125367640902,2967431734295244183825704836416477816951624,265862476172035466043487901105787507532,927990703253169466154378442547320940739615716728247119,4536115777825355249546074100560,54455112777958980424529,27422946905149826026989546490663762,309729758638751676104378891996071203667,21905774882800077508576728058008404,36835133924361464071286379633546069,3169277632975053047279622984534,4199325962653197797241613718359,4437086614293694133112160031576,186110093954344251740454968437213107035,186110093954344251740454968436675842908,186110093954344251740400925241684267869,32453915507237153225034192329904990,5546266388730122256313482351455,5189558292861519477007419118435,36348613544293942230364024766206820,5318272621038750063339484910437,36348603708474949819458535864701800,4199393669877974005338281743210,25962752094399687139728229582410603,34401432944849288853340232105464685,18174980293139174060225129935278958,18174187943807691561866494699770735,2439425823195492343089745482477069460214640,19960248368332926830510404273181553,18173989854052098290133653684360050,18173989856470245077272489970045811,84046469904561297854487083966286508354429724398453,84046469904548003627170330893769131603056846181238,35374988619123491063346348387079032,265862476172011286936547585587996529529,41657524977319446616675792362226858838780171883386,724429103592755484300714002958611064868642031043351419,670546460201625782030767653344937378398759303548769148,1611651070329456825902275018425158424859518,19983776343622017019636671540078572498660529023,110356576607101797108096330946540970069349691233153,1101589333251432291040549813650016233428320518077453187,41657524977319448158416254658033963592196535980932,13462135324860980234167806821129318512050723642659111441285,32886730854124797821054468377034102546341315056518,157130338340921962499440171194290743612240146371464,904032306555553959086863776766251526758219632680899466,447606166683197760683615782468577704922341420401486074406953390987,528333642151192743371608974,44461359499843887198057044671304591,45110337235605698947248891143230352,1236054446338977105458410921030451597415313,3169281252668782003083959243667,82950209708729805635667359383420450167846698226580,110286520482402536654564736620962466178636420528474893176968085,6155190601164377089566246992393932657381420761132999644054,903467175375002793158672503926787461685282240816347550335639131031,1269252069309309763796052773776183699364047160143352728,41965017434389698994899431035885241410077246356043609283158967218520298394,361875017664494854621134527501346915362151713765830403473208432994953722336155,2430953611362396539340380868236401094297677196968004233141626540062892783187366812,2896559281827520084878133608921308148601760,34401264581377316174745946485429153,25962752021863399894898354881598370,270830230279067553111610275,289786876145961771415217476801295684516,270830820466905869969658789,270824916499872821079839654,270830230279190698413921193,270832001382820944923726762,270832001274611408564523947,270830230170981162054718380,270831706018720993224561583,284130627904244862528394160,305741587843851042723493856147996545969,286549217719415873223398322,286550103163131411281875891,270829049507276462326420404,276877072878457502283731893,276877073094630284397515702,2515536751024247826002906874826300089308087,17841815864429237262929107258300729040478671800,305741587843842580242756553743773602745,20517970637757052793057247912995755720685523898,2504627111924215622084398421148414569255867,2482865656764937009726005795924714444952508,2177956038138304911425754660693707634250685,303082807333721508659821354806889812926,2177956038625102553789726595411356749927359,20517905292907319673073667452354843539045520320,11280538132163766774490894059969612259869155905074123641793,372202663164065615954142628666107368386,2504634423002829849533663681995719112528835,305741587843851042575811817167263241156,307070978098915205513754278258968761285,2504635087616827741990714690168318031434694,877098927044758602652360096384347518313577540215329467707533923271,34401264526974473574346326309704649,4437010450491282843585693619146,3054523416300277276397621354951847396643788,116933333969616434252208668891460359412122296521677,4437085405367838472092169278415,244597423605431251003613896115611931600,334986226650931673685770582966497186769,334986226591489999765774803113902609362,25962722369331634455210688206869459,34238985495091836323404952289514452,334986145461851585159093107324897465302,2482865656764937009724971769450270179070935,51227305408228257998856359938602100352417564140969986834306009,34753566459996380427636555832741417969961038425321494710162406,148881324755664744537275540893635679210,93180721300727184573834513605215371800935943640045,1524613889673988110260316291049809447719919,61873980954527875648395524384232360461110028036361105808823284,48371428931205704204863820773136646621084746170711024416246649468055983097,11240942302936455829974666913667743779101086714,108675438576186990391265663742851098626412985792673477695640572,148891386108538248549245806503316067325,19148813305883960231054804305449982,19148813320391955510145892460401663]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 5750961603314454829076701517346360761391617479745763616653383755989594060630739854594799728843642308073236428717302148489271113052318786653920429976812349975036385918118082296677142649549042347915745499411431443140033576781606898463831515132546025777368970009656688507044442933245460441314644438586127957238951360773156582490530738447180487858003941356189726038079739087678762236621821099136430770232445873721451752831533262431266215256802324240153424993190283167639094684453941034129925854537858089527864992895678336555538754386034950461115210768841105458201259713497093758500543141136888661729977143022548935572627769391991564580201812987414227000887184666448676694476769468387232288983943772242720889511186472679102199180468500756465312598866321678793408963254577728044538783819015151912875705133722110353367127137598811794452783762880812240161765494663753559128768840700345617512045476476673504587319499720422640765774557565058576900204203539577158067069617867934004886356180852758126648872024389191272369879282289380014977378060393983293336638021358753041462647795136055131333966150510597728414753534752257657971063742316687317328633436650698632821105696128433432115440345961903918583544620821775165256692199145808394598434259167433823597822648860442478699688550532765197004867150892798672518446477997811957020841873526929177109604703296326313500725724974199246317951230235462316956774913460584640419501708249425409245082560912484993082913366139458955633797170721479210571197355535918252575811352259686215724274956556789025983803496924261822542054649688948437026468332161851272165968010545989791308871131830806117707061790663536172050751661569394943002053081324733701638778823497772582445911497156512120163005638136533698870703904947005586133789428182254233839526025304772608896581843025465111376704830007325282458561932240952203694521229401122500149525533172332731883203519906039673441975665936664368977908945327823651274509093169293956775090230964874004266029700980838399712909939342446152467696891157082956667276129923753655125105869481872045694852012471175690864281944259233912821216120365273065683915702879782801045146831926553034754445479694534361748554193367047753406139827401742211221157500785258670791090123487235480856656447858177592622902023069107179300676201336135398906044479753918516829770047660369700894289646821635054449295728250701834263513873350323079247461865574713029956116479483760015118725141561576945415125198111816527066815900938742660261240404042336365202084467788204899494964703129740184944720772159706614106451372702188499548473915804852971976508728348156478840729153837197916835062251371817900878782823108280785070356954927843717585451563540752161551566603808767578753442642196095985961645746543118510758316636576229680035127269808883179346322024351830497924570821324153478941217671295889550770554087957079928647214000176100472410999306466998315616543158481959734000046118641133451337379703269047248131662756215666134061960594659985025703384385741322134657266908954988884591477299509471916992136404704769040210683528440066176846534186330277001749476631593878890584337816454812297113098559780765214021214944297531264752544625054083659578167970617775238579058430369885651262968516888025712799711164925035683655221676062627817258586431724772669135747516775222891330029713658720654739242591232985689517784955330426847394600161851648055801876061534952106933079595061303886297052785862222342543047461267072425342491323371560024143702098824076889401057563339658813683956314667218545989597633418585310798817139621671942633980656563723707191782268704635301779585880015879640381686636096615918522973792114275160369177825402694296980487734486528534170751969078741150567075043652909982140093101929051037852020625262370960557988176548820369328621442747014324727245522137408000995280394621634511830850193852840437666754499437400839903660561775314960505695955354529452962372393888923244610222174650422794261343816778205423072751252745354468792800054854741421163458095499919731264140362980730915836785843497969998547541905832052838033734350828598109517858258027305)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [19148813320391955618232283517293568,19148813311929474880929879294350337,1285055108879502844387102159263135183541250,148891386108530993961310450600532939779,1219710259146382860806641518350953543537668,1370951390824776973459940143336668435235965802811626501,156202464722758443226571297905076212742,19148813320391807936193302783988743,196739779833645886687998519554444137481,156867971186287543094068355076763030538,269415041646639487052476478322663701749358368716329996,446097317110909466358944783,1640342679679731728621728526829996197254051935277814801,200601894536733175024275831476404633229847842657301,2373971310124390039708249346681830655824921,1219717570792855066153983905526932722586650,48615614190648504690464444740936719462821785641556808223298588,1355833840631021815614042223184033812714603,573444380925672786718349010888930296181780599246663491249357905930475905609477447608047882928040389481640,12489636984209310569541949965820931016237815141,148890818082201710365904652333069899110,571203542558132595479802862546386345511143630943640196703493291407476288087965300085798976586362665407847,19960139378827648578792758921860458,334986226650931677817625082695322965356,1524613889673988110262382308340880082474349,429102029690197582362956039058308798547455395544565556595801606184676286189995355238662634445508504407630896920680577601469309711397663346521357563098928632,16182339101238056025980079951416896784898886840155758973621773018554623648787921252513084806452305186146793706939023544863329093362984274279888176021655524650426020020158012145279390815743]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 11632791946731022969119022822325201927632461675643023269987545653938268355473442928164660177686989313788743293940456856525425392821626018593660280480590857726935409984830237908474471408062331951145419454152291235678767792601743045877908278783773177781541797921647358524921412243873902966776808829907380898878244983664612428712362518816277109396762118839008846143478194770542220328784753282999833660502477070806265390307239746808582900515296976365356430868037811490495103062463647693038303901690988006465561699238218129061861033878696868604272914544043889315949966803827703322173873877941705889620177397813293213053407200979179429602816847101370882861221222673266209576942106516441055239489164529653384229433320587212845389314436165682825391352854711403333642885126010335519339791554544957985367029729541502540048093497885160594613312307075197508124064405200967367086292819523045823146938895543089809335222430164992199405616341656300213182576500870619990994358080661607367407256300427858864909728782573719202933265902035371571955971056474675697041279148952687587092164968319665614202031174253180968715327529371113104854595383138537642005079371536062242136962994581613667713864240455993329013948510998515020844993556740938845711733855728300147731847125682782768848936745656405522609603432313692317240298355636139233623071859693174498296976052063281959005624231499777257273950814422343603342164976082981559620902922432685196528895085980548560100712528374490816119281616933638559694895212701687851689681914842920117158933513490195836058002848092597532167638800732086779139885181452192795847210441510726279894724938027157629500728457780398007015298235549654732690520242752704081545490172690732094809913868503433194935698324502835246101129186007784312419712103420786441443877749317868507322356776411316993971911796293321465646897409889033985480094412917890672400926765378180686786923938818841624547455488196903845620905810212329308190953265440066755368137569973998160786939231485795767972540069288370586714956315909595566922935351986632566784304589676481417711942509625356537722234126456767091255158347341547051280318525224106970644218097331719752641326012057716046928898383506422836497020946090755010931211170093190415725846781638819086803376867281302479003052571838946337809007214353980518980504246759837620373510872898032380952427949402009980565135197975911640962601247856851594948258726735104510134532344624181429963700741474509190406189153001449861532471393956625512644740535656222639577065452416157369726645924105776709839846879437399635750389734735469871701546635769629378307973046233228377024391794818282562325059914551973054562235350718028351991676882469951056762943148166327862690046428662067539601066095896114659788821524561627739291129890210291997241113297744524659085748854119201375601978088159626976039739884423132422276078825823375609542)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [12489636984209310589363497704006218182606198366,281815159173344406336611280158658565731,34401264578959464535507890432218727,2297891170954439507351533885032,13756446315763372637780886095290368446618184681930200454762,13756374469804382995368190931850307344383237654320748959342,2991094064390740015298436863850,69726994941178294982382945450368828672315149499335368138725041803088769304442247794063895353857513341,307596149418457077539071430404436086028325582356431085537784566284230806574990,334986226591490000060922708293792307088,36348603708474949729382141777057683,69726994941178294982382945450368923032128484526574649473277846371796127034447726686067579216493385673,334985658654310536576153805993287620554,69726994941178294982382952689583126595230346788339821059738452895031207600938559201249790221705385979,69726994941178294982382945450368747787537027118631074857830189087323894108631055275146608322977830910,106868932620061880663978500938376706401769242383753374826829823]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 316809446151536075577631779249431979230672844373808711773805932972680257292613227475340602295352864334731683052993998963153779532470342692165615326228384492581834719314297019037080750619655965561108718225801913678690949307231711917429266525060050761572835155271814827938614998190375477873018200263910788686216684446902551694226416961235877248672201646879046363230062978183956197513789908991495053828786456460514255806429693804105307592028106742208000104565031465587173555034437076048982791826620565952010753516763848780769030809090381079892249367781657681761136775442986474462275042653696188515307546350314629605145285553253892995137112038192001654704950330432517631461705529953353513769475050963034890204229659810341317288988710193922532991352489603574205664444254353772946928741516606167518917867892536177511269806114341021609592447665991941603209501473941148284151864176651023801898526574728510526117413286915858490630091012096629343390120778693189980182802173505052753981559493157868989870050251535638300095243840450484049418168101850657550654728194226153455713983763665574861677587091273845266682072548434774753134749117327921734041151447319383449144986902906637808250364211409763095712637106682099122041838401637309748063101183187772802320573783464670136729988811267477743361462932573276107671628984444715137743747227210280579749557740971518715101079662921121739371969263250136152160323176307822127672108347928198732042172397720851468418278114587403120019262595204706001333869031388784308042692017922049078362288767447788802251196858599924464910604181789431235566291129254700059613377747665714936681369359315935036901719696521969912675365036005624593388010604365364327141699122484208207151651257071931713571195844601734608537201163978372287864522188254069798474480487703376314519928720832721617860676217617702972109863961907654768114772296258233186300542175332033095258812926935478486005393722500983174692182423069554633559732133974634969526154513927885006449543833153828242042467571715230385466011647361043549309531977074232927148810980972703664967940735449651022679573638871271736666227350209664445927989934148646146098525604476718187541589854409658415490012465578176148238119289658652955468983561517858091134264538196799203797347559639392912195229948416813209563984610415050521820444522319033867259101915577808212746794100837606774000948423817068728354952056377325866467292858488764068888742680284539351036054273009582943065743215946862532965757767632901021853730155134266610292167548080836808947177273781286562163609047743939068942679804540254126313450693152667721072604620991344271500709139274350611425167048866823647647321387167661655670826675540296625435665901023838481281816215565531735053998261219366872885900011209219640596847682940149085618478932626181746411218737827727279171843328977993360966749446472964)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [1524613889673988109053161340821071554943122,2297891166231496493352251136151,87584989722549807870795175296264085439459736187013117293893801,1295944143566178621388550335967165834238126,289791500822561956476607513468725762299,1039013191181097849940999529516231235676065491417513413098904327859340519003200381182581774734,135574886799,24443005256483781546740571962419760307570219413,372204042367918662496844026003077863834,1301396638184270491731230128609945673144731,24621242416082364024468560078762793946563221932,5715890496698269623059272647365659300573917391120040460055870711011758,4199393665450719392253900003760,25963316598693233331240442138237361,11230833791809695919920201006508899382129093299661292575155,25111423198109535113332885581654124277511383157483258131880383,156867078601794142607333275491098827201,44461359549411616743750903688960450,2436540451517046901664355391939,2248356640289046589891889732036,552514816676287322310941125,3169277632975053034082530236870,13462186211060773214304728104483198917477558375102058764743,4516306319640423952865722374600,244597423605431251003613880717079517641,16458891953818143886143477998843836195359791562,16458891953818143886143477998843851591206934987,18173989838337981510897889685248461,724429103592755484299740407641238582022685392357431758,419654085389269427766421087014192051919470075508257690453365758415,1101598100833398757870815965617958307325277028198357456,921570136329459195251692019748633172417667038613773540235809298897,3016268536164266604342101360234427708220789828257075796434,3262538640996700573075741188037291834680042622649510266595999174629843,1269182646866461183661543601799982580058649821233715669,285804709508811731431063030512051755478,2439292895284697101690518865515776998578648,1862167348761360615526361766260890915248601,282480259840127418054408643319870986717,4179560028158991884237173529054,8032388858218151860399957738625504,156202464653433801026590002510725257698,1366730852633199616649760839346043989924324,289788985546274739647263435732494719462,5934532196097912688446348617740069516657205567964160858600,107067740117768384112836925828167421669137883327051190103022057,1524613889673988110260316291049806226495979,11240795298959860601965833549194421863845992940,253319933114650008090838105250882580770638890218308775141345687067362072828400,285804709479109633116561196507926567409,2482854357677856502461718395797135918766578,5051103673118555361937637218804,25962722369331634527283676212894197,291121297022968533017237208294028417527,2744207168724432291386014829440765141981688,110282229441009854171535333965256500308757949587102729244154361,281816538674303064078691374547804264954,2983765287907498764597741837626058719894011,5493116597221481213257741063984317156468531207613872871932,81853013044958110887408813549096219382021146810878,42512703040110174659307135364602367]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 701990794190211403774625513852723392562329623213301055374249303737510509136189970049646813947038968246205960665959991777495394739713517623855104398459924731466617141792083962369964736909212982850743860432089649995947243023940374797841916215605724561277157252197477915588853631448891458698658540101945351241200394076813086225786275041989457180208991146372328898716679123204904998024046415316662420449970286075582073375546410526469032192845182517195086548126851816685122627824580558837182605387272647051407045663056828656527327372533500902431915040926544531440081793987453070453840031930678410312321640898032168436867637691534454884862042339854407351897339401284071732452353760655713374670727527663847326960817878180097877907793263215426546665903773617096475330633196624693080538918623660032768522692635128275967573495813078969949309166391443706560236516241278803701996352773123039463448031789429025552426639466734810930563240981088128518926780117747526665525272816464822513509967352728630413053665458046569608945767010822541462665953533492697289759535062317457518914842059244297904551069840496967865332143824486419500480641682702723279377436372376703055894516307949576662357900810700712478777832442434514586687606557501107780183644798288730412103170005324965894656703453659773282060197076404570962228638057488332371141494618457315065036073949865254138182818233518611411332003939815790818440992872880137937442877305820597429933718423167549722887679106624987255206535739481803427764186921242758372758000664815020990252435809741492689304487032422097234103456005521042277503552487908768127111033162753855360831066555907004836036260872743824001771492337245053920999268279883282648638571327370926098667567566709327036179888305562802950737724906895226252564167718091842436570968935243524003610187165902012182625937871976407753528413432612760600940498495825716777127040663173496762373845729984930244858599313317426437925637837036248239200674172630292196588917191659241518717382531443754748538991584453837642401549321074700431965603086112810837707070269075157869713045144409880827748218111491825686135800299936472362722624494804447816996693176210802531664962840223117836842832350938910844146206113588266359358093943197789600589007547723610083026411251828046704932886091527889613363411093299546253950046678012971741777333167833198540778221301606838382547923257392589198461313707396106871531654862703737377335810110127130468585071955106981966670117622715569728849309429513372417354923376042019722096335286185926485988280018885627616899721781018690097764094110888947474010965842046149587752572885071975724118275777025816121091782845627111131822090634936789324597882678487558786461982459243482592465190616237632470520312931919844067795002321536698348838418291736831099868920044181918766604653331356757027875979868746863958866378040709761410151472554912791378103644440813282972403570161820995073843804101017022955131649436095663257495124514480082860666610754261710121877898398425301714069204069271762837374143389333348738769327534165416868698976954087426109236388587976540604)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [94017302606321964355249417964668734786051895342907800603466241,1017796326450663813898155357799849828476367701811501573,34401432944848993705435052751723015,2983765290098117864583500502694937205152269,15482503044322266006715078416333093850445972290447476605059091103715135981009482717714,334985658624599976076242709947388533267,34401432941222658986463332766325270,148882704207133606149329491150784043549,148887571985438482550231238491091769889,18173989809320810216975414136674851,18174158218735063220030781166230052,904014768535905965656997872938767932631947870950857253,18174069087049578341508773374630438,9991338259553015624027530063710002056175819303,148881324498142991744578465697429199400,1219686989704712047842863706073769573620265,18174069087049283049475206436919850,148881973961107727184094841680779549228,1219686989704712069604709086795409537145389,1524613889673988106633538832205918702377519,18174693018506835172055343559875120,6106195643379353728251483171948160007686651570719667788340,334986226650931677965757479436548839989,126832664939098858635375919130399320761238463307801930309924844709392153198632859030624835,34888101789465955160890588653886035,5492981886959093302092308662861460023076864307971636697684,148889195410195585049679444862458862165,34401432943640362997688000956504669,148882704207133605706607633378264226402,170159358411083247347465203752570886756,20771406056040435539301661093665381,20690276417625533637625502216755814,157122845214313999780638438336357463279334315170407,18912425873818071948649036997959342122004290152,20771406056040435413176680392432233,170159358411074783538562347849651067498,170161873736886856527401123077680011883,20690524043110829063569926335240814,20771406056039402395512951777794672,170159358411079620570186539055184878193,170161873736886857117750976631914109554,20690524043110828937451543777516148,154930592894456515444119561249015265982956636117621,20690276417624500421783597714774646,18174950605552692354797264937425527,169496772961163910950714894420389829240,169496773089947153212722194983475911289,10397353775696969203173310245223045637028092668569652238970,44461527909256959555468289969855099,169496772961163909770123293511369366142,157130338400843564443795387540773098955725361027711,10544281773983956699148361729828654846959174174887558683268,4714346501600092891179363768969,353592821046921971108603317899259615885,354257434866464008331114690610815146638,6155172604593951186859500412563789020770404927746397772431,9991937232294204471960346802266921243480431248,18174069087054006046532404737481361,148883921359683753177862576648347884181,148883921072444185592214731108882619031,2880298834943519351224119548562822792321688,148883921072444186625178347243116731033,148888545778819010125291825335701641883,670501879182572257573138604011989252719745914837768860,368618132263148262977826593113964289290872807704890939896961800862,13069792494844773451274037986077428378434252635184740539041,148881973961148835384940781860431338146,30922843397784424815776138452510992864558487010050602656491584088721955491,2896650343518776301566406323798027980053156,81848373858303674526465640711863371934591122250405,18174277081533967967090203429968550,170161386959056369477642787499373763241,148883677851926265586222793717059459754,148881973961148836122702447418076797611,148883677851926265586402964094460533420,148890412206203279415075193042462317233,18175099149889169848391522354469554,18175099149891826215575729641888435,148887572381579298663327768813393681076,18174782217896299677207081383369397,18175099146266377246548929213373110,18175099149889612570161313541823159,148885219315056145179246387556738407100,148890412235913840062758477041683143360,670530014650442541015630175147635252018902138314037954,86383317023163856156064212328050278621065763983846223434390220,4091091943910558122382071067839536300821334396444058538614960557632240087924644557,307070978098915205661400288442683169488,270830229162067088552368851,18174772330094676587540592502250196,148883921359683753177808511456680385237,44997060828430007293783685727519236374351592443734670562368215,605593890728513480180522024613356593293063825671255622629707750104,1862167349166771109813520647898357708987098,124238166344570713647214692787538424323976987286244,10397371725858294749144948133596066262049970742125050239717,1508732997163863097923444534693267451703691783807179494,5001548583038996235876527512295,126832664939098858635375886216692490153798937551812990994501798161147934118299191428094696,270825211647782398479244010,18174277081533967967105596592528119,2341291573367949163201618596371798473022201,270831705946428098866453261,156867078710753425624817613058905348878,110884512427577271977899711765959588655036229987035167139961615,4199373112531194322840519383830,19148813320390183613811737957374743,9991675835612386488521140358813380272231553819,270824326204053666281036572,1023772406735364766994935842199919654836276911556729633,18174772330091134812678440268340008,2373958682458459794777620577196360282544940,2308641084251953513006969381996101338667824,20690524043109057941929657886579505,22480539677683615325579228269752787239109401394,1677060392326961022418412147018859434089269,204719286172666702790916339971197279030,1677060392326961022418412128993465271458615,4199373111202884625542819257144,4199313873395001650944229481273,1677060392326485629263186855211230703688506,289789877982200819896869068893866040123,13738478733942464695651633341486236605090503484,289791500931500679785840725309997587261,289791906767903160858345204394413923134,19447572979852109951526977708680041661612858175,2373958680349059484226502282673951673555776,1677060392326396497576668959016693102975809,2373975298701090625150727584878408515590978,2373971311017103270403109053669382490299204,112496354532404686920372561004471822795217964865143094489029446,157130338400839573352293885065771998076831536683847,10691898216639371391728084766786241467701660927671406304072,5787373706577590111326227486473867693196664327200852810569,697740539147737991096102618086628170320409175755687739779850443594,625317445856125722091889847539288461186190956406618870320172702540,26726716547044971094636470715650704269886841512399808866133465992354208589,27499819984255004613264065151643154935349241904623421118193193922911935311,148890412235929556393579309827633978195,530751493790422001721023316,48149602348504349939208048837264984891573519378398142897233001269821283157,2341291573367959069143474858249915947490136,148881324844804893388803525574773676889,30600177418301117635882998122027604074096345487183414881640132029677795562042174741339,1269191051615978441792497746277920166066440798500985692,148883921240841509406412005068243770205,148883677851926265586366917701228338014,270824326059934080158669690,270824326059929682112158587,301056917850592985932372860,270820784285071927924759421,270820784285067529878248318,270830228279321978632149888,270822850464540963656637313,270830229162170447477283714,4674732419752592854428772768643,307070978098898279814409910502140877700,303082158217377564597558558331819531141,270832296242464961799330694,270832296242341816497019783,288966331110513843794025352,301055589559015646301526921,281712776120755280568130442,301056917976814721777802123,301056917940785924758838156,36835133924361464053129043805248397,279294924769892737812274062,279294924481435857433402256,308309144584803006546385810,308311358338218034884713363,1285055108879453298976104678037803862596500,2989189200309805771679269397730038926023573,3054523414758625956664237322356938422623126,303082807333721508657821486087108041624,24799817173679070094151651783515919379660741529,3019872785687348171187224404743001442335710839112831247481594312137627,84046469904561297286213155797601261330072211004316,670546459621762834774782834376597408599036918350945181,1370951390824776973459940044251897120029848612609858462,2776874275948812680572291451929493103909791,156202464722758438208462337943410187168,148890412206214159452285805136030735265,2776874275948733435483487097038428126518178,148890412404289404245220278832988691363,303084186587103038877219797340512328612,270830820394626169214081957,2482865656764937009726004624900845029563302,148887816057774011115096592342642596775,18174752518218344742993278297185192,270830229162067088015367081,22480545126190549439982623771440318446917917610,22480545122201486060597061535421764202769161131,154208866157620066048920010077516340140,1295944142186905431603170056897534656682925,419654085389269427766331682583578093970562828419550253270824131502,372204042367918659545220689691314232239,18912295205388444141530917159427209088214670256,724429103592755484299415542435354345368743638972242865,11230812838991338433823771435740260352045364571527159487411,1269182646866461176349734840643511675455734241876679604,3262538640996700573075741188037284520761435471831363449226775025163190,1366730852633199616642086723498641319140279,81852745294454275385398324932259042436804262534072,2983765287907498739205872389089362578971577,2482865656764937009716707465887695415548858,22480507008582548921809361976434763198940584891,22480539677683615325581647449611633000074976188,2482865656764937009726005741793552617446333,148891305028382361906103826656628480959,225279077369836672307054195434559435919015248155713890250100847856383294839745,218944820214664615836600068590510514850649317793633515478528318465636624112578,156202464653433796008481042549059230659,2482865656115790957635309575646198611844036,4536115777825301100790985235397,110884218155501407861303586082985370362541617755943027321772998,8477342087694816085839419447575772195978715856111644163958950623200803570012292423535914348177339476910447559,3262538641398484126992048301703420486247409855503666853715979389901768,26947680276511759510269284681813493802876101807112806729491870070580976585,154208866157610392722838859866265885642,158861894309592449553406848228789722059,2515525452586283654216658252273844711005132,127330231009105694733542836569084604722757730468111236757175375776692965256334032307854285,18174841640224601951404152210234320,148890817933628350370878644295930485713,20203498572628569832502208399416274,44996619421810231502009720924116177590005916515583876439055315,170161386959056368592018892784332184532,745383383050133325305024698914596067150126407164009448,15239654603264554038243959788526568416361898025872446019037482359118598417663622978556,1866138818857286533354980552481550212592342257188851819747892437455582377903378804325666429951]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 23554565510228368014245585992242950188976743342009402010344356344949643722006144580422891867946429819034998329521767397020741353434648971615197943200543916260975516261809835982260984256009349254932978404604098871322990682041534043174989335304840724888191619567288204231817314502087689004439263360373040687838399361810664603546431266243295524281325036905456787060627582874610458524724494859310482332526318436933166281171732848792409141440225027222474293809990503500241594901398473745317573430226720675616933551959392578875291075177000182857704168499955665201806543196340787028030650982077838990120912453977966307053314102428400643582942538221486272283955576585365412146379552004632861178042079010248629040791467510687719153668216626381141301453010603520164218442110222041146226921059414123897537281779455728422596684193768675387449944139516607019162160482747653841267316820840621229845390543616106711352347317151193794801252901662168581272242703216334318661271881880767181702979497734710542803700642474771799761114732613955549426028613529688031329253148056580684047839919043530702622617507784432997445826750107319451463449255393637617236465209895856486842663459150718183168478306339372891308597596891827136898754330209528515794546421463677192092593827590761380638098686747218629907785579476628688885776054602254198729227187202360513272801164416087308582474955672662436114552964034922627187340408016493594264160360340145813839551466037924572746384849715624982535518674403880495202966716500937147416384653155389977723183502958355845373150144646422264540078812911020782124350039180547282649194847695185480466050028394311757947664389059516671881198410751627074597964134077897277532712913243186903021254140102319997342914827343939376884765229652043464211156118333710048433990743683109362995315779151295447593420052354758327578163337706918330012748521990932227070811362308884082709939099058234030051542021980308624225512283725833545071903887303307051119696628654034143012673656547448159606781910913105686492721677684032114532849262816511345952812697309443704046720397533498732080485993259265082827482689683672120170466332145097540484683529690185095329149679401343136573115220408866624047146261802036341116320433632105055716712752470219444762349268468613413663922939967998860803449020701451516012482201953567391771371375397835729000976105020873328696700618133670496026687177970872898389155271662891168734604132997386452248953663038365518036246306521787913505816458771245561020244416092498792464023381175231717624577800337580316935466023407613168176335140650576148915111585108838247967877726570153896672066697562684120211182433860014038802069806898445674805159816407907551212993712901453043786208456656947320022574341657983392762600079544262317256646569720251644754836353278856475189719827850956320909547700708229269527301215493789955426854808307639800451799505774956891619535712388412995535273028846292388553797744666977217092920112150064468726228236192351122639194802029543851612959754096361423313966436020773869429710122536881473421349931769692216568504581394647286012445716255508157163578587170377042921988453311354890946587797745792806655881042788329532305498021742606027177474810944675506661228304653004456369148395677291434953807559711681926435649416382988143874717027857172619106511853399033640095231815433710457557798837371592270264192041508877853119616718195762191011520901693665326385221686171659184763308375307752579902045063236898800779562236005389736219330450099197979576612447243528166009008676022870339563287001969504569616459289787509404598930365378909601910427921223119734307555642932385527394029965057502737833531210277679620145867230034612698459135612538245086364163803755282479508859912430980734166967302604312144707143267141984409242303197981131068558635553396520975504741075227682997944008840571402455194189984025936572835908535701097043664800868108632320455861395154625114248027400308948583470186102585541529323274284807579513772574666753452843212462222034530904850210977022970791877673026283388530440207087650636654088658557561557540085707065726693309083431471114630142641606698474525752175716212449714113445240965266514309288670953972747173235447455584113213759842159049323594676)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [169496772961163910655566989254192012380,1039013191181097849940999381236524566347549613904283688180112104001583601962496989348484980069,682522370751549866031102264213521499286257255821876582,18174752478314347638485596091456871,1660192621133675506859155684209035217175640805238195551024028201489810331913428333,137810947618531979691416683037629069328073935809343715021950256674906624331858079293528316068722908533,8477720606196982637079651983128469643972172480945978649782836329993784845682681646876962351522103882642005404,30923207475557633846351262447763270874591335679225880482714886983309696417,42090562382727727665977216913279334615748596658292697901795221624003494370029922739718477569255774878204656983551]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 13445279798340744374899222761493894623315681749775065400174170210139856169332649636594987280011827725142016175886378133460340777190258159207267091828296079256902434819795978811718211492806645027012706171274155414354722655284799363882579660909401081526136518161162625468300089172494039765802422366797109398595444468774397419459827513819879114725179064616003522097884322328299641316766034927400260566698543845750177403809866776997886425426314540817493040971165256554019089936200229268185991697087144701627174588657607781890280662770986684949076893966438208842538856635473085967793146791468385834106210121622888737264514287686463480717834498741909955700036848681949788447333775144337165600446323761248555105654724294843002055890463788042061153063123115271872055001789511178269607763551316302728782930822352754960456537095236591065933322067352791036310326684499450139762857561012541307549014489488297638284446828758066555057216771619073894589372012894660531990787105699084955167709564380544619258802913513550549550251740604017405975816045270432677459800006084985301164819343467226793204127601130427883040634965864263249948192201197996714150707869339585389658517378354194086381776816287628563824397493425800814487787789559421876388776902986686351080956709097289410325201307488303996726624400669465297225195722296679866033874448608567401484798330055746113092239272030764430915042166900101666004111671605684995559935766611505441878603965630693453777602601344627947165175411247324737085052517796664118635652826820725957713244771622083148028108913666250162314213254959694957098295350402469191974627799506369225447496128302663370755448092440408523834532117411767461695158609088574027404646338948664216080730060002661714059216990460516359589902853308791099166891315475801452012240249896180085478807266421103790601465813852181807920285902118448951943762474755187795237376810168981718955133559401799852358807765066328157452127623538572710359098832197038259774187910740472978885579980713893326923050181868145729970599479444859465324178874667185398013172327449579569995651047938690071542910788811748221070797012808520686215318404256588338075644581614578198796185713268275005995740267272198472797612367920949433221668290884933113123116924319756608490482413434436892945297405482607613431496863731539668072668029035815366980234580097719704050033392422799367487068329214908812813012315180638986262199291683070560105125763820596319199812945604648492685733131995162164846743886643223754814331775062562278366595428086228485910331562817979484603469443380891812371213088761036986846171149990492376974756259352021906986926216625209515108554289812629231548726141259097920089837766344063606048882122647614645249906114279980183773142714531395375121134700311636348850541271703398471152721775073046825402167168845943510280242201572)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [126832664939098858635375901029849190227972364978550254904798840820505810300009276179062724,1548300532810492915151053217453161173869607016262127538403365571092281835889627787137694932942,11181850811761430490656910172724825301265369013053418643415,15482503044323591142013659793682762478999908380761689859732719039978915041585905377240,165507709769941606432767633009004715994,15482503044323591142013657985436094984727261427958948613402996494459766585633437491163,5797086301295095110318948673549090615428708835211746624278615366737886,69726994941178294982382927357302664749138247082669886781362501202938356518707361944515733053765689312,18174752507328567309236696284405729,11107067058330107690098888055931397399343701988,110884218155506889295357517730947434386225242310424959072509925,1287211731421408894002826433200640284435472128304127976,18174821841644682928895724364799979,47488975891071927256912350543684978143014881410986490392872203826036482029,3779684499758355394655198036686548702958471085887906848745283474469412142332780537,11374735885088814786275449425897213972685692927]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 186295803775956188574046051699173939575854414284202603098177354459151596227267762887164918565520800112436655151975044798236052389190087001769037644722261344832506137461229018693650942498685059232964277964582280272929679608192791899785397591755192001702939418967435662666621648729693144562678055330730128033358316649554464677666310686581163513435458325939447505062020174961142298059568506907827662371723512633646574030092769028187340319663568791890067979533455374619178330516131912484878534462385420156433702880796863196951711960505190501985939461933362858337670819566394689667030256331504930930188572924517207729161000088887090182861387848958562702233861969204589612492239298519926675328891190384738392793888355307824910894720560945063548573410048884096041506393363909156278683592283560637811467040348603123718912206260780472951825189757344486814358710494215272467917277635104354927723112101796146125024901293481846617313877878827648725064120914748958956999858267156938489882070970258577721147645395845369433552026886126644252940638098096138248044276023961709455818159391997521358774889186145465815289945762756658706549739499722393196831809025510574623273666802825686748705692696903659608119539078284323403609862147452222678013509545124350358695266898900805083315988346625235830628603607105063633448532656918428799241055390510823644491050318343774151040615535734292044186143486465821387867582320880056844979287735852583438959250988615140598409219965037145948811791571961051480478334464307680824956581475847339201091063210530891506274122809744577183650636401090701065430187321510091461955986835998522398298515565981808051651391444058893001362474026491688588393470560948784178100387261269207493553753045931273058565939141107821613665047148495025131441231285205158616217525355783631754281536705963759163379836531104040290706363905951891788245831239525408269350323668415672072925616702858594544818033590574896317333088531405791359063593117757085310429124390839671382850776285362297101401324895471426434512250401813400218348922463700782419874024470174587904224399971594332495528205718953883392086270753228232351255086753591085220397602357484454793515073459513561434782415518959545366833675847503854153537484805815739997335058720127234443228991707690316508924924070738759465149844834785423232853888113660286138289545379482322640688947251889197794052206095479348710382975821248063566927163532385059799143156129097057021888464081854369979457495697117090036722228857432323620862156647359647310363413319638460474823856778343496424084829354596006711611862092601065962768370076506071708027396885678731797346371450495674596995841430469803812080242210560418906228411833267881733675098924617176054063939084717183465110769641701233495645212400133680585133774233531797438156968353117546774342301210422417757207385833912870435546726636)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [169496772961163910950859038208923017217,15482503044323591142013659793682762478999908380761689859732719039978915041585905377284,8036990353971768733727709198669757855951023248798208463094078512682357803642299646544715724677492962914050053,8036990353971768733727709198669757855951023257027137590217030729155321737309830008644643498377313605212282886,15482503044324364312849098623402809814817492976088620605197652318949432470724868677639,8511596062155917933475696016031733151148417025215412274390347205367244122616313155067879400513545,87588030133835394179702892951285445011478819048665521090043921,126832664939098858635375886216692490114885725617839707040997347304378024425903206940385595,126832664939098858635375886216692490114885725617839707040997347304375220520804003088540072,1039013191181097849940999259910182545940343807366808692888414685017108580077674902118652289520,126832664939098858635375917484894763440027671004891588904435484202870060751421849615835633,9531809998354689017080389842357298136115035282800314270362744197112512739335896928490641773991104460613234957750993771743183184130269499539051144937115937054482803156884793478369401605750469444084223]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 13279337953247036228767374470590513239606514644142670979693302090033815260987258488831008463183139313262108137292494305435183826470283495566269847306425833694148711538977732411529023331470253080518029689718534601701790040826905987640016728744986801614186358497315476637045217890047459209047732221652387299330560202413493453841382164536742700648066203526255500390534427029528004272996297724015505063376756639223128875533193444640531008417972279792276031935845888404973073568317711016610175999082653497608335564122357378727288966968708022597307646850065051151549782014557819220752354286487283919060575082820183081643073705666449153205386470326665785942604508304406192899033250935337223357571191944714186522905883847593311215367399295014546266519208237836238407760508543874282920203917959624184157412172715134748283394363455385812865657965338091083793236355846136604645138000305043351700452107646507828951608193113970271788162529973267050309349765101706254009846723663363307461814035982714508014245380600619242998991659198982002341512608053784325186071321929183358366940953830124290664681992409149382694681778185050194060529931578879825249469375483037629591720180079913599873113788822517221881827448875616568377991503734969306099034251813570738480822885288373608790062866090867994920143328637248017184404738417024870857211144035082132163534970811564878494061730815015935794643996784346242573710163946886829900292951306273943637244789130045533530477592189405587261159286958437877961724673306425449714663615024998010304814801705306866568457138951076100961169160336072715122059741816920437552993205411784702521394449657753631168166216569273352703563439274198556144391163352827635592910720083905625830598593475381589035299482479593557499689296154671711962490928215521685102719859447897571771259615304463482161691555398938300400777308153991609561027260704951110021254592464457075080531551371110058531290367199272343901425723497095138604221360439075883533225514688016522686727408965610641134475292903817762358873511927178535657395479830581616788224079143869244117924412328180168853051662686341661137767013125267205676458003572854077890469206669046314245831848279401258595238737025929888932301213974143934558742445734057227657574966691234419547782851439059310095057070392797334437138579321278569555293553820350628635740255833830576827095600910351505044440298250157122480535223551783854167552567654844391880728079820950957493562140595910186878727128241557014239317917967714469468104100368021385003344694143431249376880298303900095666013956681927218514091692194881797707395052893364462830242230395776741073324252085286979324650928592660873588786668990521576076200066890917157542497572069489016936240843558232451216597655245564291312563489490272362371099646375464937107871390310124885750155308018448441849523406104952203694)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [1889953984902782121827839109550304563565339529780145094409545470334924655855510500]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 485 s9 8704 (Replay.Compact.unpack 485 8704 323156992016710675793925237125918251497057551694934254431356815411828572634947207644849690129274550295537540152598828186831551067482551073810065550888313207165687493672548892474397396549347134625278914860747843797100116227121115956231747270843337363888986955227315909227141929136976873320521458139525248149267682107463108692098325144487168484300738934106380019692913924281443837485246223002849144453660712065424358695934257648398142546727904101726628963126333549993560331295656108876453622518631316958057611597104169659797286527335364126322427313365582637761026770367428146749089278157137061839676892044342243106191959459600086602026951605631216717452210663641330249989678686409338461708847279184981670626139167195362629588140491996058662155518721313779288825370229674553273376288947583901109877519762416870814590240393897443377431280807093417949254058446087819952211843243321486897870981431910898710044174957581025960258804814323515586176484884909129994764526771569245465919573900242394880001479963341520967365775955221643729933718849636126625991366525652790481035086909953364019418806042191888124551963317579988973131189133211026519580137801749964824545283144466621346293456079600083149547595461733337944779569048386587368895218718037819818065314154000841059867746784608698425059967601339357763950589696352118341054026267494651357472016456111956811983305752574524540531082888377114810942543166306692805640051167313969929330819250192553014811404337982631874452408719069786443769091321362468058124206659501369848503820927013881892075228654311007071887178669994017637700131121696624928812787700768140539639212569396886953805764482555215068292823004529704803003998135822967509661779792376547400880439811465985550158993100410002754614843267378201023380434163393320172317052490900882464159372672310388348062610446404959941222994008353220419176774178621717173988243825577375008650851118353883937224960171927582579933687886037103715488199227943496062607759914247106857710302828648827329774644680347843290388640876162024959437823020920909737028105378773521054997894745907595940643308362227092955310888357140396953204475817673877281316434314448622423631369415182108609509626523079500358016579284408113813387729592751857091932896722142524515078417431902593969036800483290142369840133362030459056731622751371280541440913667053586980006731705930787627773580660644259684569413086347603847812367458366211927475444793877306021951500268763405266312221194042836182349288851023613792443540887116408005314701218072426512624875415838891062677044565851669713959817701509942941219927960298029011190470404341945577003530900124899981615726720097657682219442865414219646273)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 62420940194195059984204087528422497963316732419665032677716352410074992607240 := by
  have h := step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))) 9188
  rw [show get s10 9188 = 62420940194195059984204087528422497963316732419665032677716352410074992607240 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 62420940194195059984204087528422497963316732419665032677716352410074992607240)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b22 : f 22 = true)
    (b38 : f 38 = false)
    (b48 : f 48 = false)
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
    (b120 : f 120 = false)
    (b124 : f 124 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 256 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 62420940194195059984204087528422497963316732419665032677716352410074992607240 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (62420940194195059984204087528422497963316732419665032677716352410074992607240 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=45 ∨ z.val=76 ∨ z.val=96 ∨ z.val=99 ∨ z.val=120 ∨ z.val=123 ∨ z.val=125 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=173 ∨ z.val=224 ∨ z.val=227 ∨ z.val=240 ∨ z.val=249 ∨ z.val=251 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b22,b38,b48,b49,b60,b61,b62,b65,b76,b77,b86,b112,b113,b120,b124,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have b38 : total t p u 38 = false := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j6.mp (eq.mp z))
  have b48 : total t p u 48 = false := by
    have eq : total t p u 48 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j8.mp (eq.mp z))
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
  have b120 : total t p u 120 = false := by
    have eq : total t p u 120 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j7.mp (eq.mp z))
  have b124 : total t p u 124 = true := by
    have eq : total t p u 124 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact eq.mpr (j9.mpr trivial)
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = true := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact eq.mpr (j0.mpr trivial)
  exact block27 (total t p u) result b1 b9 b13 b22 b38 b48 b49 b60 b61 b62 b65 b76 b77 b86 b112 b113 b120 b124 b125 b127
