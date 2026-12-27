import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72020360486915) (leaf 72022507970563)) (.fork (leaf 638797008801739530532833755139) (leaf 4210947))) (.fork (.fork (leaf 4243715) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095))))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (leaf 20342374440963))) (.fork (.fork (leaf 37935634227203) (leaf 22541666164743)) (.fork (leaf 40133852209159) (.fork (leaf 22541666164741) (leaf 40133852209157)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 17, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 18] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 18, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 40134926082057) (leaf 48933166587913)) (.fork (leaf 57729259741193) (leaf 14844413698051))) (.fork (.fork (leaf 43433863536647) (leaf 668530539777937239348428750854)) (.fork (leaf 4292879) (.fork (leaf 14844950634499) (leaf 28039358603267))))) (.fork (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 29138736029701) (.fork (leaf 47830836387863) (leaf 47830433718279)))) (.fork (.fork (leaf 688339999733990172990103502854) (leaf 48934106112023)) (.fork (leaf 4210967) (.fork (leaf 4276503) (leaf 48929945329673)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 12, 36, 44] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 4, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568)) (.fork (leaf 693292363247137775041065943048) (leaf 4342041))) (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4210971)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 35736342749209))))) (.fork (.fork (.fork (leaf 35736342732825) (leaf 54428308889603)) (.fork (leaf 54428443107331) (leaf 54429248413699))) (.fork (.fork (leaf 29140078370853) (leaf 29139809902597)) (.fork (leaf 55528894308389) (.fork (leaf 25841275035655) (leaf 56628003282983)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 26, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 26, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 56627600613383) (leaf 92915779313701)) (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256))) (.fork (.fork (leaf 732911281978543928618877485064) (leaf 732911281978543932467369525284)) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521))))) (.fork (.fork (.fork (leaf 4309289) (leaf 4358441)) (.fork (leaf 4374825) (.fork (leaf 95110776053797) (leaf 747768376060085868192602570766)))) (.fork (.fork (leaf 747768376060085868192602603534) (leaf 4210991)) (.fork (leaf 35737416622121) (.fork (leaf 35737416605737) (leaf 757673105447744466510940487698)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [18, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 20, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4243763) (leaf 4325683)) (.fork (leaf 4358451) (leaf 64324987297813))) (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591779518863261716)) (.fork (leaf 762625470141591779518863261732) (.fork (leaf 4243765) (leaf 35737953542185))))) (.fork (.fork (.fork (leaf 35737953542169) (leaf 66524816023605)) (.fork (leaf 35737953443865) (leaf 66524816023593))) (.fork (.fork (leaf 66524816023577) (leaf 67623924949019)) (.fork (leaf 68723839311931) (.fork (leaf 68723839311925) (leaf 68723839311901)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 58] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 14, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 106107234672701) (leaf 106107234672697))) (.fork (.fork (leaf 106107234672689) (leaf 106107234672673)) (.fork (leaf 106111529656383) (.fork (leaf 106107234623521) (leaf 106111529656377))))) (.fork (.fork (.fork (leaf 106107234557985) (leaf 106111529656369)) (.fork (leaf 106111529656353) (.fork (leaf 792320313167227029817276104736) (leaf 4292929)))) (.fork (.fork (leaf 4399639) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 802244386511814693860875452420)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 96] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 24, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 64, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [28, 16, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [28, 64, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [24, 16, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [24, 64, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 38, 42, 50, 2, 98] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4243781) (leaf 4391237)) (.fork (leaf 47834058006599) (leaf 43435608825863))) (.fork (.fork (leaf 47833655336967) (leaf 47834057990151)) (.fork (leaf 56630151012359) (.fork (leaf 807196750615330164414538596358) (leaf 44535523123271))))) (.fork (.fork (.fork (leaf 4211015) (leaf 812149115899509319876720754696)) (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888))) (.fork (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208)) (.fork (leaf 812149115899509319876720771140) (.fork (leaf 66527500640329) (leaf 4309321)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [39, 51, 3] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 43, 3, 99] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 827006209981051255051862458382)) (.fork (leaf 827006209981051255601953849414) (leaf 846815668756404478836625424406))) (.fork (.fork (leaf 66528440164439) (leaf 4342103)) (.fork (leaf 66526426882121) (.fork (leaf 48934106505241) (leaf 66526426882073))))) (.fork (.fork (.fork (leaf 66526426767385) (leaf 69825364451407)) (.fork (leaf 69825364418639) (.fork (leaf 69825364353055) (leaf 4366867)))) (.fork (.fork (leaf 124801751228515) (leaf 124802288148579)) (.fork (leaf 124801751212067) (.fork (leaf 876496006111077417330701516834) (leaf 4211043)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 39, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [53, 17, 113] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4243811) (leaf 4309347)) (.fork (leaf 4358499) (leaf 4391267))) (.fork (.fork (leaf 64328209031237) (leaf 55531981545509)) (.fork (leaf 886434585716887172541300916262) (.fork (leaf 4211047) (leaf 4391271))))) (.fork (.fork (.fork (leaf 66527500755017) (leaf 66527500754985)) (.fork (leaf 57731273269289) (leaf 66527500738633))) (.fork (.fork (leaf 57731139051561) (leaf 66527500509225)) (.fork (leaf 69826438291535) (.fork (leaf 69826438094895) (leaf 4334095)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 34, 18] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 50 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 50 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 67627683438643) (leaf 66528440393843)) (.fork (leaf 68727597867123) (leaf 66528306159669))) (.fork (.fork (leaf 68727597867109) (leaf 68727597867061)) (.fork (leaf 66528306044981) (.fork (leaf 69827109511283) (leaf 66528440377431))))) (.fork (.fork (.fork (leaf 69827109511271) (leaf 69827109511255)) (.fork (leaf 66528440279127) (.fork (leaf 66528440295513) (leaf 931005867666333555936184696888)))) (.fork (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776)) (.fork (leaf 931005867666333557036501631032) (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [57, 58, 59, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 52, 44] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4301323) (leaf 4325753))) (.fork (.fork (leaf 4358521) (leaf 69827377979507)) (.fork (leaf 69827377979499) (.fork (leaf 69827377979483) (leaf 69827377979451))))) (.fork (.fork (.fork (leaf 137997233135739) (leaf 68727732068443)) (.fork (leaf 68727732068411) (leaf 68727732002907))) (.fork (.fork (leaf 68727732002875) (leaf 137997098901611)) (.fork (leaf 137997233119347) (.fork (leaf 137997233119339) (leaf 940910596906454227163330347068)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4243837) (leaf 4268551)) (.fork (leaf 69826975227967) (leaf 69826975096895))) (.fork (.fork (leaf 945862961526514563876414799934) (leaf 4211071)) (.fork (leaf 4235779) (.fork (leaf 70927023841345) (leaf 70927023808577))))) (.fork (.fork (.fork (leaf 70926889590849) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (.fork (leaf 4538755) (leaf 4563499)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 55, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 47, 31] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4571523) (leaf 77524764762243)) (.fork (leaf 81922811273347) (leaf 90718904295555))) (.fork (.fork (leaf 108311090339971) (leaf 81923079708803)) (.fork (leaf 90719172731011) (.fork (leaf 960700713901814876047806603268) (leaf 4538757))))) (.fork (.fork (.fork (leaf 78624276406403) (leaf 83022322917507)) (.fork (leaf 91818415939715) (leaf 83022725570691))) (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 70] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 82] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 70, 74] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 70, 82] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 84122371432583) (leaf 92918464454791)) (.fork (leaf 110510650499207) (leaf 110511187370119))) (.fork (.fork (leaf 84122371432581) (leaf 92918464454789)) (.fork (leaf 110510650499205) (.fork (leaf 92919001325701) (leaf 110511187370117))))) (.fork (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261177481) (.fork (leaf 970605443289509498214958530568) (leaf 970595771292620742025836265480)))) (.fork (.fork (leaf 4424073) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95117487743109) (leaf 112709673787525)) (.fork (leaf 112710479126669) (leaf 112711552868493))) (.fork (.fork (leaf 112711552835717) (leaf 130305886625933)) (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 113809185431687))))) (.fork (.fork (.fork (leaf 96217938927759) (leaf 113810124972175)) (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062))) (.fork (.fork (leaf 4407695) (leaf 4456847)) (.fork (leaf 4489615) (.fork (leaf 4505999) (leaf 4538767)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [70, 86, 102, 118] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4571535) (leaf 79724190736521)) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120))) (.fork (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)) (.fork (leaf 990414901474535384244131266576) (.fork (leaf 990414902064898750246649168008) (leaf 4424081))))) (.fork (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 85222151577731)))) (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 117108525703317) (leaf 117108257235077)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 117110136316053) (leaf 117110136283269)) (.fork (leaf 1000319631452557347465475424276) (leaf 1000319630567095617528907464724))) (.fork (.fork (leaf 1000309959160538700495509815316) (leaf 134704470073493)) (.fork (leaf 4424085) (.fork (leaf 4473237) (leaf 4522389))))) (.fork (.fork (.fork (leaf 4571541) (leaf 100615985504407)) (.fork (leaf 118208171548823) (leaf 100615582834823))) (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 118209782145159) (.fork (leaf 1005271995260933923337441165334) (leaf 119311441272983)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 78, 66, 90, 106, 10] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 90, 10] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 4407703)) (.fork (leaf 4456855) (leaf 4473239))) (.fork (.fork (leaf 4522391) (leaf 1010224360840251973481186525208)) (.fork (leaf 1010224360840251973481320742936) (.fork (leaf 1010224360840251973481320841240) (leaf 1010214688548219814063071363096))))) (.fork (.fork (.fork (leaf 4424089) (leaf 4456857)) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777)))) (.fork (.fork (leaf 4571545) (leaf 102815008776219)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 4407707) (leaf 4440475)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (leaf 4571547))) (.fork (.fork (leaf 86322065875085) (leaf 121506572230797)) (.fork (leaf 1020129090227928585098253926428) (.fork (leaf 4440477) (leaf 4522397))))) (.fork (.fork (.fork (leaf 87421577519247) (leaf 122606218076311)) (.fork (leaf 105014032031887) (leaf 122606218076303))) (.fork (.fork (leaf 106113677910169) (leaf 106113677910161)) (.fork (leaf 123708011454623) (.fork (leaf 106113677893785) (leaf 106113677893777)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 70] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123708011454621) (leaf 106113677861009)) (.fork (leaf 123708011454617) (leaf 123708011454609))) (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 99517413531813))))) (.fork (.fork (.fork (leaf 95119098552453) (leaf 99517145063557)) (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 125905692565637)))) (.fork (.fork (leaf 1039938548413022026771641434148) (leaf 4555173)) (.fork (leaf 100617059377319) (.fork (leaf 100616656707719) (leaf 100617059360903)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 90, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 66, 114] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 82 [81, 84, 90, 66, 114, 18] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 17 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 127005875364007) (leaf 1044890912811712427400822308902)) (.fork (leaf 4407719) (leaf 4555175))) (.fork (.fork (leaf 128104447402121) (leaf 128104447402025)) (.fork (leaf 92919806631977) (.fork (leaf 128104447385641) (leaf 128105521160329))))) (.fork (.fork (.fork (leaf 128104447156265) (leaf 1049843277800734667185862017064)) (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800734667185996464168))) (.fork (.fork (leaf 1049828770395719859609753681960) (leaf 4473257)) (.fork (leaf 102816082665643) (.fork (leaf 1054795642494563965795006758954) (leaf 4407723)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 67, 115, 19] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 116, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [82, 68, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [82, 116, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [92, 68, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4489643) (leaf 1059748007188411278802929418284)) (.fork (leaf 1059748007188411278803332071468) (leaf 1059748006745675908585750626348))) (.fork (.fork (leaf 1059748007188411278803332268076) (leaf 1059733499635840533035654152236)) (.fork (leaf 1059748007188411278803332268172) (.fork (leaf 4424109) (leaf 4440493))))) (.fork (.fork (.fork (leaf 4506029) (leaf 4555181)) (.fork (leaf 4571565) (.fork (leaf 96218744414351) (leaf 105015105904783)))) (.fork (.fork (leaf 131404458746027) (leaf 131403384971407)) (.fork (leaf 131403384938639) (.fork (leaf 131404458745999) (leaf 1064700371882249584611597336622)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 94, 70, 118, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 118, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106114751783081) (leaf 106114751783057)) (.fork (leaf 132504104607919) (leaf 106114751766697))) (.fork (.fork (leaf 106114751766673) (leaf 132504104607917)) (.fork (leaf 106114751733905) (.fork (leaf 132504104607913) (leaf 132504104607889))))) (.fork (.fork (.fork (leaf 102816619602099) (leaf 133602945179827)) (.fork (leaf 133603213631667) (leaf 1074605100974805312646807699506))) (.fork (.fork (leaf 1074605100974796305447552958514) (leaf 4407731)) (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4571571)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 84, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 96, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 96, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [84, 96, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [84, 96, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [96, 72, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 121] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 89 [90, 93, 81, 73, 121, 25] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 134702859460787) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004))) (.fork (.fork (leaf 1079540540559590555808458506292) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4555189) (leaf 100617327796375))))) (.fork (.fork (.fork (leaf 135801968418983) (leaf 1084509830362486425114991837238)) (.fork (leaf 1084509830362490931463398277174) (.fork (leaf 1084509830362490931464203583542) (leaf 1084509830362490931464203714614)))) (.fork (.fork (leaf 1084492905179650891422031331382) (leaf 4407735)) (.fork (leaf 4456887) (.fork (leaf 106115288719541) (leaf 106115288719529)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 122] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 123] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106115288719513) (leaf 136902151184567)) (.fork (leaf 106115288703145) (leaf 106115288703129))) (.fork (.fork (leaf 136902151184565) (leaf 106115288604825)) (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 103916399648923))))) (.fork (.fork (.fork (leaf 138001394393243) (leaf 105015911211163)) (.fork (leaf 102816351084699) (leaf 138001260109979))) (.fork (.fork (leaf 138001260044443) (leaf 106115557187765)) (.fork (leaf 106115557187757) (.fork (leaf 106115557138605) (leaf 106115557138589)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [94, 89, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 85, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 85, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 78] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139101174472885) (leaf 106115557073053)) (.fork (leaf 139101174472877) (leaf 139101174472861))) (.fork (.fork (leaf 106115691405495) (leaf 140200686117051)) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047))))) (.fork (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 106115691421761) (.fork (leaf 106115691388993) (leaf 106115691323457)))) (.fork (.fork (leaf 106115691192385) (leaf 106115557171265)) (.fork (leaf 106115556974657) (.fork (leaf 106115288670273) (leaf 106115288539201)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 78, 126] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 88, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 80, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 88, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 80, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106114751668289) (leaf 1109271653573455062324326301856)) (.fork (leaf 4424129) (leaf 4456897))) (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4571585) (.fork (leaf 4596271) (leaf 124807791796355))))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 124808731320451) (leaf 117111747322053))) (.fork (.fork (leaf 112713432342661) (leaf 117111478853765)) (.fork (leaf 125908377247941) (.fork (leaf 117111747289221) (leaf 1119166712108022117865006071876)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [88, 80, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 119311307448517) (leaf 121510330736837)) (.fork (leaf 4587973) (leaf 118211393167559))) (.fork (.fork (leaf 113812943986823) (leaf 118210990497927)) (.fork (leaf 118211393151111) (.fork (leaf 1124119076801887445271303995462) (leaf 1124119076506712518494186946630))))) (.fork (.fork (.fork (leaf 1124114240803434059977488121926) (leaf 119311441666247)) (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4587975)))) (.fork (.fork (leaf 128106595147913) (leaf 128106595147849)) (.fork (leaf 128107668906121) (.fork (leaf 128107668906057) (leaf 128106594639945)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 67, 35] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 116, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 116, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 68] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [116, 68, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)) (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096))) (.fork (.fork (leaf 4424137) (leaf 4473289)) (.fork (leaf 4506057) (.fork (leaf 4587977) (leaf 1134023806189564056888371396682))))) (.fork (.fork (.fork (leaf 114912858317003) (leaf 4407755)) (.fork (leaf 4440523) (leaf 4506059))) (.fork (.fork (leaf 121509793800333) (leaf 130305886822541)) (.fork (leaf 130306960629901) (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 70] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 70] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 70] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076)) (.fork (leaf 1138976170883411369896697167948) (leaf 132507057660109))) (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4506061) (.fork (leaf 4538829) (leaf 4587981))))) (.fork (.fork (.fork (leaf 131405666967695) (leaf 131405532717199)) (.fork (leaf 131406606491847) (.fork (leaf 131405532684431) (leaf 131406606491791)))) (.fork (.fork (leaf 1143928535577249675704961974350) (leaf 132507191877839)) (.fork (leaf 4407759) (.fork (leaf 123709085573325) (leaf 132505178595533)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 118, 120] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [104, 119, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 119, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 119] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 119, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [111, 119, 71] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 114912858284177)) (.fork (leaf 132506252353743) (leaf 123709085573265))) (.fork (.fork (leaf 132505178595473) (leaf 123709085556937)) (.fork (leaf 132505178579145) (.fork (leaf 114912724066449) (leaf 132506252353741))))) (.fork (.fork (.fork (leaf 123709085556881) (leaf 132505178579089)) (.fork (leaf 132506252353737) (.fork (leaf 123709085524113) (leaf 132505178546321)))) (.fork (.fork (leaf 132506252353681) (leaf 120410953392339)) (.fork (leaf 133605092925651) (.fork (leaf 1153833264669805403740172337234) (leaf 1153833264669796396540917596242)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 121] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 119311441764563) (leaf 4407763)) (.fork (leaf 121510330785989) (leaf 117112149942421))) (.fork (.fork (leaf 134704738771141) (leaf 121510330671253)) (.fork (leaf 134705007206549) (.fork (leaf 134704470204565) (leaf 1158785629363652716748094996564))))) (.fork (.fork (.fork (leaf 1158785629363639204299945443412) (leaf 1158785629363652716749034520660)) (.fork (leaf 1158778375661147563935220793428) (.fork (leaf 1158785629363652716749034913876) (leaf 123709890961621)))) (.fork (.fork (leaf 136905641107669) (leaf 4440533)) (.fork (leaf 135804250415303) (.fork (leaf 122609976631495) (leaf 135804653068499)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [105, 98, 74] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 74] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 122, 74] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [98, 122, 74] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 123] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 122609976631447) (leaf 135804116164807)) (.fork (leaf 122609976533143) (leaf 1163737994057486516208356474966))) (.fork (.fork (leaf 1163737994057491022556762914902) (leaf 1163737993836125587323841855574)) (.fork (leaf 1163737994057491022557568221270) (.fork (leaf 1163730740281207899548793618518) (leaf 1163737994057491022557568614486))))) (.fork (.fork (.fork (leaf 123710025179351) (leaf 4407767)) (.fork (leaf 123709622509781) (leaf 119311441764553))) (.fork (.fork (leaf 136903762043093) (leaf 119311441764505)) (.fork (leaf 123709622509769) (.fork (leaf 136904298930391) (leaf 123709622509721)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 123] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 75] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 119311441666201) (leaf 136903762043033)) (.fork (leaf 123709622493385) (leaf 136904298930389))) (.fork (.fork (leaf 123709622493337) (leaf 136903762026697)) (.fork (leaf 136903762026649) (.fork (leaf 136904298930377) (leaf 123709622395033))))) (.fork (.fork (.fork (leaf 136904298930329) (leaf 1168690358493065901385463300184)) (.fork (leaf 4424153) (.fork (leaf 4587993) (leaf 122610379350171)))) (.fork (.fork (leaf 138003542139035) (leaf 122610245001371)) (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 123709890978005)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100, 124, 76, 44] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123709890977997) (leaf 139103322218715)) (.fork (leaf 139103053766869) (leaf 139103053766861))) (.fork (.fork (leaf 123709890928845) (leaf 139103322218709)) (.fork (leaf 123709890928797) (.fork (leaf 139103322218701) (leaf 123709890863261))))) (.fork (.fork (.fork (leaf 139103322218653) (leaf 139103053717709)) (.fork (leaf 139103053652125) (leaf 123710025195735))) (.fork (.fork (leaf 123710025195727) (leaf 140202833862875)) (.fork (leaf 123710025162959) (.fork (leaf 140202833862871) (leaf 123710025162911)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 102, 126] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140202833862863) (leaf 123710025097375)) (.fork (leaf 140202833862815) (leaf 140202699612375))) (.fork (.fork (leaf 140202699579551) (leaf 1183547452574598831010953281630)) (.fork (leaf 4456927) (.fork (leaf 4587999) (leaf 123710025212113))))) (.fork (.fork (.fork (leaf 123710025212065) (leaf 123709890961617)) (.fork (leaf 1188499817268446144018875940960) (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504)))) (.fork (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632)) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 127] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4563499) (leaf 4588001))) (.fork (.fork (leaf 129207986053219) (leaf 125909316427875)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4407779) (leaf 4440547))))) (.fork (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (leaf 4588003))) (.fork (.fork (leaf 130307766132963) (leaf 134705812644067)) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 130307497681093)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 82] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131407277777123) (leaf 135805324288227)) (.fork (leaf 128108608643239) (leaf 135805726941411))) (.fork (.fork (leaf 131407143526599) (leaf 135805190037671)) (.fork (leaf 1203352075904991068102371623014) (.fork (leaf 4456935) (leaf 136905372803303))))) (.fork (.fork (.fork (leaf 132506789404873) (leaf 132506789404841)) (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 132506789388457)))) (.fork (.fork (leaf 136905372803273) (leaf 136905372803241)) (.fork (leaf 132506789159081) (.fork (leaf 1208304440340565946931072008296) (leaf 4456937)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 50 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4473321) (leaf 4506089)) (.fork (leaf 131407546245347) (leaf 138004616012003))) (.fork (.fork (leaf 138004750229731) (leaf 131407411962059)) (.fork (leaf 131407411962027) (.fork (leaf 138004481728715) (leaf 129207851638955))))) (.fork (.fork (.fork (leaf 139104396091627) (leaf 132507057873101)) (.fork (leaf 132507057873069) (leaf 139104396091621))) (.fork (.fork (leaf 132507057823949) (leaf 139104396091597)) (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 139104127590573)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [118, 119, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 85] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 101, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 126] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139104127393965) (leaf 140203907735787)) (.fork (leaf 132507192090831) (leaf 132507192090799))) (.fork (.fork (leaf 140203907735783) (leaf 132507192058063)) (.fork (leaf 132507192058031) (.fork (leaf 140203907735759) (leaf 140203907735727))))) (.fork (.fork (.fork (leaf 132507191861423) (leaf 1223161534422098876556561989742)) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4489711)))) (.fork (.fork (leaf 4555247) (leaf 4588015)) (.fork (leaf 132507192107241) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 1228113899115955198964373258352)) (.fork (leaf 1228113899115955198964373520560) (leaf 4424177))) (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (.fork (leaf 4530727) (leaf 4555249))))) (.fork (.fork (.fork (leaf 4588017) (leaf 135806129692899)) (.fork (leaf 138005152948451) (leaf 134706483716275))) (.fork (.fork (leaf 135805995344051) (leaf 138005018599635)) (.fork (leaf 138005018599603) (.fork (leaf 136905641320661) (leaf 139104664576213)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 88] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 89] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 106] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 134706483601589) (leaf 139104933028053)) (.fork (leaf 136905641205973) (leaf 136905641074869))) (.fork (.fork (leaf 139104664461525) (leaf 139104664330421)) (.fork (leaf 140204444672243) (.fork (leaf 136905775538391) (leaf 136905775538359))))) (.fork (.fork (.fork (leaf 140204444672215) (leaf 140204444672183)) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983)))) (.fork (.fork (leaf 140204310421719) (leaf 140204310421687)) (.fork (leaf 140204310192311) (.fork (leaf 1242968575382764907675556429942) (leaf 4588023)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136905775456473) (leaf 136905641238745)) (.fork (leaf 136904835801273) (leaf 1247920940039696207939779362936))) (.fork (.fork (leaf 1247920940039705215139034103928) (leaf 1247920940039705221736103870584)) (.fork (leaf 1247920940039705221737177612408) (.fork (leaf 4424185) (leaf 4473337))))) (.fork (.fork (.fork (leaf 4497955) (leaf 140204713140467)) (.fork (leaf 140204713140459) (leaf 140204713140443))) (.fork (.fork (leaf 140204713140411) (leaf 140204713140347)) (.fork (leaf 139105067229307) (.fork (leaf 139105067163771) (leaf 139105067032699)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 108] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [116, 108, 92] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 117] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 109] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139105066770555) (leaf 140204578857179)) (.fork (leaf 140204578857147) (leaf 140204578857083))) (.fork (.fork (leaf 140204578791643) (leaf 140204578791611)) (.fork (leaf 140204578791547) (.fork (leaf 140204578660475) (leaf 140204578398331))))) (.fork (.fork (.fork (leaf 1257824460501553204927940493436) (leaf 4440573)) (.fork (leaf 4465183) (.fork (leaf 140204578889951) (leaf 140204578824415)))) (.fork (.fork (leaf 1262776220732490710621275799678) (leaf 4407807)) (.fork (leaf 4432411) (.fork (leaf 1089541) (leaf 1105927)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1122313) (leaf 1171471)) (.fork (leaf 1220629) (leaf 1237015))) (.fork (.fork (leaf 1253401) (leaf 1286173)) (.fork (leaf 1318945) (.fork (leaf 1351717) (leaf 1368103))))) (.fork (.fork (.fork (leaf 1433647) (leaf 1466419)) (.fork (leaf 1482805) (leaf 1515577))) (.fork (.fork (leaf 1564735) (leaf 1597507)) (.fork (leaf 1613893) (.fork (leaf 1630279) (leaf 1695823)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 11 (by decide)),(Wedge.Fifth.gone h fit 13 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 15 (by decide)),⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 22 (by decide)),(Wedge.Fifth.gone h fit 24 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 25 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 32 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 33 (by decide)),⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1761367) (leaf 1777753))) (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1892455) (.fork (leaf 1908841) (leaf 1925227))))) (.fork (.fork (.fork (leaf 1941613) (leaf 1957999)) (.fork (leaf 1990771) (.fork (leaf 2007157) (leaf 2023543)))) (.fork (.fork (leaf 2039929) (leaf 2072701)) (.fork (leaf 2089087) (.fork (leaf 95119097569321) (leaf 138000051691561)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 42 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 50 (by decide)),⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 52 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 53 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 56 (by decide)),⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 59 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 62 (by decide)),⟨(uniqueC h sub rfl (by decide) 19 21 (by decide)),(uniqueC h sub rfl (by decide) 19 60 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 111611906449451)) (.fork (leaf 111612040667181) (leaf 138000320127021))) (.fork (.fork (leaf 138002199175241) (leaf 9663807499)) (.fork (leaf 9664815120) (.fork (leaf 12214951990) (leaf 1138755))))) (.fork (.fork (.fork (leaf 13422362635) (leaf 13422911560)) (.fork (leaf 13825564750) (leaf 14227767307))) (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 17046790270) (.fork (leaf 9663832080) (leaf 9866182672)))))) :=
  ⟨⟨⟨⟨(uniqueC h sub rfl (by decide) 20 21 (by decide)),(uniqueC h sub rfl (by decide) 20 36 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 21 36 (by decide)),(uniqueC h sub rfl (by decide) 21 60 (by decide))⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 35 60 (by decide)),(jointC h 4 0 7 0 (by decide))⟩,⟨(jointC h 4 1 7 0 (by decide)),⟨(jointC h 4 1 26 0 (by decide)),(jointC h 4 1 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 0 35 0 (by decide)),(jointC h 4 1 35 0 (by decide))⟩,⟨(jointC h 4 1 38 0 (by decide)),(jointC h 4 0 41 0 (by decide))⟩⟩,⟨⟨(jointC h 4 0 47 0 (by decide)),(jointC h 4 1 47 0 (by decide))⟩,⟨(jointC h 4 1 62 0 (by decide)),⟨(jointC h 7 0 8 0 (by decide)),(jointC h 7 0 8 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 83572547584016) (leaf 9663963152)) (.fork (leaf 10939924496) (leaf 92368640737296))) (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 100065222246416) (.fork (leaf 9664225296) (leaf 13087408144))))) (.fork (.fork (.fork (leaf 109960827043856) (leaf 113259361976336)) (.fork (leaf 116557896908816) (.fork (leaf 117657408552976) (leaf 123154966773776)))) (.fork (.fork (leaf 136349106503696) (leaf 138548129792016)) (.fork (leaf 139647641436176) (.fork (leaf 10201751576) (leaf 11275493416)))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 11 0 (by decide)),(jointC h 7 0 16 0 (by decide))⟩,⟨(jointC h 7 0 16 1 (by decide)),(jointC h 7 0 19 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 22 0 (by decide)),(jointC h 7 0 25 0 (by decide))⟩,⟨(jointC h 7 0 26 0 (by decide)),⟨(jointC h 7 0 32 0 (by decide)),(jointC h 7 0 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 7 0 35 0 (by decide)),(jointC h 7 0 38 0 (by decide))⟩,⟨(jointC h 7 0 41 0 (by decide)),⟨(jointC h 7 0 42 0 (by decide)),(jointC h 7 0 47 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 59 0 (by decide)),(jointC h 7 0 61 0 (by decide))⟩,⟨(jointC h 7 0 62 0 (by decide)),⟨(jointC h 8 1 11 0 (by decide)),(jointC h 8 1 19 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 11678146606) (leaf 12080799796)) (.fork (leaf 12215017526) (leaf 13422362643))) (.fork (.fork (leaf 13422977096) (leaf 13825630286)) (.fork (leaf 14227767315) (.fork (leaf 14228283476) (leaf 14362501206))))) (.fork (.fork (.fork (leaf 15033171987) (leaf 15033589856)) (.fork (leaf 16644202616) (leaf 16912638076))) (.fork (.fork (leaf 17046855806) (leaf 92369177608216)) (.fork (leaf 100065759117336) (.fork (leaf 10201096216) (leaf 109961363914776)))))) :=
  ⟨⟨⟨⟨(jointC h 8 1 22 0 (by decide)),(jointC h 8 1 25 0 (by decide))⟩,⟨(jointC h 8 1 26 0 (by decide)),(jointC h 8 0 35 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 35 0 (by decide)),(jointC h 8 1 38 0 (by decide))⟩,⟨(jointC h 8 0 41 0 (by decide)),⟨(jointC h 8 1 41 0 (by decide)),(jointC h 8 1 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 8 0 47 0 (by decide)),(jointC h 8 1 47 0 (by decide))⟩,⟨(jointC h 8 1 59 0 (by decide)),(jointC h 8 1 61 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 62 0 (by decide)),(jointC h 11 0 19 0 (by decide))⟩,⟨(jointC h 11 0 26 0 (by decide)),⟨(jointC h 11 0 32 0 (by decide)),(jointC h 11 0 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 116558433779736) (leaf 123155503644696)) (.fork (leaf 136349643374616) (leaf 138548666662936))) (.fork (.fork (leaf 139648178307096) (leaf 11274616867)) (.fork (leaf 12215148598) (.fork (leaf 1335363) (leaf 13422362659))))) (.fork (.fork (.fork (leaf 13423108168) (leaf 13825761358)) (.fork (leaf 14228414548) (.fork (leaf 15033172003) (leaf 15033720928)))) (.fork (.fork (leaf 16644333688) (leaf 17046986878)) (.fork (leaf 98967321215016) (.fork (leaf 100066832859176) (leaf 11274838056)))))) :=
  ⟨⟨⟨⟨(jointC h 11 0 41 0 (by decide)),(jointC h 11 0 47 0 (by decide))⟩,⟨(jointC h 11 0 59 0 (by decide)),(jointC h 11 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 11 0 62 0 (by decide)),(jointC h 16 0 19 0 (by decide))⟩,⟨(jointC h 16 1 26 0 (by decide)),⟨(jointC h 16 1 32 0 (by decide)),(jointC h 16 0 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 16 1 35 0 (by decide)),(jointC h 16 1 38 0 (by decide))⟩,⟨(jointC h 16 1 41 0 (by decide)),⟨(jointC h 16 0 47 0 (by decide)),(jointC h 16 1 47 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 1 59 0 (by decide)),(jointC h 16 1 62 0 (by decide))⟩,⟨(jointC h 19 0 25 0 (by decide)),⟨(jointC h 19 0 26 0 (by decide)),(jointC h 19 0 32 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 109962437656616) (leaf 116559507521576)) (.fork (leaf 117659019165736) (leaf 123156577386536))) (.fork (.fork (leaf 136350717116456) (leaf 138549740404776)) (.fork (leaf 139649252048936) (.fork (leaf 11677491246) (leaf 109962840309806))))) (.fork (.fork (.fork (leaf 116559910174766) (leaf 123156980039726)) (.fork (leaf 139649654702126) (leaf 12080144436))) (.fork (.fork (leaf 109963242962996) (leaf 116560312827956)) (.fork (leaf 123157382692916) (.fork (leaf 139650057355316) (leaf 12214362166)))))) :=
  ⟨⟨⟨⟨(jointC h 19 0 35 0 (by decide)),(jointC h 19 0 41 0 (by decide))⟩,⟨(jointC h 19 0 42 0 (by decide)),(jointC h 19 0 47 0 (by decide))⟩⟩,⟨⟨(jointC h 19 0 59 0 (by decide)),(jointC h 19 0 61 0 (by decide))⟩,⟨(jointC h 19 0 62 0 (by decide)),⟨(jointC h 22 0 32 0 (by decide)),(jointC h 22 0 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 22 0 41 0 (by decide)),(jointC h 22 0 47 0 (by decide))⟩,⟨(jointC h 22 0 62 0 (by decide)),(jointC h 25 0 32 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 35 0 (by decide)),(jointC h 25 0 41 0 (by decide))⟩,⟨(jointC h 25 0 47 0 (by decide)),⟨(jointC h 25 0 62 0 (by decide)),(jointC h 26 0 32 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13087719478) (leaf 109963377180726)) (.fork (leaf 113261912113206) (leaf 116560447045686))) (.fork (.fork (leaf 117659958689846) (leaf 123157516910646)) (.fork (leaf 136351656640566) (.fork (leaf 139650191573046) (leaf 13422362691))))) (.fork (.fork (.fork (leaf 13423370312) (leaf 13825065027)) (.fork (leaf 13826023502) (.fork (leaf 14227767363) (leaf 14228676692)))) (.fork (.fork (leaf 14362001475) (leaf 15033172035)) (.fork (leaf 15033983072) (.fork (leaf 16643981379) (leaf 16912449603)))))) :=
  ⟨⟨⟨⟨(jointC h 26 0 32 1 (by decide)),(jointC h 26 0 35 0 (by decide))⟩,⟨(jointC h 26 0 38 0 (by decide)),(jointC h 26 0 41 0 (by decide))⟩⟩,⟨⟨(jointC h 26 0 42 0 (by decide)),(jointC h 26 0 47 0 (by decide))⟩,⟨(jointC h 26 0 59 0 (by decide)),⟨(jointC h 26 0 62 0 (by decide)),(jointC h 32 0 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 32 1 35 0 (by decide)),(jointC h 32 0 38 0 (by decide))⟩,⟨(jointC h 32 1 38 0 (by decide)),⟨(jointC h 32 0 41 0 (by decide)),(jointC h 32 1 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 0 42 0 (by decide)),(jointC h 32 0 47 0 (by decide))⟩,⟨(jointC h 32 1 47 0 (by decide)),⟨(jointC h 32 0 59 0 (by decide)),(jointC h 32 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 17046683715) (leaf 17047249022)) (.fork (leaf 113263120072776) (leaf 116561655005256))) (.fork (.fork (leaf 117661166649416) (leaf 123158724870216)) (.fork (leaf 136352864600136) (.fork (leaf 138551887888456) (leaf 139651399532616))))) (.fork (.fork (.fork (leaf 116562057658446) (leaf 123159127523406)) (.fork (leaf 117661971955796) (leaf 123159530176596))) (.fork (.fork (leaf 136353669906516) (leaf 138552693194836)) (.fork (leaf 139652204838996) (.fork (leaf 123159664394326) (leaf 139652339056726)))))) :=
  ⟨⟨⟨⟨(jointC h 32 0 62 0 (by decide)),(jointC h 32 1 62 0 (by decide))⟩,⟨(jointC h 35 0 38 0 (by decide)),(jointC h 35 0 41 0 (by decide))⟩⟩,⟨⟨(jointC h 35 0 42 0 (by decide)),(jointC h 35 0 47 0 (by decide))⟩,⟨(jointC h 35 0 59 0 (by decide)),⟨(jointC h 35 0 61 0 (by decide)),(jointC h 35 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 38 0 41 0 (by decide)),(jointC h 38 0 47 0 (by decide))⟩,⟨(jointC h 41 0 42 0 (by decide)),(jointC h 41 0 47 0 (by decide))⟩⟩,⟨⟨(jointC h 41 0 59 0 (by decide)),(jointC h 41 0 61 0 (by decide))⟩,⟨(jointC h 41 0 62 0 (by decide)),⟨(jointC h 42 0 47 0 (by decide)),(jointC h 42 0 62 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136354475212896) (leaf 138553498501216)) (.fork (leaf 139653010145376) (leaf 138555109113976))) (.fork (.fork (leaf 139654620758136) (leaf 139654889193596)) (.fork (leaf 2433035) (.fork (leaf 2433163) (leaf 3088395))))) (.fork (.fork (.fork (leaf 3285003) (leaf 3285131)) (.fork (leaf 3350667) (.fork (leaf 3514507) (leaf 3580043)))) (.fork (.fork (leaf 3596427) (leaf 3678347)) (.fork (leaf 3743883) (.fork (leaf 3776651) (leaf 3940491)))))) :=
  ⟨⟨⟨⟨(jointC h 47 0 59 0 (by decide)),(jointC h 47 0 61 0 (by decide))⟩,⟨(jointC h 47 0 62 0 (by decide)),(jointC h 59 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 59 0 62 0 (by decide)),(jointC h 61 0 62 0 (by decide))⟩,⟨(endpointC h 4 0 19 0 (by decide)),⟨(endpointC h 4 1 19 0 (by decide)),(endpointC h 4 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 0 7 1 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩,⟨(endpointC h 4 1 11 1 (by decide)),⟨(endpointC h 4 1 21 1 (by decide)),(endpointC h 4 1 25 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 26 1 (by decide)),(endpointC h 4 1 31 1 (by decide))⟩,⟨(endpointC h 4 1 35 1 (by decide)),⟨(endpointC h 4 1 37 1 (by decide)),(endpointC h 4 1 47 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4071563) (leaf 4137099)) (.fork (leaf 18858770448) (leaf 19932512272))) (.fork (.fork (leaf 20737818640) (leaf 22079995920)) (.fork (leaf 25301221392) (.fork (leaf 25703874576) (leaf 26911834128))))) (.fork (.fork (.fork (leaf 27448705040) (leaf 28522446864)) (.fork (leaf 28790882320) (leaf 29327753232))) (.fork (.fork (leaf 29461970960) (leaf 30133059600)) (.fork (leaf 30669930512) (.fork (leaf 30938365968) (leaf 31475236880)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 55 1 (by decide)),(endpointC h 4 1 59 1 (by decide))⟩,⟨(endpointC h 7 0 11 0 (by decide)),(endpointC h 7 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 25 0 (by decide)),(endpointC h 7 0 35 0 (by decide))⟩,⟨(endpointC h 7 0 59 0 (by decide)),⟨(endpointC h 7 0 62 0 (by decide)),(endpointC h 7 0 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 11 1 (by decide)),(endpointC h 7 0 19 1 (by decide))⟩,⟨(endpointC h 7 0 21 1 (by decide)),(endpointC h 7 0 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 26 1 (by decide)),(endpointC h 7 0 31 1 (by decide))⟩,⟨(endpointC h 7 0 35 1 (by decide)),⟨(endpointC h 7 0 37 1 (by decide)),(endpointC h 7 0 41 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 31609454608) (leaf 32280543248)) (.fork (leaf 33354285072) (leaf 33891155984))) (.fork (.fork (leaf 34159591440) (leaf 34293809168)) (.fork (leaf 2302099) (.fork (leaf 2433043) (leaf 2433171))))) (.fork (.fork (.fork (leaf 2482323) (leaf 2695315)) (.fork (leaf 3088403) (.fork (leaf 3088531) (leaf 3285011)))) (.fork (.fork (leaf 3285139) (leaf 3350675)) (.fork (leaf 3514515) (.fork (leaf 3580051) (leaf 3596435)))))) :=
  ⟨⟨⟨⟨(endpointC h 7 0 42 1 (by decide)),(endpointC h 7 0 47 1 (by decide))⟩,⟨(endpointC h 7 0 55 1 (by decide)),(endpointC h 7 0 59 1 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 61 1 (by decide)),(endpointC h 7 0 62 1 (by decide))⟩,⟨(endpointC h 8 1 11 0 (by decide)),⟨(endpointC h 8 0 19 0 (by decide)),(endpointC h 8 1 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 22 0 (by decide)),(endpointC h 8 1 35 0 (by decide))⟩,⟨(endpointC h 8 0 59 0 (by decide)),⟨(endpointC h 8 1 59 0 (by decide)),(endpointC h 8 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 7 1 (by decide)),(endpointC h 8 1 11 1 (by decide))⟩,⟨(endpointC h 8 1 21 1 (by decide)),⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 8 1 26 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3842195) (leaf 3940499)) (.fork (leaf 4071571) (leaf 19932577816))) (.fork (.fork (leaf 25301286936) (leaf 26911899672)) (.fork (leaf 30133125144) (.fork (leaf 2433059) (leaf 2433187))))) (.fork (.fork (.fork (leaf 2531363) (leaf 2695331)) (.fork (leaf 3088419) (leaf 3285027))) (.fork (.fork (leaf 3285155) (leaf 3350691)) (.fork (leaf 3514531) (.fork (leaf 3580067) (leaf 3596451)))))) :=
  ⟨⟨⟨⟨(endpointC h 8 1 41 1 (by decide)),(endpointC h 8 1 47 1 (by decide))⟩,⟨(endpointC h 8 1 55 1 (by decide)),(endpointC h 11 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 11 0 59 0 (by decide)),(endpointC h 11 0 7 1 (by decide))⟩,⟨(endpointC h 11 0 31 1 (by decide)),⟨(endpointC h 16 0 19 0 (by decide)),(endpointC h 16 1 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 25 0 (by decide)),(endpointC h 16 1 35 0 (by decide))⟩,⟨(endpointC h 16 0 59 0 (by decide)),(endpointC h 16 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 7 1 (by decide)),(endpointC h 16 1 11 1 (by decide))⟩,⟨(endpointC h 16 1 21 1 (by decide)),⟨(endpointC h 16 1 25 1 (by decide)),(endpointC h 16 1 26 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3678371) (leaf 3743907)) (.fork (leaf 3776675) (leaf 3940515))) (.fork (.fork (leaf 4071587) (leaf 4137123)) (.fork (leaf 25301418024) (.fork (leaf 25569853480) (leaf 25704071208))))) (.fork (.fork (.fork (leaf 26912030760) (leaf 30133256232)) (.fork (leaf 32280739880) (.fork (leaf 33354481704) (leaf 34159788072)))) (.fork (.fork (leaf 19932758062) (leaf 25301467182)) (.fork (leaf 30133305390) (.fork (leaf 32280789038) (leaf 33354530862)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 31 1 (by decide)),(endpointC h 16 1 35 1 (by decide))⟩,⟨(endpointC h 16 1 37 1 (by decide)),(endpointC h 16 1 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 55 1 (by decide)),(endpointC h 16 1 59 1 (by decide))⟩,⟨(endpointC h 19 0 59 0 (by decide)),⟨(endpointC h 19 0 61 0 (by decide)),(endpointC h 19 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 19 0 7 1 (by decide)),(endpointC h 19 0 31 1 (by decide))⟩,⟨(endpointC h 19 0 47 1 (by decide)),⟨(endpointC h 19 0 55 1 (by decide)),(endpointC h 19 0 61 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 19 0 (by decide)),(endpointC h 22 0 59 0 (by decide))⟩,⟨(endpointC h 22 0 31 1 (by decide)),⟨(endpointC h 22 0 47 1 (by decide)),(endpointC h 22 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 19932807220) (leaf 25301516340)) (.fork (leaf 26912129076) (leaf 30133354548))) (.fork (.fork (leaf 30938660916) (leaf 33354580020)) (.fork (leaf 19932823606) (.fork (leaf 22080307254) (leaf 25301532726))))) (.fork (.fork (.fork (leaf 26912145462) (leaf 27449016374)) (.fork (leaf 30938677302) (leaf 32280854582))) (.fork (.fork (leaf 33354596406) (leaf 2302019)) (.fork (leaf 2433091) (.fork (leaf 2433219) (leaf 2695235)))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 19 0 (by decide)),(endpointC h 25 0 59 0 (by decide))⟩,⟨(endpointC h 25 0 7 1 (by decide)),(endpointC h 25 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 37 1 (by decide)),(endpointC h 25 0 55 1 (by decide))⟩,⟨(endpointC h 26 0 19 0 (by decide)),⟨(endpointC h 26 0 35 0 (by decide)),(endpointC h 26 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 26 0 7 1 (by decide)),(endpointC h 26 0 11 1 (by decide))⟩,⟨(endpointC h 26 0 37 1 (by decide)),(endpointC h 26 0 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 55 1 (by decide)),(endpointC h 32 0 11 0 (by decide))⟩,⟨(endpointC h 32 0 19 0 (by decide)),⟨(endpointC h 32 1 19 0 (by decide)),(endpointC h 32 0 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2744387) (leaf 3088451)) (.fork (leaf 3137603) (leaf 3285059))) (.fork (.fork (leaf 3285187) (leaf 3350595)) (.fork (leaf 3350723) (.fork (leaf 3514563) (leaf 3530819))))) (.fork (.fork (.fork (leaf 3580099) (leaf 3596483)) (.fork (leaf 3678275) (.fork (leaf 3678403) (leaf 3743939)))) (.fork (.fork (leaf 3776707) (leaf 3940419)) (.fork (leaf 3940547) (.fork (leaf 4071491) (leaf 4071619)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 38 0 (by decide)),(endpointC h 32 0 59 0 (by decide))⟩,⟨(endpointC h 32 0 62 0 (by decide)),(endpointC h 32 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 7 1 (by decide)),(endpointC h 32 0 11 1 (by decide))⟩,⟨(endpointC h 32 1 11 1 (by decide)),⟨(endpointC h 32 1 21 1 (by decide)),(endpointC h 32 0 22 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 25 1 (by decide)),(endpointC h 32 1 26 1 (by decide))⟩,⟨(endpointC h 32 0 31 1 (by decide)),⟨(endpointC h 32 1 31 1 (by decide)),(endpointC h 32 1 35 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 37 1 (by decide)),(endpointC h 32 0 47 1 (by decide))⟩,⟨(endpointC h 32 1 47 1 (by decide)),⟨(endpointC h 32 0 55 1 (by decide)),(endpointC h 32 1 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4137027) (leaf 4137155)) (.fork (leaf 4186179) (leaf 19932971080))) (.fork (.fork (leaf 21543583816) (leaf 25301680200)) (.fork (leaf 25704333384) (.fork (leaf 26912292936) (leaf 28925558856))))) (.fork (.fork (.fork (leaf 29462429768) (leaf 30133518408)) (.fork (leaf 32281002056) (leaf 33354743880))) (.fork (.fork (leaf 33891614792) (leaf 34294267976)) (.fork (leaf 19933020238) (.fork (leaf 26912342094) (leaf 27449213006)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 59 1 (by decide)),(endpointC h 32 1 59 1 (by decide))⟩,⟨(endpointC h 32 0 62 1 (by decide)),(endpointC h 35 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 31 0 (by decide)),(endpointC h 35 0 59 0 (by decide))⟩,⟨(endpointC h 35 0 62 0 (by decide)),⟨(endpointC h 35 0 7 1 (by decide)),(endpointC h 35 0 22 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 35 0 26 1 (by decide)),(endpointC h 35 0 31 1 (by decide))⟩,⟨(endpointC h 35 0 47 1 (by decide)),(endpointC h 35 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 59 1 (by decide)),(endpointC h 35 0 62 1 (by decide))⟩,⟨(endpointC h 38 0 19 0 (by decide)),⟨(endpointC h 38 0 7 1 (by decide)),(endpointC h 38 0 11 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 32281051214) (leaf 19933069396)) (.fork (leaf 20335722580) (leaf 20738375764))) (.fork (.fork (leaf 22080553044) (leaf 25301778516)) (.fork (leaf 26912391252) (.fork (leaf 27449262164) (leaf 28791439444))))) (.fork (.fork (.fork (leaf 29462528084) (leaf 30133616724)) (.fork (leaf 30938923092) (.fork (leaf 32281100372) (leaf 33354842196)))) (.fork (.fork (leaf 19933085782) (leaf 26912407638)) (.fork (leaf 30133633110) (.fork (leaf 18859425888) (leaf 19933167712)))))) :=
  ⟨⟨⟨⟨(endpointC h 38 0 47 1 (by decide)),(endpointC h 41 0 19 0 (by decide))⟩,⟨(endpointC h 41 0 22 0 (by decide)),(endpointC h 41 0 25 0 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 35 0 (by decide)),(endpointC h 41 0 59 0 (by decide))⟩,⟨(endpointC h 41 0 7 1 (by decide)),⟨(endpointC h 41 0 11 1 (by decide)),(endpointC h 41 0 21 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 26 1 (by decide)),(endpointC h 41 0 31 1 (by decide))⟩,⟨(endpointC h 41 0 37 1 (by decide)),⟨(endpointC h 41 0 47 1 (by decide)),(endpointC h 41 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 19 0 (by decide)),(endpointC h 42 0 7 1 (by decide))⟩,⟨(endpointC h 42 0 31 1 (by decide)),⟨(endpointC h 47 0 11 0 (by decide)),(endpointC h 47 0 19 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 20738474080) (leaf 25301876832)) (.fork (leaf 25704530016) (leaf 26912489568))) (.fork (.fork (leaf 27449360480) (leaf 28523102304)) (.fork (leaf 28791537760) (.fork (leaf 29328408672) (leaf 29462626400))))) (.fork (.fork (.fork (leaf 30133715040) (leaf 30670585952)) (.fork (leaf 30939021408) (.fork (leaf 31475892320) (leaf 31610110048)))) (.fork (.fork (leaf 33354940512) (leaf 33891811424)) (.fork (leaf 34160246880) (.fork (leaf 34294464608) (leaf 19933364344)))))) :=
  ⟨⟨⟨⟨(endpointC h 47 0 25 0 (by decide)),(endpointC h 47 0 59 0 (by decide))⟩,⟨(endpointC h 47 0 62 0 (by decide)),(endpointC h 47 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 47 0 11 1 (by decide)),(endpointC h 47 0 19 1 (by decide))⟩,⟨(endpointC h 47 0 21 1 (by decide)),⟨(endpointC h 47 0 25 1 (by decide)),(endpointC h 47 0 26 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 47 0 31 1 (by decide)),(endpointC h 47 0 35 1 (by decide))⟩,⟨(endpointC h 47 0 37 1 (by decide)),⟨(endpointC h 47 0 41 1 (by decide)),(endpointC h 47 0 42 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 47 0 55 1 (by decide)),(endpointC h 47 0 59 1 (by decide))⟩,⟨(endpointC h 47 0 61 1 (by decide)),⟨(endpointC h 47 0 62 1 (by decide)),(endpointC h 59 0 19 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26912686200) (leaf 30939218040)) (.fork (leaf 32281395320) (leaf 33355137144))) (.fork (.fork (leaf 19933397116) (leaf 26912718972)) (.fork (leaf 27449589884) (.fork (leaf 19933413502) (leaf 20738719870))))) (.fork (.fork (.fork (leaf 25302122622) (leaf 26912735358)) (.fork (leaf 27449606270) (.fork (leaf 28523348094) (leaf 29328654462)))) (.fork (.fork (leaf 29462872190) (leaf 30133960830)) (.fork (leaf 32281444478) (.fork (leaf 33355186302) (leaf 34160492670)))))) :=
  ⟨⟨⟨⟨(endpointC h 59 0 7 1 (by decide)),(endpointC h 59 0 37 1 (by decide))⟩,⟨(endpointC h 59 0 47 1 (by decide)),(endpointC h 59 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 19 0 (by decide)),(endpointC h 61 0 7 1 (by decide))⟩,⟨(endpointC h 61 0 11 1 (by decide)),⟨(endpointC h 62 0 19 0 (by decide)),(endpointC h 62 0 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 62 0 59 0 (by decide)),(endpointC h 62 0 7 1 (by decide))⟩,⟨(endpointC h 62 0 11 1 (by decide)),⟨(endpointC h 62 0 19 1 (by decide)),(endpointC h 62 0 25 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 62 0 26 1 (by decide)),(endpointC h 62 0 31 1 (by decide))⟩,⟨(endpointC h 62 0 47 1 (by decide)),⟨(endpointC h 62 0 55 1 (by decide)),(endpointC h 62 0 61 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72020360486915) (leaf 72022507970563)) (.fork (leaf 638797008801739530532833755139) (leaf 4210947))) (.fork (.fork (leaf 4243715) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095))))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (leaf 20342374440963))) (.fork (.fork (leaf 37935634227203) (leaf 22541666164743)) (.fork (leaf 40133852209159) (.fork (leaf 22541666164741) (leaf 40133852209157)))))) (.fork (.fork (.fork (.fork (leaf 40134926082057) (leaf 48933166587913)) (.fork (leaf 57729259741193) (leaf 14844413698051))) (.fork (.fork (leaf 43433863536647) (leaf 668530539777937239348428750854)) (.fork (leaf 4292879) (.fork (leaf 14844950634499) (leaf 28039358603267))))) (.fork (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 29138736029701) (.fork (leaf 47830836387863) (leaf 47830433718279)))) (.fork (.fork (leaf 688339999733990172990103502854) (leaf 48934106112023)) (.fork (leaf 4210967) (.fork (leaf 4276503) (leaf 48929945329673))))))) (.fork (.fork (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568)) (.fork (leaf 693292363247137775041065943048) (leaf 4342041))) (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4210971)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 35736342749209))))) (.fork (.fork (.fork (leaf 35736342732825) (leaf 54428308889603)) (.fork (leaf 54428443107331) (leaf 54429248413699))) (.fork (.fork (leaf 29140078370853) (leaf 29139809902597)) (.fork (leaf 55528894308389) (.fork (leaf 25841275035655) (leaf 56628003282983)))))) (.fork (.fork (.fork (.fork (leaf 56627600613383) (leaf 92915779313701)) (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256))) (.fork (.fork (leaf 732911281978543928618877485064) (leaf 732911281978543932467369525284)) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521))))) (.fork (.fork (.fork (leaf 4309289) (leaf 4358441)) (.fork (leaf 4374825) (.fork (leaf 95110776053797) (leaf 747768376060085868192602570766)))) (.fork (.fork (leaf 747768376060085868192602603534) (leaf 4210991)) (.fork (leaf 35737416622121) (.fork (leaf 35737416605737) (leaf 757673105447744466510940487698)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243763) (leaf 4325683)) (.fork (leaf 4358451) (leaf 64324987297813))) (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591779518863261716)) (.fork (leaf 762625470141591779518863261732) (.fork (leaf 4243765) (leaf 35737953542185))))) (.fork (.fork (.fork (leaf 35737953542169) (leaf 66524816023605)) (.fork (leaf 35737953443865) (leaf 66524816023593))) (.fork (.fork (leaf 66524816023577) (leaf 67623924949019)) (.fork (leaf 68723839311931) (.fork (leaf 68723839311925) (leaf 68723839311901)))))) (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 106107234672701) (leaf 106107234672697))) (.fork (.fork (leaf 106107234672689) (leaf 106107234672673)) (.fork (leaf 106111529656383) (.fork (leaf 106107234623521) (leaf 106111529656377))))) (.fork (.fork (.fork (leaf 106107234557985) (leaf 106111529656369)) (.fork (leaf 106111529656353) (.fork (leaf 792320313167227029817276104736) (leaf 4292929)))) (.fork (.fork (leaf 4399639) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 802244386511814693860875452420))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243781) (leaf 4391237)) (.fork (leaf 47834058006599) (leaf 43435608825863))) (.fork (.fork (leaf 47833655336967) (leaf 47834057990151)) (.fork (leaf 56630151012359) (.fork (leaf 807196750615330164414538596358) (leaf 44535523123271))))) (.fork (.fork (.fork (leaf 4211015) (leaf 812149115899509319876720754696)) (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888))) (.fork (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208)) (.fork (leaf 812149115899509319876720771140) (.fork (leaf 66527500640329) (leaf 4309321)))))) (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 827006209981051255051862458382)) (.fork (leaf 827006209981051255601953849414) (leaf 846815668756404478836625424406))) (.fork (.fork (leaf 66528440164439) (leaf 4342103)) (.fork (leaf 66526426882121) (.fork (leaf 48934106505241) (leaf 66526426882073))))) (.fork (.fork (.fork (leaf 66526426767385) (leaf 69825364451407)) (.fork (leaf 69825364418639) (.fork (leaf 69825364353055) (leaf 4366867)))) (.fork (.fork (leaf 124801751228515) (leaf 124802288148579)) (.fork (leaf 124801751212067) (.fork (leaf 876496006111077417330701516834) (leaf 4211043))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243811) (leaf 4309347)) (.fork (leaf 4358499) (leaf 4391267))) (.fork (.fork (leaf 64328209031237) (leaf 55531981545509)) (.fork (leaf 886434585716887172541300916262) (.fork (leaf 4211047) (leaf 4391271))))) (.fork (.fork (.fork (leaf 66527500755017) (leaf 66527500754985)) (.fork (leaf 57731273269289) (leaf 66527500738633))) (.fork (.fork (leaf 57731139051561) (leaf 66527500509225)) (.fork (leaf 69826438291535) (.fork (leaf 69826438094895) (leaf 4334095)))))) (.fork (.fork (.fork (.fork (leaf 67627683438643) (leaf 66528440393843)) (.fork (leaf 68727597867123) (leaf 66528306159669))) (.fork (.fork (leaf 68727597867109) (leaf 68727597867061)) (.fork (leaf 66528306044981) (.fork (leaf 69827109511283) (leaf 66528440377431))))) (.fork (.fork (.fork (leaf 69827109511271) (leaf 69827109511255)) (.fork (leaf 66528440279127) (.fork (leaf 66528440295513) (leaf 931005867666333555936184696888)))) (.fork (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776)) (.fork (leaf 931005867666333557036501631032) (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4301323) (leaf 4325753))) (.fork (.fork (leaf 4358521) (leaf 69827377979507)) (.fork (leaf 69827377979499) (.fork (leaf 69827377979483) (leaf 69827377979451))))) (.fork (.fork (.fork (leaf 137997233135739) (leaf 68727732068443)) (.fork (leaf 68727732068411) (leaf 68727732002907))) (.fork (.fork (leaf 68727732002875) (leaf 137997098901611)) (.fork (leaf 137997233119347) (.fork (leaf 137997233119339) (leaf 940910596906454227163330347068)))))) (.fork (.fork (.fork (.fork (leaf 4243837) (leaf 4268551)) (.fork (leaf 69826975227967) (leaf 69826975096895))) (.fork (.fork (leaf 945862961526514563876414799934) (leaf 4211071)) (.fork (leaf 4235779) (.fork (leaf 70927023841345) (leaf 70927023808577))))) (.fork (.fork (.fork (leaf 70926889590849) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (.fork (leaf 4538755) (leaf 4563499)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4571523) (leaf 77524764762243)) (.fork (leaf 81922811273347) (leaf 90718904295555))) (.fork (.fork (leaf 108311090339971) (leaf 81923079708803)) (.fork (leaf 90719172731011) (.fork (leaf 960700713901814876047806603268) (leaf 4538757))))) (.fork (.fork (.fork (leaf 78624276406403) (leaf 83022322917507)) (.fork (leaf 91818415939715) (leaf 83022725570691))) (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051)))))) (.fork (.fork (.fork (.fork (leaf 84122371432583) (leaf 92918464454791)) (.fork (leaf 110510650499207) (leaf 110511187370119))) (.fork (.fork (leaf 84122371432581) (leaf 92918464454789)) (.fork (leaf 110510650499205) (.fork (leaf 92919001325701) (leaf 110511187370117))))) (.fork (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261177481) (.fork (leaf 970605443289509498214958530568) (leaf 970595771292620742025836265480)))) (.fork (.fork (leaf 4424073) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003))))))) (.fork (.fork (.fork (.fork (.fork (leaf 95117487743109) (leaf 112709673787525)) (.fork (leaf 112710479126669) (leaf 112711552868493))) (.fork (.fork (leaf 112711552835717) (leaf 130305886625933)) (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 113809185431687))))) (.fork (.fork (.fork (leaf 96217938927759) (leaf 113810124972175)) (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062))) (.fork (.fork (leaf 4407695) (leaf 4456847)) (.fork (leaf 4489615) (.fork (leaf 4505999) (leaf 4538767)))))) (.fork (.fork (.fork (.fork (leaf 4571535) (leaf 79724190736521)) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120))) (.fork (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)) (.fork (leaf 990414901474535384244131266576) (.fork (leaf 990414902064898750246649168008) (leaf 4424081))))) (.fork (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 85222151577731)))) (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 117108525703317) (leaf 117108257235077)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117110136316053) (leaf 117110136283269)) (.fork (leaf 1000319631452557347465475424276) (leaf 1000319630567095617528907464724))) (.fork (.fork (leaf 1000309959160538700495509815316) (leaf 134704470073493)) (.fork (leaf 4424085) (.fork (leaf 4473237) (leaf 4522389))))) (.fork (.fork (.fork (leaf 4571541) (leaf 100615985504407)) (.fork (leaf 118208171548823) (leaf 100615582834823))) (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 118209782145159) (.fork (leaf 1005271995260933923337441165334) (leaf 119311441272983)))))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 4407703)) (.fork (leaf 4456855) (leaf 4473239))) (.fork (.fork (leaf 4522391) (leaf 1010224360840251973481186525208)) (.fork (leaf 1010224360840251973481320742936) (.fork (leaf 1010224360840251973481320841240) (leaf 1010214688548219814063071363096))))) (.fork (.fork (.fork (leaf 4424089) (leaf 4456857)) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777)))) (.fork (.fork (leaf 4571545) (leaf 102815008776219)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 4407707) (leaf 4440475))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (leaf 4571547))) (.fork (.fork (leaf 86322065875085) (leaf 121506572230797)) (.fork (leaf 1020129090227928585098253926428) (.fork (leaf 4440477) (leaf 4522397))))) (.fork (.fork (.fork (leaf 87421577519247) (leaf 122606218076311)) (.fork (leaf 105014032031887) (leaf 122606218076303))) (.fork (.fork (leaf 106113677910169) (leaf 106113677910161)) (.fork (leaf 123708011454623) (.fork (leaf 106113677893785) (leaf 106113677893777)))))) (.fork (.fork (.fork (.fork (leaf 123708011454621) (leaf 106113677861009)) (.fork (leaf 123708011454617) (leaf 123708011454609))) (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 99517413531813))))) (.fork (.fork (.fork (leaf 95119098552453) (leaf 99517145063557)) (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 125905692565637)))) (.fork (.fork (leaf 1039938548413022026771641434148) (leaf 4555173)) (.fork (leaf 100617059377319) (.fork (leaf 100616656707719) (leaf 100617059360903)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127005875364007) (leaf 1044890912811712427400822308902)) (.fork (leaf 4407719) (leaf 4555175))) (.fork (.fork (leaf 128104447402121) (leaf 128104447402025)) (.fork (leaf 92919806631977) (.fork (leaf 128104447385641) (leaf 128105521160329))))) (.fork (.fork (.fork (leaf 128104447156265) (leaf 1049843277800734667185862017064)) (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800734667185996464168))) (.fork (.fork (leaf 1049828770395719859609753681960) (leaf 4473257)) (.fork (leaf 102816082665643) (.fork (leaf 1054795642494563965795006758954) (leaf 4407723)))))) (.fork (.fork (.fork (.fork (leaf 4489643) (leaf 1059748007188411278802929418284)) (.fork (leaf 1059748007188411278803332071468) (leaf 1059748006745675908585750626348))) (.fork (.fork (leaf 1059748007188411278803332268076) (leaf 1059733499635840533035654152236)) (.fork (leaf 1059748007188411278803332268172) (.fork (leaf 4424109) (leaf 4440493))))) (.fork (.fork (.fork (leaf 4506029) (leaf 4555181)) (.fork (leaf 4571565) (.fork (leaf 96218744414351) (leaf 105015105904783)))) (.fork (.fork (leaf 131404458746027) (leaf 131403384971407)) (.fork (leaf 131403384938639) (.fork (leaf 131404458745999) (leaf 1064700371882249584611597336622))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106114751783081) (leaf 106114751783057)) (.fork (leaf 132504104607919) (leaf 106114751766697))) (.fork (.fork (leaf 106114751766673) (leaf 132504104607917)) (.fork (leaf 106114751733905) (.fork (leaf 132504104607913) (leaf 132504104607889))))) (.fork (.fork (.fork (leaf 102816619602099) (leaf 133602945179827)) (.fork (leaf 133603213631667) (leaf 1074605100974805312646807699506))) (.fork (.fork (leaf 1074605100974796305447552958514) (leaf 4407731)) (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4571571)))))) (.fork (.fork (.fork (.fork (leaf 134702859460787) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004))) (.fork (.fork (leaf 1079540540559590555808458506292) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4555189) (leaf 100617327796375))))) (.fork (.fork (.fork (leaf 135801968418983) (leaf 1084509830362486425114991837238)) (.fork (leaf 1084509830362490931463398277174) (.fork (leaf 1084509830362490931464203583542) (leaf 1084509830362490931464203714614)))) (.fork (.fork (leaf 1084492905179650891422031331382) (leaf 4407735)) (.fork (leaf 4456887) (.fork (leaf 106115288719541) (leaf 106115288719529))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115288719513) (leaf 136902151184567)) (.fork (leaf 106115288703145) (leaf 106115288703129))) (.fork (.fork (leaf 136902151184565) (leaf 106115288604825)) (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 103916399648923))))) (.fork (.fork (.fork (leaf 138001394393243) (leaf 105015911211163)) (.fork (leaf 102816351084699) (leaf 138001260109979))) (.fork (.fork (leaf 138001260044443) (leaf 106115557187765)) (.fork (leaf 106115557187757) (.fork (leaf 106115557138605) (leaf 106115557138589)))))) (.fork (.fork (.fork (.fork (leaf 139101174472885) (leaf 106115557073053)) (.fork (leaf 139101174472877) (leaf 139101174472861))) (.fork (.fork (leaf 106115691405495) (leaf 140200686117051)) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047))))) (.fork (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 106115691421761) (.fork (leaf 106115691388993) (leaf 106115691323457)))) (.fork (.fork (leaf 106115691192385) (leaf 106115557171265)) (.fork (leaf 106115556974657) (.fork (leaf 106115288670273) (leaf 106115288539201))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106114751668289) (leaf 1109271653573455062324326301856)) (.fork (leaf 4424129) (leaf 4456897))) (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4571585) (.fork (leaf 4596271) (leaf 124807791796355))))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 124808731320451) (leaf 117111747322053))) (.fork (.fork (leaf 112713432342661) (leaf 117111478853765)) (.fork (leaf 125908377247941) (.fork (leaf 117111747289221) (leaf 1119166712108022117865006071876)))))) (.fork (.fork (.fork (.fork (leaf 119311307448517) (leaf 121510330736837)) (.fork (leaf 4587973) (leaf 118211393167559))) (.fork (.fork (leaf 113812943986823) (leaf 118210990497927)) (.fork (leaf 118211393151111) (.fork (leaf 1124119076801887445271303995462) (leaf 1124119076506712518494186946630))))) (.fork (.fork (.fork (leaf 1124114240803434059977488121926) (leaf 119311441666247)) (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4587975)))) (.fork (.fork (leaf 128106595147913) (leaf 128106595147849)) (.fork (leaf 128107668906121) (.fork (leaf 128107668906057) (leaf 128106594639945)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)) (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096))) (.fork (.fork (leaf 4424137) (leaf 4473289)) (.fork (leaf 4506057) (.fork (leaf 4587977) (leaf 1134023806189564056888371396682))))) (.fork (.fork (.fork (leaf 114912858317003) (leaf 4407755)) (.fork (leaf 4440523) (leaf 4506059))) (.fork (.fork (leaf 121509793800333) (leaf 130305886822541)) (.fork (leaf 130306960629901) (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860)))))) (.fork (.fork (.fork (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076)) (.fork (leaf 1138976170883411369896697167948) (leaf 132507057660109))) (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4506061) (.fork (leaf 4538829) (leaf 4587981))))) (.fork (.fork (.fork (leaf 131405666967695) (leaf 131405532717199)) (.fork (leaf 131406606491847) (.fork (leaf 131405532684431) (leaf 131406606491791)))) (.fork (.fork (leaf 1143928535577249675704961974350) (leaf 132507191877839)) (.fork (leaf 4407759) (.fork (leaf 123709085573325) (leaf 132505178595533))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 114912858284177)) (.fork (leaf 132506252353743) (leaf 123709085573265))) (.fork (.fork (leaf 132505178595473) (leaf 123709085556937)) (.fork (leaf 132505178579145) (.fork (leaf 114912724066449) (leaf 132506252353741))))) (.fork (.fork (.fork (leaf 123709085556881) (leaf 132505178579089)) (.fork (leaf 132506252353737) (.fork (leaf 123709085524113) (leaf 132505178546321)))) (.fork (.fork (leaf 132506252353681) (leaf 120410953392339)) (.fork (leaf 133605092925651) (.fork (leaf 1153833264669805403740172337234) (leaf 1153833264669796396540917596242)))))) (.fork (.fork (.fork (.fork (leaf 119311441764563) (leaf 4407763)) (.fork (leaf 121510330785989) (leaf 117112149942421))) (.fork (.fork (leaf 134704738771141) (leaf 121510330671253)) (.fork (leaf 134705007206549) (.fork (leaf 134704470204565) (leaf 1158785629363652716748094996564))))) (.fork (.fork (.fork (leaf 1158785629363639204299945443412) (leaf 1158785629363652716749034520660)) (.fork (leaf 1158778375661147563935220793428) (.fork (leaf 1158785629363652716749034913876) (leaf 123709890961621)))) (.fork (.fork (leaf 136905641107669) (leaf 4440533)) (.fork (leaf 135804250415303) (.fork (leaf 122609976631495) (leaf 135804653068499))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122609976631447) (leaf 135804116164807)) (.fork (leaf 122609976533143) (leaf 1163737994057486516208356474966))) (.fork (.fork (leaf 1163737994057491022556762914902) (leaf 1163737993836125587323841855574)) (.fork (leaf 1163737994057491022557568221270) (.fork (leaf 1163730740281207899548793618518) (leaf 1163737994057491022557568614486))))) (.fork (.fork (.fork (leaf 123710025179351) (leaf 4407767)) (.fork (leaf 123709622509781) (leaf 119311441764553))) (.fork (.fork (leaf 136903762043093) (leaf 119311441764505)) (.fork (leaf 123709622509769) (.fork (leaf 136904298930391) (leaf 123709622509721)))))) (.fork (.fork (.fork (.fork (leaf 119311441666201) (leaf 136903762043033)) (.fork (leaf 123709622493385) (leaf 136904298930389))) (.fork (.fork (leaf 123709622493337) (leaf 136903762026697)) (.fork (leaf 136903762026649) (.fork (leaf 136904298930377) (leaf 123709622395033))))) (.fork (.fork (.fork (leaf 136904298930329) (leaf 1168690358493065901385463300184)) (.fork (leaf 4424153) (.fork (leaf 4587993) (leaf 122610379350171)))) (.fork (.fork (leaf 138003542139035) (leaf 122610245001371)) (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 123709890978005))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709890977997) (leaf 139103322218715)) (.fork (leaf 139103053766869) (leaf 139103053766861))) (.fork (.fork (leaf 123709890928845) (leaf 139103322218709)) (.fork (leaf 123709890928797) (.fork (leaf 139103322218701) (leaf 123709890863261))))) (.fork (.fork (.fork (leaf 139103322218653) (leaf 139103053717709)) (.fork (leaf 139103053652125) (leaf 123710025195735))) (.fork (.fork (leaf 123710025195727) (leaf 140202833862875)) (.fork (leaf 123710025162959) (.fork (leaf 140202833862871) (leaf 123710025162911)))))) (.fork (.fork (.fork (.fork (leaf 140202833862863) (leaf 123710025097375)) (.fork (leaf 140202833862815) (leaf 140202699612375))) (.fork (.fork (leaf 140202699579551) (leaf 1183547452574598831010953281630)) (.fork (leaf 4456927) (.fork (leaf 4587999) (leaf 123710025212113))))) (.fork (.fork (.fork (leaf 123710025212065) (leaf 123709890961617)) (.fork (leaf 1188499817268446144018875940960) (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504)))) (.fork (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632)) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4563499) (leaf 4588001))) (.fork (.fork (leaf 129207986053219) (leaf 125909316427875)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4407779) (leaf 4440547))))) (.fork (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (leaf 4588003))) (.fork (.fork (leaf 130307766132963) (leaf 134705812644067)) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 130307497681093)))))) (.fork (.fork (.fork (.fork (leaf 131407277777123) (leaf 135805324288227)) (.fork (leaf 128108608643239) (leaf 135805726941411))) (.fork (.fork (leaf 131407143526599) (leaf 135805190037671)) (.fork (leaf 1203352075904991068102371623014) (.fork (leaf 4456935) (leaf 136905372803303))))) (.fork (.fork (.fork (leaf 132506789404873) (leaf 132506789404841)) (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 132506789388457)))) (.fork (.fork (leaf 136905372803273) (leaf 136905372803241)) (.fork (leaf 132506789159081) (.fork (leaf 1208304440340565946931072008296) (leaf 4456937))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473321) (leaf 4506089)) (.fork (leaf 131407546245347) (leaf 138004616012003))) (.fork (.fork (leaf 138004750229731) (leaf 131407411962059)) (.fork (leaf 131407411962027) (.fork (leaf 138004481728715) (leaf 129207851638955))))) (.fork (.fork (.fork (leaf 139104396091627) (leaf 132507057873101)) (.fork (leaf 132507057873069) (leaf 139104396091621))) (.fork (.fork (leaf 132507057823949) (leaf 139104396091597)) (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 139104127590573)))))) (.fork (.fork (.fork (.fork (leaf 139104127393965) (leaf 140203907735787)) (.fork (leaf 132507192090831) (leaf 132507192090799))) (.fork (.fork (leaf 140203907735783) (leaf 132507192058063)) (.fork (leaf 132507192058031) (.fork (leaf 140203907735759) (leaf 140203907735727))))) (.fork (.fork (.fork (leaf 132507191861423) (leaf 1223161534422098876556561989742)) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4489711)))) (.fork (.fork (leaf 4555247) (leaf 4588015)) (.fork (leaf 132507192107241) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 1228113899115955198964373258352)) (.fork (leaf 1228113899115955198964373520560) (leaf 4424177))) (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (.fork (leaf 4530727) (leaf 4555249))))) (.fork (.fork (.fork (leaf 4588017) (leaf 135806129692899)) (.fork (leaf 138005152948451) (leaf 134706483716275))) (.fork (.fork (leaf 135805995344051) (leaf 138005018599635)) (.fork (leaf 138005018599603) (.fork (leaf 136905641320661) (leaf 139104664576213)))))) (.fork (.fork (.fork (.fork (leaf 134706483601589) (leaf 139104933028053)) (.fork (leaf 136905641205973) (leaf 136905641074869))) (.fork (.fork (leaf 139104664461525) (leaf 139104664330421)) (.fork (leaf 140204444672243) (.fork (leaf 136905775538391) (leaf 136905775538359))))) (.fork (.fork (.fork (leaf 140204444672215) (leaf 140204444672183)) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983)))) (.fork (.fork (leaf 140204310421719) (leaf 140204310421687)) (.fork (leaf 140204310192311) (.fork (leaf 1242968575382764907675556429942) (leaf 4588023))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905775456473) (leaf 136905641238745)) (.fork (leaf 136904835801273) (leaf 1247920940039696207939779362936))) (.fork (.fork (leaf 1247920940039705215139034103928) (leaf 1247920940039705221736103870584)) (.fork (leaf 1247920940039705221737177612408) (.fork (leaf 4424185) (leaf 4473337))))) (.fork (.fork (.fork (leaf 4497955) (leaf 140204713140467)) (.fork (leaf 140204713140459) (leaf 140204713140443))) (.fork (.fork (leaf 140204713140411) (leaf 140204713140347)) (.fork (leaf 139105067229307) (.fork (leaf 139105067163771) (leaf 139105067032699)))))) (.fork (.fork (.fork (.fork (leaf 139105066770555) (leaf 140204578857179)) (.fork (leaf 140204578857147) (leaf 140204578857083))) (.fork (.fork (leaf 140204578791643) (leaf 140204578791611)) (.fork (leaf 140204578791547) (.fork (leaf 140204578660475) (leaf 140204578398331))))) (.fork (.fork (.fork (leaf 1257824460501553204927940493436) (leaf 4440573)) (.fork (leaf 4465183) (.fork (leaf 140204578889951) (leaf 140204578824415)))) (.fork (.fork (leaf 1262776220732490710621275799678) (leaf 4407807)) (.fork (leaf 4432411) (.fork (leaf 1089541) (leaf 1105927)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1122313) (leaf 1171471)) (.fork (leaf 1220629) (leaf 1237015))) (.fork (.fork (leaf 1253401) (leaf 1286173)) (.fork (leaf 1318945) (.fork (leaf 1351717) (leaf 1368103))))) (.fork (.fork (.fork (leaf 1433647) (leaf 1466419)) (.fork (leaf 1482805) (leaf 1515577))) (.fork (.fork (leaf 1564735) (leaf 1597507)) (.fork (leaf 1613893) (.fork (leaf 1630279) (leaf 1695823)))))) (.fork (.fork (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1761367) (leaf 1777753))) (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1892455) (.fork (leaf 1908841) (leaf 1925227))))) (.fork (.fork (.fork (leaf 1941613) (leaf 1957999)) (.fork (leaf 1990771) (.fork (leaf 2007157) (leaf 2023543)))) (.fork (.fork (leaf 2039929) (leaf 2072701)) (.fork (leaf 2089087) (.fork (leaf 95119097569321) (leaf 138000051691561))))))) (.fork (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 111611906449451)) (.fork (leaf 111612040667181) (leaf 138000320127021))) (.fork (.fork (leaf 138002199175241) (leaf 9663807499)) (.fork (leaf 9664815120) (.fork (leaf 12214951990) (leaf 1138755))))) (.fork (.fork (.fork (leaf 13422362635) (leaf 13422911560)) (.fork (leaf 13825564750) (leaf 14227767307))) (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 17046790270) (.fork (leaf 9663832080) (leaf 9866182672)))))) (.fork (.fork (.fork (.fork (leaf 83572547584016) (leaf 9663963152)) (.fork (leaf 10939924496) (leaf 92368640737296))) (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 100065222246416) (.fork (leaf 9664225296) (leaf 13087408144))))) (.fork (.fork (.fork (leaf 109960827043856) (leaf 113259361976336)) (.fork (leaf 116557896908816) (.fork (leaf 117657408552976) (leaf 123154966773776)))) (.fork (.fork (leaf 136349106503696) (leaf 138548129792016)) (.fork (leaf 139647641436176) (.fork (leaf 10201751576) (leaf 11275493416)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11678146606) (leaf 12080799796)) (.fork (leaf 12215017526) (leaf 13422362643))) (.fork (.fork (leaf 13422977096) (leaf 13825630286)) (.fork (leaf 14227767315) (.fork (leaf 14228283476) (leaf 14362501206))))) (.fork (.fork (.fork (leaf 15033171987) (leaf 15033589856)) (.fork (leaf 16644202616) (leaf 16912638076))) (.fork (.fork (leaf 17046855806) (leaf 92369177608216)) (.fork (leaf 100065759117336) (.fork (leaf 10201096216) (leaf 109961363914776)))))) (.fork (.fork (.fork (.fork (leaf 116558433779736) (leaf 123155503644696)) (.fork (leaf 136349643374616) (leaf 138548666662936))) (.fork (.fork (leaf 139648178307096) (leaf 11274616867)) (.fork (leaf 12215148598) (.fork (leaf 1335363) (leaf 13422362659))))) (.fork (.fork (.fork (leaf 13423108168) (leaf 13825761358)) (.fork (leaf 14228414548) (.fork (leaf 15033172003) (leaf 15033720928)))) (.fork (.fork (leaf 16644333688) (leaf 17046986878)) (.fork (leaf 98967321215016) (.fork (leaf 100066832859176) (leaf 11274838056))))))) (.fork (.fork (.fork (.fork (.fork (leaf 109962437656616) (leaf 116559507521576)) (.fork (leaf 117659019165736) (leaf 123156577386536))) (.fork (.fork (leaf 136350717116456) (leaf 138549740404776)) (.fork (leaf 139649252048936) (.fork (leaf 11677491246) (leaf 109962840309806))))) (.fork (.fork (.fork (leaf 116559910174766) (leaf 123156980039726)) (.fork (leaf 139649654702126) (leaf 12080144436))) (.fork (.fork (leaf 109963242962996) (leaf 116560312827956)) (.fork (leaf 123157382692916) (.fork (leaf 139650057355316) (leaf 12214362166)))))) (.fork (.fork (.fork (.fork (leaf 13087719478) (leaf 109963377180726)) (.fork (leaf 113261912113206) (leaf 116560447045686))) (.fork (.fork (leaf 117659958689846) (leaf 123157516910646)) (.fork (leaf 136351656640566) (.fork (leaf 139650191573046) (leaf 13422362691))))) (.fork (.fork (.fork (leaf 13423370312) (leaf 13825065027)) (.fork (leaf 13826023502) (.fork (leaf 14227767363) (leaf 14228676692)))) (.fork (.fork (leaf 14362001475) (leaf 15033172035)) (.fork (leaf 15033983072) (.fork (leaf 16643981379) (leaf 16912449603)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17046683715) (leaf 17047249022)) (.fork (leaf 113263120072776) (leaf 116561655005256))) (.fork (.fork (leaf 117661166649416) (leaf 123158724870216)) (.fork (leaf 136352864600136) (.fork (leaf 138551887888456) (leaf 139651399532616))))) (.fork (.fork (.fork (leaf 116562057658446) (leaf 123159127523406)) (.fork (leaf 117661971955796) (leaf 123159530176596))) (.fork (.fork (leaf 136353669906516) (leaf 138552693194836)) (.fork (leaf 139652204838996) (.fork (leaf 123159664394326) (leaf 139652339056726)))))) (.fork (.fork (.fork (.fork (leaf 136354475212896) (leaf 138553498501216)) (.fork (leaf 139653010145376) (leaf 138555109113976))) (.fork (.fork (leaf 139654620758136) (leaf 139654889193596)) (.fork (leaf 2433035) (.fork (leaf 2433163) (leaf 3088395))))) (.fork (.fork (.fork (leaf 3285003) (leaf 3285131)) (.fork (leaf 3350667) (.fork (leaf 3514507) (leaf 3580043)))) (.fork (.fork (leaf 3596427) (leaf 3678347)) (.fork (leaf 3743883) (.fork (leaf 3776651) (leaf 3940491))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4071563) (leaf 4137099)) (.fork (leaf 18858770448) (leaf 19932512272))) (.fork (.fork (leaf 20737818640) (leaf 22079995920)) (.fork (leaf 25301221392) (.fork (leaf 25703874576) (leaf 26911834128))))) (.fork (.fork (.fork (leaf 27448705040) (leaf 28522446864)) (.fork (leaf 28790882320) (leaf 29327753232))) (.fork (.fork (leaf 29461970960) (leaf 30133059600)) (.fork (leaf 30669930512) (.fork (leaf 30938365968) (leaf 31475236880)))))) (.fork (.fork (.fork (.fork (leaf 31609454608) (leaf 32280543248)) (.fork (leaf 33354285072) (leaf 33891155984))) (.fork (.fork (leaf 34159591440) (leaf 34293809168)) (.fork (leaf 2302099) (.fork (leaf 2433043) (leaf 2433171))))) (.fork (.fork (.fork (leaf 2482323) (leaf 2695315)) (.fork (leaf 3088403) (.fork (leaf 3088531) (leaf 3285011)))) (.fork (.fork (leaf 3285139) (leaf 3350675)) (.fork (leaf 3514515) (.fork (leaf 3580051) (leaf 3596435))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3842195) (leaf 3940499)) (.fork (leaf 4071571) (leaf 19932577816))) (.fork (.fork (leaf 25301286936) (leaf 26911899672)) (.fork (leaf 30133125144) (.fork (leaf 2433059) (leaf 2433187))))) (.fork (.fork (.fork (leaf 2531363) (leaf 2695331)) (.fork (leaf 3088419) (leaf 3285027))) (.fork (.fork (leaf 3285155) (leaf 3350691)) (.fork (leaf 3514531) (.fork (leaf 3580067) (leaf 3596451)))))) (.fork (.fork (.fork (.fork (leaf 3678371) (leaf 3743907)) (.fork (leaf 3776675) (leaf 3940515))) (.fork (.fork (leaf 4071587) (leaf 4137123)) (.fork (leaf 25301418024) (.fork (leaf 25569853480) (leaf 25704071208))))) (.fork (.fork (.fork (leaf 26912030760) (leaf 30133256232)) (.fork (leaf 32280739880) (.fork (leaf 33354481704) (leaf 34159788072)))) (.fork (.fork (leaf 19932758062) (leaf 25301467182)) (.fork (leaf 30133305390) (.fork (leaf 32280789038) (leaf 33354530862))))))) (.fork (.fork (.fork (.fork (.fork (leaf 19932807220) (leaf 25301516340)) (.fork (leaf 26912129076) (leaf 30133354548))) (.fork (.fork (leaf 30938660916) (leaf 33354580020)) (.fork (leaf 19932823606) (.fork (leaf 22080307254) (leaf 25301532726))))) (.fork (.fork (.fork (leaf 26912145462) (leaf 27449016374)) (.fork (leaf 30938677302) (leaf 32280854582))) (.fork (.fork (leaf 33354596406) (leaf 2302019)) (.fork (leaf 2433091) (.fork (leaf 2433219) (leaf 2695235)))))) (.fork (.fork (.fork (.fork (leaf 2744387) (leaf 3088451)) (.fork (leaf 3137603) (leaf 3285059))) (.fork (.fork (leaf 3285187) (leaf 3350595)) (.fork (leaf 3350723) (.fork (leaf 3514563) (leaf 3530819))))) (.fork (.fork (.fork (leaf 3580099) (leaf 3596483)) (.fork (leaf 3678275) (.fork (leaf 3678403) (leaf 3743939)))) (.fork (.fork (leaf 3776707) (leaf 3940419)) (.fork (leaf 3940547) (.fork (leaf 4071491) (leaf 4071619)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4137027) (leaf 4137155)) (.fork (leaf 4186179) (leaf 19932971080))) (.fork (.fork (leaf 21543583816) (leaf 25301680200)) (.fork (leaf 25704333384) (.fork (leaf 26912292936) (leaf 28925558856))))) (.fork (.fork (.fork (leaf 29462429768) (leaf 30133518408)) (.fork (leaf 32281002056) (leaf 33354743880))) (.fork (.fork (leaf 33891614792) (leaf 34294267976)) (.fork (leaf 19933020238) (.fork (leaf 26912342094) (leaf 27449213006)))))) (.fork (.fork (.fork (.fork (leaf 32281051214) (leaf 19933069396)) (.fork (leaf 20335722580) (leaf 20738375764))) (.fork (.fork (leaf 22080553044) (leaf 25301778516)) (.fork (leaf 26912391252) (.fork (leaf 27449262164) (leaf 28791439444))))) (.fork (.fork (.fork (leaf 29462528084) (leaf 30133616724)) (.fork (leaf 30938923092) (.fork (leaf 32281100372) (leaf 33354842196)))) (.fork (.fork (leaf 19933085782) (leaf 26912407638)) (.fork (leaf 30133633110) (.fork (leaf 18859425888) (leaf 19933167712))))))) (.fork (.fork (.fork (.fork (.fork (leaf 20738474080) (leaf 25301876832)) (.fork (leaf 25704530016) (leaf 26912489568))) (.fork (.fork (leaf 27449360480) (leaf 28523102304)) (.fork (leaf 28791537760) (.fork (leaf 29328408672) (leaf 29462626400))))) (.fork (.fork (.fork (leaf 30133715040) (leaf 30670585952)) (.fork (leaf 30939021408) (.fork (leaf 31475892320) (leaf 31610110048)))) (.fork (.fork (leaf 33354940512) (leaf 33891811424)) (.fork (leaf 34160246880) (.fork (leaf 34294464608) (leaf 19933364344)))))) (.fork (.fork (.fork (.fork (leaf 26912686200) (leaf 30939218040)) (.fork (leaf 32281395320) (leaf 33355137144))) (.fork (.fork (leaf 19933397116) (leaf 26912718972)) (.fork (leaf 27449589884) (.fork (leaf 19933413502) (leaf 20738719870))))) (.fork (.fork (.fork (leaf 25302122622) (leaf 26912735358)) (.fork (leaf 27449606270) (.fork (leaf 28523348094) (leaf 29328654462)))) (.fork (.fork (leaf 29462872190) (leaf 30133960830)) (.fork (leaf 32281444478) (.fork (leaf 33355186302) (leaf 34160492670))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [4040896236944540014442923462661,285803329859308732636102202275495612424,33103031866896808222679354279858215,42512821916204311943080085215842366,319035490701483669138864181300555681862,329669314647975301553575518833496035399,24016036961624486269438030772441297,186104251976621770942652866670885540176,32886730854116157514563312765433374896712696566108,41657524977320113908159717963498964063937754141024,265862476172014914599720371986606068065,265862476033365626952860601650311074146,145238757733,329669314667782341296265542130132848998,303082807254490927556011996220332708199,36997412993723310739679069849522537,35569520371000612753771,334986226591506927531424742891830645102,139865002351,281815159094115033863545688605492253041,265863855316467392913848121517423464823,1311150395616590034313596228146028124996498239490036090,301753417009324239270164767464520618363,18824324462786328761422470980047234,265862475864980392987137256747411444100,79660492936459243168279190776369438369388167270792,45110475893359959425771834543509897,484807885930895959371387274,139867361677,265862476152207873676006382408867254670,43650142401897039155247632450916755,146314006932,43812540278438790198256112732475797,303082807254481255116275158327312519574,303082807244587406798934915512770236824,319035490681676628067450122950411293082,143087341979,143085310364,303082807254490927555939795688977863071,265862476152228425857607645678338052513,763347066254478399935320489579232241472735602020782498,145240330659,33022159769583563853099272777044390,147384406439,4318229862674610502618921439656,303081428020921273522829946884962128298,36997412991305459100454209546621356,265862476172035466486209758873743004078,35212749148124799782704444284146098,763346334567017546442542152883858875442943944816431541,320364475268745306334792378415365067191,51227305351356479409826245152150093067293464952333329739387325,319035490404370804974719485047160705472,265862476152228425414939831104837259717,196739374353835422318540011134037266887,337644682622688420911639707092166513097,329669314529129430709121967186045833674,42918232394773811676058716882440652,421299590265283845563022586959029954737240300920931041559567667663,281811994919366157507995793282596868561,2613538739826554216375616409903186559635922,284473939723086812436538625628543783379,3031205339775125708388667511058751116947097074684931398848961559304524431517815266,370020183078018274347088668220705255381004329484303539578939145804485350658539,4050843282868604409090360054258,265863855316467392913848121516618158579,265862475864986437616253342092771201525,3031205339996116445524165867433986249219612841836943003846006270720386597128770044,284475319283472636693415046357110362622,329669314529129430119150420398557368831]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 9121896666657360925686441581433494553166427896662776968714577210436514981761122648379152145679892861692047905311350700754720868980517975027087115634655973460633660181790983905654546577026323883870452631601976350511198549393675059113721899383979669083224939005171945603886277539407911217593992777017714985239548764491370595460277379636089235677086782392364447583936089023569882065364620734463077835398319772023798195808640730193049218373450063829019855889264204748459425592657700077336506098646221558395683753896032188900089637560490437050806381039749593078581823857511693009303586309046288797608416034843294028486665415515276065591291822037999484155822611072264501384423608335114804693540362645732946781665464799653934563470853142253874205725290619916374443096678115649655430560151685237203018672536180388483369452303650633877794294115806923791425252950266862074458965844001623269750676778308512217014488045227751749608356150474112639889489101239673372688375797651381039446491753867633530234857052330611750944570145684731491120384514733135160187062103110678129107885210500258338827959638185245385675877623947158471388146049576627618572462157800034112860253983063081719992066590102766868380725103126855555577778215526962379352132466691041595609085259010989078321222116578052499125898033198780135383988411668125426019948952208333865471363565331217866042122168034932996441030488077580671280739726400130728417900992970353964481043496724699117316421458391784954554112756763892727183454848828396826184403227807371457085347057757980342395833119973438278324002174576902455469510884859301743861360749022957241852875527874650471123556999819222948405881897057020609946342080418665741122699861625907656369958770637465443520018459104338095319755352360722532128999937523396611389647408094664151045457334153629396593225924659199957298770203737108006150747387040738812696244137007191965370786505477108214399703794096166428853798719386003570257407550849476581486083257987907193231991252285090319965118907901352263395829067165957023829292745222480667605204384624791528219339188823070841290707865842927539963419980309155837549506260341217181445557713463078325052038576133279003484731235963113939117300595950476114938815988986551005323035833675559640847208307961696251539560591417089408095829077371042286535580358125727339909131893412532007822098892441679833016766359646021423689665923692794485258985217782705628347896914511417622898371230026342492648693277889849972254125241191982446155087312250735149929955887792157126400026653350489164016668055947172015295647629853695649797061188227407035123665378532109298320158803028091109492701418415643730206957139534419595565399322347552036640249086915440497656025848171366772251288526420363122044834216626035307592565433315626420004170301830028074291608186665244694805040756154168692072604522078658311876143013450098518535704155401680844886710899250139524890428003572574472988654832902311754076368379771707917598501735365567203408097414730813685366913933264559735545018536646050167570840318351234235807081519394462177894681592121172013038691969810365581958084983810089794189782531873289380157010007077868613748843608215142077360916661898)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [494487705428296436656476679,281815159004980933183323050765439996424,138793685513,319035490404367178935148418506528133642,319035490562834384738865555117765038603,70000534797267675746048190439713142453587158721700295821960154525002339968181984278512354779338379800,8544970855611896167549991617095620553950668381496973186512218973597818529654050471072415422616089,8544987156874335686100939237200415175040244581533253698770544953528013402695256921874048116855322,573444380992426458648894621541546402725311968148852033948289468508537308311569867363285045130673154167323,319035490404372014638426850633068843550,3050424501049698372594479272479,40242836246227191659959081829175841,145237971497,147386044972,146312434221,149533659708,123762807357,1611705573869967105698885752560502811300417,133425566275,338973910638288843731310175021873173063,284473939604236106184404827827779015242,284473939604236106184404764054225556044,196739374185465904240987789000708428367,146311647828,33103031866897103370584529874162262,148457951831,329669314529127012709926804134576001624,265862475865002155865607695309296112217,40729594278142440278533253914792543,32845143323868962180204724065310218970795202644566916848648385561224470665252424913505,2204200256382030136773275328560156780298753184231877669694163498268320412372100331291693027938,303082807254484882484119864774075093603,148459786852,319035490681676628510171989515533554277,33573644158453610581799522280369038560786105209211469169117815214876559772204378100327,289791500574969112472936587887525335656,21410109355329904154667654661602020162864714346,146312696427,147387617900,150605697645,148461097582,149534315119,303081509170366727872543827391292904049,265863855316467392914352535669999932018,2177945404152109054947954768107927327216243,38944762012252738341072510657761909,24016036887874255726649669692134006,2700651024622608480868969384942470551835256,45516262685145530513867681840501371,329669314667782341296571855074783400572,149531955838,33103031891077095664547994443879040,265862475864986437616289366491743654530,147384472195,44542310883356645489690779599475335,2674006099871630507778622296712,265862476152207871757418897952702206603,329669314667782341296265610300122206860,33103031891077095934748576775836302,42837340469862738669863241236419220,43486615319706200879726026239840921,33270102144043340589726110244356347661728451709528967337886181491214718153585007792799,33512935755571556723591042982709287525058752564410484778042658042432081189235658855074,45434994447018386152554990564086437,138791064230,138790277799,138791850664,41944676733798531495709248820712106,41944914447302065171209562179834539,41945152189828673927506035142103724,139864937133,139865526958,42269670743487100654289191162679984,145236660913,145238495922,145237447347,145239020212,145236923061,145237578422,145237840567,145238627000,145238889145,145239806650,32845143323868962355462477952238702900900425213486311817612347526584332841196368433851,43893531317140859200334999466349244,146311385789,146312368831,33087976935397178314069656803663158834125503499448434288804862112441833700903075975872,33087976935397178489327410690591642764230726068367829257768824077801695876847019496129,44218049870799285927118155486925506,140938351299,140937761476,42593713841115384949275560861864645,142012093126,142013141703,42918707850803954107855503203832520,143086883529,43242750948432238402841872903017162,144159576779,43567269502090665129625028923593420,147384996557,147384341198,147385324239,147387093712,33330810546925394447934589542016098697455804354329951728961338663659196736553727038161,44542568424457712653901311507501778,148457886419,148458869460,148459852501,148459918038,148460835543,44867086978116139380684467528078040,149531628249,149531693786,33816477769981826715664455018721978424116406064092986609274291766093922807855029162715,33816477769981826890922208905650462354221628633012381578238253731453784983798972682972,150605370077,150606353118,150606549728,34059311381510042849529387757074918287446706918974504049430768317311285843505680224993,34059311381510043024787141644003402217551929487893899018394730282671148019449623745250,42513198258443458378993460449383139,132933184885340708902957803887639139044,43487764142570948211683791339721445,41946301012693421259463800241984230,44785739406633699313910045381366503,44217831937731452542039522345358056,20771099043283620086169228714021609,44137058832097216925039268753052394,44786095939414070378605580794204907,45110614493072497105388736814781164,20771099043283620086169228716380909,20771118853951321331077884498940655,170158547114699101871142249806382699248,170158384855422272657778858228372345585,170156843362579415745898321645895422706,170156843362579415745970414428601586419,170159358411083247937959207696434467572,170156843362579415745898321648043168501,170161792300235686138410081366589772534,170156843362579415745898352436516950775,170157411299761297377598508760310223608,170156843362579415745898339242377220857,44136959851301934857934275641283322,3216472682554845155345784427904090763345979499850808121404087009790053436315144956,26349344215489291512592666033390329493358777519870711631877729107863990545962559345405,24649508934791667783601104698206898953242032843579158093642122319824947916730041635582,26349344215489291512556462522550539111340461913809861520888514466554101847924759073536,231768171378401448620131373482009916701732134492301872942480264100245700702504098686571265,231768171378401448620131373481608182190667386923416382419394973449615149954058400477745922,24528092129027559689708691662051473625182654889506102727989589970243171929939545428739,16876707997218406375844691342529284,4654951975344502349295367426821,4991683760158820860556136420102,4991683760158820886948710454023,4654951976229964090230272889608,4991683760158784831759117456137,4991683760158820886944415486730,4040897443361007893925282976523,4040897443361007893925283369740,4734189810298395324043813131021,4654922961124831598195174478606,4654951976229946064833425904399,4654951976229964090227051664144,4654951976229964090230274462481,3763492480381300689683561190162,4318162162238362223233834029843,4318229862674610502622680060692,4040897443361007893924746105621,4040858754192879256252285457174,3783299521305050712456902415127,5051104882929962842485103203096,4575714142308998702819847901977,2990996125904086208418188563226,34888101789465364865018655418028827,4892646137688395506226247963421,22717160450618391376939224295740190,3387146614605051960198850876191,2773092081736095763897082188576,2773092081736095763896545317666,2773053392567967126224084669219,3050424501049698372590720652068,3050424501049698372594478748453,2753282622960706511864854680358,3030615042274309120559030014759,3307908780684086572792722690856,3307908780684068547398021354281,304412197529351250052039954364388152106,3208861486807248399025861432107,300424026853304950734035560866265568044,283144549279841255679351079270186554160,4833217761362263787724288037681,3228651601588824109881751704370,3723878398533908730527935632179,3723878398533908756916214698804,3723878398533908756920509666101,4674761433972263605541853205302,301753173590698434359696468968049152823,3723878398533872701730916668218,5031297842006212819711761978171,2990996125904086208419262305085,34401264537855839076643503055573822,40891873363221060489675871935042367,34725991123470780792301148217676608,329669314529122175530890774536009552705,34400878286054996355003299541553986,41216391921714895130815393932153667,3723878398533854687332407186244,30506001937267399695828636403503941,33103031856013376667035917302731590,30506001942105612235952505587766087,36835133912271025301533785090888520,38944762012252295511121753501864777,265865153450103148359149781719745827658,265863855356081473728528659517924709195,265862232723699100337762574941049852748,32453885830527166342785339377587021,1328603939874382336621273115367992518153038,99641439108593858181950352691270949505376135584016666511020879,32291636424574613711617968346075984,35374939035030409237473995610297171,303081428020921273522829814942761489236,33270102144043340589726110244478977242031886495080285854787398378066521160567923151702,30506011845625926573037897893188439,33103031893493618976058963810030425,37484279964356260222626800415052635,102823138141,2436540451517046901664355390305,16876708003264511321536722106848100,311059148824479106846075963685976281958,41216391921714895419078755432960871,70000401253258165552486428812150913625459916183489577384047796636889575771512456460722009074653729640,4697647407376691808474083754967460244940767043918787466906143116320628694500275295077831208180785593891427177,41378651200962255605637966211027818,329669314647975300667699521503689708395,30506011845625926320801134388351852,41378651200962255659681161739211630,24795162489738342732656,55639722121949175288690,38133366614664193500814556741178227,42919242638476284414209602265289588,38133455720958694374519808792925045,264535763185106448378442290108093797238,40891873363221060489675871934518135,3742631936049196408132364431168669341128352270422533919341986484519665478729732985,3683346386359690516075496086844221132307478038273725950553784201507613956354085755,36835133924360283479665662222242684,1400899021321301292185862732853296189269058085550560125,291120891374731728843041253739219063679,3416561412756914001819588537384204192613543993604090091006873927953382105663673217,24097998442554676169981207371682694,291121621571191648023484453335724659591,40891873363220765341770692582216586,265862476152207873676006382410477867915,32846425378405230995665744776037515896620766001789368755433971930487018196970531984268,40891873370475058129221416012977038,25681551783786586231189208283898493002551327425562152364032327300312261113558218576783,34238985495088146722386423364817808,1043087262647847615565845577213411386197831072800641767525503801808259922905004263590148445076,41378651200962698327495735240266645,33103031893493619390405524838421398,4991683760158568623784039519128,271180037271510610378740736123195659161,1311104360812730240879346660018182486310669869004362651,29081222345181612105298266620839651089175539393903396526222999017355343612667333448604,32291804823107943934244923040175005,7224068506856297374,305741587833946313483445275512317285280,8544970855611106921259056358544129106148966787700678420535813921735661827747240325018334181987234,70000401249172653404569531327578715260497844694177503926822247785400941290408001072587085065889518499,34888101789465364883099033755128740,285803329997961643813541717330058843045,3971621163802630309371117048744,3724022261739514582722989003689,36835133924361464179372770690438058,40891873363220617767842298336121772,34076706411219190236621586443637677,3564775286980678731961759398195324714665729573976110012977379635483510911602791343,24224550114617289603257365740709337752674744865192442692057429958367945075598255723440,37970849813664483375029306637554609,24016036887874255834744861137048498,3031205339775125703449944299275290835277861484636838293883559088375047210221966260,265862232723699100337762592535651816373,1611718202510116595827754823650566471947190,19148843016445345784024781799429049,3386918637912161055791154365221980088203106877529686106612772786447356344475849659,30506011840789780518678416636679100,2493748045960720490691225097465613347263422,291120891097433160043116039172976743360,40891873363220617479581127268864961,37321971159045143031472553543996355,149091008780065036875210723805539438836380535886788,26566338151190611399622,264537061606031335744268153004509729737,41216391921714895509150751201825738,346269247864191388985578384743951602636,4697647407650331788951296613000328971315520487458684004407576745999100978857827512589829025325049532752860109,4697651889600606737650844282736773757228999012014278851340939258973608182435437376256444281690493643789964238,2853010448317195894807053773247084847502287,1043087262647936543890379836076179257074144816673535985780462843808003287034480465281192301521,34076755928820761651832582408606674,35537307324328882912408855878767571,35374939041075628631368500943918036,40891873363221060705848654049219541,8544970855611106876793989134635944815663029997052993744741683580235250648746118764849694339765207,32784434920986908241116404766051428978412883955477695693309792711633515142061681546200,41216391921715633288841709183964121,305742967166537872327796054899818894299,305742967166537872327796065894935172060,55635704398676391728096,35537218124944732582975341588059106,36601366995458328400869,4398209577397747750922329972910407329036682161303336050955125362565205321445152272966397190620706890694333822167981495276,53119291171143632113360733397116285477385885711125881645067393544221103086,24224550114617289427999611853780853822569522296273047723093467993008082899654312203247,119765528392716288780569884369822472756679941304873511451376793491032282239224059552542188717864391665,4318229863412426204780931191796,33103031891077095880720776557761525,329669314529122173022097551713954698231,8544970855611106876793987257091302816639185017741524154625315489927498276422404605834332517962745,4697647407376658421445975802047737345090494633335429790255970196304796241646078647508839862582335940256601087]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 443630575743634635408609835633370126310918973559766402846409561959158510467502032846253287280220922990215998633055763136377125115453009485245876039717875308645767103068571480889608438945317828320374904979995467280850415921213645982925338948122673636855953312459337745721828905224754912896760935727779163654725494337205307719579604529712184475412627609640323332979786474785587609274466863853540606564603410700956380892119128538886136903893806478597810588352722719352125630695179270914129564910570065964102074998718279917545141311791326104606831444408335609562416827699736217382298658731286223820971962758997695711032304957861145140058415300240401447409788485245932805361656072062304832698839023218921873302510588414214328327251584391980534417250105893959704932136324823203468871322210521002115830628558205431285141704605055153156162024189498572354963039810436753465514018986920112362950225110462669964995944789680889771558038289468429483200999887435736910375587237550319970198352227630928581789648416811178998843459498665306894686481934419016695907697056626524668850555321760584912312823961382408624620140089382407312821603286930989625919490989616952844279262617979837542575067037727182203440123088732182176513559373424815821962469332339667909124425176075874871555483124293450004957304109787429568599166263280978473568259133360861083042285192104537916476819015069351015983229841341470242181196804379796666428085415871313884465093215093251031493813589620030447097368789280619778999019155313114321805137603444909922899810989306752015228567371735591189398614310225664507120181823038213746987083832053078985319380443939306587580107377012013291558982638014624973054640040414685484021768343649498370112821142540620981865055180335751773672757974620394662394342274765572430913611557872300764579510311679871294902630230302407385810276012674156234482364785428613231426295297778433496528604044065828393052252473795321778187669832338240229367127159357998940775493019267291235662126660636378517981395658733974527894029808386842786625067252572956939061954757471354002773214701439969404656725189663229576620005049481073172300944731062050593897479609313470699353497635284763833729208420655410660094412803603141862968271566561170517528670673251738325115805149412513664869742787329589802812017767881626762223274454535117881784153797379243341230581786737200268904778101113641957060434674615408776235799750327487879227074793127845436222533731822210221214060529635869768404063388818053660008261697047887730163736350601552380644665617312358245687200798690830562478232622151710765607128050058546170469062811810523271511506828690745934268517664178240721031119429948276549475712865455990583616992643835995514043159885212190270739024372341706118819404507364919736649942826763985078036997162365059286856622618974503338005747497673447797598741879621660421649373661246471148222816024732426696695827832009150694466020748089917777523087976883740184564769524805842140899301588905119228575459062319878152516055972088574714950114680439246094203930392418594408066632550105273306645357429971813781246219208728154828806708071550480471076304801355876402700868438172992477024440400745657802411224650904721143187480637582435144413543727182963390081189692459362688951520782460423646363286832785961836427820213122240133624209497628735810167658302486393311488926015483431719408194069613185377010232694190480717531854547424560926183515963439077834567076027191428232222502572006844512017837706643075423729699656939546535230080672181680797549955895996419199883789136777921948701226372435730352333911926363751861166697766942680650585746322525280076379181363618665961394104887411685950194211089005807114486629694562862189476273037270099460892602277985443436072581437194169431291219989517170113086993763684960384902159979628833871890640829613635292460147137947790258602533646737207989153734419109437076920677843590361998793942326990337151141216465215173180378420520325155682614868649593107485075166828132396472701084232723156984187945931178329176864264900707810597011095750294213679450990775937111227645309093054053342073703580126305229634195543855778939995429557656252914933530326339561253534868916803212521324116613063628513655994776270095152702169771257420888519828833572071087279221421496547649827928461957103738059328448429392129104235475486884890210389860529987372262212618266287733371941185450581142962016057520042629999867008385508)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [8544970855611531917132699292813943314841638009465321375815684807453351507013704860638884993176589,1400934096290139684260861387889650111736616923160122382,11476452126674138767747037494553620819391899814876149453840,573443287300338922173039867404166820529560820895555543708741615150851333967202221575018355177121320014866,41216391921714895004714604365779991,274537969739294016321494739925108790198330041585382723395985355777248452565183604975997977,265862476033328148629048984453708780572,4040896234435188279295571399711,8544970855611653333938463400786497866522163155812303967842431870252791453715375441120777915077664,41216391921712681521544140972004387,573443287066690892205968824829140284419767633375318278388995874985081575588914926725277152334235459654695,30992779767755925355850484384502828,319035490562834384295999573364566922290,319035490404372015081094682800634729523,2613538737392546209603353204558321005139000,30830530399284353119650682955797562,329669314647975300667645469512068240446,329669314647975300668005766278350902335,1143524196207240330529422047852626763949243836936524865,26612502210451127562158214848222277,329669314529118549048597859022709199942,70000401249172653526067855627577369567056449202104160247768367331664888522662784894077529080128345160,329669314529129430118718006656287380553,319035490404374433523083748017005663307,319035490701483668991037994142371157068,281815159004974888111430989679873496145,329669314529127012267511177946068423764,348267876991845202002309771546824348757,40891873363221060489678076327498838,24989166711983131733716100369224793,303082807254481255116275211106286572635,184166245466987527707668448957139101836551691113565,33512935759191164101733441221958163456076284680471898262357639143596864140154629526624,8544970855611106921261770346333177948527895517274195311842799943389415100974952725168392736609377,38674356733203795313607988729685748578088614719215523028856003123148333974016941419993734396145152264701199351761032519881830,289791500822561956476607434303891149927,291120890849837898482719613321364575337,36672854840491326993900825301062764,41216391921714895509150747980108913,24502408681282565147809607997396082,573443287066690892205968824829140284514129096232346029238463688500673005359794041033293873358763282928755,24907452666731128339593557740459124,4697647407650331788951296613000335305131112174674138774153050625917047908392497301849814618611315414498022517,319035490701512684686700505707836347515,2177966009133472012568690941952080027849852,319032975336058724851748516842209023105,2613538737392615547544770219309152291820674,265865153628345960063431576791345009795,70000468039519683894136752990255989013531864843562158030775728234189965769242077016345787235463337092,55769561768311208607735679648230663251127111556439310082249802846160032902,37321971167507476194809173950993547,272548676793654869752873210932521506837928216982193332526223499869675814577133471473865869,29202639150945720320528540209475167171662939986826893504731543807940061533021416199316,319035490404372015081022607610384225430,35374948968774459360753078645167255,33103358710874244463769060832220312,40891873363221060687834260908545177,40891873363221060201438898713957533,319035490404367178935094348918694089889,1197407569992621785689112292567490223501408153194992805,10055611818355683300192400313972426766106603084326194642930629208092316583197665801284111012859337577280836776,40891873363220322565869733393732779,265862475864997320162473371773761492140,30506001937267399695828636403012784,319035490642062546810263893361898296497,70000401253258165309637994989457143125553714043952349879789537035712382879550171255903355660745053362,32453885830529675334184139907142835,319035490681676628067324004564632343732,70000401249178622619139537808598233738534147694492411900587972504838887881038311939411879164088161462,22717170371062338806867940534883513,2308629782568754278572844745501408327111866,3050435390384248141810139534524,8544987156874335752776372602575848137908418944131793348759191045487739677941367485660972590830781,284473939723092858836524129850534270142,291121621571191648023484479724003726527,4199315081582879372452476130500,343611360027678467343618696126251766982,37971087502988024648448987171001544,4654951976229946071430495671498,41216391921713714629284261254567116,329669314667782341886561420658827859149,329669314667782341886543375465671300303,329669314647975300667699495114605335761,40891873368057206490011954241606866,41216391921714895509161746318103763,38944762012252443229196128323900628,319035490404374432932787937660447495382,319035490562834385624363287459046364376,30506011840789484884316310222443742,33103031893494947555998623135732959,265862476172014912385840847372339909856,573443287066690892205968824829141167991586315473841751127392383589749783261802653379717809955494961878241,329669314647975300667645451911560697060,38133455746347022048194349479695590,30506011840789780320482652052034792,30052556791294476640757997574251410542496742813429466286848905222224795755269937698025,34401264537855543892709526683784426,40891873363220617479581129684784365,305741587804222453913696440221962736878,41216391921713714413076293425468656,34725822705595227751661480550208753,33103021987556781651715175823447283,33103031893494947573991031412364533,40891873368057206489989964009051382,35374939101521919666154153545176311,6791441433288086776,392635825507181598184932577659611985464483884521555977012884078186255782253817,26349344215489291512592666033390329492628026701205260172775886691505849036134593074432,2060145019191591904061881324801,2060145019929749903983484867842,4258801487971846296999347590404,21905457970150020451226353882207493,304412197618497440433306697062836147463,283144549685900096117675172342810350857,26449242675652024806357864512853258,36835104198083304975548885372081419,304412603266689513023128600722098427148,3783298311493228867758369248525,3050435390384248141813898155278,4258801487971846297005790270735,319035490562834384295999555770501829904,32454083905771664273469045863879954,5120262671966055852052971722003,5397684562711358952885683885332,5387812481848380719962680136981,1393956762541558138892681223561215836951830,5308429557937433653837638604055,4575717769086439512511479321880,33103031893494947573977835125314842,127329988116192335884502633937184007104227425878984586774625404572047068797568292626109723,30506011840789780032221489575269661,249910522485671579516185172468912067873,291120891097436786820574902846878324002,38944762012251410031368622331401507,24989077518644348462157684579407140,329669314647975300667681480716095853862,162183098129197062575839003340819305767,329669314647975301553089167449619174696,36997244631459968714667684551464233,127329988116191429933616240701770671530850610490782503497589975374915789531133547398042922,329669314529127012709908758941419443499,149091008780065037605456717042326952270141921432877,536890817553436004751260983021289957150385611547346214018939064769695737164875211015912842671032945305425795615298862,41981775260211547300770286613324569926413510654509728286096846801104266043483355774718772534832313339328195947138101394543919,54886138235922016442944030897859203993213369608001500603188999745513723184,50910732340170651701381611521187637332601530840031357947415385792605328689,45168479379640902630235894643773152156162208175185596333520165638404314418,50469020573976055618985787146001907703644659865812453207884984242282173747,48481317626100373248204577457666124373338740481827381879998177265827976500,3030625928657217708396455761205,3723874771756449886634237400375,35537307283225405045537853023130936,72151925799181793864788086055948650214899685930888204738515651933182941335459504158774314445918316637103977927994,34239015205649089553432651736651070,26349344215489622796417311980452126360909415998426977826006550870060496837297335440703,2613538737392645261733671389052576612750656,319035490404370806155329021205692814657,70000401249177627972600011135079471394442812446108774265971822145702176895856280432991664260109571394,196739374185509425570602017444075935043,35374988582855716492921871658521924,33103121022759924428120360504300869,41216391921715633288826313873691974,299846662153940434245686599,4734152332860045432391905285448,196744648216124740953546574380654662987,338973910638286425141620994841796908364,296512690997165359258972419910240181417617891685056313468880248755941991036832679445418656288839952556206898494434835803476071760,41378651200961074725771479485224274,303082807343625028236126541080311371091,38944762012252738341065924593849684,1311156243273427170388779330397614541892891046219289945,319035490681695972651541460085870957915,329669314667782341296247582707473192284,40891873363221060651798861450614109,338973910638286425141566969238454244702,265865153390682024259572017104729675103,40891873363216485354821440067245408,265862476152228424824644020745326302563,38133455746347022048194349478122852,186107578301690617396307045672911377767,348268039597815355338288729511734613352,41216391921714895419089750548452714,30506011840789780518678419052598635,269067414109134538180331461005878513220062644202743456424767138515257922864767064823305580,24016680692862766306410236666451310,29081222345181612280556020507768135019280761962822791495186960982715205788611276969327,573443834179749342438543222132177458945776282196346125657607478903346012768985569045691436766094523110769,319035490681676628510117919927699510643,529524585651817231921457542074603517673841541174505014699107419383812237845500648002044403903730918229182895924712824,24016036964042337908651894616888698,329669314667782341887047811617607128443,40242836246231619887547615263855997,2613538738690739279781081811531288454108542,8544970856110615912168753517108265823420399945700679709455637155984771291775424523742607621756287,348265037206904216298512341443081999745,319035490701483669138719960555337028994,366887697935680064393962976275827004803,356903639985527626072656766729055212934,3723877189607836876930057803144,319035490681676628362598036925857142154,30506011845625926320801136804271499,59460827296920820355150501429657162094005705915736329411466637,39593719901079369783117789707605390,356243407532905944832218536410596054416,303082807224773112024146506872621634964,4035080688291776257384918952655748660150744894976025584282064626817815774308369682401672801702149863851365721959796577690,311059148824477897920256232504542500251,3453614881312855220561052842818554126948595847954641068609525361051952108641195420,33103031893494947555978831926138269,34888131516952745072457126110598558,85177721398588035625789483408068784373769532176195290152998303,41216391921714895509135358039037344,30992789678530975148183583850993057,33330810549640376304146815122661769820164443997224427030865334384348292447589206857123,154208622461647328959305521680484668837,329669314667782341296265579513528194471,140912772552032865212682853712222492072,329669314529127012709926773347981989290,8043506453878939731175049648435426764239652612422752114092,337644682622684794134325004786367894958,2504635087292190342452736448408576963515823,41378651200962255659687762567566768,449627244428673158700597501115263089756020880856132483804196252773749407356339,96427856828202430009819342711668004930180967361344805863953845,337644682622688423273183280483014448566,2814902813908429049165974065099229397882298,1513660381019859336289918784786454227817915,319035490404372014933574755810274186684,138255371325052250088146331120909686206,11770763109538093678408134901956680582491259438317898831296,1197407569992621795658484658882890735245172730359190978,26612502229795121375705987180402116,319035490701483668991254199925939901893,15688053439904115311898311615701080534325129959227369173677428679528842546555496935166417742337478,1484780446829679601757256995183364806788371361895028168,272548676778833482330496734627295306129373511745623519264062926418464462655831044457502154,38944762012251705323402195979212235,39593719915588103040117599519380940,170159439659508282149765885297405990352,2931641506007522030163795940817,319035490404374432490048065490761291218,24989166718027022962026301618787795,291121621264182518280710145161547158996,291386396521124147257349590,119644150667697816297870712448964892121,319035490562823502782220542133812696539,319038817026581531140030335360363533792,2221512180455019162315868567654360086615523,2613538736662369563972304505898907854312932,16226957768729485148800407407007205,167500902290684222645970995796459001321,1393965406418100028511042699046009877173739,319035490404363551419765742084935390700,319035490562834384591291602528088626669,32291963299983678378700678363190767,34319877384939780754012693474678257,30173973597058584748148484494284394386541228640123441735985804787543133694609053980148,274537969739294016321494739925108790207312431406643789481306389571337149274033257588463094,80356661767205337177473120537051608978465779068104641431999992,2700651024622568823254280205167048962184698,44786066243359941712486814548792828,16226957768730665866535124361909759]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 84856412916145053540536191807487608371328575655563105238151020610842921274364544776297948367846872373153269152123887207934682441762718271347750863543695757118062656306396315876995770889013797562182269142639806669678097405373379175870219037478792519828651655635016863236838389186399368798451301820234640735053444933685458868713501227221186380409213629492325346473521802003492273687042423231905309319901380584304092012939338655042458593346164292551385984332821573898078858655434864417128050944995277746663598520129305894941548585791008631692064391382460460910880624929305119067468284245387404896058689205074041348892406998032736261351886381401173700732364151869293141848703087317045619775235817131391006505221417051457720709113437886774961858607729868673257039892951074482056713980537983432810736056494821217027600934906381023986289795746975831881802915827290310041438644989003030951151238752615469610675415909529053286949679517151905057665527545906116656994693721276829862872079540660006794969066553553393106542543955500018797409927912596401485431868315895203136361125576338486225752357649201958006948772244773992012065288850084725259841599892849811004247998985992382889134222725177059693153367977980867263785991783433342243411927333650061572933272816740173960308670025934643656223794363107769524195889099818989097432265785320849081119250131769826000922134828063362272292358809170571707837171884058871461152664141306734035825188798063708068235783842549573831883145993488558900191763995866693223614945020976108733059284095230497879487158270019222168289649338327834981637668845566072583560006098912918806366391893988047328609601576966109002394365089367931251645095755972593362612495519495919459508510759774452745640555327396103733877347294696158189871215909780431612208280227798060339733794473672782278141317277517381764630508242903431005180591931593517464264648661468797311707440607844901406719042647955117640724563894324007201909244342103883417101565236813289824144097058018410868366766621370398829944842273906236940443258616703729438086782768794343482747311530298054421103358546971733859733869107157462164279901308289181473629356636832005995212883589196354173094922319677306533687115248880436284949154217177975535032492934470466927957025145354384807809443491020872044574546522015660387806016194787152074259643555204384832237328775481278790919992692331439682192538646941459845570584330918881793429857930209326587895689753746296287737935026991330682110339700665318388189197003430763337086999461284086779931957932746424413602674133318471557839789137807557493301205962422085869529558738685444474029972333270118549150132790105959697577124178821761271430932868845403236242328447107927994615139652675823527123856901566639722895393677892274086364994405510935195564926670199299873626969668408818959941582580085507507634992960955355861481807177666025979079231993868001645839306323002274321745470901073144647043234008336651394159386619702389570317481301243540903028686512845787582091484112012208591452576666318019882554510425763611686270426825136273713448421052189605831179267719673882773799472127616835218609370565481205720937925032450007708908253686019560183642540655784789462403848140715856705041934726535196967350026380181241925424552446614831296045398397652525398642517294791226243431992170922343993775261349350207502012100892871701765292970182104055410754879229154838662490626088982098590020178157748237336997908209590988787443450349568605692255653215073984970358450494761093369329830605870981870820691203636493579855740923427954593268605198530060774260556832451787952457811871993335384598985315155967293505262584837817576618105872199852919845314919135396799852137152975379721713339042950483163398393866610481914833658451219012166759487134279969774810144405418676667004155098216084009433362861184391261185656275628791625466711875663242590972965131379991641010158542018541939171978962941833242108391030132741847714948670360376764310061317362628308056564610961313319763753255484088345164538601187031152049169529817584776150886322319469221169000902452548754756620825527392015486363135443500031733104797693178752383871802246983262158610340762296977773225155729667615676031456243228421231395695245399110451784)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [330333928527006168034874034307128235526,3723874771756197649870732563975,4040908328268771496990140012040,329669314667782341738987463671104935433,2765985240045132896560959587817046922892810,37484250253796350409202512236353036,42269690500955571663360742675093005,32536709032571321818201923099072017,148889195132872832862268591755453208086,20771366464931424806360736344970787,30505982130226770877525063476483623,3564775286980678731963165468984051331469055557139949459282332860901304641291556395,28485105660880857208365,319035490404363550976971826719720740400,329669314647975296683076674402702071346,435153233274008634272847347288092203592024838824606480174445986560202817148471,32027168869968750712382,2384868324317345400682418509601883326977602,20771574443693285306847666529998408,343615741612568149783125404800753407562,319035490642062548138483509866661942859,1568460177171815787977549467101376294105667460831450700,829430722539922469194208327230760610751239308658583664681648330317,329669314529125799799556395602015688272,81345680977,5350289552529528407,2613538739339934854303296170304450155517528,330333928606234330549138354308486141534,1393962082049838266670568543180297231144545,329669314608361218967845494937888495205,484801835092601605047031398,40891873363220027454017541120988775,40891873370475058129214818943211114,329669314667782337606790663980440884851,20771653691200088856952360512099956,291121621541481087080635359723494512246,148889195132872826959130339777202230903,185632118050380002463381571920966723547762113156732,30506011840787714231105397662062205,305741587804228498838104475562785773182,218009618266480425531645882333047035520,329669314529122175530854745738453718657,305741587804228498985678428152462186117,305741587804228498985678500720229619334,1393965406418100028511042212591276200302257,337644682622688424011053043431396251314,239228019924547343074530864886127215126135243688010506716809927070365605968752138732967609,421583847816510647041046057155600018643993861416734429002835212245097513490111,4179567285845836127128009152192,4068702459672897498064796743323249735137236785764580340772701946492474769491367617,16876876382452667138984182544864962,1980829805753110966868197349059,1980829805753255110659413219012,1663917155695621229155599881925,552514816676287322310940358,319035490701483669138720033123104462535,35537307283225405045511464744064712,17201266180668074366782574914967241,14604998857175588030114459515360970,20609424062054540505995096306521803,3683346386359690521014219298618700486638333566922821126313585505283805722974885580,8544970855612624831437931861401151579209549013955125108803046632582957482977482320104005636200142,170158709562164573587520822927990331087,1043089252548136688571334546212872087147023796891088033489055146025163642209712152653725177553,1915045585925795326159461867151010807241075136233775711147084100597573135875618798798060918486,1436860731144786825977555520103561075094091675292145367,1400934097494401704382469392087169179038031209666713304,1311104360946768848271802010904415304102818574139397851,492563560582492218919057489337859943866057726326819060391605570243081332370691031465770705040555729118383761969911518,2582558973951661470348159115472893615237309771628856145654675131769785131940404702419450620499843387149452782199804270303,41216391921714452282856835336804064,1043087262648025492117894153421576340185092459393866241167355867487921889871877393478935123681,127329988116222190741324103028426167405857153992112811359004336151519542609097586769401570,838185081883606610774961631211871695349491155540743907,1197407569992621796988929599237979603446725781605586660,149840292608077575269228223759668994818619691448209837603687906943036126707905231828371964232666191589,11770978616723929444558025233357901085638562289445648733926,2582558973801226300168612530026465100152651290674162748748513362999242872113528818571573933596556078041247628988107986665,281815159004974887521045105129060308815,329669314529113710098422174761748830032,8544970855612442691399755209655132418565913852776321261770561506178531600689035619037046051542896,204710523369454193730557241595472746353,319700104699337437316459227463626200950,18323806879771704722273632125282806936576319829203252706624274795875104695090596444826654632056698,30587131575682891947371539358783355,2765985240045113087101298664775282918332284,29202639150945720441877923713549186171024077359347397716778286213397037391463991220095,329669314529093158359488726065778825088,269067414138786363257785535195493760957225023926611898504140252031423698098045737845135234,35374929161734568646417228789585797,196739374175572055333279691436420503431,455986130101956483679701687080134270928953450373415611872823618968017621161864,10495415530284898565306441102696917081137842164654567331723,35374939041075038335547145779287948,329669314647975301553143210652663814030,38483127561227398337520014284224274628030466132187751319472568738730308777057700203558539905569636698561515624339,256320758936252964450998164,35374988582855716492921874073950102,329669314529127011234061109276645529496,449627244428673158700597501115263446611504188645116291831514186913391445546906,30993730512961275047298244552398750,168830211544911352882800190403721828258,329669314529125799799340183236946433955,11770787054781365831729833051540869357550788869624077227942,30506011845625926518959526314252199,281815159004974888111431009471082796968,2931723717094461788736094214058,373554645935111881104291337326100218755358552881980112238266128302,3050435390384248141813897631664,3723878398533908756912188168113,196739374155765014704803681229605181362,337644682622684794872194741343249405875,346284257699108444012651162648282470325,24502408681282565147809609071138742,1393938817963615037692251310126208473831351,61388733816034139914685613380726497188075050080186,19554471383336483625744289860425662,291379607488893421475076031,20771653658555843515045365584238529,170159439659567519514981045319542249413,1897364677730344590138424712012707648715811077188789835883508810606467532141893630,56249648666959476391519700806808042129842623926371718990501887]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 3307429459844429541561622072409469876059563745369266650860717744742815760368972515004988886510946918895917072232906547288108774846012858086192850028127999439069950249795888589298674801402185608048887981438333236693212878949063254413963668847855137430919708239169494157880611056765004915889333783022217022995325298227763448594960046769600474012576935231946213508100091737295288418294387129814663762113141499693358303588051407000708927567136701050028657898008223566003761880766807031781141907473464859535946104275796596730916689290269246468305358077068568618457608478448749184866206070023719840399286487545324446436754907998544175713417825951016598396240050637801996282268602989711500469732228853624754770386048343002004211676898057526592346416887549340144964139531273167648872396643745839507930554054217756249673940733193181497880274909252497067686745607924617649260777092905804419352073508789725648786897272190308928889169591846999794248187092186171498047799451864801023483125360563041025803391588503219734384538996423622225059565031789925385788739274569836573990631225583818757679337915973544800117487158385995460531912060570189107189696095657836600733341624404472704981020565180973032711131038234298480436692182325328186777547027179909642028635036164770849958203688820367215084663586449447706945274502702604183201016380148478052027730487504908981237429443510235095279037007775634966729206592168540049011334125454515359571765044983840008489282130829188304292245404032220626695306013204978868429610677489155924587249667939200432686327748196025835305450848698459417280619685442059070795886938603559858501406002624276102249261182479190811964388398102806770372417445041191910309774907116538822908546465539869326867449219585419942278642018632572825238684072865525754130832284594594034025069190256537536169972357981823197798964396480142754449726574755577929809628138917980432066653907913300625045601637498211548354556042063000551922820424067265165341748632128591389158037190039982421690514262715319245494937891071191904193972303411053245308997051367436957750095856073968592940876054911070483518010506170731441486070305331663230619733783392017647651931204151200233700187991394282220789312771609832856970183824250826221566730603707157155678105957373066238606851258398157369149705064510848609281310872159145248776224876626342583996473721324939388631972554968010610581822842937330681531329614425819603222011013479424679523564342916955148857908657036637681763147364795592921618321743982471501915680722812320496170285289770556083563114824247306127801544173871092718796112790220225235338327699008843996400398675589815275770224021168627158509287245417735493588948590321822855371826445370752582306008986132893911708132566837501654521065166681376139254268561673755730059454770234838557523090536919994583157280494950774838388409734186678646208596998482529348232583655789446380292872362506667394662425074506712322232661704163810985347439301455527257269074337693806960928705612681943915426403897060133205552504514136462740946838186301972726695982815486735420221076360124618202467821328400048711996028102090585577492330845288386035072017611005327538863387235426857043907913095229731075098838938018124253850748230216766584496475540902971374747629290254052190132817631752473085248195758710740518463050341208397749301767332336327237216882212443595423393706697280119171883735948964121275989493252057136686328629474932639955494770283166952478326)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [305741993452414526947104919165646280765,329669314647975301553575582612688738368,329669314529122172579159477174830372930,1897364677730074982444230419008730767790094970090116548285075051785881470306982077,1897364677730074970921680731260993674107927687989054822236544126426944757420890305,303082807254490927555939815480187164866,265865153430296107435435792142007015634,449627244428673158700793720414178192030127443941931427356066234809925627287768,303082807343625027203054713208815491289,269067414138786363810140929094094298346207532035600666391557084819379169628259500283140319,33103031866897103244466148121745632,250568888887314100217177095654399383778,2814859607020515796908202152946818590284034,33103021963376936535383138090883331,33103358707247467275141150144633092,303084186616800300898129499820508059909,2330413837281566153416450077927207565924614,54886138235922016442944030897859263882244684549224109429363671299191740681,3008973258641561008740369225855333248618139918147572869053173502562512394279983370,329669314529129426429441286899326523660,319035490562834385329197367881184057614,2613538739664453407961723005173997232986383,96427856828204257199076432473117697052093971073859803851790609,54886138235922016442944030897859187653677420016591800928472986763980708114,2931723717389609693915447040275,319035490404365970009328777488805927189,2177945402286018432688543975636191039461655,33103121025177776121423600707836186,21410109347354536209678390002103266839872149789,9833206840563960543671596238083313688373677605610446756136,59181749084542920759593,369546153927247477845391475772064569643,266530741181952592657873546902841465135,329669314608361220296425406007764064560,2493744722890731032029648786650718707030332,39593719908333662588642293865257277,32534896568662920305550336010492229,319035490562834385329215309711926106438,266530984848191792720145801640689310025,484816298871379403258829147,41216391921715632874477552747845981,329669314529122172579303636350887532894,84415795508103302067770441191859722600,23774777711731887818994642081535272521836894569,111665456140073215790834787913652476271,659906788926341236348097691335630654318308264335308391921072904565,319035490562834385624309244263517919608,704335413445269385480896991071701911353748679227228547414304758145,319035490404367177754430598042698652034,266530984729330208644662908564816796037,44285055853835738446304937720116098079635450452907999827426760630659979669,362783177554622367744799686685739132378671780930109252913808844149014181452213,2183421828038646466969982129894909867989435,199442161041416233356058983692615108586450316675131157322860841868922375558891198661269990,366887697935680064541536911269021915623,362783177554622367744799686685739489288612230478405279337384637680568580446708,493813060481661853767118706695984089159429025168038383421523736752945293215904173065009187280224922324092981656787455]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 2959679807771706202959562918288095075822992641381307600999212646558360080536451169726714445215997779485944167765840117925168834613006128454949132955100685020841551859455087963536450844217592393220518648285743021842069236212767772102719798051866615018710402796865135626692958270986878733600461713393198114556650648920810828750891671908774008962881819135680770069419212361898081798060245401619643022197438394120609198401944803231226817567317397200441366758803969249228508327429518963383577403937120471779953861909083621965656564858904750804002975127811541923035148959157999429384268420939772253631208255021435714493125980324453063470786437960983630444129680576097371893347448174307867585882568244933058584396082717898771176037889891448389970227382667163645779108074799448544111407621023849630967442048118157360683960075053291280472421754097969243692443922404329803650038794758133631695144928546720665642579120913388679855413458513874038408916993078922490465516618373810231779098270890783424452523665238796314229298165058686813468303525200869488729436126457588631126988002639625565866920725181577565316643967485166613357706962897939015392134321929054554258146542930972187472686300660897576332567686273117355029837922865808502209181401108888851705111042540355220610827411389402720766837760538667540708343401258349061143125379841440562787395403319971381113462560617230431455956969172136646974935591685789953603880030098261747687570195787000554983519817726229511511460522179711450962979553605206639494414946603731064551599274541497273762269824537882910132174570217851300073996723550477695551682379109028814196845417753816172852479488765457796338420472484265712727288009459041948684519479788372097099247449602517378973760852242541853341622688920420643023243106473449940530033615432099943553141864788257807048597984404561777845019472900070834907632688393972868078408109215395205715468558349906176114163171130956007305721083962983765579103536071549775781964899051281052260077342831449538568478652591550676156325510334829806749537041165198519612432858433584980102652898367199436782187562203085054428467414941578796658873321413057796015949275114594851398470064327811458877073519597641871720343851768136753009330453085763192937543665736971959216663414642732940684207870234917616730444459099758435396445503314957199061391047444918160894316476163862397239674643275931482238340313160634566389454326843290184558968730553659985223167457200517222197649766372953892176306253401206674459235379182014221279680150218921988402201868530618603079777974713958735881033345987610135394719431407924850584893601223588514591848751055225468540175174690715589299919893102504422066663906689717419485377019430229558843861661083882815054551804010311068483100261371621116648275015200948573060477333075561084190353214689100548409248407029721818169013837034883148389042399620099855627735378459705487497082738803093672866440005529122496003796741214615746321916688109131753064868281253555107563313972417117143255304735086948930451238818353483138611341692163662153498001697238820436821710861659802865)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [329669314529118546244638725419421932065,3971604241645385117933263690279,40891873363221060363568485299296823,284474345371284931869932608795559991931,319035490562834385329215382279693540023,199442161011764410708046578579414006179253384299243134774428054014108477426868009650199236,266530984729318118058103030582377716428,266530984808558369830563514467668728527,32534896542061386969449094627990224,3763488853013401885057635490522,311059148824477897920256305072309934811,1633830183008374052521201157047542441034600079996526998140859203426703812572014451993352444885,35374988582856454362684822456015853,1633830183008374052521201157047542441034600078899910082967587205881046190439503738851962231792,30506011840789485172546683957713905,23061153915227959596245716825670963040161471479,2106494643147442127026458212879522749503754516373282532949191708449796516830331520762614225919]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 326230759057221027946885918092466977332601657323185260627737723749539102726401118888571785085685792743895190423985452909268340510393509972966678042497534549315286525985832393713550939559224621679143727423522897838457679189436473076956745219326756175709521360872313182254383194108898381758866848390996491542309969357912431431728694613526603386097769522880497432794665646780102662223605213790649618439535693019127196808595442287239322550985394784976826739887848759516030671282652767636946628410466645981213170200907797492265927421394244146695987027207632588126661222663082424332381235558651576213903620473981567676282962652687989075655660876597101112366937300184507186143535500878933499375118114319583891051198518302135845805607444976082281365860992726242475379003823759147947477330653302107832261695885523782051511974375246105662840721292814156356651934356700892626439073637554224588630165911934555067623720258121433736144220812762415817899738933551668851536926769099654586420791745896197553620156931644374658896804846355833080758584715840406082944316967994322428314036707304099171434098547911393645588938581338136320209649330424833168708336814822033717057335855865186022789757099879599093382210717473138204541375442563871480986938287198088204594535210668378669792108124232738787596344094603663605251783232761376296597692076090887429046456900645024658070053564118692915118733214902534608780756898273013838819626750421465872279766654412632544800304048852717225701198497083217973502599995873956177109615036442515705824263342851648555873409878191787525754742923010731907504287245730487926214103962473625198896962558730222519789138612271784772350856955649634572091117192382011650023044247435129220500692596573971153460155635358467761899765079647953713082189572705983403666651585490011499452294293207210763535989448337387697654165197930657938782870908545071189058513278838540104961637636398532672266586677964379724962620132752032363213545439035595890028340135296925661691551291839477938723781354575307573391286890718559871237888295427651006881366394496390825606774161640935548774979923558692256047547134766189303906553209213992236294693582046538419097683631008548557821857530440606226606134901350185961339480547934157062389211142304653215292394066306904538284094569668653180238281896226684216700387371539018959003793807624667786813297853600719147756576036121587870772564689198793263694609345095474092155908351337448119243627185481857603025503133495842604015422018217746722491974563953006814587007260934751435351353101686163225924449521056731735096345725457009893991400083573590360523940738593055306034994132089268365850372725896906338189076227155131066364225300443354465954059149687616664823747159280781911542025358827316685898736459595395762305948084235042015949095541724479966591573086600430508945108377612820077784445144339344298721779052911080834742444459173086909)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [2773090875319465704250602134601,199442161011764410708154438116155083134106454943836680049754297592901146293856143491046492,4318229863412426215777121901662,24345966920381397791509592111744873801178391599970937654768572542199271928567104117855,24345966920381397791509592111744873801178391599970937654768572542199271928567104117856,284473939554712459540521088403316808802,11280520173231379643402818738217885603405115349482460290147,329669314529122172579159477174830373993,421297580709975169499183928924193030675814669270440458336650927284,305741587804228498985678439147578465487,561538715686387746282469003112082341394496718327471177368285837191641445868285180939403218163109462433282552890924249,329669314608361219262975359322131274972,265862476033365629314187964871353048285,2700651025433954389870162534752951322811615,265862475864992484459050771678291827937,265862475865002155865751830288581270754,249905248999747462533502454780260031718,284473939723092857803506472717915659540,704356304694294483978932868381541370200069110712205907944295374102,85978444024080735532254387387434959757260232686097420763012375,1400899021321301292185861663268264329812753210862214424,1406949638189059655579381643424062811024140587852111309,2773090872810276149267370614227,33087976937207534473115349406523286604600112453373317692432166011983630163537987902932,28272977362750935867430173183246957057059106330284377674435214334568701397,364892720602487060701889076130604981719,303082807343626236719224161600209690072,33270102144043340589726110244429946364190327015661142315850766835906684868153615850969,2232718760050712961885449567397753485779886044601560910931715131508359088990578161866934590938,311057201673539447808402394296527494619,1897364678614064741185949868845091791013501089301309767210312360925414124457303516,30113265194176531092157708562992470089608949670470964576948844400446917731328757079517,1897364678614064744479771664539309011091653627590830636299947743426478085251800542,4318235910993219520095706062305,291120890849837898483458203660253339107,34725872237705680033803085018439141,60362088574054774087142,28272977362750935867430173183246957057059025200645963067753518545563557351,44708913589680401160917311632050324460531726960444236720390956301497609510364434780579313746201960333536465239592128653827583]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 29722474683535872001950847803493870601575858025159228891564574605151333827528903399908509091256131928084677104054747700974442553313955805095256457325450755830370019969633718900877354712874356786767418439010731000573043626746615700581972367959335158002144451220791845271887204437612938825797120753351550126488729218227611082401338334840743764918469990126049895437211570865822780732269056610713932638299300354406921978530202206213520187374661066635158215124167247508978210963259645454581664051569759164636163796979373169994707589457779058718888123687407896606545167745118773992889584292878665567087852583906972834364613950815561199329339501780088033909642996128839154430169129978554506584326340063223838219325403552538063672742197193695875477578205725173064520487521523775166587332156174052953391544225282213631349134490339358351304200576028785726466142264147268527075437832961015456333381958882659772904969659496911495919466385263350798980428020007956345392385196808025784198449408684235638220681620082578249822145290570270075195043163002392487366074758755109550105359410258363854195930379078500999135290519769529994229569914958752222144656653552044003963605162706978553975772745988590076416468507357251922926115785249829951711602597634320115682540610070689644985776385751696500108770381307831502712446878452666079714652205000256434705431026633233401751082641826481649116562021329875050045362940140856156097387313972104090511243579804296896044838621617520935199239150864490203265086972556391329010723767671507891438421837693017895567295972007123016437844888253643345632257747818183548671374771253821366536619447250384916324290965231762440364996371585420303092911361018911516656773740521466137022586269053894753318553301395240019636694653997704650743869450777525992558844009469171813905249767638580597156044914840152170933166517655037445061664325503435402692381570700267121767182559238611913906366846731717028506963213072709425158219777002116374936387073565592995012273271879968278811979268606988219713132602338924970378066463481630022110833783910799736421430575139461980179851770926805163925986854337790312213389521658882491678182501948794232425013100732713859899633261738101022139872229258337739726059839419718595417041586180884109762593369801520704647921897175212809454610664458227135541170385265912006486882627660637334576871793910092868641700704586843501851740543133490223089925562119992840650524823196929351128142466965882421711282429350790598622238997431793658091484654365215076768065217761437880892991938041285715484396235826644443224160348366888182309877526166791473439896368521212293669425086165374217500476525648976031190257749582348427971160359369988095000115560944471088879136940941189339914153093971751965791130176498181490256834732283431130145681227262159444654191902341020790291496998859431713351199649191559169075419411415500295490047418320274875703181313131632940461307474454077929333206632842127851790024642427663125619853154112803184108)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [238730696688137555438591411857213500291016958446822127015778783374612702739566116121091609,2330412510568539635707036219505654175768151,231611899137027996334058340464189851316907564107925913419680066199143311744601,24345966920381397791509592111744873801178391599970937654768572542199271928567104118362,9144400007774111762232173058741015542793510492,3723877189607530601369071558237,329669314529127011234061146660040875618,2613538738690739283408006592042623638183523,32454083900935960995010528359751268,196739374175572056661589379931584077413,196739374155765016032969254536692899430,36997412991305311526385071369231975,40242836246230291235576752327106152,2700651025433954389870162516775928692481648,32453915531416259787036344963309170,9833206840563960543671596400372297449095829897506893897331,914763418078921338221992896317231580028532,1436887038174335020766801125897083559792936564592483957,8367578919029053245223596738421833359833041807247312234728499282245997104059333489663606906489898442116570742,2177967336576467142736480053501428396203639,369546153927247477697781494385369194104,319035490404372015081148708402098085497,272548676764003046442495379168511941077163080331861988427934232692487663766774349782589105,305741587804222453913786450638637768374,312388944717829404946760612842339770057,3253526151110772820056969375517423875241424977295283709288437851573669618405351116,238730696688137555438591411858820610010701698252028422201161546934202421690823168487857870,2384862338085251070052857511162795695742672,1784570845257163089039927830685514138635567977457536863838293180346595728868774474588631867089,35374939041075038335547141483830994,28272963882777602292110275849739413547243769511712166404148973782763577043,231611899137027996334107416245938556172634212118469753896150630503703059635924,30113265194176531038237815429558446033380257639114742041204972726997041031895736393429,32454083905771664201411451020648152,329669314529093158359488726065778826969,35569520192866844155612,291385508555258670204362462,127329988116211334238998767869312914375680541309763028797090558755121411935495001773448927,15543211439967203873116557554505420273969934930121686048815811366159722173043248209633,127329988116211334238998767869312914375680541309763018827880590368252365156942049670864612,127329988116211334239133587350511430487043958293522824126544647959526372938929141006737125,18290432082335440583759269592926557971009237789399905831564040934268422955488259707674252045459175,127329988116211334128678685855195259248293928322068600309814739684718127117605720277130984,127329988116211335232958101341685391678073289228639470191615464103758739160322470331293417,127329988116211334239133587350511405967120419784278292136434278065539491589051995589713642,15543211439967204007932746739300853437221697828020477566651629977192350136819941646059,127329988116211334128570826320663893761757939773208827673980099469034640672187518787526380,15543211447205755603403345697598392830030168119785957755542787730362198666864604225261,15543211439967203886596529280897466687644245562907662348394161763598940849288908381934,15543211439967204007932746739300853437221697828028452934626339472429772979181623713519,127329988116211334239133587350511430487045419884406692631165222226283210714197039434440432,265862476172035466486101672482417680117,40242836246227191659959081292308215,12848825784180769315352295140134624836052379544942419451642,22718210291474798481321865488080636,231611899137008245859996619152226780052799772208570399149516749955255748796160,319035490562834385624363305055258943234,127329988116211334238998781035157423483319627710282462575958135197030350036497496894086915,1043087262648003250086761491705458185042308728401074832309936015552654938362163241157011185413,246687868470694142706955950193940901105361932872655793337299465546193237085136555564605192,32291636445128713828308099138690825,30506011840787271275027462660726538,8544970855612624838860385596076321880052490595778157403175276708355540556042344850489089473388299,265862476152228425857535588083494821645,44786066243360679582249762930859790,75759287197362328808379540491309529902512723665335283187212148785421561992954218854716240447743759737673432440594,127329988116211334128570826320663893761757939639355352498240609953407027922716108557655827,253650393780431155917987207803965174605826644649659322835256537141431415167698075581423380,1376997623187579777367508482604147636084280316687556413,11476452126674272593996964937628350266907288466575203245897,28272936906373076887206611971429319749621925727115470721070642590934114124,3723874771756197647671709310798,311059148873996708417491174681941253967,303083537391520052411056219294296973137,24016086405475827249955857102020435,45516262685145087701931323194089301,34725515690420118009519416777514839,2177945404639055260999187096408658641690457,127329988116211334128678685855194989517105383672549568152423906871433667184933685829312347,41216391921714452571104806896017244,1897364677730371583001209860569849026575474797959226922774053562503896025595912029,1897364677730371579708593758807395471909899213093857656560166687902984996181778270,1897364677730371583001210154808992872826135602761856135633416817301807484847529823,1897364677730371583001209811494066546495379540300899829128160622163927515714297696,1897364677730371579709397473064736677961539321666774806746896232938452541982121825,1897364677730371583001210056729278257409248667827646398013629065702503665096990562,231611899137027996334499735104400223720373948957420233047157027718982061793123,4892628003063159413461057773412,231611899163991234010666937596536131858823760122329723153677268055992618721125,231611899163991234010323622675325681254285018237184077812100754898941416841062,28272936906374684364725226518467978230470334952788493554995356951040761703,1897364678393127955209176166164522526792493716989434555005506946081977762331500392,231611899137008245859996619148572401538606956055613224067614408251993749987178,231611899137027997941535859078005916149270975508320455357111620805594647633771,231611899137027997138066836948510778378289929337739154096010123914198229983084,70000468039519685412098819386717483315426102277404090654929243414251484848386425920477128427863285613,573443287033271276994103531954644818668666904253355339340282946620543251278144546890335320544816631652206,231611899163991234010323622675325681254285018237184077812100754898941416841071,253650393780435679377864713129393429598234880864515600132038216607176432700042620227297136,217843120758933755019660814867558015521510482240807207300706220651315619857789873658797937,15687197882306831420843955501775983958764734802329194207471781100149531582413484659721279994601330,197950191302535052107012309582172922288829117115977322734177254043576978529630209188568947,1955681867269282152367611102857095822914108543221879006756952795300129098056140834197192843124,217843120758926516467930541244254850125762458400140667309699179665079555565215203291832181,253650393780438393254848369647032943508617105222562959506661722686547829821456530104917878,238730696688137555438591413503119890203002363587563735030424316627766870720895497429065591,217843120758926516467930541244254850110794124006006892347186590529607563948654056169807736,246701467190004048531367441480759903885733632912306656265426000375008961501773322772815737,8544970855613171207055727391130747829743229174776103953140068511021372405732797180239696682819450,2249015047861388850575597132905028511141881529166659054307754163944368742827581209717712101243,30113265194176531078677735430284405725746155678976913781211610568986970508465134903164,30113265194176530970805038067835576113401921098116759805251886517650893562782660697981,250666454361979673401983479317034213243107362872091258962659913603608607783080910201036670,217843120758928327265477815670897560181450965500394156805673159168172809888061848619065215,239228019924547342080477158434173393432916706397880300411989501306294999965512701567311744,2204200256382030156677691327760022191525165487090237803422809165217397750793891447980367028097,231612120127717411798763073981939910982385405969885169757299028068435881369474,15687197882306952941403955357545205911823822324375536128807450926241103909166024815964368233045891,8544970857602585569518733784334637450574200475890136772966778965881726471374294369520811967520644,1784570845257140856958794265975992813006470257179682930843729333387047833847134282464407068549,253650393780438393254848364712126209589255046029922712121114962971197003348460421029306246,30113265194176531078677734827388349100040617267949823346135626345261472792672075259783,247185191707103929348814748342363516096713574301677988575064187787911050604118414996283274,289791500624486714044802158846227357579,8544970855611896234256185900458580977668250813044338481221889225875875016677501580232752640827277,720790459680642253541233544292772257529496264359018745774091804562,319035490404367177754430670610466086803,4152034207104778348984174285201518258336846597023746685395813617737623,217843120758928327265477815670897535655536000939665044719158431688419976739725193985400730,210880595449189504030056657193447365188925077301808328912173791881158748186826339357564827,147223221188736813281731442523998136799616640230173329932059882566548527035243663385141148,36998056722544477115159205841739677,70000401249181605405031633764012295656071244128155945539403172774763005099734358629551583482150920105,43833805884011015839658,32454242362096692441856261956837291,1043087263133774232807358239323369532570160321848129782197061714806027491714341854200793145269,43833805813633681727420,147720544425153838475751917878856031814170040510816185573751516308389397067326318408998847,265869696888132241756820192842828226498,201066786019540246899481453098141850703695652023412660935412597563688530773173703867035838780678246547137254425503904842591084501,201066785999354104495660231685478181787603312093721975391621092087481399519605398402374105288739341269011851124210266883896745960,55793011919144048360494103209205592492217411828902931059105576703428069161990720120052935007577351112090083735188071727633240813261609046315750674459849525590859775]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 2801321183286506235060709857718432777898774817966492617014754917587650809014501451431973177241965778781286860006428390190379985363655199017343272577796112145159479182218159258223236972033995258872540907025851774193288942393006357338357343441318536841100275810770984360407610201200268560157581743883957945229779017554918517505138687967160662073906326225593785932543922299120217032279602653757159428609231811500314179933113557614616642752632163276310939177159854221267420497288830741641826013723046916375150676329011251328320760291507619032399367015897246180439183094367707000415671275941998546081023785114870187907158171331201631836115569593491491238311672085115576854674397414883829463430530580653549840942999768152183706298387850645494129483588706578271606341508603038815642641373802354497494102842492160217858487076179086068123150283839330847437668788521043986646161877025233276694011460145083469645353661886685213401673808900297093696775835069167358043850650727115932427802678054411110981674472045638331469580180705741045398073102234022673829767613188067403013691806291061953715292290723213840326940234017713565841406105101609729816745156150399267896187229173849317692638996436651134822792354150328315237380436411641419710301750517514648402789350179128463481366634248653512076394707046352965745018562013434623829143647582818692284513711451427181201132343606520947889116390384246831088759645355461440231844836244506806399877225669775541321702583007386879314647308771404828802928616477969435436643304454734153614683099360217502817385250840468928992022321013958248816741929710077687262214652001017158029745138158372244422592455140749293409256591735373834722064400117260844434655284082147896262073611717063161443577492220614649582556970105439110340869895758446061908772542737235650936031199718867961069507834904501318885239225495380405256635019207944335169387280645450661110790108112799454478922246125321193087398061090187535805217743782001111659847682975761146681758768676242767742773756297626998065333894405202523723573174833294458701959086820840094727816150561953623151659455528866635022196583983488944472242675163206397672144797137576460574690203603202054429921305841884831820735301276909250290736558152547964247283113783739307599917743028000926270246368996179571929455708954093062760289389829850195042477209627570397018565732127960228368843195729095820891605012331278425638514116104331260215860063441754453044676682170990393171415069222252308300979962565473582003202806095112300579482790649086847773428907581457764093208685019474819939037980566773784334042327141832963923461294647749324130726219790977412490610472773555051438199548774472684159573402575854445467855277940550451086159235890116034653204483161385699567515116963783193040639380391037481090058879357294792931323423114317605476801633213262225281826454910656725790474002593910598557253997503770039726210731335828366404399113020537348288977541134678495485823951189920781444008177125503543167991707727228451897511952931193226806973335895949941157760566540386192655863339366558431368752510963973038305587228467185085118536691514039094661483444691357440163735207337342600835921049650148580551352931279138422712611186396910453740147224976218886293644831436825637882905066988648978840310067288759456572672280254367832833552775547031043739477865845454249875631117269723628919273279474230029433696877381394262225462703048998194144044053993731183864785703372802912325741378823513287930522067351978668051485536517304548060328928918015199123994669893845873769994332424356)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [12163028091203491770137435812007010148432116416227812286557,147720544425146599924048604202220017043248349291086556697293318284857639749514879656108131,9913357925833121354354531275025685558568899235712574082348005027277326476691583091264459437613185,665274188828057027666088304123505445258165520317972763227219226588091166954400194399977592341669529886902,9913357925833121391427905130430083051833878662521461116200691761558155172011397102601871181324476,5449926154879443170640595387379756607554891942444832876375341394269257076808783374668108573464423904512680332,72302984794265108677006619405771719741168404971174030228618793120385964343970386128375663275185861009581606543793,179014019652245310169944195466883514771279177191172032874690959130810691135118141824167677185078416987186278429841917403591005251211653915135]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1091271254518022931332693227619597747293426231851220608630680825137548309408863409760647827404744890138232895325718121040918525891786464692959504957755875140743297559841586236344639749049171363447469302292683905304902260818049558111788561435188993791281551105008674318786958180170240312806203518741574434329155091154176873379728427610717852425326282466706626142119528362994595599466313163210178629581952317611517373755976158621601187253722096790150574685249201715842823805335417461705718138020435389143968709573497201698854471442937090300960871611883856635039809432498944637748609407954292066061985923494297357702517464254623768131766369040006356918472460367490876286023800510775954419449186066047421653634299035189257750236268011066764433401014460122102999254149542778097466934492687017744211277465728556030238151331208625259811375537315110826392088554523783909232362425674446754884638862659017970370832007393498308050333723414768741601785934391940713025049538083452934124057406858568949530956806945024421339604149433792812190380890404702350894735289550579720293094115644798254671594385608454280656054468992986012066715362486328398987227414734714752999435701556235091597287771315298830414753762859651380248050894221175718918057391196049472221584391954067006918720466345808573100085174997434722253862721684640438574940595058766862470073148237007679560969120354965414671862182389656052014944620663929283965769852166098276742704336658644681999242189864936300364775375671007231743363672989861549207919780050841027232245455308427450672265177668124580044006774992789626128906791421886022798296628047436752837878630724868558598013628117397914666818092092587406612488183099121716672170321909201562263572909201426938405883616505333567381209041508073582548484577071018850338902635876292968204939633466515270089388045638429160396784282731439028536013218773380481523893641688077360268153247495288012567608286650494184729125755315651945050304121842653786730010601349199454381557703208909716694640711404185774853331450477718081337103655774923855412142703350313340012604600675879281296391382521514440028672728421289184090943312269019551980009577317533002839150352751571424880103935293781416418628582224616986397958141741768994581739092961921567250798986617526990291343076751040308419028657809722327317944786912427682215153881134695601926533936376503440114622484488645341876577510931411886020625452543203479816313317280077319645135828078194402859892566346096261918919975426182257403522731164384638731622824075705702919621924535840241092576198981300646301348029942990814284343170626827561217275960445915011766367336996029897840775704008066333956235937603517539197076259851662769129585410219581600272026290141022809202841227198195545539990300153687012016917743870873511251111597248)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [435153233274008634272847347288092203548468695858726356851134036808936486085175,35374939065254882947473826491048563,1784570845257163089039927830695388973809344867839541205927801576915416183998675839637592220297,362233777625087423584090239209493111567,4318192386712018162272706011924,1252389994361004062564640208081472282796822,70000401249180114588782059161455817038899143162025633606014945437993430094729447449571362636981969690,1955681867269282152367611102857095822914108543221655944859788781718559586733477161499219206939,22717160440945213770446130469053218,32454242386275208690022663064134435,265863855375888514799546365916219974437,13350962061768335877405838821045028712494126258887779370141578952331420946661567410714294241207078,573443287033259043337746764746607501294386227988275413115352054462624999532629744775578611470607688246059,573443287033283498711302628650645832326768808850721062965734984579693504751008923593420715636438956352302,573443287033283498711302628650646053182651906148762260877922577444507983186496033045790480837214117929776,35370529410966591820198292367425959355551167381660748564785331415916117459753434165030041188644499721194931624533088073261874,70000401249177129313689790617377758039962504586288371014343357991056802959579200791206630359637795636,296514674215518612866973124969870044456040836522494149472280682158606331700508466363510576322859102335920634909320796107110982453,70000401249177129313689790618813644812621193856307236791008178941217851518919996039081258876997313334,32453915531415669491225988136706871,2249015047861388850573388169646879937127115265823648255005457602996899047531128719911244276537,231611899137023056003908521730229928297262145233766829935737265331532825371452,369546153927241432773427425271039435581,238730696688137555438591418439834429422152864059975925128032058470801065659530634552943423,319035490681695972651595512077492429632,291121134793361161268838020528031343427,70000401253258165552486427905979225282182768178106522535129150825645566600820526571885530355463627591,70000401249181606558506120766521665367867317753696866961800297746733105377644875534493857334163514190,30113265194176531024757842095983126135315820870977887000299425813622432094623917155153,573443834179745264387883237645350322795221100474460664214785882332898541390996091825622285888733649052498,64335976074748216236431675329478884194421759854008827630327742132295588068048163339091397738751590234140174295896,1377016622708908647876320646755112987670075187313124185,1075147476646595197202361017396987325955632632149579761615435592411385785138247754819831753387185172652891,2613538739664532655468526122871554336367518,275035292946051981641096558044930152504399820489566218937449170462016700566572882396193696,3723878398533872701730648236961,319035490404363550976971826721868227490,70000401249177129313689790618813644812621193856307236791008178941217851518927252250366122063508382627,28272936906373076887206615260031011196138797916821701515632103008460350376,37971087509032358454512760732132265,35374929161734568646417228789752746,213864534867648223330552663777680973621792761312529607762853272300845923847710531129975724,2047343430650119926761830786358584415658925,3050500676511659017748449239984,8544979008730430348156594163417661537527600375659679035025542408966215985170057868527223383270322,18174544493511105135300845095658422,8544970855612199805921514082472749508507129276254937458550870811142746788019264765161283300893623,36195396850239912018917531727324277567823499395477240001913035324747089961505967427191085168151069737069199160445085231358906,4418383404570393515745715499904300175138577114009954045081736485152666527085236456156116155214621441213643229928870126525,773481154682872412259094793679738997088579518014832830974311801800,15543211439967204007916290890258619247305010365213193277022608899498065543259897734089,1914941147742533132427571932166105431163011493853784081066730336689923389111964506076601656267,1393938817963615036483325490511579299128268,127329988116211335232958106280609961166517546758005740800523428927784062277321745161003985,329669314529129430118718044039682728914,1393929513367644543281140983476786510963667,1393956765056606642724873572644685364601813,246687868470694142706955950193538872304269332672387449285675919979141142855683536704775126,231611899137008245859996619148572223001973615599500386210388814361762881610711,1393964741803854533537697172403905852875737,1148928048968420821649426850778,573443287033259043337746764749321378304992820070868883791939001886456639805321234412632740971209543492571,573443287033259043337746764749321378304992820070868883791939001886456639643052035927889598715889807631324,573443287033259043337746764749321378304992820070844363863285147664728223895056529156453388886256648299485,573443287033259043337746764749321378304992820070795324005977439221260756790167911013170777487908888749022,573443287033259043337746764749321378304992821878870343012533895645039179750754287220861205980012504785887,5467049101972739200218112238560,1043087262648003240133669832607776740723567640466522281730319422592881918185942642403955549153,435153233274008638290290537650183933765617604644174922724835336202352985646050,319035490642062546810317936560647971811,217843120758933755019660814867558015536478817125584599220246193977650483441209515369309156,1200342631770954089209008567736629050341320994230150117,30505982130228394461267909293122534,30506011840787271275027465076646887,70000401249177129495903945682907613591468917793634389963861684246884944469839791194242890251479655400,3675935692648502328940153177171428236571942632783531085759161408385034152112038889,36997502122987254576058909761741802,2177945404152277425675843727775407912002539,3451286243453205262852281032357484353466002525195542711278671539741676,1393956765137805609408752914510699355710445,64335976079230440251530062174521536435545493336755324365692898037947066664563668895370691405119340763692476244974,38483127561227944616122953702002202468962313683112410284225038773894140537555867992992315647521653307943883482095,1862049827207495637471327133012803588473222374735924966181573888073251905927404170979108725745,217843120758926516467930541244254604890551478772188307282677010344144057286444035781174258,64335976079230440251530062174521536435545493404155191033569497524614604382112745579463552461470771966451501868019,210880595449189504030056657193447169023502958156703546176338184896538278067333895006200820,231611899244871074011775542058595975696678458555495795351503026900535154844661,250666454361979673401983479317034213243103708315040432806050843590669479847487417333851126,217843120758928327265477815670897486591730892286579668640212697311487985039778795491959799,15543211439967203873116557554505390335839555778694615771944606327270126626124602024952,1784570845257163089039927830685515343863636068688491875818558257744214727589232266896191529977,1897364677951416189012571116938311241770994229593572454667106248933420518477407226,231611899137008245859996601192563909711999261619091459003611558981439567963131,1784570845257163089039927830685515343863636068688982519435515285128405590461199125390780015612,1897364677730371566542548333383409866395694909090094934809765944994826851390596093,1897364677730371550085091862694419645618558663298104463016857330705059390352270334,1897364677730371550085091911746250306026162328044742675523944873561181369557066751]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 43022427999789694043408509182569719105647599804723877647781681090562420009802288934585871269077757056208214775520865887467817079717946050373599198788093716070427974329037471203948007129154081254972503005743244130521918992888904264310643526985977584352660357673259400630543838851832870378460697163540071729170476651511340056156008987122237989034175079579079589639689273035177578138157805280959521938112937115687133548009196929558258501021244545354637036028463168921202041107026357815458331375076237599575064815432123528965202576485412150806174591341715337082699743986276932206652826784405688905274700105299593239839803558730615074090634030946465066809381259419278043807834254598262295138521175552614618041770495688252846995942218912024509295450768338944311469246409934648760410920611702998312363201174452405891319282169604140537413165016503758055718605937336367062364979260533107175183487556813986527517908988575782419996639529555554351558860858492571204368719514581656850935511633986875068489702053725421104032609566962495029253450397901443208312962645738510956749085225327443899351930048345956166832292809928263752619247822216104051267160956869305817643862599054073457820288333934076077428761496867544027118537282986085740864683649762883583967500991456913647614713191908689369728476912196912074743151095980014139022141761052352532501175363442339413768232920389277866804475127543383645178694513945963400894371750997909455440118002300036080513381636076809235628412514998946770638823833894394764391861359444530205456552240802774895976598445791341868025744716420761412607682247353602467721391897620271961415721351118021898808807282532224607877992441361877302829796085194471616820358543410567796774535331984808890061271058064960901329339851760102567319182704185603738800829674141332517365467392151363160762810570766839956200232285606344242593939966145917787978597021562706758558396486033942583681814230031399025083154672189267091708693173792596624629660132706593816711809347516737361615323227071688745120950586956307849845385190823649143488750034967192315095019328939910454827543947227878814668272279320875100160489427808026893969267856640667784710317337843178142546487713440206597212406374681856843936874875089493811857746277679437574415717372867478049248029222703351932338839974815786758937214788541673769156301743297346795814524862096918204032775025676802494069575882126637817160691670539298227639127917984495506641818889754135856819504656527782007867504647979475737708906068339394891244290221566961472186427055630475767363291589147992610748914194601498819878178906765132412876800395820361785060198387533778734480521832638066615704431923184961563075147719024138356793162251374334689731092185274118057301419556271796235780753723615009620358495421022227745918588358125734058643734351985666097950145691160341308695329271583598788622232976822139266303856026302927933177951672347469997972016082971028082215148566530193306426239332532421648660891019200822733927392854681848156717653855700465705866065686197724743419107648903776878588144799211207883128253995558010634767699011653618164019376618609703678958178178701973146680941465810746130103700015291082874402483762731930616138707853945041072645733509780405817089513256831073013438148441503696299925173612990685732828044508935134011000118968800)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [1897364678614064741185950114080299847548856024011659881047387040818355122714715136,231611899137008245859996601189640728031375867537698957052432811755235655033857,231611899137008245859996601189640103599621272938780963221493190163296904815618,1784570845257163089039927830685515343863621100354097742043595745155079255597615705749069505540,213864534867648224545556599974222217657842258241517272879126154328616413495293512409162757,1897364678614064741186753877341573188937287809860459675208011397113157978383983622,1897364678393127955209176166164518872235442890832825484992567818146384269464314887,1897364677730371550085091862664483707491993910316347654268833456422356010712704008,1897364677730371566542548333383409866484985002170149187622555441984922830076650505,1897364677730371550085092206009343049124554915898884047593042119332465105495925770,231611899137008245859996619148572401538606955812115350755753104320104623514636,231611899137008245859996619149303776778137966128665156172222879984054757237773,1897364677730425506181937322523464594463107243166137119385445796863972304205915150,217843120758933755019660814867557770301267836873200484598625106662884045540846409108431888,272548676764003047105063028460406064640961878195944545554467526627439560760097369066316817,250666454361979673622960682174937230282043422213087364806999948866089040340404287304115218,217843120758931041142569315269227579417121206410421024593966299351333117780389901516678163,1784570845257163089039927830685515343863621096334165330888697556636619448560116277056668967956,1784570845257163089039927965504995336906447132184720426607886955460862176453041749647824528405,18290432082335440583759269592926557971009237759461775452374506891194391889747027319419686340797462,2582558973801226300168612530026465100152651288864027836516662460542039577061041773048154186861401848420731429268327244824,127329988116211334239133587350511160755856144484068993692438145720281625023797282587812889,253650393780438393254848369647032943508613450665512133350052652673608701885863037237732378,15543211439967204007932746739300823499091318627598727979146318321004878251497934562332,250666454361979673401916059704311648789147458723924853746067161233993649303478073899361309,65839483690659198104698402090317094161271583195338519872278732361554069503469398431010747710978308532173197812766,217843120758928327265477815670897560151516853849244869840870000526328798739256660304864288,15543211439967203886596529280652213523578237094128684401852542682531744895792579093537,15543211439967204007932746739300823499091318692932942427966503305972802878397431161890,1897364678614064741185949868845088136456450263144700697197373232989820631590118435,36195638942324049422237930294173589411137797427057750424634793537964473969294040441942664842808011022287707285032158072251428,573443287033295720927342849722229193537113963357121616660879178146631661421704342228955882177930254099493,276527262655281340242130827043778664963382200365442268659069191620814238763274648137770022,213864534867648223330552663776073986525698726079919495155581167656803774983470703075402791,217843120758933755019660814867557892921867212969595089470086595998086520914551301607007272,1784570845257185325645736168988541635608163106869325403920133443754648108612451941729155163177,216848474286108753981167064341051004810658449967158561408057872525675714635231052561916970,1043087262648003248276626512062220475746622586707912423119716096726943248866167403709616104492,2249015047861388850573388169646879535269995573590645040329565310573514838457949377553142129709,1784570845257163089039927830695388973809314929708359249457637612180401715368715438054183543856,253650393780431155917987212740478846569441116557516044350698982076699884132844172760065075,1784659369096823098941057732058866936574276915169981482434042183855471039210649917652434691124,127329988116215858582448096809536298423139961624436029002682848446751208067294376143365173,36749967911704657667127,3179419213998890433591913802399381197575379064134974270518378338667625219975816248,175391615838873209389091209369578006267058484159547,8037046348957421643639941297002186639837215414244712163563479998417195172062677727235369943652263027915629628,304678823657541190314665021,173312598954901592187634642730630947008356234795448248867292726398076708913694925648223572266939327245192140260703267768022606910,1393956765056725498267566584395186809349202,329669314529129426577015239489002939476,329669314529129426577015239489002939477,12163321420428646029267811769106073980590493262901120377942,265865153390682024259824225280663757942,573443287033259044830445123038902299094549196126152886157051399100353553703143233199306612276475912627323,981119208593131837691764166552029959490446158090920311344783399867518010962109227001291199199454412940413,150928844980883435224394069710913483257177971450125017592206185906393153337355559883591386734180967575,238730696688137555438591418439834429422152863836914027964018476901289742995857936579306662,1784570845257163089039927830685515343863621096334432939831079924114317877179388057394740733099,7339769014455262096204430724675384356902912546862715842588960061507763621319623186272573338058168948392207540,981119208593131837691764166552029959490437929161989356801994571257187192753763821274221712262329126102197,1043087262648003258227509288738802594781230328018135236415318040640247252289845899278782932236,8807876899425334708145852364226546110003981495690991347431646063274982753499765665704974569492246529386325503]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 6503931389445952885389482916393223107585029216618112325822261381663548806810537372862301797394618704351360167245215005713275584779655694454914493422243618735807958524796387401441812955937147326964250341811615183408562967981474027338143333093826888561911290863431039690416906174130061318679382010122440875204836735011814360328848240848170765870605562945502946509273638308066837841911586023042699456797727430528007631032246715667751506867595923519717469646106877323028026664560073054276115088715714270809349887664507817349005592579872329442093135609575288120781950373741512460873720033679233344391097189714767315875571527150733330980441345463409492267050012699947618451881386544531619243760639957483976382727639386884236098871818059519978885185504997626739850213364067134364372394879969233089170815539488469601687072046783129657634303219051657184484551736180225672213330711582639948651090708030499630978268970742403100848994521803970747064090696008978892754947054724801671776988509734763950872633373507878994865891940353725286941473550774224275296027468368210608924723403612500362901265475166001914265390750395052729490933747601390494600918539775757886111318478703937464039217084070933716467342021176822765164930404390580054604385919330844582801973983679058427679063935323580301607013469916566457011648485876884797211868448486826941294880244688447552951297882190870465651455754091739345630612938161731930192995290900277225882694980715525878682817029295081353198546880003021209661457717157251304520190334978438594398547223675617716175931490151238263102452896553834460867625059389663868798419640630506674347918353303771142348249367355641446453534471982045840466996361244360076517896490245043132417894641644999517081516134575976713206157235619121648694489083807674390584610132540756706296915266750893008836332557256171256342784004975598385352969649331849019398364783473889470127360323000207210881153950417610723748762584087033307978533323549212223210627383255245490621955759892508376715503211050339892642354873100803192012173548066637955651739222549183050805011586712108215228589384056663742056626067878093636704922974070458929148220275437311646923987426704312872524789700320248562567164409085874126677539059330252786152588818776481720717923558480290533998796137565678169035670424173496338205402767953093821157728858354998118033670216000862937982275139969699665291284408809838244953832238760339839532552199801996944675238093438210117765735210256769411210578936126979076439654167990382775728517095466579964422133904507471550177945300368687823574158468469866176759887793684261456507734678739355148701710867191518523038429530434624560589648671845799039260854842444450658130389937369597931904384882611604813900560939956139860315921400921414643813505782360022050830357419678232794002898556586355459830948385225697732475173425498032384965307534582578298871184585151679444858598620528168569686835661263799291762608778495814861998360309105920697764370863098253960654560181945800067432565660021202721497087468415054949949010051066894039400385251886431358934952180808366016580325818477141000788959829885975865473490569970328736420393796396278770786744352491885465250)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [238730696688137555438591420085338986743358906170343617288321317170465494747813774889592324,17363168881202524053937175134742027,127329988116211335232850254972998363620750539663048794302972004307673333495484329259804198,8036992593716510891156586760269700778977774121598890209889238490538597323057455810044385693864879471154701868,127329988116211333797287014840561095834321320309427500193141338096232930021679290709550637,1393964740424581352219520501533697899505203,238730696688137555438591408566606218239384237345718084522386383249070596483828605356877368,170156843362579415745898286431727003194,8036992593716243835732628124923841599338071023893661171258352895178958049065952851036550380637526119500228155,92410021268093851146496558669613668811608917311941246424852028,265865153628366513721258765711646926398,573443287033259049804284719401176820911431823679524530348758933589821639996442454983276290964646718350919,284474345371284930836914951662941382216,4418383404570448568673391974579364297892157976311316006179970897522707447685185325253559056412240500232001489342403454542,167499928735060727756250161887091664466,15543211439967203873116555947076908592752603455097897290573779889264077534510367385175,1393929513367644543281140929404999653664344,32454083908189515840640709906933344,10073619364715694393468985190531856940977008991101751330972374348884662968452195703502001747227372624493946467,981117568155088252920287149913474276659024534573219416741717979889946460210005695484097951926135881737828,1629756111055705063159892434209598231505621665909325731745803269102342239302506329555430024806,75532365822520643423426303082604331922732343860176665071101546,299846661559386112420259436,1393962082049848184701682010412788432184941,36195638942324049477281897077935305689796466656506201862413098364624206322263976203434135493140075397745552731087971817727599,11280364529152876603538307568721428219628953109842461468272,26349344215489843652300409278493324273097008863241456261493660322430262038072497022584,305741587804228498838104548130553210489,1393956765137934369681424258964545398384251,284474345371284930836914940667825104508,265865153430296107435435792142007019133,127329988175509549903241984092185408633274650484622305369822101806291998867984046902224515,1043087262648003257322883483699572254816576578631463502610231228847664643656571290866143471242,1393946130259233273357078550029378903484044,1335428033278114365344765710771460814394579037524114430305173357317529807358777872657994168847383794163128705214669091932022005229908045068773017,3941890051267538864587485062881,53119291171143632603795231646750968477247999286259177241959359118450370275,573443287033259053284940142013418503753218420444966760729540580546645864257277304055802168316930637801189,1043087262648003240133669832630814206456770936899333553916631608186979261730250878026722158311,11419331918341150356619990881261238276879853288,1077387221388805601946925910295703729234494478629363528651986778747397697996203061418574022113669236762346,72155888967029969450566473263146182672183979178259292391990353538427749315104427164428495479027208257147121018603,8544970856110615912168753406491604648703926613820738503050338181015083072805145029253109280941804,18423931272080497463915291712757993561667232843032839061510491729617875532241969599096374124095213,329669314529122172579159477174830376686,1229689863856863688725349509251483377270865578601046342082747993678152421996055591764548663720113064126191,895967897272370861353079922445725629504750066755653574649418124949442351554260746573464016418360286258928,4697647409564209576454361272674747482707367748517437677771207678627678857408902351165555844660452675337856754,47377038210613883042215016519701800300946563046280120031172173390020093687,8544970855612199805921514082472749505895487146416765102830395496023852905818681718430774717851384,8544970855612321141201504410897516753270688104002058525469425282519253194748544629519713764386553,628035312798364737282698534561648101006413449239950287142947351486515271745869741931643276452491101371396169545557756,573443834179745262895913528415989623319970629856567870431142236963297092372641240990859870300462794680172,127329988116211333024237490938629405251189095829060854528162676433588191309790138427615197,539353442940721864714819489131530499773274864395008665661537551952553964088314494435270059458436419028654236113577952,2528848073637208661923556971563821330149351192926417887846817766450771683352851883016553528132265236235030617560539432350218251773951]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 4640102781567074615706070437616696841798079842525913298758531492699676961426976892299244613480167566236298279144416311570708671791047464647695532381358925987570866464933559572461965886876323899762452687823200634579416851026511647786891310376971003203356960325501869936596635392579009536856431869035056308345402699387375781995964316361436118172217604096116583911958214643306162417397817674747560160395984923342092235089242461257429114015924675109114264387648715064020049491535089363839738249140495939167257877537412163958332719459336547464959415322962699135919798585989785033935646729214817895209217133475450772906568278671010452539414485156532371656526884021491432546639356361765252116903668810567117004405138207528643710361980631929454352125231112406938199183260736680853352917449699977507496523274603992080791640074439858220669171731070383198600908081725701488034975884182190162644280774153394730038555759064225885381336017647488803041010392655338696786677727378387860236483118141418723013543595312277807894576322791768199848610262507130823121305305110949341790164934560547817950362095775138595189729195268519995211836700246660981686388768329042562222840378442176118275976101092009897857533672689035341272321746754403467229158631022416215912516016207433591073539747116510155961504721731373596930209976040852491785224936527774775279705337343303326426310381130076727958499005905332393051986116940370470604641371083401126371309097999745940883158131572507665546455735433733243770582393823039359412501932912267937527133383138900007417065947251382720919898440579357643836233978887697449919346598837306214594310013450451619638208341285913623450670590847568977786077356098982615834696563795299829496218800320913568691891553597531440184341337778062991000450555702721969146905725592313407211738511156994142584635902661436055910307985697291612395539913990081610465415464482972119602114903723790201968605571183978205877421928865646070844762693944241129149762117067145569771095448046180153664652439731553028283048847418022261403539869278496795963771813769823359321818222540599810114030721601786407985503210111460650379331079672266967463030133258875435728831428736652874276263612356226994838774887412796808310908339512677037682512558005980163787991658820145592917915841518395298048822489797165670000437609890700511602632334641023300758878836686099241594556071608702287842887262193779792880450131290024500008802998819650268269268611454691915092641359687118055119611203843694907979081157472062369941786967907736620662449388081091037507709599632265625071370324234915698987522526449067441798226683173218223024358986908822319810950824689038229644562751911263875575538323613557047826227360132684196928903702520873687610682484498231093609754796340206133521117986698375841138038305769560152291962128489743099307420426316441342827859586530443373211079133396343216678921310286537262470562833907577535534158550573140150689756734743342291544571903192836645382956719510152819338884701567350563545317146602454796523209237570359089201901398519169201874682711377128179704545058005977621459696548507894475351103753759920582124136254271579115515545196)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [15543211439967203738310240593094409820701793875436604031674350110563167586392066861070,15543211439967203738297072538849298970467517225486574238091533958952775916530576762895,329669314529129426134077164949878614032,15543211439967203738297072538849298970467517225486574238091540003581873989676450294107,1043087262648003257322883483711091590186868102509158784684113402352338909949426849027924797924,361878551803519485985086345620232190401161308682397305598557298066276607338983,30113265194176531092157708562992470090705878779741467575384857464981882526167835617768,7339769014455529151625403902707405614721020803563193100356621817483397429031662568121632398834017476219611638,284473939940949751798028123926252890617,11489339553781850188812008037104767707991822500911904941532035716481679900812760619581030547702187309242232976437419023907803473868884723556545997311]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 362626788488478244105690522647995792199662708931887687371302898473353574125235457972294739555376350410854667568788644704153160872342881199594068347335361121818273178516859157398186997173221387922128536816208759050235942324915701835517147283928821291305742443429353238979556552187450894192281924098454948452789373830987202857878703080003875459240222095309334835427751474815620587549193864444203161245819756110385762266632973251583631802628429139725984628080952322727514467238505093533873561496247089419300350681111940380803885491985434636181228086973836453986760972339939955242127039320718377181248605572349617979724340197017607623914844029934861886313363444878344926616895869093290939102583092481609324310845664239465743070831215077040324053185216011524656469882593303753856600180779902054658724289765087640344699405533652133591898189953883584707679664967280912355699497525335138949035781093450293518895739481639558683587053989866333648807754939916853535440465366457159282373513943907647576971090117122222083161279058596746149598379360763122962609191304970126302521941553221848814675627502486186288410384040687993305465417071236858296425622940835086613532306966999130479979673173125983985792838284076511294991107644124446981985095071058254657482223029299264766809642546916915999445869675447601130608376755037357488582001420483440121539661327278851172838960699225494397056298724579694451611421483439683208869427207475729042212148291468519547009231855717811126038024765689366041363481784671872882560623560024423600441140672164271106144376486299362383778038175191216782869164680270153748810061432584534346108876680869297554406174645727442143933595631840275853418175937885266550387959377798238039472684003697635220373470890509277447004310410432675506645352467758421354490889896785713811488616445976489245678125870185289523093479432940703849300051313305792052026072895992368677419195282703526164497405005989725683461635819206966424803455505665782961933063352843422549256076146974178531159252771793987936349468811780990255294145503037676345511115921569477142501124334785733697978864617921164260593689665706486081482295578608411946273489900005431787250026225799614095717311572060623998846426687480910573376920358913438276989217382422917324254129570608442115182277006657845694595587040089811686379275774908584579627074094298490690836397029540828651774708916287105384616555982817693946951940646730721008746335809680812544344428631759053159890646409839859130338743345175193486425799737803794502635335261027211660268334933871088857448708791723934063259584891780239405223284401233266473633762458274570747840552257564967453522796676791802579989628243404966616948913268873809912400677257421934687553183735388869494308658810847818224532386044710013593741532616237037222687805912474075601021013432160659915277241823121916256141382423903270438721784)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [315253780981586047818986477386163065343513324630041008428602084875056378598532039144546762577509005978988128757721827,127329988116211335122422300257701610130225249429107238204895831661961643679347996532779760,198944837775354621967760306910351174946911834495901297949242754463383889566400629021616885,1043087262648003240133669832607772321104471573051029318712058180327996980652312182338053319438,1043087262648003240133669832607772321104444629902835844369988209634512152698956139362378689295,627198528211034356085397528349781775632100701730165549516987582074122051961715858128419773207933760940816,1043087262648003240133669832607772321104444629902835871599889858967442609715278340720284510994,1175935990044596387671970887089050623771903848552654685566388428710432697767438840440731627733099785333523,38483127561227944616127037720723238018343140142086911290619238413478639236070233340161216340656864339781394475796,734706275835568958192154757817067100981939685597551335818210946923641828141888741412383578627622408661782,8544970855612442691399755209655132418565913852776321261770561506178531600687854829198571408042775,102809329035657172888050779697796927042454254601196348495229769243227897868253498463052887021234268952,842214023460103560298911987284352426331786899197557820056335851799262148221477384588507984268421538884377,573443560773404663526481775131619741847681166758373239937112824392997809277931319783907292944319358544666,70000401277702596843356142662351137958479358180283328830926452648368074316354621005543797715783232283,1897364677730317633485177573534174022181318045213754707234634037242187804704254753,72154567911826612022909941704466321891681010425475968343249920222868541676687046098980820563981253008285659310897,21156323123231199712300075401328690393266742967293550711837291166589041439386355212753646418541195024169155797708543453408060,33055380998487433756127516657145590242784257184397899510347487765087976857456323413762312691720674362155980401180748688763716,492563560582510139884865196660129911116524660248734547126563384306726622009562717135604165042266783343981009100188506,2024941090464595381084190603014123209271088548411444053593272029611670721057368916631497485160,9119523940463557589208459678371319720272188511725128097939049484789339005643956519448263048516437314354916253,173312598944808520985283614207852047894212702924892210009190566699885404422540203723560472079426297913741537123151883497174576034,4327601182293808884495346699040634503792649507961730068993660594401206324858409130742853872764908690405007323021103442859,491332247888870572664539062297847804761526305496859993486762243017036501860530778238806224537759625082368311831931824,4697647407376858706905198193894485048516956270657701579180788301430308701957890951342071471528199114704661443,18172387884201306609551657673930548747291224063864054160404849129340707603356982014202002787517556164992525809517361433817472976927435728,3032734710344452681219184110277260388871121,573443287033295720927342849722229193537123836786518829003810525131648297023555560531088647463176623369171,173312599015423074456885231010161850399428891620329532189497545027813282965606274681038907115143751982219213007403408697841527774,9809162824706284724008665942283490872871156712477878135775,173312599015423074456775100520897379487783093031645569295178810035583968634022327184698372156071562796473534020630293954825399284,2330410515996379212601471526582387998829557,231611899137016473382783171300525360782283365292161749216749336960447296318455,22533420229974369508697387492142735817973702963079145610980280496418784384534787332701797864486044827279569238444577509370718836138028031]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 20469125046096382898918810611890604999275661224495467989237918774134056222049182844283841410709087731236819935672994673401297118545982980220078012876983409412590428344490978479099311086208804748700073550430952115002481376236256624752046122248964782162858354270068803268217371596492410602935442529263782068108008584054740663234557068387623889087661491912622569574032436719004528754208097762713581941884101981813166220362829769366444053673601618314136512579650027268318566432074290094682335022198074246013158936410469796550623375732321398458267651228554917928981913978812130516722046407175509177786312987945394239479194497577184740138799943666200398109431821923631176690626158160401761303670230656843247018473983923139956570423188277842023829083887399083258060672520710305284238022927061595486552214183546282380171379526423226735863446821094466489634564334993169364219852807693698079533908086238634258622361544225488330614801355396100629165136846754281006552042715414887965720136909901746468826471868165530539220606461517843014733181049372110689200250378096517679703646895231563808663678041688297359359910350046494493609902953984563024138678396524652341678291596267388712315019889020340455224187959509334410338631328028747166551086690798087925648372936599721417026576016565048581946950761406721728005807346976903603898230968874575725136543417311474045062257983911971068944872770004598242930395359901927467947082439232101852188243018367876412001198133302755181509926059171002754459276221043795401555871833539105555960092387752181146278120713349462733311833643034545656926593495791696632370067612291582500920335125836739197590144648424403405111394336203545877621669122572060694588457989456225025469059191789114597476503990434122615152910659204105729405196767004223023635571830719641478492507120287218664966640170728200386730370091337539025997390358705352345185955254573242977096125283761249150800677518994672764147215356224348185509556294187206725793620009772173569430902233744630899494119657388442611647991856489889594844193418086750864682560361227565032316188212449298008227669018679506240953354210723370913489242398933141223247439037918293728054203091783775033093122241101973044895706566567839422236119437622432726539561641747267812514296092067812922768974910645900963904641908261634602289065372326842072285650323595978778345971051569038810964872642106192047214680542738621756508590411848878492400319445744699999989150873858602179880197506989684009055763119557718678144747686347137742091931171360160804277965075420493338206939056915658716954946496415812631268782028862879336763806338956105430928300316671285678616263716883954504699847577248822511158041631764325428077810713826680257729362419751394438698011370922149795659017885372196465345582347860549610475334741280724240300458254556811523619063537799818469664523632248389802016360929169368323959275815229546726258329607887494075656)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [4697647407376458164511722402403557043791232398212709661377929596873627036437090004846571564899195394533207066,3683346386359690521014219298618700486638333574233575103130622806254744554516786204,780530556026468509372813487252459049017706019601893670125880308488003886939709426096536817427673232341821187974654874975145684726726912985115691,15543211447205755603390179250242304334563724003913493933715171121026454603905875684647,4035080688291776250660489605096363665505055321090411399333315478429112633185675909832345460346560624292008882682447637847,15543211439967203994436315949254772694207057078853324833247153068161140476329758666150,1043087263073065829925304165397466274707995232026952391066446706258940349863199766564210585039,1043087262648003246467375117701178732989499295691365051299508421355138801018509038080382578160,8544970855612989081847081118440647902742669933720851133763150150159757391894596539126264446955007]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 373817247682612330323016342832918312627455083089918267716910139419311282715397996633257423396108893363999250486393567045110727311806294674174838568011100709586874351092806415647680807498406662698474525630189013552413773133594439954936011341437188084844746984597997679337020586337448850150901406331744338917146055895855238749163848045875960232405566582595525584853753768583136426408299624164322815736523026179211568532619729250691002549562527031409618804717173462802499382313585640479954057988165759763977555436658203018114531619553839586484409823654060375160071831390745429818235051379818705039767850419724727824873061895083640304218018589289318386325808587142179077098627237976612727320836886861370536705860742388924254205049339468368037647605028179267747440674242571714007814583402457218969275357749069843801877174924028112432202173380804245927231869608433233261627335843791369500437910395428590211661117053505651403564912551113754453313314443746588349586398443537569062413175679891944817887444596860957782919768255110982524730157692588451178747520160494109087943331741146141391454541745496267508277606160863434696617745312272506028812974085260862879732636650878758033365202774924749537272642991451504657581837415486943403420711526460691953805753279736167867499332031796558632657821765609109164388253498930961616576277862372032507726011565540238563224450656606651884893192919163113767313475382672460462396025618276805850426624619043710164374640705055311186005974665922268346517456864730437550386083218057421371688287280581658765499121326764520815329827698590636773842199521260452411825287256474276293523380478854112051903195163791177537707895661586473631986454753262472487964902821247623636329475587609212957336290078835684174065183655028001184232592832827104561175145801058185762237546284331301088501817210715393860077215431832698070008185203942052939036232609941017633111395084512598970944451781421222301248660769645905123491695133239060105860050071784822874920315781331096432558886002952045479205072763049803021178763267376868268213982718098242352167745816481842203647255157961396852466130146793023516512535928004656203016301518863556845143650408453847384934543633913587394118619282360977255126677718702374431531913678249916447334481732689235269450658738472309117009104702402711726689518500459699722461575080290941784424602936333913110089698781104193154896732838511146660258115131413509229973723276251510542750841637761923571926227738413123227668652558688653955797770649716476476555181355917336802996843672681802825102297670156815903406344987429628294078202876023804807843163028433814905098841746902901114107468678646381066593570434665726089855718321367881149314759661713275936841767812506107607722538866204040267566696)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [1897364677730371550085091862652502315730898098814279081798282658627604589335129971]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 372 s15 11776 (Replay.Compact.unpack 372 11776 710089091798563420900430247151471608102548387315572194127507267828735428968801590424968655213781536618629840901986745657730162773232243348842803059813648659782611929951744729772416711659481377907922459920857692915147070816394312370606800741391786041828266894192958413941506327210010478164682767129513353306987543385695518715213651315797321732251938819707612695482059565362590730781735283356425081332219795979799115407411888432100760146538730393623278263721735814856692375635242463567676645351681858383646180967416181199741367427675876432721666882949411019942092423380665423402953669152482866262363915084688390276481243383233692928901805798557659916942419689567986485623028140479400982744229836950136476192507850871724396752769757735929258551080924018157650986956346086477649276359806968688415545327444808912062854027429180788805513578359492632380413580665444026752468298133781366970483376848246489972644782639154275816274789889631219205650689021186753445991176741521289515370496951310412027986445348185308112215207403629871432375016327756060037924446153045312356468163120763456293265846402280744693287617126421734042061662076770699050480472266961832747572967745177753946435332953210062712969405119195285085460455611971232306530620013799505444158045908224272377100909238766759449010147891511485849249926772281306780910837962467906386798434062833096799869552811418604359295334223298525460620416146627829763950349505599934475922066849233671768887198786403658389925926407716060092095772051427280754068542262294174844237134974888724658060490495450898282008047164536080503747375880367520377547804315715591773227132771046174052418810143984078597818452318865824584689389862218380076836305179120612060649361347715826495764177827338597835799204053456121152855492991931719052357233281598229465904413344619044532392025738348251980228076699400282170360641146193364348245036941277656810423313380762048136381101378531493943717581295045808264464655207423188494002373983887202566282854076353089380)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 119414125935791508070993494973676275320988100400075085039998973320756115603464 := by
  have h := step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))) 12147
  rw [show get s16 12147 = 119414125935791508070993494973676275320988100400075085039998973320756115603464 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 119414125935791508070993494973676275320988100400075085039998973320756115603464)
    (b1 : f 1 = true)
    (b8 : f 8 = false)
    (b13 : f 13 = true)
    (b27 : f 27 = false)
    (b32 : f 32 = true)
    (b38 : f 38 = false)
    (b42 : f 42 = false)
    (b48 : f 48 = false)
    (b49 : f 49 = true)
    (b56 : f 56 = false)
    (b61 : f 61 = true)
    (b65 : f 65 = true)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b96 : f 96 = true)
    (b102 : f 102 = true)
    (b113 : f 113 = true)
    (b120 : f 120 = true)
    (b125 : f 125 = true)
    (b128 : f 128 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 257 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 119414125935791508070993494973676275320988100400075085039998973320756115603464 < 2^257 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 257, (119414125935791508070993494973676275320988100400075085039998973320756115603464 : Nat).testBit z.val → z.val=3 ∨ z.val=16 ∨ z.val=27 ∨ z.val=54 ∨ z.val=65 ∨ z.val=76 ∨ z.val=84 ∨ z.val=96 ∨ z.val=99 ∨ z.val=112 ∨ z.val=123 ∨ z.val=131 ∨ z.val=155 ∨ z.val=173 ∨ z.val=193 ∨ z.val=205 ∨ z.val=227 ∨ z.val=241 ∨ z.val=251 ∨ z.val=256 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b8,b13,b27,b32,b38,b42,b48,b49,b56,b61,b65,b77,b86,b96,b102,b113,b120,b125,b128] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have b42 : total t p u 42 = false := by
    have eq : total t p u 42 = true ↔ (∃ i, q i = (fun h : Fin 6 => (41 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 41 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 41 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j4.mp (eq.mp z))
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
  have b86 : total t p u 86 = true := by
    have eq : total t p u 86 = true ↔ (∃ i, q i = (fun h : Fin 6 => (21 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 21 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 21 (by decide)]
    exact eq.mpr (j8.mpr trivial)
  have b96 : total t p u 96 = true := by
    exact unit27 (f:=total t p u) (x:=slot 31 1) (portPin (p:=p) (d:=u) (t:=t) hp 31 1 (incl (by decide)) (by decide))
  have b102 : total t p u 102 = true := by
    have eq : total t p u 102 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact eq.mpr (j7.mpr trivial)
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b120 : total t p u 120 = true := by
    have eq : total t p u 120 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact eq.mpr (j9.mpr trivial)
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b128 : total t p u 128 = false := by
    have eq : total t p u 128 = true ↔ (∃ i, q i = (fun h : Fin 6 => (63 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 63 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 63 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j6.mp (eq.mp z))
  exact block27 (total t p u) result b1 b8 b13 b27 b32 b38 b42 b48 b49 b56 b61 b65 b77 b86 b96 b102 b113 b120 b125 b128
