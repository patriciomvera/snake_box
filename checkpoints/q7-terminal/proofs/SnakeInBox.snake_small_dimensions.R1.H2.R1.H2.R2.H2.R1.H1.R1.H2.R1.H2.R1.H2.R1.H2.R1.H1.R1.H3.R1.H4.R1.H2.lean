import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 72018481422339) (.fork (leaf 638797008801739530532833755139) (leaf 4210947))) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))) (.fork (.fork (leaf 4309251) (.fork (leaf 4342019) (leaf 4366867))) (.fork (leaf 4374787) (.fork (leaf 4399639) (leaf 643768717489364360317315907589))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4243717) (.fork (leaf 39033266823171) (leaf 21441483431939))) (.fork (leaf 39033669476355) (.fork (leaf 13745036271623) (leaf 40133315338247)))) (.fork (.fork (leaf 13745036271621) (.fork (leaf 40133315338245) (leaf 40133852274697))) (.fork (.fork (leaf 653673445696395303623195672580) (leaf 44535120011273)) (.fork (leaf 4227337) (leaf 14844279480323))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 8, 12, 20, 68] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 36, 40] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 14844413698051) (.fork (leaf 24740152582149) (leaf 24740957921293))) (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799)))) (.fork (.fork (leaf 43432789811215) (.fork (leaf 43433863553039) (leaf 668530540958600925356459376646))) (.fork (.fork (leaf 44535522664463) (leaf 61028197326863)) (.fork (leaf 4260111) (leaf 79716807745551))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 673482905652448238364382035976) (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364))) (.fork (leaf 673482905652448230117843501064) (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)))) (.fork (.fork (leaf 673463561658670717739598970888) (.fork (leaf 4227345) (leaf 4342033))) (.fork (.fork (leaf 4374801) (leaf 46732801155093)) (.fork (leaf 46732801122309) (leaf 683387635040034771392100712452))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 64327134912533) (.fork (leaf 4227349) (leaf 84116464934921))) (.fork (leaf 85216110829595) (.fork (leaf 698225385127853240133640929290) (leaf 4210971)))) (.fork (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 34636696870927))) (.fork (leaf 53328528793625) (.fork (leaf 35736342749201) (leaf 53328528793617))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [4, 28, 76] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18143888220177) (.fork (leaf 53328528777241) (leaf 35736342732817))) (.fork (leaf 53328528777233) (.fork (leaf 53330676293661) (leaf 35736342700049)))) (.fork (.fork (leaf 53328528744465) (.fork (leaf 53330676293657) (leaf 53330676293649))) (.fork (.fork (leaf 54428443107331) (leaf 29140078338053)) (.fork (leaf 727958917284696616160911966214) (leaf 4260135))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4358439) (.fork (leaf 95111044505643) (leaf 95111849812011))) (.fork (leaf 95110776053773) (.fork (leaf 95115071037483) (leaf 95111044505613)))) (.fork (.fork (leaf 95115071070253) (.fork (leaf 95110776004621) (leaf 95111849811981))) (.fork (.fork (leaf 95115071168557) (leaf 95115071037453)) (.fork (leaf 61027123585039) (leaf 96214717030447))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 96214716899343) (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766))) (.fork (leaf 747768376060085868192602603534) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)))) (.fork (.fork (leaf 747768374289135386171611070478) (.fork (leaf 747749031476021552104815771662) (leaf 4358447))) (.fork (.fork (leaf 35737416622125) (leaf 26941189365777)) (.fork (leaf 62125695688749) (leaf 35737416605713))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 62126769446957) (.fork (leaf 62125695672337) (leaf 63225878454323))) (.fork (leaf 762625470141591777869394378772) (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)))) (.fork (.fork (leaf 4227381) (.fork (leaf 35738356228151) (leaf 35737953542169))) (.fork (leaf 772530199529286403885239697432) (.fork (leaf 772530199529254877038446444568) (leaf 4260153))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 29, 57] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20, 12, 60, 92] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20, 12, 60, 92] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4325689) (.fork (leaf 4358457) (leaf 34638576115739))) (.fork (leaf 67623924949019) (.fork (leaf 35738222026797) (leaf 33539064504365)))) (.fork (.fork (leaf 35738221977645) (.fork (leaf 35738221912093) (leaf 68723839311917))) (.fork (.fork (leaf 68723570810925) (leaf 35738356244527)) (.fork (leaf 35738356146207) (leaf 70922862583841))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 25, 13] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 792339658304644127970357018656) (.fork (leaf 792339658304644129070137081888) (leaf 792339655980340863884071403552))) (.fork (leaf 4399639) (.fork (leaf 54430456635395) (leaf 54431396159491)))) (.fork (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 48933972287557))) (.fork (.fork (leaf 47834058006599) (leaf 47833655336967)) (.fork (leaf 57730333745161) (leaf 812149115899509319876720754696))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide))⟩⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [44, 52, 4] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 812149115899509319876720771080) (.fork (leaf 812149115899473287231209766920) (leaf 812149115899509319876720771140))) (.fork (leaf 62129454063689) (.fork (leaf 817101480593356629586108497930) (leaf 4292939)))) (.fork (.fork (leaf 61029271330831) (.fork (leaf 827006209981051255601953816590) (leaf 827006209980988204657079271438))) (.fork (.fork (leaf 62129856716879) (leaf 53331750412361)) (.fork (leaf 62127843434569) (leaf 44535523123217))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [47, 55, 7] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 62128917192783) (.fork (leaf 53331750412305) (leaf 62127843434513))) (.fork (leaf 62128917192777) (.fork (leaf 53331750363153) (leaf 62127843385361)))) (.fork (.fork (leaf 62128917192721) (.fork (leaf 836910939368709853920291733522) (leaf 4325715))) (.fork (.fork (leaf 841863304062557166928214392852) (leaf 841863304062557166928214507540)) (.fork (leaf 53332690018391) (leaf 53332287348821))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 48934106603593) (.fork (leaf 53332287348809) (leaf 53332287332425))) (.fork (leaf 53332287332377) (.fork (leaf 48933972287513) (leaf 53332287234073)))) (.fork (.fork (leaf 52233044189211) (.fork (leaf 67626206978075) (leaf 52232909840411))) (.fork (.fork (leaf 67626072694811) (leaf 53332555817045)) (.fork (leaf 68725987057755) (leaf 68725987057749))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53332555767837) (.fork (leaf 68725987057693) (leaf 70926889394269))) (.fork (leaf 53332690034775) (.fork (leaf 53332690034767) (leaf 53332690001999)))) (.fork (.fork (leaf 53332690001951) (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256))) (.fork (.fork (leaf 871577492225609516479488327712) (leaf 871577491081897872010833952800)) (.fork (leaf 871577492225609516479488393296) (leaf 4227425))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [46, 48, 62, 64] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4260193) (.fork (leaf 4366867) (leaf 4391265))) (.fork (leaf 124801751244899) (.fork (leaf 124801482776643) (leaf 876496006111077417330701516834)))) (.fork (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))) (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4391267) (leaf 61029808365607))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 56631493189671) (.fork (leaf 62129454243913) (leaf 62129454227529))) (.fork (leaf 62129722712109) (.fork (leaf 62129722662957) (leaf 68727060930605)))) (.fork (.fork (leaf 62129856929839) (.fork (leaf 62129856897071) (leaf 62129856700463))) (.fork (leaf 906244044492244896076461097006) (.fork (leaf 4260207) (leaf 70926084202601))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 55 [53, 51, 63, 39, 23, 119] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 911196409186092209084383756336) (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568))) (.fork (leaf 911196408632676376074215096368) (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208)))) (.fork (.fork (leaf 4227441) (.fork (leaf 4309361) (leaf 4334095))) (.fork (.fork (leaf 4358513) (leaf 67627817787491)) (.fork (leaf 67627683438675) (leaf 68727329415221))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 64329148440629) (.fork (leaf 68727329169461) (leaf 4301323))) (.fork (leaf 68727732068443) (.fork (leaf 68727732068411) (leaf 137997098901619)))) (.fork (.fork (leaf 68727732002907) (.fork (leaf 68727732002875) (leaf 137997098901611))) (.fork (.fork (leaf 137997098901595) (leaf 137997098901563)) (.fork (leaf 940910596906454227163330347068) (leaf 4243837))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 42, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4268551) (.fork (leaf 4235779) (leaf 70926889525345))) (.fork (leaf 70926889525313) (.fork (leaf 70926889394241) (leaf 70926084087873)))) (.fork (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4407683) (leaf 4432411))) (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4505987) (leaf 4538755))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4571523) (.fork (leaf 108311090339971) (leaf 108311895646339))) (.fork (leaf 960700713901814876047806603268) (.fork (leaf 4424069) (leaf 91818415939715)))) (.fork (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315))) (.fork (leaf 91819355463811) (.fork (leaf 109412615250051) (leaf 965653078595662189055595044870))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4538759) (.fork (leaf 84122371432583) (leaf 92918464454791))) (.fork (leaf 92919001325703) (.fork (leaf 110512261111943) (leaf 84122371432581)))) (.fork (.fork (leaf 92918464454789) (.fork (leaf 92919001325701) (leaf 110512261111941))) (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261243017) (leaf 88520954880137))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587))) (.fork (leaf 111610833232003) (.fork (leaf 95117487743109) (leaf 112711552868493)))) (.fork (.fork (leaf 112711552835717) (.fork (leaf 112711552966797) (leaf 96216999387271))) (.fork (.fork (leaf 113809185431687) (leaf 96217938927759)) (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 985462536780692576485103419406) (.fork (leaf 985452865374135659451705769998) (leaf 114912857825423))) (.fork (leaf 4456847) (.fork (leaf 4489615) (leaf 4505999)))) (.fork (.fork (leaf 114909770817673) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649167888))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 990405230067978467210733617168)) (.fork (leaf 990414902064898750246649168008) (leaf 4506001))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661))) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 117110136283269)))) (.fork (.fork (leaf 1000319631452557347465475424276) (.fork (leaf 119311307055253) (leaf 134704470073493))) (.fork (leaf 4522389) (.fork (leaf 100615985504407) (leaf 100615582834823))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 78, 66, 90, 106, 10] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 106, 108] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 118209782161559) (.fork (leaf 88520954929289) (leaf 119307817394313))) (.fork (leaf 1010224360840251973481186525208) (.fork (leaf 1010224360840251973481320742936) (leaf 1010224360840220446634527490072)))) (.fork (.fork (leaf 1010224360840251973481320841240) (.fork (leaf 1010214688548219814063071363096) (leaf 4424089))) (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4522393) (leaf 4538777))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [80, 68, 108] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 120407060602907) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707))) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))) (.fork (.fork (leaf 4571547) (.fork (leaf 121506840682651) (leaf 1020129090227928585098253926428))) (.fork (.fork (leaf 4440477) (leaf 4489629)) (.fork (leaf 88521357615247) (leaf 105014166282395))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 105014032031887) (.fork (leaf 122606218076303) (leaf 122608365592731))) (.fork (leaf 88521357598865) (.fork (leaf 106113677910169) (leaf 123705863954585)))) (.fork (.fork (leaf 88521223381137) (.fork (leaf 106113677893785) (leaf 123705863938201))) (.fork (.fork (leaf 106113677861009) (leaf 123705863905425)) (.fork (leaf 123708011454617) (leaf 123708011454609))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))) (.fork (leaf 124806583574659) (.fork (leaf 99517413531813) (leaf 95119098552453)))) (.fork (.fork (leaf 125905692598437) (.fork (leaf 99517413499013) (leaf 100617059377319))) (.fork (.fork (leaf 96218610196615) (leaf 100616656707719)) (.fork (leaf 127005875314855) (leaf 101717107876007))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1049843277800734667185862017064) (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928))) (.fork (leaf 1049843277505555235159850156072) (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)))) (.fork (.fork (leaf 136904835539113) (.fork (leaf 4424105) (leaf 4456873))) (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4555177) (leaf 4571561))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [84, 92, 116, 124] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1054795642494563965795006758954) (.fork (leaf 4407723) (leaf 4506027))) (.fork (leaf 4555179) (.fork (leaf 97318390292525) (leaf 95119232770093)))) (.fork (.fork (leaf 103915460059181) (.fork (leaf 130303739125805) (leaf 97318390243373))) (.fork (.fork (leaf 103915728511021) (leaf 97318390046765)) (.fork (leaf 130304007577645) (leaf 103915460010029))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95118829920301) (.fork (leaf 130303739076653) (leaf 103915459813421))) (.fork (leaf 130304812884013) (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172)))) (.fork (.fork (leaf 4440493) (.fork (leaf 96218744414351) (leaf 105015105904687))) (.fork (.fork (leaf 105015105872015) (leaf 131404458746023)) (.fork (leaf 105015105871919) (leaf 1064700371882245078263190896686))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1064700371882249584611597336622) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438))) (.fork (leaf 1064700371882249584611865968686) (.fork (leaf 1064685864255900868649226977326) (leaf 1064700371882249584611865968782)))) (.fork (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647))) (.fork (leaf 4571567) (.fork (leaf 97318524526761) (leaf 106114751783085))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 97318524526737) (.fork (leaf 132503030849709) (leaf 106114751766697))) (.fork (leaf 97318390276241) (.fork (leaf 132503030833321) (leaf 106114751766673)))) (.fork (.fork (leaf 132504104607917) (.fork (leaf 132503030833297) (leaf 102816619602099))) (.fork (.fork (leaf 133602945179827) (leaf 1074605100974796305447552958514)) (.fork (leaf 101717107974323) (leaf 4571571))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 89 [90, 93, 81, 73, 121, 25] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1079557465668652625654730358836) (.fork (leaf 1079557465668652625655670014004) (leaf 1079557465668652625655670014100))) (.fork (leaf 4424117) (.fork (leaf 4522421) (leaf 105015642841255)))) (.fork (.fork (leaf 105015642742935) (.fork (leaf 135802505322663) (leaf 135801968320663))) (.fork (.fork (leaf 1084509830362486425114991837238) (leaf 1084509830362490931463398277174)) (.fork (leaf 1084509830362490931464203583542) (leaf 1084492905179650891422031331382))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 83, 75] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 83, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106115691389111) (.fork (leaf 4407735) (leaf 4473271))) (.fork (leaf 106115288719541) (.fork (leaf 101717107974313) (leaf 101717107974297)))) (.fork (.fork (leaf 136901614297269) (.fork (leaf 106115288719529) (leaf 106115288719513))) (.fork (.fork (leaf 136902151184567) (leaf 101717107875993)) (.fork (leaf 136901614297257) (leaf 136901614297241))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 76, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106115288703145) (.fork (leaf 136902151184565) (leaf 101716973658265))) (.fork (leaf 136901614280873) (.fork (leaf 136901614280857) (leaf 106115288604825)))) (.fork (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 136901614182553))) (.fork (leaf 141303955857593) (.fork (leaf 138001528610971) (leaf 138001260109979))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 76] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [84, 76, 124] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [92, 96, 124, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138001260044443) (.fork (leaf 106115557187757) (leaf 139100906021037))) (.fork (leaf 106115557138605) (.fork (leaf 106115557073053) (leaf 139101174472877)))) (.fork (.fork (leaf 103915996946589) (.fork (leaf 139100905971885) (leaf 139100905906333))) (.fork (.fork (leaf 106115691405495) (leaf 106115691372719)) (.fork (leaf 106115691372703) (leaf 105015911309487))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 86, 126] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 105015642808479) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224))) (.fork (leaf 1109271653573455062323789299776) (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760)))) (.fork (.fork (leaf 1109252612881106658073752371264) (.fork (leaf 4571585) (leaf 4596271))) (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (leaf 124808731320451))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 125908377247941) (.fork (leaf 117111747289221) (leaf 1119166712108022117865006071876))) (.fork (leaf 121510330736837) (.fork (leaf 4424133) (leaf 4587973)))) (.fork (.fork (leaf 127008023109831) (.fork (leaf 1124119076801860423673539772486) (leaf 1124119076801887445821395845190))) (.fork (.fork (leaf 4407751) (leaf 4587975)) (.fork (leaf 120410416455883) (leaf 129206509478091))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 115] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1134023806189564056888371396682) (.fork (leaf 114912858317003) (leaf 4538827))) (.fork (leaf 4587979) (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860)))) (.fork (.fork (leaf 1138976170883411369896696709196) (.fork (leaf 1138976170440675999679115264076) (leaf 123709890896077))) (.fork (leaf 122609439695047) (.fork (leaf 122609439694991) (leaf 1143928535577245169356555534414))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1143928535577249675704961974350) (.fork (leaf 1143928535577249675705230409806) (leaf 1143928535060736335292688089166))) (.fork (leaf 123710025113807) (.fork (leaf 132507191877839) (leaf 123709085573325)))) (.fork (.fork (leaf 132505178595533) (.fork (leaf 114912858316945) (leaf 132506252353743))) (.fork (.fork (leaf 132505178595473) (leaf 132506252353741)) (.fork (leaf 123709085556881) (leaf 132505178579089))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1153833264669796396540917596242) (.fork (leaf 4407763) (leaf 134704470204565))) (.fork (leaf 1163737994057491022556762914902) (.fork (leaf 1163737993836125587323841855574) (leaf 4407767)))) (.fork (.fork (leaf 136903762043093) (.fork (leaf 123709622509721) (leaf 119311441666201))) (.fork (.fork (leaf 136903762043033) (leaf 136904298930389)) (.fork (leaf 136903762026649) (leaf 136904298930329))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [98, 122, 74] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 141303956119769) (.fork (leaf 122610379350171) (leaf 121510733373595))) (.fork (leaf 138003542139035) (.fork (leaf 122610245066907) (leaf 122610245001371)))) (.fork (.fork (leaf 138003407790235) (.fork (leaf 123709890977997) (leaf 139103322218715))) (.fork (.fork (leaf 121510733455565) (leaf 139103053766861)) (.fork (leaf 123709890928845) (leaf 139103322218709))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 105, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 126] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 102, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103053717709))) (.fork (leaf 121510330736797) (.fork (leaf 139103053652125) (leaf 1178595087991454503742496538716)))) (.fork (.fork (leaf 141304224555229) (.fork (leaf 4424157) (leaf 123710025195727))) (.fork (.fork (leaf 123710025162959) (leaf 123710025097375)) (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [110, 112, 126, 128] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1188499817268455153417153937504) (.fork (leaf 1188499817268455153417690808416) (leaf 1188490447982663666200514658400))) (.fork (leaf 1188499817268455153417691201632) (.fork (leaf 4424161) (leaf 4489697)))) (.fork (.fork (leaf 4522465) (.fork (leaf 4563499) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 4407779) (leaf 4473315)) (.fork (leaf 4555235) (leaf 4588003))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 134705544192197) (.fork (leaf 1198399711211152762293703704676) (leaf 4588005))) (.fork (leaf 135805726941411) (.fork (leaf 1203352075904991068102371623014) (leaf 132506789404841)))) (.fork (.fork (leaf 136904835915945) (.fork (leaf 136904835899561) (leaf 136905372803241))) (.fork (.fork (leaf 141303956250857) (leaf 138004750229731)) (.fork (leaf 131407411962059) (leaf 138004481728715))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138004481728683) (.fork (leaf 129207851638955) (leaf 132507057873069))) (.fork (leaf 130307900154029) (.fork (leaf 132507057823917) (leaf 139104396091565)))) (.fork (.fork (leaf 132507057627309) (.fork (leaf 130307497500845) (leaf 139104127393965))) (.fork (.fork (leaf 132507192090831) (leaf 132507192090799)) (.fork (leaf 132507192058063) (leaf 132507192058031))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 101, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132507191861423) (.fork (leaf 1223161534422098876556561989742) (leaf 4588015))) (.fork (leaf 132507192107241) (.fork (leaf 141303419363565) (leaf 1228113899115946189564484649072)))) (.fork (.fork (leaf 1228113899115955196763739390064) (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216))) (.fork (leaf 1228113899115955198964373258352) (.fork (leaf 1228113899115955198964373520496) (leaf 4424177))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4506097) (.fork (leaf 4530727) (leaf 4588017))) (.fork (leaf 135806129692899) (.fork (leaf 134706483716307) (leaf 134706483716275)))) (.fork (.fork (leaf 139104933028083) (.fork (leaf 136905641320661) (leaf 134706483601589))) (.fork (.fork (leaf 139104933028069) (leaf 139104933028053)) (.fork (leaf 139104933028021) (leaf 136905641205973))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 89] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136905641074869) (.fork (leaf 139104664330421) (leaf 134705544077493))) (.fork (leaf 141304224751861) (.fork (leaf 136905775538391) (leaf 136905775538359)))) (.fork (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 136905775554793))) (.fork (.fork (leaf 141303956300009) (leaf 141303956185305)) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [122, 124, 126, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1247918824308831417896466317432) (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408))) (.fork (leaf 1247920940039705221737177874552) (.fork (leaf 4424185) (leaf 4497955)))) (.fork (.fork (leaf 4522489) (.fork (leaf 4588025) (leaf 139105067229403))) (.fork (.fork (leaf 139105067229371) (leaf 139105067229307)) (.fork (leaf 139105067163867) (leaf 139105067163835))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 93] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139105067163771) (.fork (leaf 139105067032699) (leaf 139105066770555))) (.fork (leaf 141304224768221) (.fork (leaf 1257824460501553204927940493436) (leaf 4424189)))) (.fork (.fork (leaf 4465183) (.fork (leaf 4522493) (leaf 4555261))) (.fork (.fork (leaf 4432411) (leaf 141304224751857)) (.fork (leaf 141304224751841) (leaf 141304224751809))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 141304224555201) (.fork (leaf 141303956250849) (leaf 141303956250817))) (.fork (leaf 141303956119745) (.fork (leaf 141303419248833) (leaf 1089541)))) (.fork (.fork (leaf 1105927) (.fork (leaf 1122313) (leaf 1155085))) (.fork (.fork (leaf 1171471) (leaf 1220629)) (.fork (leaf 1286173) (leaf 1318945))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 2 (by decide)),⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 5 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 6 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 13 (by decide)),(Wedge.Fifth.gone h fit 15 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1368103) (.fork (leaf 1400875) (leaf 1515577))) (.fork (leaf 1564735) (.fork (leaf 1581121) (leaf 1613893)))) (.fork (.fork (leaf 1630279) (.fork (leaf 1646665) (leaf 1663051))) (.fork (.fork (leaf 1695823) (leaf 1712209)) (.fork (leaf 1728595) (leaf 1777753))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 18 (by decide)),⟨(Wedge.Fifth.gone h fit 20 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 30 (by decide)),⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 34 (by decide)),⟨(Wedge.Fifth.gone h fit 35 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 38 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 40 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1810525) (.fork (leaf 1826911) (leaf 1843297))) (.fork (leaf 1876069) (.fork (leaf 1892455) (leaf 1908841)))) (.fork (.fork (leaf 1957999) (.fork (leaf 1974385) (leaf 1990771))) (.fork (.fork (leaf 2007157) (leaf 2039929)) (.fork (leaf 2072701) (leaf 2105473))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 45 (by decide)),⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 47 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 49 (by decide)),⟨(Wedge.Fifth.gone h fit 50 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 54 (by decide)),⟨(Wedge.Fifth.gone h fit 55 (by decide)),(Wedge.Fifth.gone h fit 56 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 59 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 61 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 84122370514961) (.fork (leaf 96216998600721) (leaf 99515533533201))) (.fork (leaf 137998441078801) (.fork (leaf 137998977949721) (leaf 138000722780211)))) (.fork (.fork (leaf 138000991215671) (.fork (leaf 9663807499) (leaf 16107266160))) (.fork (leaf 17046683659) (.fork (leaf 17046790270) (leaf 139647641436176))))) :=
  ⟨⟨⟨(uniqueC h sub rfl (by decide) 7 11 (by decide)),⟨(uniqueC h sub rfl (by decide) 7 22 (by decide)),(uniqueC h sub rfl (by decide) 7 25 (by decide))⟩⟩,⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 11 60 (by decide)),(uniqueC h sub rfl (by decide) 24 60 (by decide))⟩⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 26 60 (by decide)),⟨(jointC h 4 0 7 0 (by decide)),(jointC h 4 1 55 0 (by decide))⟩⟩,⟨(jointC h 4 0 62 0 (by decide)),⟨(jointC h 4 1 62 0 (by decide)),(jointC h 7 0 62 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 17046855806) (.fork (leaf 17046683683) (leaf 17046986878))) (.fork (leaf 139649654702126) (.fork (leaf 105565196386356) (leaf 139650057355316)))) (.fork (.fork (leaf 123158187999296) (.fork (leaf 139650862661696) (leaf 17046683715))) (.fork (.fork (leaf 17047249022) (leaf 139651667968076)) (.fork (leaf 139651802185806) (leaf 117661971955796))))) :=
  ⟨⟨⟨(jointC h 8 1 62 0 (by decide)),⟨(jointC h 16 0 62 0 (by decide)),(jointC h 16 1 62 0 (by decide))⟩⟩,⟨(jointC h 22 0 62 0 (by decide)),⟨(jointC h 25 0 31 0 (by decide)),(jointC h 25 0 62 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 31 0 47 0 (by decide)),⟨(jointC h 31 0 62 0 (by decide)),(jointC h 32 0 62 0 (by decide))⟩⟩,⟨⟨(jointC h 32 1 62 0 (by decide)),(jointC h 37 0 62 0 (by decide))⟩,⟨(jointC h 38 0 62 0 (by decide)),(jointC h 41 0 42 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139652204838996) (.fork (leaf 139652339056726) (leaf 139653010145376))) (.fork (leaf 139654083887216) (.fork (leaf 139654889193596) (leaf 2236427)))) (.fork (.fork (leaf 2482187) (.fork (leaf 2531339) (leaf 2891787))) (.fork (.fork (leaf 3022859) (leaf 3350667)) (.fork (leaf 3481739) (leaf 3514507))))) :=
  ⟨⟨⟨(jointC h 41 0 62 0 (by decide)),⟨(jointC h 42 0 62 0 (by decide)),(jointC h 47 0 62 0 (by decide))⟩⟩,⟨(jointC h 55 0 62 0 (by decide)),⟨(jointC h 61 0 62 0 (by decide)),(endpointC h 4 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 22 0 (by decide)),⟨(endpointC h 4 0 25 0 (by decide)),(endpointC h 4 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 55 0 (by decide)),(endpointC h 4 1 11 1 (by decide))⟩,⟨(endpointC h 4 1 19 1 (by decide)),(endpointC h 4 1 21 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3530891) (.fork (leaf 3580043) (leaf 3940491))) (.fork (leaf 4071563) (.fork (leaf 4137099) (leaf 4169867)))) (.fork (.fork (leaf 24764350480) (.fork (leaf 3481747) (leaf 2482211))) (.fork (.fork (leaf 2531363) (leaf 2891811)) (.fork (leaf 3022883) (leaf 3350691))))) :=
  ⟨⟨⟨(endpointC h 4 1 22 1 (by decide)),⟨(endpointC h 4 1 25 1 (by decide)),(endpointC h 4 1 47 1 (by decide))⟩⟩,⟨(endpointC h 4 1 55 1 (by decide)),⟨(endpointC h 4 1 59 1 (by decide)),(endpointC h 4 1 61 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 55 0 (by decide)),⟨(endpointC h 8 1 19 1 (by decide)),(endpointC h 16 0 22 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 25 0 (by decide)),(endpointC h 16 0 47 0 (by decide))⟩,⟨(endpointC h 16 0 55 0 (by decide)),(endpointC h 16 1 11 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3481635) (.fork (leaf 3481763) (leaf 3530787))) (.fork (leaf 3530915) (.fork (leaf 3580067) (leaf 3940515)))) (.fork (.fork (leaf 4137123) (.fork (leaf 4169891) (leaf 28522692654))) (.fork (.fork (leaf 33891401774) (leaf 24764743744)) (.fork (leaf 2482243) (leaf 2531395))))) :=
  ⟨⟨⟨(endpointC h 16 0 19 1 (by decide)),⟨(endpointC h 16 1 19 1 (by decide)),(endpointC h 16 0 22 1 (by decide))⟩⟩,⟨(endpointC h 16 1 22 1 (by decide)),⟨(endpointC h 16 1 25 1 (by decide)),(endpointC h 16 1 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 59 1 (by decide)),⟨(endpointC h 16 1 61 1 (by decide)),(endpointC h 22 0 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 59 1 (by decide)),(endpointC h 31 0 55 0 (by decide))⟩,⟨(endpointC h 32 0 22 0 (by decide)),(endpointC h 32 0 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2891843) (.fork (leaf 3022915) (leaf 3350723))) (.fork (leaf 3481795) (.fork (leaf 3530947) (leaf 3580099)))) (.fork (.fork (leaf 3776707) (.fork (leaf 3940547) (leaf 4137155))) (.fork (.fork (leaf 4169923) (leaf 28522954830)) (.fork (leaf 23691165780) (leaf 24764907604))))) :=
  ⟨⟨⟨(endpointC h 32 0 47 0 (by decide)),⟨(endpointC h 32 0 55 0 (by decide)),(endpointC h 32 1 11 1 (by decide))⟩⟩,⟨(endpointC h 32 1 19 1 (by decide)),⟨(endpointC h 32 1 22 1 (by decide)),(endpointC h 32 1 25 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 37 1 (by decide)),⟨(endpointC h 32 1 47 1 (by decide)),(endpointC h 32 1 59 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 61 1 (by decide)),(endpointC h 38 0 19 1 (by decide))⟩,⟨(endpointC h 41 0 47 0 (by decide)),(endpointC h 41 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18322800766) (.fork (leaf 20336066686) (leaf 20738719870))) (.fork (leaf 21544026238) (.fork (leaf 22080897150) (leaf 22483550334)))) (.fork (.fork (leaf 22886203518) (.fork (leaf 23691509886) (leaf 24765251710))) (.fork (.fork (leaf 25570558078) (leaf 26107428990)) (.fork (leaf 26912735358) (leaf 27449606270))))) :=
  ⟨⟨⟨(endpointC h 62 0 7 0 (by decide)),⟨(endpointC h 62 0 22 0 (by decide)),(endpointC h 62 0 25 0 (by decide))⟩⟩,⟨(endpointC h 62 0 31 0 (by decide)),⟨(endpointC h 62 0 35 0 (by decide)),(endpointC h 62 0 38 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 62 0 41 0 (by decide)),⟨(endpointC h 62 0 47 0 (by decide)),(endpointC h 62 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 62 0 61 0 (by decide)),(endpointC h 62 0 1 1 (by decide))⟩,⟨(endpointC h 62 0 7 1 (by decide)),(endpointC h 62 0 11 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 28523348094) (.fork (leaf 28791783550) (leaf 28926001278))) (.fork (leaf 29328654462) (.fork (leaf 29462872190) (leaf 30133960830)))) (.fork (.fork (leaf 30939267198) (.fork (leaf 31073484926) (leaf 32281444478))) (.fork (.fork (leaf 32684097662) (leaf 33355186302)) (.fork (leaf 33892057214) (leaf 34160492670))))) :=
  ⟨⟨⟨(endpointC h 62 0 19 1 (by decide)),⟨(endpointC h 62 0 21 1 (by decide)),(endpointC h 62 0 22 1 (by decide))⟩⟩,⟨(endpointC h 62 0 25 1 (by decide)),⟨(endpointC h 62 0 26 1 (by decide)),(endpointC h 62 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 62 0 37 1 (by decide)),⟨(endpointC h 62 0 38 1 (by decide)),(endpointC h 62 0 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 62 0 50 1 (by decide)),(endpointC h 62 0 55 1 (by decide))⟩,⟨(endpointC h 62 0 59 1 (by decide)),(endpointC h 62 0 61 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (.fork (leaf 638797008801739530532833755139) (leaf 4210947))) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))) (.fork (.fork (leaf 4309251) (.fork (leaf 4342019) (leaf 4366867))) (.fork (leaf 4374787) (.fork (leaf 4399639) (leaf 643768717489364360317315907589))))) (.fork (.fork (.fork (leaf 4243717) (.fork (leaf 39033266823171) (leaf 21441483431939))) (.fork (leaf 39033669476355) (.fork (leaf 13745036271623) (leaf 40133315338247)))) (.fork (.fork (leaf 13745036271621) (.fork (leaf 40133315338245) (leaf 40133852274697))) (.fork (.fork (leaf 653673445696395303623195672580) (leaf 44535120011273)) (.fork (leaf 4227337) (leaf 14844279480323)))))) (.fork (.fork (.fork (.fork (leaf 14844413698051) (.fork (leaf 24740152582149) (leaf 24740957921293))) (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799)))) (.fork (.fork (leaf 43432789811215) (.fork (leaf 43433863553039) (leaf 668530540958600925356459376646))) (.fork (.fork (leaf 44535522664463) (leaf 61028197326863)) (.fork (leaf 4260111) (leaf 79716807745551))))) (.fork (.fork (.fork (leaf 673482905652448238364382035976) (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364))) (.fork (leaf 673482905652448230117843501064) (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)))) (.fork (.fork (leaf 673463561658670717739598970888) (.fork (leaf 4227345) (leaf 4342033))) (.fork (.fork (leaf 4374801) (leaf 46732801155093)) (.fork (leaf 46732801122309) (leaf 683387635040034771392100712452))))))) (.fork (.fork (.fork (.fork (.fork (leaf 64327134912533) (.fork (leaf 4227349) (leaf 84116464934921))) (.fork (leaf 85216110829595) (.fork (leaf 698225385127853240133640929290) (leaf 4210971)))) (.fork (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 34636696870927))) (.fork (leaf 53328528793625) (.fork (leaf 35736342749201) (leaf 53328528793617))))) (.fork (.fork (.fork (leaf 18143888220177) (.fork (leaf 53328528777241) (leaf 35736342732817))) (.fork (leaf 53328528777233) (.fork (leaf 53330676293661) (leaf 35736342700049)))) (.fork (.fork (leaf 53328528744465) (.fork (leaf 53330676293657) (leaf 53330676293649))) (.fork (.fork (leaf 54428443107331) (leaf 29140078338053)) (.fork (leaf 727958917284696616160911966214) (leaf 4260135)))))) (.fork (.fork (.fork (.fork (leaf 4358439) (.fork (leaf 95111044505643) (leaf 95111849812011))) (.fork (leaf 95110776053773) (.fork (leaf 95115071037483) (leaf 95111044505613)))) (.fork (.fork (leaf 95115071070253) (.fork (leaf 95110776004621) (leaf 95111849811981))) (.fork (.fork (leaf 95115071168557) (leaf 95115071037453)) (.fork (leaf 61027123585039) (leaf 96214717030447))))) (.fork (.fork (.fork (leaf 96214716899343) (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766))) (.fork (leaf 747768376060085868192602603534) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)))) (.fork (.fork (leaf 747768374289135386171611070478) (.fork (leaf 747749031476021552104815771662) (leaf 4358447))) (.fork (.fork (leaf 35737416622125) (leaf 26941189365777)) (.fork (leaf 62125695688749) (leaf 35737416605713)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62126769446957) (.fork (leaf 62125695672337) (leaf 63225878454323))) (.fork (leaf 762625470141591777869394378772) (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)))) (.fork (.fork (leaf 4227381) (.fork (leaf 35738356228151) (leaf 35737953542169))) (.fork (leaf 772530199529286403885239697432) (.fork (leaf 772530199529254877038446444568) (leaf 4260153))))) (.fork (.fork (.fork (leaf 4325689) (.fork (leaf 4358457) (leaf 34638576115739))) (.fork (leaf 67623924949019) (.fork (leaf 35738222026797) (leaf 33539064504365)))) (.fork (.fork (leaf 35738221977645) (.fork (leaf 35738221912093) (leaf 68723839311917))) (.fork (.fork (leaf 68723570810925) (leaf 35738356244527)) (.fork (leaf 35738356146207) (leaf 70922862583841)))))) (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (.fork (leaf 792339658304644129070137081888) (leaf 792339655980340863884071403552))) (.fork (leaf 4399639) (.fork (leaf 54430456635395) (leaf 54431396159491)))) (.fork (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 48933972287557))) (.fork (.fork (leaf 47834058006599) (leaf 47833655336967)) (.fork (leaf 57730333745161) (leaf 812149115899509319876720754696))))) (.fork (.fork (.fork (leaf 812149115899509319876720771080) (.fork (leaf 812149115899473287231209766920) (leaf 812149115899509319876720771140))) (.fork (leaf 62129454063689) (.fork (leaf 817101480593356629586108497930) (leaf 4292939)))) (.fork (.fork (leaf 61029271330831) (.fork (leaf 827006209981051255601953816590) (leaf 827006209980988204657079271438))) (.fork (.fork (leaf 62129856716879) (leaf 53331750412361)) (.fork (leaf 62127843434569) (leaf 44535523123217))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62128917192783) (.fork (leaf 53331750412305) (leaf 62127843434513))) (.fork (leaf 62128917192777) (.fork (leaf 53331750363153) (leaf 62127843385361)))) (.fork (.fork (leaf 62128917192721) (.fork (leaf 836910939368709853920291733522) (leaf 4325715))) (.fork (.fork (leaf 841863304062557166928214392852) (leaf 841863304062557166928214507540)) (.fork (leaf 53332690018391) (leaf 53332287348821))))) (.fork (.fork (.fork (leaf 48934106603593) (.fork (leaf 53332287348809) (leaf 53332287332425))) (.fork (leaf 53332287332377) (.fork (leaf 48933972287513) (leaf 53332287234073)))) (.fork (.fork (leaf 52233044189211) (.fork (leaf 67626206978075) (leaf 52232909840411))) (.fork (.fork (leaf 67626072694811) (leaf 53332555817045)) (.fork (leaf 68725987057755) (leaf 68725987057749)))))) (.fork (.fork (.fork (.fork (leaf 53332555767837) (.fork (leaf 68725987057693) (leaf 70926889394269))) (.fork (leaf 53332690034775) (.fork (leaf 53332690034767) (leaf 53332690001999)))) (.fork (.fork (leaf 53332690001951) (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256))) (.fork (.fork (leaf 871577492225609516479488327712) (leaf 871577491081897872010833952800)) (.fork (leaf 871577492225609516479488393296) (leaf 4227425))))) (.fork (.fork (.fork (leaf 4260193) (.fork (leaf 4366867) (leaf 4391265))) (.fork (leaf 124801751244899) (.fork (leaf 124801482776643) (leaf 876496006111077417330701516834)))) (.fork (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))) (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4391267) (leaf 61029808365607))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56631493189671) (.fork (leaf 62129454243913) (leaf 62129454227529))) (.fork (leaf 62129722712109) (.fork (leaf 62129722662957) (leaf 68727060930605)))) (.fork (.fork (leaf 62129856929839) (.fork (leaf 62129856897071) (leaf 62129856700463))) (.fork (leaf 906244044492244896076461097006) (.fork (leaf 4260207) (leaf 70926084202601))))) (.fork (.fork (.fork (leaf 911196409186092209084383756336) (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568))) (.fork (leaf 911196408632676376074215096368) (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208)))) (.fork (.fork (leaf 4227441) (.fork (leaf 4309361) (leaf 4334095))) (.fork (.fork (leaf 4358513) (leaf 67627817787491)) (.fork (leaf 67627683438675) (leaf 68727329415221)))))) (.fork (.fork (.fork (.fork (leaf 64329148440629) (.fork (leaf 68727329169461) (leaf 4301323))) (.fork (leaf 68727732068443) (.fork (leaf 68727732068411) (leaf 137997098901619)))) (.fork (.fork (leaf 68727732002907) (.fork (leaf 68727732002875) (leaf 137997098901611))) (.fork (.fork (leaf 137997098901595) (leaf 137997098901563)) (.fork (leaf 940910596906454227163330347068) (leaf 4243837))))) (.fork (.fork (.fork (leaf 4268551) (.fork (leaf 4235779) (leaf 70926889525345))) (.fork (leaf 70926889525313) (.fork (leaf 70926889394241) (leaf 70926084087873)))) (.fork (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4407683) (leaf 4432411))) (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4505987) (leaf 4538755))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4571523) (.fork (leaf 108311090339971) (leaf 108311895646339))) (.fork (leaf 960700713901814876047806603268) (.fork (leaf 4424069) (leaf 91818415939715)))) (.fork (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315))) (.fork (leaf 91819355463811) (.fork (leaf 109412615250051) (leaf 965653078595662189055595044870))))) (.fork (.fork (.fork (leaf 4538759) (.fork (leaf 84122371432583) (leaf 92918464454791))) (.fork (leaf 92919001325703) (.fork (leaf 110512261111943) (leaf 84122371432581)))) (.fork (.fork (leaf 92918464454789) (.fork (leaf 92919001325701) (leaf 110512261111941))) (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261243017) (leaf 88520954880137)))))) (.fork (.fork (.fork (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587))) (.fork (leaf 111610833232003) (.fork (leaf 95117487743109) (leaf 112711552868493)))) (.fork (.fork (leaf 112711552835717) (.fork (leaf 112711552966797) (leaf 96216999387271))) (.fork (.fork (leaf 113809185431687) (leaf 96217938927759)) (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062))))) (.fork (.fork (.fork (leaf 985462536780692576485103419406) (.fork (leaf 985452865374135659451705769998) (leaf 114912857825423))) (.fork (leaf 4456847) (.fork (leaf 4489615) (leaf 4505999)))) (.fork (.fork (leaf 114909770817673) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649167888))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 990405230067978467210733617168)) (.fork (leaf 990414902064898750246649168008) (leaf 4506001)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661))) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 117110136283269)))) (.fork (.fork (leaf 1000319631452557347465475424276) (.fork (leaf 119311307055253) (leaf 134704470073493))) (.fork (leaf 4522389) (.fork (leaf 100615985504407) (leaf 100615582834823))))) (.fork (.fork (.fork (leaf 118209782161559) (.fork (leaf 88520954929289) (leaf 119307817394313))) (.fork (leaf 1010224360840251973481186525208) (.fork (leaf 1010224360840251973481320742936) (leaf 1010224360840220446634527490072)))) (.fork (.fork (leaf 1010224360840251973481320841240) (.fork (leaf 1010214688548219814063071363096) (leaf 4424089))) (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4522393) (leaf 4538777)))))) (.fork (.fork (.fork (.fork (leaf 120407060602907) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707))) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))) (.fork (.fork (leaf 4571547) (.fork (leaf 121506840682651) (leaf 1020129090227928585098253926428))) (.fork (.fork (leaf 4440477) (leaf 4489629)) (.fork (leaf 88521357615247) (leaf 105014166282395))))) (.fork (.fork (.fork (leaf 105014032031887) (.fork (leaf 122606218076303) (leaf 122608365592731))) (.fork (leaf 88521357598865) (.fork (leaf 106113677910169) (leaf 123705863954585)))) (.fork (.fork (leaf 88521223381137) (.fork (leaf 106113677893785) (leaf 123705863938201))) (.fork (.fork (leaf 106113677861009) (leaf 123705863905425)) (.fork (leaf 123708011454617) (leaf 123708011454609))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))) (.fork (leaf 124806583574659) (.fork (leaf 99517413531813) (leaf 95119098552453)))) (.fork (.fork (leaf 125905692598437) (.fork (leaf 99517413499013) (leaf 100617059377319))) (.fork (.fork (leaf 96218610196615) (leaf 100616656707719)) (.fork (leaf 127005875314855) (leaf 101717107876007))))) (.fork (.fork (.fork (leaf 1049843277800734667185862017064) (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928))) (.fork (leaf 1049843277505555235159850156072) (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)))) (.fork (.fork (leaf 136904835539113) (.fork (leaf 4424105) (leaf 4456873))) (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4555177) (leaf 4571561)))))) (.fork (.fork (.fork (.fork (leaf 1054795642494563965795006758954) (.fork (leaf 4407723) (leaf 4506027))) (.fork (leaf 4555179) (.fork (leaf 97318390292525) (leaf 95119232770093)))) (.fork (.fork (leaf 103915460059181) (.fork (leaf 130303739125805) (leaf 97318390243373))) (.fork (.fork (leaf 103915728511021) (leaf 97318390046765)) (.fork (leaf 130304007577645) (leaf 103915460010029))))) (.fork (.fork (.fork (leaf 95118829920301) (.fork (leaf 130303739076653) (leaf 103915459813421))) (.fork (leaf 130304812884013) (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172)))) (.fork (.fork (leaf 4440493) (.fork (leaf 96218744414351) (leaf 105015105904687))) (.fork (.fork (leaf 105015105872015) (leaf 131404458746023)) (.fork (leaf 105015105871919) (leaf 1064700371882245078263190896686)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1064700371882249584611597336622) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438))) (.fork (leaf 1064700371882249584611865968686) (.fork (leaf 1064685864255900868649226977326) (leaf 1064700371882249584611865968782)))) (.fork (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647))) (.fork (leaf 4571567) (.fork (leaf 97318524526761) (leaf 106114751783085))))) (.fork (.fork (.fork (leaf 97318524526737) (.fork (leaf 132503030849709) (leaf 106114751766697))) (.fork (leaf 97318390276241) (.fork (leaf 132503030833321) (leaf 106114751766673)))) (.fork (.fork (leaf 132504104607917) (.fork (leaf 132503030833297) (leaf 102816619602099))) (.fork (.fork (leaf 133602945179827) (leaf 1074605100974796305447552958514)) (.fork (leaf 101717107974323) (leaf 4571571)))))) (.fork (.fork (.fork (.fork (leaf 1079557465668652625654730358836) (.fork (leaf 1079557465668652625655670014004) (leaf 1079557465668652625655670014100))) (.fork (leaf 4424117) (.fork (leaf 4522421) (leaf 105015642841255)))) (.fork (.fork (leaf 105015642742935) (.fork (leaf 135802505322663) (leaf 135801968320663))) (.fork (.fork (leaf 1084509830362486425114991837238) (leaf 1084509830362490931463398277174)) (.fork (leaf 1084509830362490931464203583542) (leaf 1084492905179650891422031331382))))) (.fork (.fork (.fork (leaf 106115691389111) (.fork (leaf 4407735) (leaf 4473271))) (.fork (leaf 106115288719541) (.fork (leaf 101717107974313) (leaf 101717107974297)))) (.fork (.fork (leaf 136901614297269) (.fork (leaf 106115288719529) (leaf 106115288719513))) (.fork (.fork (leaf 136902151184567) (leaf 101717107875993)) (.fork (leaf 136901614297257) (leaf 136901614297241))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115288703145) (.fork (leaf 136902151184565) (leaf 101716973658265))) (.fork (leaf 136901614280873) (.fork (leaf 136901614280857) (leaf 106115288604825)))) (.fork (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 136901614182553))) (.fork (leaf 141303955857593) (.fork (leaf 138001528610971) (leaf 138001260109979))))) (.fork (.fork (.fork (leaf 138001260044443) (.fork (leaf 106115557187757) (leaf 139100906021037))) (.fork (leaf 106115557138605) (.fork (leaf 106115557073053) (leaf 139101174472877)))) (.fork (.fork (leaf 103915996946589) (.fork (leaf 139100905971885) (leaf 139100905906333))) (.fork (.fork (leaf 106115691405495) (leaf 106115691372719)) (.fork (leaf 106115691372703) (leaf 105015911309487)))))) (.fork (.fork (.fork (.fork (leaf 105015642808479) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224))) (.fork (leaf 1109271653573455062323789299776) (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760)))) (.fork (.fork (leaf 1109252612881106658073752371264) (.fork (leaf 4571585) (leaf 4596271))) (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (leaf 124808731320451))))) (.fork (.fork (.fork (leaf 125908377247941) (.fork (leaf 117111747289221) (leaf 1119166712108022117865006071876))) (.fork (leaf 121510330736837) (.fork (leaf 4424133) (leaf 4587973)))) (.fork (.fork (leaf 127008023109831) (.fork (leaf 1124119076801860423673539772486) (leaf 1124119076801887445821395845190))) (.fork (.fork (leaf 4407751) (leaf 4587975)) (.fork (leaf 120410416455883) (leaf 129206509478091)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1134023806189564056888371396682) (.fork (leaf 114912858317003) (leaf 4538827))) (.fork (leaf 4587979) (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860)))) (.fork (.fork (leaf 1138976170883411369896696709196) (.fork (leaf 1138976170440675999679115264076) (leaf 123709890896077))) (.fork (leaf 122609439695047) (.fork (leaf 122609439694991) (leaf 1143928535577245169356555534414))))) (.fork (.fork (.fork (leaf 1143928535577249675704961974350) (.fork (leaf 1143928535577249675705230409806) (leaf 1143928535060736335292688089166))) (.fork (leaf 123710025113807) (.fork (leaf 132507191877839) (leaf 123709085573325)))) (.fork (.fork (leaf 132505178595533) (.fork (leaf 114912858316945) (leaf 132506252353743))) (.fork (.fork (leaf 132505178595473) (leaf 132506252353741)) (.fork (leaf 123709085556881) (leaf 132505178579089)))))) (.fork (.fork (.fork (.fork (leaf 1153833264669796396540917596242) (.fork (leaf 4407763) (leaf 134704470204565))) (.fork (leaf 1163737994057491022556762914902) (.fork (leaf 1163737993836125587323841855574) (leaf 4407767)))) (.fork (.fork (leaf 136903762043093) (.fork (leaf 123709622509721) (leaf 119311441666201))) (.fork (.fork (leaf 136903762043033) (leaf 136904298930389)) (.fork (leaf 136903762026649) (leaf 136904298930329))))) (.fork (.fork (.fork (leaf 141303956119769) (.fork (leaf 122610379350171) (leaf 121510733373595))) (.fork (leaf 138003542139035) (.fork (leaf 122610245066907) (leaf 122610245001371)))) (.fork (.fork (leaf 138003407790235) (.fork (leaf 123709890977997) (leaf 139103322218715))) (.fork (.fork (leaf 121510733455565) (leaf 139103053766861)) (.fork (leaf 123709890928845) (leaf 139103322218709))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103053717709))) (.fork (leaf 121510330736797) (.fork (leaf 139103053652125) (leaf 1178595087991454503742496538716)))) (.fork (.fork (leaf 141304224555229) (.fork (leaf 4424157) (leaf 123710025195727))) (.fork (.fork (leaf 123710025162959) (leaf 123710025097375)) (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952))))) (.fork (.fork (.fork (leaf 1188499817268455153417153937504) (.fork (leaf 1188499817268455153417690808416) (leaf 1188490447982663666200514658400))) (.fork (leaf 1188499817268455153417691201632) (.fork (leaf 4424161) (leaf 4489697)))) (.fork (.fork (leaf 4522465) (.fork (leaf 4563499) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 4407779) (leaf 4473315)) (.fork (leaf 4555235) (leaf 4588003)))))) (.fork (.fork (.fork (.fork (leaf 134705544192197) (.fork (leaf 1198399711211152762293703704676) (leaf 4588005))) (.fork (leaf 135805726941411) (.fork (leaf 1203352075904991068102371623014) (leaf 132506789404841)))) (.fork (.fork (leaf 136904835915945) (.fork (leaf 136904835899561) (leaf 136905372803241))) (.fork (.fork (leaf 141303956250857) (leaf 138004750229731)) (.fork (leaf 131407411962059) (leaf 138004481728715))))) (.fork (.fork (.fork (leaf 138004481728683) (.fork (leaf 129207851638955) (leaf 132507057873069))) (.fork (leaf 130307900154029) (.fork (leaf 132507057823917) (leaf 139104396091565)))) (.fork (.fork (leaf 132507057627309) (.fork (leaf 130307497500845) (leaf 139104127393965))) (.fork (.fork (leaf 132507192090831) (leaf 132507192090799)) (.fork (leaf 132507192058063) (leaf 132507192058031))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132507191861423) (.fork (leaf 1223161534422098876556561989742) (leaf 4588015))) (.fork (leaf 132507192107241) (.fork (leaf 141303419363565) (leaf 1228113899115946189564484649072)))) (.fork (.fork (leaf 1228113899115955196763739390064) (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216))) (.fork (leaf 1228113899115955198964373258352) (.fork (leaf 1228113899115955198964373520496) (leaf 4424177))))) (.fork (.fork (.fork (leaf 4506097) (.fork (leaf 4530727) (leaf 4588017))) (.fork (leaf 135806129692899) (.fork (leaf 134706483716307) (leaf 134706483716275)))) (.fork (.fork (leaf 139104933028083) (.fork (leaf 136905641320661) (leaf 134706483601589))) (.fork (.fork (leaf 139104933028069) (leaf 139104933028053)) (.fork (leaf 139104933028021) (leaf 136905641205973)))))) (.fork (.fork (.fork (.fork (leaf 136905641074869) (.fork (leaf 139104664330421) (leaf 134705544077493))) (.fork (leaf 141304224751861) (.fork (leaf 136905775538391) (leaf 136905775538359)))) (.fork (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 136905775554793))) (.fork (.fork (leaf 141303956300009) (leaf 141303956185305)) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928))))) (.fork (.fork (.fork (leaf 1247918824308831417896466317432) (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408))) (.fork (leaf 1247920940039705221737177874552) (.fork (leaf 4424185) (leaf 4497955)))) (.fork (.fork (leaf 4522489) (.fork (leaf 4588025) (leaf 139105067229403))) (.fork (.fork (leaf 139105067229371) (leaf 139105067229307)) (.fork (leaf 139105067163867) (leaf 139105067163835))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139105067163771) (.fork (leaf 139105067032699) (leaf 139105066770555))) (.fork (leaf 141304224768221) (.fork (leaf 1257824460501553204927940493436) (leaf 4424189)))) (.fork (.fork (leaf 4465183) (.fork (leaf 4522493) (leaf 4555261))) (.fork (.fork (leaf 4432411) (leaf 141304224751857)) (.fork (leaf 141304224751841) (leaf 141304224751809))))) (.fork (.fork (.fork (leaf 141304224555201) (.fork (leaf 141303956250849) (leaf 141303956250817))) (.fork (leaf 141303956119745) (.fork (leaf 141303419248833) (leaf 1089541)))) (.fork (.fork (leaf 1105927) (.fork (leaf 1122313) (leaf 1155085))) (.fork (.fork (leaf 1171471) (leaf 1220629)) (.fork (leaf 1286173) (leaf 1318945)))))) (.fork (.fork (.fork (.fork (leaf 1368103) (.fork (leaf 1400875) (leaf 1515577))) (.fork (leaf 1564735) (.fork (leaf 1581121) (leaf 1613893)))) (.fork (.fork (leaf 1630279) (.fork (leaf 1646665) (leaf 1663051))) (.fork (.fork (leaf 1695823) (leaf 1712209)) (.fork (leaf 1728595) (leaf 1777753))))) (.fork (.fork (.fork (leaf 1810525) (.fork (leaf 1826911) (leaf 1843297))) (.fork (leaf 1876069) (.fork (leaf 1892455) (leaf 1908841)))) (.fork (.fork (leaf 1957999) (.fork (leaf 1974385) (leaf 1990771))) (.fork (.fork (leaf 2007157) (leaf 2039929)) (.fork (leaf 2072701) (leaf 2105473)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 84122370514961) (.fork (leaf 96216998600721) (leaf 99515533533201))) (.fork (leaf 137998441078801) (.fork (leaf 137998977949721) (leaf 138000722780211)))) (.fork (.fork (leaf 138000991215671) (.fork (leaf 9663807499) (leaf 16107266160))) (.fork (leaf 17046683659) (.fork (leaf 17046790270) (leaf 139647641436176))))) (.fork (.fork (.fork (leaf 17046855806) (.fork (leaf 17046683683) (leaf 17046986878))) (.fork (leaf 139649654702126) (.fork (leaf 105565196386356) (leaf 139650057355316)))) (.fork (.fork (leaf 123158187999296) (.fork (leaf 139650862661696) (leaf 17046683715))) (.fork (.fork (leaf 17047249022) (leaf 139651667968076)) (.fork (leaf 139651802185806) (leaf 117661971955796)))))) (.fork (.fork (.fork (.fork (leaf 139652204838996) (.fork (leaf 139652339056726) (leaf 139653010145376))) (.fork (leaf 139654083887216) (.fork (leaf 139654889193596) (leaf 2236427)))) (.fork (.fork (leaf 2482187) (.fork (leaf 2531339) (leaf 2891787))) (.fork (.fork (leaf 3022859) (leaf 3350667)) (.fork (leaf 3481739) (leaf 3514507))))) (.fork (.fork (.fork (leaf 3530891) (.fork (leaf 3580043) (leaf 3940491))) (.fork (leaf 4071563) (.fork (leaf 4137099) (leaf 4169867)))) (.fork (.fork (leaf 24764350480) (.fork (leaf 3481747) (leaf 2482211))) (.fork (.fork (leaf 2531363) (leaf 2891811)) (.fork (leaf 3022883) (leaf 3350691))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3481635) (.fork (leaf 3481763) (leaf 3530787))) (.fork (leaf 3530915) (.fork (leaf 3580067) (leaf 3940515)))) (.fork (.fork (leaf 4137123) (.fork (leaf 4169891) (leaf 28522692654))) (.fork (.fork (leaf 33891401774) (leaf 24764743744)) (.fork (leaf 2482243) (leaf 2531395))))) (.fork (.fork (.fork (leaf 2891843) (.fork (leaf 3022915) (leaf 3350723))) (.fork (leaf 3481795) (.fork (leaf 3530947) (leaf 3580099)))) (.fork (.fork (leaf 3776707) (.fork (leaf 3940547) (leaf 4137155))) (.fork (.fork (leaf 4169923) (leaf 28522954830)) (.fork (leaf 23691165780) (leaf 24764907604)))))) (.fork (.fork (.fork (.fork (leaf 18322800766) (.fork (leaf 20336066686) (leaf 20738719870))) (.fork (leaf 21544026238) (.fork (leaf 22080897150) (leaf 22483550334)))) (.fork (.fork (leaf 22886203518) (.fork (leaf 23691509886) (leaf 24765251710))) (.fork (.fork (leaf 25570558078) (leaf 26107428990)) (.fork (leaf 26912735358) (leaf 27449606270))))) (.fork (.fork (.fork (leaf 28523348094) (.fork (leaf 28791783550) (leaf 28926001278))) (.fork (leaf 29328654462) (.fork (leaf 29462872190) (leaf 30133960830)))) (.fork (.fork (leaf 30939267198) (.fork (leaf 31073484926) (leaf 32281444478))) (.fork (.fork (leaf 32684097662) (leaf 33355186302)) (.fork (leaf 33892057214) (leaf 34160492670)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348545,62721974620447916003338,29856974738307892275596510602104844,36348583872420101510567642270797840,38944762041267400733681391961640985,42512821916204311943080085215842330,180786690887057399296261342489443831836,3763488851832612090560235606050,180786690887057399296261375476134842405,32886730854116157514563312765433374896712696565802,29856974738307891843248747082846254,24502874215652748996693369538678833,36754123136655471211105567013670964,38944762046103104174287087970193463,40891873363221060489675871935041593,289791500574969112473477099017311227962,43567269502090665129625028923592764,4753999269073820604872522731583,180786691055417244786286724495748370497,3169205089899514502266808700994,34400878286054996355003299541553221,145237708870,281815159004971260743622292214492958796,3644650234838908665822849798224,129130860628,29856974738307892383682901658996823,3347527697054309484932488564828,281811264772426257750606996552715341920,3644632100508856551023087980643,310731423910927149884641380,28337441763843861024875,310731423911032702999990380,3169281252668872079474821173359,1677031139817766893050037790876274155720816,25962752094399687139706233443356788,34401264525765547754731697400451194,43162096766047774152942870219264124,24989711368122979023220606944546942,2308641084901010426155525582032168899842175,43242750948432238402841872903016577,285803329997958015855437189731939979396,25962722349988821341376621411569810,265862475835286759219624245176182509720,32454242362093741088905258800255131,271180767438245461506337321580575330461,760349891013496714025773096096321950924712764856275103,4912455596463784758257670164641,2341300878207387803441047987334787848638629,37321971159045143031472553543995559,29856945013238511299404873109770408,36348465030176330186136438178844842,760341120219373510069379499691123885335545539798700204,25962603507745050016945417319125170,289791500822561956476607493682885169331,337644439194159096572332202881644892341,904032306555553959086944797447808493758212629883982008,41657524977320113908159717963498964063937754140861,3961659608259324773984574607552,281815565128544398711162796566763540674,4575714140242945341170752360646,4912455596463820795857493037255,370210605675735188022168430346980233418,41945152189828673927506035142103243,3424329589804749168920475707445030308054542324329608958339328795054284,2733473160643470340087429075149,30830976061325863755319075577106640,3268289863133308068728265838801,40242687689799242288995239051301076,34400779250852148744550678072135894,200727545010068633427437175704557555928,364893693692595524530553202105858855130,2911758290802529200292499755229,4476666848432088471460024291551,24502874109260193320881697697501412,265862475864968302991017218532130722022,3486193907448872446047302979815,180786690877146625427060612515202601201,362235237938739197499084771006273753336,42837340469862738669863241236418816,43486615319706200879726026239840514,364229079932416571308440481596694270215,366887535923986403054248095717254959368,45110396607160740651623352146137355,45110475893359959425771834543509773,45434994447018386152554990564086030,41944676733798531495709248820711695,41944914447302065171209562179834128,139867361553,42269195287456958222492404841287955,145238495508,145239019797,145237971222,145238888727,359576781709455861038937973864737476888,359576781947169365753277156885713064217,43893452030941640426186517068976410,362235237701025692784745587985298166045,42593713841115384949275560861864222,142014451999,42918232394773811676058716882440480,42918707850803954107855503203832097,143085048098,144158789923,147384471844,147384996133,147385454886,148457951527,148461097256,148458737961,148457885994,367552149684165356276360816226419544363,44867007691916920606535985130705196,149531955501,150607008047,150606221616,150606418225,150606549298,372869061667305019767976044467540922675,372869061905018524482315227488516510004,42269848960903835281478738002481461,43811946032154885476094455557787958,168827858498169851994921370342022844727,45191169694661974454170502289363256,44461220852975272587126889360789817,44217831937731452542039522345357626,19148456740462739700920826275926331,44217990394058842542234905365319996,168831103921424778598484417481879261501,45435014256477161523720047385776446,168831915713052648785145562319149011263,40242836246231619887554211526119744,32778889669979767178158737272541505,2363089587490082194938460263115617436504386,37159692081219635016118158491750723,2537314159353602726922057232732438301053252,30830976061325863755319075576123717,3644646608061341711345616720198,37322020676646271670718814619046215,32291636424574613711617968346075464,3169281252668908119266956415305,3169281252668872081673844429130,4437086614293784211702045217099,4437010451524426632295009489228,4437086614293820249297304686925,3763492480381300689683561189711,2614577723545570838075144278352,3486156430305742534773857849681,3486193907448908474844321943891,3644650234838872628229737812308,3486193907448908483640414966101,2674044787859293618926168248662,4753961791930654664802058637655,4753999269073784576075503767896,4912455596463784758257938600281,3941811461496542637806823084378,3941850147122770305940413682011,3307908778618033211142551572828,4991683760158784831759117455709,4991683760158820860556136419678,3248480404358026903089242706271,3248480404358026903088705835360,4714380351965818014969986158945,5031297842006212819711761977698,4991675297235325671585865273699,4991683760158820886948710453604,4991683760158820886944415486309,4991683760158820886948711502182,4753999269073820613670764810599,4753999269073820613670763237736,4575714142308998702820921643369,4753999269073820613668615754092,4912455596463820795851050586477,4912437462133768681051288768878,4892646137688395506226247962991,3090043417567351111140193866096,3090043418600422826861503713649,4437086614293820240499064181106,4437086614293820249297305211251,3644650234838908665829293298037,3644650234838908665829292249462,3307908780684086572791647113591,3248480404358026903089244672376,3248480403177309174984658391417,4496476307207549783285583384954,4496476307207441694694159094139,29856826167367962444069992995918205,25962603507745050016945417319616894,40242687689799242252902669551702399,281816538773338265745710202053815701888,36348613544294680262278551577203073,305740695368295163999969028906449015170,34401264525766285732600836907078019,40891873368057206489992163032306052,92815524346369336322367099836121172859620509553029,760336735714396183146176058533612754111600567121285510,16414829489969283978913743081716961672618578311,181245115454917082018488752111769658049384592707976,175400714450346771851381695739424308123924785664393,38944771949623418457329287430148492,2341300877963929563555027906908830953804173,244588336937369961579110928389862035855,2308629782974481707271758689476028361085330,36347989610424589072672802137444755,7293363318422524365229312173219874303501574925255145066969690182783383,265862395022569459364706811967606886810,157130338340923956260304210153492876997173915685276,29856974723800339718400574065512862,305740289611161948329642283204863234464,372203474579307724337596985681841820066,244591987919657472651178308204752179619,36348613544293942248382821322199461,36348613544294680244246560344674726,36348613544294975356125141701792168,24442999813296436505318398341138542799347356073,40242836246231324721562065900442028,2341268975356205881830385713793776831861165,2983764625646537728249396515536126483567023,36348613544293942338457013966606769,37240900967143111301280301044535730,25962752094399687139712835882324403,10544838505996790911257796658915108377841251429427411423669,28558900489821163078034912025481654,28558900489821163060016115469488567,10544838505996790878585371873455051089480949450164382470584,281815159004980933183323050757386932665,3054543353178632075597302829902662729667003,5620408538847735341439116704470729969573630397,2068999877609126981555367684919829447741886,3486193907448872443848279724480,22068687921332918247471179847045569,28558593474646200891813440521245122,26611551471292768548348385963545027,305742967057593103798700479629672976838,281816538684205374434173162794622652872,37159860451945310204367207345000906,281815159004971260741442338887001477580,28558900523671823897003079251268045,28558900523671823842948886727496142,3005542694857550762757587873009091034943952,2308629786381926529147720057935600102412753,281815159004974888111430989679873495506,372204042546194121397460360335843201492,32453905642403350847595833979310552,4991680133381362016668612301274,265862476172013705378482625205320028635,751327671079381300143742187551609514912241527158018524,29856974723799896564089489206972894,281815159173344405303593612030386639327,5031294214637899650934769095137,3666789717468756055520180534594975302442822852179804280407148453794278,200728924837970407901520284693911998951,7405832655303098032860191660972618321080153553078332101096,4575714142308980684023291908586,28558593474646643631701001491190251,47489730822237565450709589855320293242477733425583309436134607643176473074,29856826164950110498593756398719475,16414829489969283978913743081716961676645405173,3248617029061636549418909176311,36348613616830967308897256181633529,36348613616830967416983647238525435,36348613544294680244259755021210108,41216391921714895419063365491626493,28558900489820572764194761377583614,36348613544294680316323948276486655]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 23063211938072487071462411098935917019709116240646900065446219720880532817264374457433507020150887881649731312983306369392665611696141983307059162042260167237036587059164734799058282276508439268195432235580691011969652467106843316637220975270930160102313495293572464649401368548781182309054115067974030820990000113934593024225916711372099235829040586513714523225512642751725097087374291607814801656863505855664740663952517734619231078107724179551939837146638537871254734702686319590185922708358912131686990313085729501399824525974519551716147452821335679216924601744350229741619056986761950885868495544862242630338427168563028519015011907100783825061175726166848101333889299009297115616238732028379195445515781908353423151596232524334521745871827913199681913542692318705806506988692865088020787566332794485857278686488430797494292295993334787256287466610869455831761723035857086655610492096028915819627124261325639529873036281976273671245616212255924661240652462638402057325362239682920135488333910607370525191875173366081476238594566109136939552242497887046938984112977545484374808887544887630309450856122724550821043977448459578773638223801249462807875037014082701345516563358794628809420503384383026564705786420936737326411465079800590413783902272271762979453220797044853395829393932346096188983981153685553960789567165901153553799625175341943086493308246551839226697622129007781879293062746358429088159927130968177521452395774146162811242790780822296289641712847648403765328530093660634113402643208729675265560634403523676465215477715266382255314254669631204279995129137235993768110137589157753562049622729494383219268352740329675777253946985690326365082934970171061595037350851390100449535999873711819413800845856846573827326811896187563679109333142525283845443826992806007724681818691353448108118831317420772649051081391395079560221457057932282407499230622132941138121412799305904805406263824287855158200576496069079827484828726071050602880498813178994360969134139772904638234044311738650043209794299707580589257295094125522333289145201442523661721068729403266320406642727269498415877092795052331292338753136251528161899891029182899215649443553191208250477661602907388358172619750537915309227273752228812354735490659339152881000439508152737645544893557950226157509599915250213904400059244817253510171996796978765742855271806670938273032054035375871714559968998595523428706393902805134223305327457495633766558107631363841991600001472554677504031637279451693701759721775483170923907418333273192428311449521794187990819169858547469267876049191354158220533934170766828077952403124844958303503610570640082766156485207632365587913242162373242014086432861688121046247762039897174960831411093503835058556796512571617131389694545788135041775520348844554022157124096841667178870064214444293433031582932273136362084857018700534442775815586933732845709257808882234760986380500530290713211825182353470242581984428916988040229146980889775199217884156697425292367512963971820888633419926145303841397335903173741158277509521685588770829663467226045685660951103930652464690895218323414432862218725855867779500859704694502548703751072128200920810479881252592745463274601507543855431392985359521745352654472826873510602289553597254503050504117883993314529847854001600015348600657394080066780731157574221033148704326777865236971288107438037382778317663856362769562361719808236335289637795871486302464848546038132515916925475785615026516053914768803679300905567626616976951882171496797503038747399814229552979295254068170388360793023024340929097436828327047467263167245864057098646102246046241362101248512921678289115630958846770366616280517293870635445145949551831835777828180613752420736291571461803822405441090070813266240676396516110859350658463616138859763619615964270484169809188638949139802201148098692956457400647596904572682416730207955302381230777716737946573925369740940021843252915967961140706318340507684662948636318505237364320590878603346112683196133754994851607594131730193550946283729129546004856478941096841473300876552671259823288901970888505074958301791386126662065149009588611369509040881287274089782314398599419502250631847481857128876319840412016378527670788444212122226102)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [36348613544294532688325962169225728,19983776343620637429534239497645663155725275652,34401432955729326045929113350574598,281816538684196910920219998687172235784,27098388734991847698855393933857292,36348613611995263976402144514282000,3248480403915305045320213467668,348928272010818129802198241841128772121,3049094187148236516265884678856758157971997,40891804034950016725963358953181728,40242806545342526317202417183527458,88431287059663199562113333663126607758584455467555,2989209138729811890613515496896480644370985,307098446130092363118580272,353583896776798888393265819896591225394,52093929536524157817404,2989209138729742555089802547448706309755454,3486175773561578226605655364164,40891873363220765035455546491966022,236968727547448260767086522290024252662352056466834517009813836363,289791500574969112473386983034631885391,446104400660633770826764880,2983764622806406099986265253967833740546642,2308629782487614741473922008970908514128473,25962128096455789640779783964758619,285803329829580036330057194135986016861,29856826164950110480566163481203297,200727545634048443732645679314963468902,3644650234838908665820970750568,2308629782974481707271758689410057663419001,372203474579310141894088338353777873531,134472423808343525672186717381100637300792832266876,92814810542832622876906183526533030314785837617790,3644650234838872628229469377162,252563705030939839788697532302248219276,35375028196935940409237765856301712,40242836246231619959664587495084689,24503042582760059558288850816504468,309730732342969082876227689542533976725,697754600885477211883748728502318361967122274891102690549785203351,4991680133381109777697224823453,36348613611995264102518327780741790,4437086614293820233901189403296,180789044280397931634582743388680098466,3054543353178632075598483421523380140970663,2341309521597240974910751932697014208762541,4437082995780556760633517314735,348267877318712142683245419468543038129,2983764622806425916699480968589982935487155,2308629782568744379888528690664498496017081,281816538684202956582497904731738084027,34401432877147376757435356195066562,354245183993957793293813470082250150596,28558900489821015504066916299674311,28558593473437275036170014327575241,34401432955729326045929121403638476,521084514452082658616742611,25962752021862366931282220647486167,40891873363220765539929073771057880,4437082995780556760637812773594,337644682622688420911333418336500749019,271179956003212031039719917882912281310,2308629782568754283408842757536114598482655,29857420400348812579478538015904480,29858074087093430806254038289912545,22068687851210498055109441380160227,40891804034951787901631408023180005,181246186805370930926867942350519935138283427992297,40891873363218994166107038874833642,40891804034951640327678826399929067,28558900523671823842933482558362348,36348613544294975410161736666747630,92814542933886252825460944645216400648388741108463,180786690877146625427060645504041390832,210880473965687497294358623074224994536311906998810598333263398044356771987781687035826934,904040344814216246511890287541567807235314452946588407,29856974723800044570442618959860474,24503517952944069847036332861756155,1287211729547928504647561370817046115738516938911126272,281811021314183953288591506789509632769,34401264523347253393620483181908739,3644646608061341673967591002884,351586728002387961548005855961689461510,271180036964489387983389212711083315978,4912447133983083493446827643660,271182714549567412066698020513477563150,38944762012251852807282781030683407,3049096845928806063295499402831311578141456,265862394705648344612942549387177366292,51026217428439573146002499201679733773992767201514925554864919,281811183622980802515359192178484319000,33103002145452433817909320525550362,281811183563557262187635827371307963163,4912451970867007552095396336414,2341300879343272075559443289259857728181023,10544838510016188251533900306310942291436749129148376814368,34401432877147376757435330424247073,35537218121317955232211248051065635,11419206704401200025327748303118594524987527976,36348613616830967290882857672151850,271182714648602611815201425556213863211,4536115777825355249546074100534,54455112777958980424503,27422946905149826026989546490663737,19148456740462739592814643741037370,1426203646406363384273394832187,21905774902143333542426947486847804,32291319492581300620417374741435197,32291636405231357677767748917236542,23853123972658047144816119916892991,36835133924361464179374987161998144,36835133924361464071286379633546049,36672854840491326993900825301062466,3644650234838854561045811729220,4437086614293694133112160031557,3644646608061449760358647894854,4437010451524300507314308256584,4437086614293658086721343984457,36672854840491326993900826643239755,5159836853209985630387390550860,5546266388730122256313482351439,5427395123654208079483262866256,5348137943378281918468561474385,36348613544293942230364024766206803,5516500206867916803487610147668,5397684562711358952885683884885,3486193907448872443848012632918,3486190280671323510374143103831,3486193907448782354261667222360,34400779244806634040597222914265946,281816538684205374286563181407927276380,20609364711065997166155464150291293,20608869445577374511098800090583902,265862476172011286936547585587996529503,22068687872975737888951016173572960,180786690877146625427060645501893743457,163707095806951563424863613256323665909027014185826,13756440327261171769061206402216927715611062582588363510627,1652315302430981793917121879517798382528120207743849317,1287211731689061386545984753071077159515751818330379111,41657524977319448158416254658033963592196535980904,923179082629305999659778346692471475205509451836055863107735786345,1287211731688832716795413882423629771671471279035388778,904032306555553959089378864863612351303845885512192875,904032306555553959086863776766251526758219632680899437,447606166683197760683615782468577704922341420401486074406953390958,528338069369770433664979823,513830959534394883568505712,43893452080509369971880380652950385,44867176101329992963947234995573618,45110396607160740651623356712457075,28558900509164714061631926932870007,999834471996949269997412914947550249691740590290834297,271180036964489387983281088936362644346,307104498373771494882153339,281815159450642974103518793608595772284,7563155343275210336960400138174705560719339478105752568430929575678845,297767842154864438412470994213272982398,307102727558389216710103935,1481023850745346749501718801246537436631939,2765985240126282349265616979947581249819525,307098004867506436405859206,244591987919657471765518364900140159879,244591987919657472651088220817162933128,307092691088311704374088585,40891873368057206489985558176895882,307098594983146421737624459,65887010150625506511631089732596156705984235308453672570164110,2613538739745662274538548713157635013481359,307100366086913007689274257,307102727270154442511881106,307100366303112178082124691,307099775971259828217975700,307104498373784689021686677,307100366302975838640280470,307099775863050291858772887,307104498373648349579842456,307104498445846681106125721,307100366303098983942591386,307100366303090187849569179,307099775863138252788994972,307100366086776668247430045,307102727774482833986687902,307104498661913910103643039,307102727270018103070036896,307101841790401311341417379,307092691016236518150116260,307092691304484486487872421,307102137334557287205180328,307102137442643678262072233,307100956454758970200298410,329669152269852600904850143745189221291,2177975979803427210865569337747048438961070,2700649695394632506617550450498360368829360,2177975977045039327527820152605235309056947,337644520363417635294140503757097931702,3005542694857550739783865175578043629310903,2177975977045039327527820152583231652762552,2700651025677343301486909396623889470460857,2177975977045039327526787134915103917872058,168831104307700759727837183830066074555,12132988410529487845262913324741374078703899580,2765985240126282343220987881874435376288702,2700651025677343301484253065477275295028161,307072276311779123620624001679806043074,2221528798401352623796457001004328005931973,2613537410436536851207330267066933975585734,281815159004974887521045105129060307912,180786691213895330036846605238414873546,4437010450491282843585693619147,2700649695394573055267944451334757364929484,2700651025677343301479678218842227146625998,3941850151993125098955074540497,271180036954583449817358817478283367379,25962722369331634455210688206869460,281816538129596146542946783057658778581,40242766921588977184368063338157014,337644520363417637064811762051101103064,6228819238102832830536411898198665575206750208203872375769,366309541181893057318065116,3644646608061215570974169535454,20609265639590651898085404767032287,20609265654098647177176492921983968,20609265654097761733460954863506401,20609265654098647285262883978875874,168830211802448826729405326532506194915,20609315163236851997049376003724260,20609265645636166547960479755932645,168829806045304732054867622475435774950,168832483491746767561028375376466154471,168832483432325647298643600667748733928,168831023108737704692656118664849134569,20609265654098499603223903245571050,1370957967805201417163056900149885376535218642663904235,168832483372903314863812265352091800556,175391526543324977234647383016854842881073394095085,38944762012252443301271327436411886,2613538739745424582797893724418202455643119,88431287059663199562053905286800548102070016775152,168831104238376111624879770450149118962,1676351158447707021379429871965142916111817388424500211,5546274849882225553863759467508,307095642855620262333780981,2613538739745701888620248693388344474080246,2308629783948037376709519607059730924835832,1393965405687933247717782063706294398096378,281815159430835933474880638420690146300,20609265654098498594386786967000061,11672246392779466305607487410673417066537219768566065533951]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 540375990203011894376439925324509338878403179107445564276444938861624411789564255417720748885055374799884128543211120477874137891512820007799832641556510281850287763276357412842545383654856448025177178444751791513904918333961444242977524913881127510740254008460227141489846238771827471853990790786641401142691774176178331657389252043542913350630653172978543538748337769548051745523850747579881635417135204930851098134636930104989324047223077766820674485166910300146325096500812366308213908497761381487313551365171647112898469973843772177713783211080207567177819012575402363356795544336619090432089922904603727405326981583150252250201578878925974782789351783906626078588159143546642169772084060483102548018803483248803553127682505363219951312145047463951664424129609121955714397779748469051882643368025842860722039182939244150717194190917454445193265340635208127080533516320780296716896784260390385712652141793718233603211014977528879796550158197317149387076582797761322174013946555554031256567932910653922264873115364893139949535512977815027498391646278946917466083688433584315219908443392637095213618343468514663591800317046678608556046777028007937214832080417045317050998117291530154425392127704906550033049936898309658822871359605348259434479642850808484354047201823535303964062506012658827395419252264839669697609683832664901905041009338869660296359223930963849589379412604083429561250471257693805042959112904470234406397840438167949035947668084167423279482040889624116833297692336351881953215238169426883280526335116453250035572420347391678912355838655062374253064476482756801776418180570158748353270130135307764171143589826350178468769253058393459727798872510721202605948924202290646815775808824587332592096627901218489211847445286373878488097931380899336090081546769064031051521185497425013951038864506357831911769546998812795550697322192328139753426375824463883404801349422510114104147449358278696736558054909081753579699381912739911512833467104201374763613720679289175254964832702132030346291881889948169608460975766144908165223724311790698619774131842891469217028132589081564586137179803433254774153728970009948676317544631801153070407040733292424757517657856524292281557730542843781476104013625973478416357508793866291935204236973927146925849587739866277231979838217970461191219080341509004176398617101850763324754414500300469668863241332499611377826749401302208835584595229983377459738960412978934661375136932468297414784819309958190434138784974783745951638288057289869273341630275679447500235757721637932252972056985146835366493541485327806084184198720121080164915503409877972442805622021024014840665517912425070306288548516319202536892254706953628044697532356622906949109502620513382455634575588716562543507034756866154184761999878947781653533203234391504558348790542756775629249956182283648898557267819206957414187381440327951250893603913731603677547559365596220274363298176266436071431498250283060019837839500661876735244450205089993677782113571399685897966889652420603519424363979610201512352001557013757132220540977702930172863863091539375420807532859752240607632332404213576885390957448329941195629500564440203692248663922451710296101232085003896389226479616256487953578993202708221797645364832094709788135489792703796555246075876644258466811992803276855886002527611401430259414971829618976990381425256424170814553690045786918346788719881703669822113858529269666743235050711112804331906141206975938504615396536047724614374836003643516131599896964419960725672314319175153778911335168342794634705959001140638822462095815710300123665689496336011301624529083192258985055442387229557024513937864811782940767876114979102236821582768758331733785229271055403426062529726648079051807605197158367893619222550288992785196987796653309525085318084971061484106716734658505223374507395307182292072611634899946754900142120798757420988520344658973047081423974565740405785333478192791803974371344160322730091304059659580117123475703910678426523196968734705744434119446970050582773473720533470820678325206923132050433716212584414686515004384452237808342791805017600543876306583520914999841586610945960847953946565410314316126922548643465980143553091740817200118847276407470651331170329167012)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [44715231907040337171460,190364379786527528689797573576860951731489330009102,319035490691580149710042763475686921262,18824324433768419273541641257096357,45600675622578395649193,297767842154855974751142071091638736050,36348544258338844324355649970377907,27098418441924980053435779555824836,20609394405902195605414496171594949,175391526543324977153517745811174196972695677441224,285800165773683075890510620397005116622,24442999794684810724724965440845046214451139792,20608195960251656454001572108047573,11330041810637965795121969092242509384863978714,24621405751618486074931022498574361195305702621,36348613544294532688310568200705246,115709613279,310731423910997518626854115,28558593473437275072209806731252970,20609424062054540361864514261914861,426767639664309891006305521,25111423198109535113332885581654124277511383157483258131879156,5476950207681667727348360910072,45110396656728470197317215730111739,3169277632975053034082530235645,329669314657878820981351927800232547582,329669152269845343660619731597900780799,29856974723800044570442618154554624,319035490691580149267321009060750693633,16458891953818143886143477998843836195359790339,122050106444935443812539099759860904148137310229765,134472423808343525672186717381100619281996276274439,1101580559825538052688241634982946502166177450197292296,25742245357139587072065261605740355778358387068479534230511670257867213298858229765385,229802758103218512212044445552825504047262901722280995739334829980099625227530,494488146420560816773207308,329669152349084389163555709875080533261,110282352043646277457852979897662430396886672847824352720459022,10397210095470824872379053607576649826121299424510351774992,168829806035401209379257223653344318738,4421878881678366561323925612962742702193758389076683844097415449941268,20609433957118720308205377103205655,43811946043037579180002533047440664,96623378595593419558343477928888088560605629567071040967021858,92810974248347523759699649386025763366454081721636,3054543357965766047199626479617027633780006,155295878921107452518589516111337754040458078328105,282480259840127418054408643319870985519,11330074484392141520156611077786818889632716083,4753995642296361760984998614324,168831023039413062492674823270498178358,25742245348091783785665977432163949692004879927334894736538998878234924623328661214535,13560280877932103497444412770266746241533582220033103500617,92815524346369336322367099837744558400099034535242,20609434019986847785215778357646668,51026217428439573146002511831293052637021657918665681956902221,28051959691997847932707919545370942695170572260950848878433400288996365646,6228786308278691303830858555485959812455237087472497595728,1677031139817756985902503183017230333515093,2700649696043699324495347059436044650157403,92814542933886252825490655206159249774986320090460,2015865205591647052364411136091317628068429446899275917414993097274631425255118176,28052054064977429105456262200080565906990805029090219238061826520972006755,447606166437992490392351740450328299844841674001001433064397706598,41216391921714895130745019278202215,36348613611995264138558119378982249,229801653796846370264743276915678762586061247679294199893628388128323268908396,2308641084819890700932639740295612485342573,200728275761249002707384825279825778034,28558900489820572728165960600425843,290370052970161854091564477485846026588871671232435573,6228786307182565075832681366902553475247314478613026248055,271180767448148981820602349378037618040,1383003664255448561511985237838963123902946215083480443,33103358709663842742498945082856828,12163225700840544527145403180251292755143472531969605375360,417973296122736852437605440536410388471687887093075626328921146630920915391874,40891804034950016707948960175265155,36348613611995264102502930590766473,13732668690003615902810059699139143446690659744077180900748,4991675297235109457012913378702,40891804031323239267119471429129616,281816538654496022417107622021683221905,281816538773337057115110561200664221074,46825518616197769787405677231235006635960620501555098592421988085984073111,36348613544294089822331009730647451,204715715834739065411480228216118580636,180786691055417248476049887996368328093,318458283744047574052888084259167185444360493181638562797649504414909990016414,271182714648602610782129703237834249631,319035328422428814843653998476259628448,282480259840117746647797676485285156257,2983764622400728185260817208937151482697122,903463962038307803116021717432368474117152612351711720632767747492,40242766921589124326005875112580518,40891873363220765341770686139241895,4991675297235325671588281193897,265859879706664532434231938141869577643,34401432941222511394496344577283501,2700649696043699331753181873957096516883888,2700649695394602796056607601371762789848497,4991675297235325671585865569715,28558870798603771158446739052041654,307095643360067401065305527,29856945013238511299404872841336248,337644520323760029755662765191688754617,2983764625483357318853965476566567692899770,307100366303098983944164795,307102727774482833988261308,32291161032627871301385623163082173,25962752060549764136460023461877182,19358429906701496672595793592696779321760388543,3169277632975053031883506980289,3169263123504034410500541158850,923213230602298677145461053304424583708854644412107500819152377287,310731423910927149884642760,38944762046103104120243892710249931,40891883266741374988945834997716428,2613537410111780591293612444441585731900878,4991683760158784794366862726607,2765985240126193174057769307307064041018837,310731423478581585657075158,281811183622982011441178769421579326935,307102136325647616044307928,126335220122834473098452178796206272910613016363090201285468791633072474947223785387955673,307103908510236331661465050,307100366302907668382488027,34400779243598298606864944455751132,307099775862982121600980445,126335220122805523971728627942694001046748713753220752372940581319266289153196701788509662,5041198931037645134433697600991,1481077686832242582297137764856648096290272,265866208472098048201201292958958622177,265866208135380777286110816674767181282,265866208135380777285984715885200807395,180795615781165135399702148816849507812,180795615781165130528878979239771379173,265866208145285504607391823870806201830,180795615781165130528878939657352779239,180795615781165130528878979240308381160,1481077684479304749297151660751038913451497,265866207828353509080889492815659668970,2177975977126149154066095133882093396301291,2177975977126485878593811967150514005087724,180795615781165133038194654805926057453,1481077684479304748087340397420871680824814,2177975977045019515651488452186304391157231,1481077684479304748087340397420871680398832,1481077684479304789194360003107633001403889,12132988410529731234218056567656957770054505970,180795615781165129495861311112573490675,1481077684479304748083651012548743569511924,3307908781126934531351048033781,2177975978505382722511054544020046353012214,1366734840804053956537292051786639048021495,35374939041074595559646182563780088,36347989618888102773586939058099705,2177975978505699635162440073219302025074170,4991683760158568621584748942843,265866208145285503574410193336183297532,1104567138421423751469685264210589217071201254132258301,134470283622853598205973222665727500704411877119486,134470283622853598205973222665727500704411877905919]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 7879425039264856804249224448884690197530067275599929578941315064790935420668931654968235428635264618364814125414466763122491018723900113837362959203327416301448641708570061041055425525037455064379088341815917400991861159705207839170741945314945574051888831974642324839789262039452610319027902234697499274547297898745141158721695127622814619790973283564699151166298669977032534066033964192706955042912778154926826352841544862386106333595072559858355091364686837186174275522292859798999984359567357367636314306425358384782295001654482621627921201585276786093722924939520154278885445592721693444510716043002884574823037226520595564298763729540129658926502476240862333118706364843380243523381383398920003817999988947028772938058633614959410580362257582740196583103572169033099851613945587906612084270515744334138939161817223651864817044691747972567143255853980773179501057837936243485698113123490681033190280634759302472257355343227983445377517483532078510814760582326355156763730832690649051121135266313507088124724898920135227753542350265486182959866004248943341916009852308950726632362326203011636774470892677725169717794028449591444620037683369409901165729583193085842111161680192932304834781002660928298595986314452404694813194701058259083330397269233611804829645956995143417062046499360320446879582150877167166410432079676416067299631580388737331221029155944294306903337565954884418824776991629514596783022518082658519795188700416384477176222408868697404249844414886878922606273296951946309158282043325975930851052603137194239144515147344083381022468342196354019439894864997417914527751613171728449122741201669440051619893315957176001668421619624439173694264755909080043367018304832526246195223995075507294969385076379170509330922125404569595415680030074093703156666294740792185687202844749555005572052251784237929169058402898088411383797611074454286071907379770341387714299502717199602328291805654815668988735621003854400281277644014563295053234947055533881182829916037777472291559607086761094303673269857162244349476483698079193439545171152129026554454994286654152945122940222693112172485942439400294389375475091268780223895755607230201003146872763838875229055161055705446450151850510130021431468638931948121499562704046742706784345818299873688631647559460845556583389372784414480877405565814193487834014539078572364662158711909950938427145204703380476335494354847629682694091155752010455706213015055859426498851989486541815763567432434552023318989253285717720035065316079050802884869137251350158612181770064422948644142948897244093095731972287160983675817862019937183065255837795921905249440856842969879399728695063640287720797167793311439717895959275374282177821042196448274515721219784998837468584019934555547075800753664379616762302831758269784372440906378991687917166056824951670392317796973532313249586825380099383217266562339826591562696696808142562492843887375010618544066748626874080536234190779859457024238484831955431459184239879087398663978290668344818498380669535541027042801704303299858894078333767295365893370452124027970122529195452464069530961525711645153001715186113665924595266037897599718872619473028760832218329682605158097109916787161504240972581440172213507858029199362627276923625114131337477425001200541707907977966717569360874993597427441639296871448108177269786064571777156448923426377397831252044001359267188188900507602474893424040490866131783450016002249536903323715326405405185095954373783341875016083376026274296316742688392900268307732785857892719533235448328670524627508857565870868920675373588039507910807752577173341573363884322478778661105024459378905732498714011069499416074676115134714795331920491081906925501587796110364585)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [760349891013496713358481612170721859339046332064011776,11329464629925234794331211850185091446994998787,615380728382023734243825170,28558900523671823842948875721414174,319035328382785708741382335152538392095,1104567138421423751469685343468975319781980315706299937,281816538674301853677060103835632277026,3049098839365042601410484820981386169423395,337644520323774535094610709665668273700,1287211731689061386546633809990270787535718814485583397,2308641084900911383697794528023898035066406,307103908510306700405642791,2765985240126242691659340722518060005987880,310731423911032703000909353,334986064332213170847234989357589730858,11330134395357178933311442823592678186934507052,126335220122834473098452178796206420036174538573611976571311649428433609231484440558016046,3486190283032686908988200064571,20608839766454406722777650705667645,170161792300235685547916077430778271294,20771703161649863904442656183227968,170161792300227222624510989049486317121,20771703161648830886778927568590402,154930592921679102282676794136247977344605460108867,20608839766453373506935746203686469,20771703161648535594745362510714438,170161792854836450515701271814878467656,1484759985717521313234981093504318798254435116671833674,20608839757990892805670935092729420,168832158973174973033452199710103115341,168827615366794498249554919916717413966,170161792854836450810939244587658450511,170161792300232058770511305335214380624,1484759985717521313234981093504318797822089552444266065,170161792854836450515575138034594551378,170161792300228430812406762348499375699,2700649696043699324495494327143859666949717,281815159004974888111431009471082796632,20609394367216569864181315249509983,20609394367216570152444676750055008,19224625390311124856475008261132735933263910499,1287211732179710479923571814734013226645302157484758629,51025579760619630532761147647594859531012671317064065286411879,149449872551447612856631926686850710458240005838447,281811183622982011441178789212788627058,307095052920141854283798131,319035328145097603719424473507422934644,307103317637965220652390005,15745709113416425623530898255427199928396519035,6228813244119153518723571763990166960690552828405149963913,51023372727553640223317427844139106353092084655737419725903499,168832158973174973033398127923245815436,20608195960244572075518170858788493,310731423910997518628820622,307103908510372671103309455,307099775971068512657872530,307099774854175805069989523,310731423947017519554762388,337644682632591943587376195696091600533,307103908510341884777731734,307104203478081088803182232,307104203478010720059004569,307104203621991767179368090,20608176126610970003109259566519963,20608176126609789285381154980239004,168822178918339627212551459005925430941,168822178918339627212551459005924939424,353595255054926325077339456348680689313,2983764625484199120498679054606510600361634,354259869052722055960056830256759281315,343626045086442728976826373774516524708,307104203621991767179368101,6228813206115516428318190507457458707338423374938097653414,168822178829195858077629295662528206504,168822178442928337952175293372570572457,2896652329409956463497373729284106960836266,1101573981061004984466064551083386767594781911389017773,168829238127932307132125065173004588718,2902096847280285339061036495735504072971952,307104203477876579103512243,2744207168643302652970964867352880840840884,20608176152002101293577846396032693,1559526750019393195851834950636048182742323980616701623,20608641670655512716736332339746488,20608710943309770149683607255815865,11329464645880271367343191649681206351823443642,760307501042462914639459527770323053570053829772285627,417983469899142690917182318765521688584947288761849536179060446911,2765985240126193182518036399291826097788608,6228439051099045391908450788205169350808774122068548622018,2613538739745424579170968673429205325059780,2858540704314405215737724545984237741905605,168822341306362220511468280791691990726,2613538739745424582797893724418202457216711,3054543355125941481254251634837141770344136,20608176152002101293575647372777161,20608176137492630274954264406955722,51026389040993711233868331655849239195081802434986119468422859,13535760970107591398607031988624113805542737071809115854540,760307502113160066226156353838544343637126606863046352,20608819884451225611557144156444369,921583795474525787829865446917132650799174592574412988428851222227,74126245871192501223879588248644529417235590594183961721804501,170161792854836450368127321424225310422,2967431066192226137598600820147839740286681,1287211732179710479923815203649257046690389524500190938,13266041753088139692047618278464861406609073797876610176734,20609394405905148075365978385356511,19492234365260308427360169792809627636250973923,20609156682730503170982401571428068,1382991290672593887100796952488782535890662,168831509767683628188111388791127152361,126335220122805523971728627942694001046748713753220752371723636743047188927759866711348971,5797086301293501120377600339992398558012862816558132626952421654140652,318456296432045259344935449052938759519124610990533406919774759222530589955825,1287211732179677784901991506458804207686957594664244978,40891873363220765341790477348542195,20608354416571813961219041644517108,20608988302330026630411814737286901,168828832172687578894311466485787072246,20608354416571813961179459225917175,168825992318389304531473313592840034040,20608354416571813961219042181519097,168823639380556304545369207983657195258,20608671370334500128080759590754043,904025729798185970027545022514633017505628662603912956,20608988302327813021100954394007293,20609315114873620439880902889707262,16414731488647610877392913737811381475231405823,16414731488647610877392913737811381475232192256,904025729798185970027545319642003110749957963538437889,51023814152119558121626780657577918536316065498972459515352834,47489730792618483418927881096530847956445424791494684233143709978522425091,20608978397602705349404618698266372,20608978397602705223303829131892485,697754600444118496114372737295114418276620102294854792006285137670,168828832479712428214479587197451769607,20608354416574323276894607799195400,168823639380555094734105877816424568585,904025729798185970027545012624413100883680421271049994,168828751013349485890964622987837839115,168823639380555094734105877816424142604,1383022528828856267482584420665419450554125,168823639380596201753711564577745147662,1383022529072245222625827336249110801159951,20608354416570780943550914446628624,168823639380555091044721005688313255697,1101573983068170063626164492840734770475526778312988434,51026070266955068987073867672379911399624577623473592547415827,51023814152115904278412141038916069520195597462074984788760340,168830211376556345457056456729799694101,168830211693468996842585655985471756054,760274131601709990162997885070932859712667478692836526138924996375,1383045793158508087451970493742538407581464,38874059575329553734849660253486495148488518802949689029521048219062212377,168823639380576856284771037636064646938,20608354416576684784388618722645787,5716005686838218720168941463921577314522042168649647071932158824617756,168826154864920218476916159563933685533,168827615079550089794080900003722958622,92811777282111549949565774252816710725364934383391,1383045128463657890210618315505524214732576,168826235865795940937318631181648402210,1382991288400795651644400243265737643530019,168828832142987899464394432657194751780,168832158973174974066469839248656635685,28051959695289660565415316704295930967914209951186957443571927641552721702,28050638476868540315482755202843135271966419922066824855379413864024217386,40080557159943335554609280177116972,51026438095824105625448861354554719879647861308831007867017009,168822178918348094415889457843326424883,2373978623799004117017057022099366553982773,11329720558159832536891078458648250420499289911,362233777308136082735086428895001843513,20608661482531844561178090206140218,444337255002009573680537873754607814501278412123529178248613304127,307098003750571934491219776,168822341306396070434417483806145025857,168831509421015682947571661931856041795,20608176152002101293591040535566150,73925378615660127528759619792002193529455847351749177464067911,10397210101682742146919483008226838427341760294048488494922,168829724915638504922364432193813878603,3005542694289365975941809600739258006443852,5001584849780512965636925626191,168827534138103948896965588483840972626,40891804031323239213012503956854611,4991675295168767875983320192896,1511636269095625782332939311278085522835103687785060231,28052054063329111744378830871041865092576672814910402275017779415384954865,2020950569119281626401460593385149961211748981290163629376272111180143601895354752622324193279]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 2072820358726140920354303855024349871321328427730542555401299775286337535368099371421812899637946336643999340463094945346071419556258040942824369643062073951670453573331470102069280527335370144391095879574864305705963261264555689707671585374233089423806702988090145572231726461748624266080225675739111286650973625583343846765037456397504500771683103481695830528246558894697754269213995841740083530054088393204509798949495361353292222620529471420348696970822756354039298574151227641594587545190019623745779678934191696883810341413006041473611030554750101746240792956260889991776460906768624544141717636710666537621101440106426492174531798305936235158819185967961650870268883866178035514262755550486381688371666096961763268450934188116918840500918779298273738311840345751447980004136151733542362176596321462738847865178037246044613127939062297383214828873408148183628477985596607258420109345819137645473964079045814011066873540344802077627381398324558651801406926164378545056196822379556357073066792608139883947006762570727511900539688427469239269985730755790430218129835205820436121875366463160206738571735830101029030053313644874185322763573129959545430969404113815918836779418908278330748182435889214856237322642719382031751637935177491644435917871834092119411228588936710476547336148057751349956727313442423197847285162493296153996591632133967556346905119783012781568103528004069873912511473455179114543058943185979881353098200030226402303564305590047317117840963229694212058377228844347003339660653103727889329199336374318555679359423570446515018775398946149002230253214713764298414432538015887068431054083277358053307977571704842734530708203106854818937508410335194287840271591606431315435788898796573001202687285365533375891794596478762038487826327877493633552485029672148856391303221897737650735989218334380368157498838108587696921965127238458561587367759990521960968648138893220751807674533032103652072082819046051070947619869160430064192861321318393818356957064146679548411534607377743818902531361120745977100887204333924326275776349506348115679492448717591904491450183979586325758603376572982893187563384821228928274053053140884446800235384572559605075726882894059368237358666129297945818258065616126112182505278982027849474797299746955861985204152839294031182384520481847012630653354411574912057975302232722323027761179496152167711147073268840678147975097986296122468071735811691099994687193518608841136937999573548065971459292113414853852356734722493903001595726712305755341670102563246899042129335670713201583497158682356724519364593224469077248061599123821980875069929091983863806124726346986030678293874258041925767615074358261498093945492204023275874465146382866083283501778610974346968107594073547072568207249242379420668736529783490738926090852225035254894696121335707409986996236622404552998896694998026650316788662274569784510739971866177416558808043906652387800436130942640802238616208061356645536800218741879080455786953019393959495574345260091709859732413809234614347399989758319567131226927767357587785961738357985247455217329836890527577497323177765850547908001241781920845871416926527147222762473487030225574731840270502825616490782331379274545270453049655966565160892321424534271429747557234694538428127789814267850769446329947143966006284875943574927516537837983308625700800279755034421811315825634971544509598146686105213600340897405792908721493778225210850531551123107303606807484558337754176722545754868760910236310873089637031929897154139385383485480797408227032231874919662165619693988376166184485711959558190330331534587777066392733564524370041193849824618860208176284735528010309476074025336338325915857879258385817304193532630423385361967006154021538449473931891306565613033893624458965006218165280795533729678467429825492251034843614839865930373543395003186958038325806122052879151385584358878)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [229801653823812899351857733557927490191136437421682750814957618387901469857798,168823639380576856432200868437105580041,5397725662351834653604645378059,831064975392311138784827375127092145941089091959178606286350850061,126335341702689976618364991597458043010405780734771063397236141563620655478281059002587514,15421794641441647536421507763361577515918674406098652149523035972394017952130033359278,168830211693493176391761420719984482736,307092986236221281773492657,418008581346866712127674929901666019695263563650116352550132652506,8478221264718500046253329060595749799436163967151201815022493003592748174314024972066526605711854,8478221264718500024021247927031040278110534845483123507194655947789759878738168842547205714844158,13437681243432288293008652904806414616532196380311258339839]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 386152077044048522314670395908881629490011086692666593469436535623634825188567771758096922808160954290028750161469317300282304731275312308263873669067147477201771752697362558939869608813951052956598649607217203962387894082994698914597887010435485469038613049828955209841354016852086859165956063938430536845489034570781127267394629520170661496866382652682794853524645414025369679068600155004125252007437466637539081387920319969846630827930710852996590941024665973740019665355381576676514340765103410769357981718269651093568580832277472008663872291912343380016176923030787931965343681372582619458310073667891727002796653852841527008332291657962461330018441541164020880826517039653595645445306756882521005165251380367118360577432274136465076591896818333516729539716297649532734484888043589207430639596788392453621457739388312680660933708001741771556739672268266609326946644710526340706801908195588605417394930419006178308343016212332216320666193964759120809520253658049707351993393222558266435134394720572968271761059258919886759570922973147133726642472200106954835068829538298485212787677405147470264484170210818789005986031025282736645339499396382159369949183683630503710455194916089159331766812529460183912087468397247355265653434988589586360710680012670985954167264365081446252181452607300439466794648953399389860779375065264979934718826047299589953993940653975450846858995535982592462510688087471546621074378167593698999999725800684252449247079085748357385617045963152950734941199294280587359801291726096818744981096749950984981902762228581984794572254151916791427276927366898584351725985423458815016779010998999684977734995021136081060666973206963162262173838212524141756643011151375533564002652818415761523422593011833745095812400274892129309304061030790834615134708039608959210102192257777877784635181687325551150585242057599938252104538074043518974398852765036595898669993285403532817061732556899456428900941871877455698354691262291501297703227685247090885934725917866119229944630346335402089772945740614003837273983348249597536243053813023595909634528147670234646473560094404918464811138696382156278929525340458676350635354219141226733268774684325915383197851896043918579941241224681243880749998027042642810384052321003252220991062904421243070379391077914123495499895282612058462968020621019916026787496356010535781809609229712024263337943817402488279886679815966204680606999339015023676966111256537521429517321371617860641655240734363679704105188540159328876577388923186189773897912922607548769686227496752626705393522270239824813113682417298769882279535681615293473365083928308168376505538327962562152010908595079874059165051765760533136981442674022314483833312752530301320590495026746248543442942946969362019333703413689384654135954385493236950244904287549883849914468383788114015787024568841057581556378174438025887182750438002461)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [1034939119228332507988415780039533858375160648218625348404499207739816607201507500882709813852,3424323004170492275095047949557263202468772877342857804194292981570305,168825992566018426641026379594749975298,1383073046308249381507744485286440185797379,281811183563557262187635827373723884295,2221526139215481527250868515849630269577992,4991675296792387603650521897742,47489730792618483418924885018085094835963677838680484340657489755377113875,307100366086734873920674580,168823639380556299970540613720418294551,2765985240126193182518036291205435040897817,28558900489820572764194748492192539,20609265654096875280908301063559964,40891873363221060489695656701369120,5716180110321294854817857713842271173492903962301016385874082201869094,20609394367218046000085551873399594,168830211376556344424038788602064804652,168823639380596201754216011719965547309,51026070266942644126766716308067411241365398476937360478313263,2744207168643302666269591605037541489515312,6228813244119153518723571763792069954642533452227322682164,3496051482825508956677266283318,17363842321789279129428211291659065,168823639380556299970306422137990257467,1704302915718581947669957877575679968647996,114008457176463619375467602817140995909171414833982,658902057888150384533248831,34401264526974030852446775298759488,1383045792915356872412319192468490000833345,20609394405905148201473367168981827,289792312475454695394662446327171521348,1383022529072245182725961725909210256087877,184525911754837131632438880769922112273115837111110,289792312425955232286144716545143216968,204721720061820348293423014013020805961,6228807255979116566900464729381147946334066474155701443402,1382991288400795651643957521407968614292299,4991675296792387599244421012300,3307912407461527382483278535501,334986064332209545545263469787696995150,6228708466507048847786738152143485810690434017875532192591,54240387573487496787175033417310524231113087417403203377011537,92811777282111549949565774252816710723165374258003,51023814152115904278412141038916069520195597624217766050503510,38874059623052399822379815558220063417861890990055347524368533096040078167,3424150204695866737729828515972055100212368334384509555110522759781208,28052054064976022985627677909881193024408314644100775666311647037871233882,20608176151999740110349605712468827,1676351158447707021379429871965142916111815183763807070,903463962038307803116021717432368474117152612351729735031277230944,307100366339009033705823073,307100070830903845093579618,307100070830780699791268707,307101841718174379627912036,36835133924361464053122432776837990,307101251638697344618666855,36672854840491326939714692990671720,92815524346369336078631532366491218702825454607209,168831023108737699674547224665827711850,168828832142987897545842977010933570411,168829238018965774248747514017849154412,36672854840491326939725688106949485,175391526543324977234647326194832509725482944961390,5546274849882171405108670602095,319035490691580149267320830926982093680,168829805926434679446998335178805779313,10397210095470824812480716236182840180040893144152516336498,1366734840804053956536848591323131523079027,92811804863913967562652511851121684771256347105536985855728502,2613538739745424579170967214258515662478199,92815524346369336078631545665265566302902100990840,1383023860653426429764815820675412237097849,2613538739745424582797893724240081035139962,6228813244119153518729553289971199082118493859386843700091,168831023039413057474565929271476755325,2613537410111780534473065418492716635265918,168826154864868225368396694893473340287,6228579755710354203396094010398382907713177156891639716736,2613537408164580138869001782024896369859457,168826154864900873449940709715113122690,92816549630694336121144476468976583563630072634247,6228723436303167555555886223611295981563724025814963329929,6228603703146324860299847748482631449517543291294152137613,1383045793077655770578263409468454366813072,2613537410111780609435322149014961551448978,2896652329409956463496635949593158105504660,1882541481167096126565082581147250435429039929238187257936234205798277705674136470,159680383920212446636974131073305318533577556892569,20609394352709459542370817854020507,229801653796846370264743276916410450057803108907557566073381406991359049407390,168826235687514440950027575621265169312,184525911754837796003008224556721555881528105638817,18418250380649432011517205115313060,3424322996134527005532359394325337487808070466984512905655623760485290,2765983910492361030180677431469676617440175,51025874128481946495423222780591967823071972249475223602371505,418008581175254163469861354028618872214038470303754620244555340722,168825992318389308811622370443855862710,168822178829195858077647323270211574712,1034939118803395951561929933935093655763759859885612179945323123241227571688767276684927081408,103904689899707240451440456637029212176037475983427935785154210379100003588357750528758637904653294537,20609027921241969256384516249263050,3486156429862930598415211437005,3424286800458638127568761683660919983916167829613756694362945146493903,20609394343031116973591694625348560,281816538684196911510605881037619993554,20609394367216569377746364729269203,760297033264208338880996624379067982793051911045905549435492670433,4974528168267041709564835131611360158787575989137223839697559877688302,11330134400007854187130188560691185806089690096,15421794635108494701178916336878746278865301618595014849849198564184605573155611122673,46825518586578687755629955148706020171436365433293582229144078642314484723,73925378675537486242098588347295993511940684444325430982614010,2167045068674590728133409362208130081463291,19310735824332876508031026382445564,126335341702677306999748272051359532940057661436725768848065552719755632660348089122528253,51026389061933010388895215348744613345002659848204601669327870,1287211732179710447356268874384893966583030793985334271]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 4447046343656598522668362274760764534391912371579571192730687305538203097277711894507397543855455780067597495015149083255632398982802383416593951340939887751718008441971945562716180478973765195211989520151386017767174381883036968634599091991327412996587531616491661163791673237629402787770123068503485694621372026816461868113351051850051580426044080541567958314589578535670189918672912802372997932676092887391396379965610791945165365686694469595793206324335574830904755218888776342318801581066734102804163411398351838243322531042880049732270771225068343387292316012957211448933805636141776190630708284240220758244306418814812598675669953592621012980941822514408052426966625265152849848879729433854819446577544028316709458770528112392039227422457223873364977897719770415504864164595841834150255515015097252082352918732509578253813182613189819673144883167270438731156689540953299852900374954301161037087965780492630383610082936068752001105419332429512239462683191136449646301617965971420308214923901141699246591473239907993004271414849564068724149245603745339470693928036918176879068542036147167773184331254259037961907586244057360862294482064249837010351698819133723562227351476996148432438186367610272599829961059545433859516825020090532550169262833306406464097494289175313252631330473062643634405477997846196753076540406008261041317692259670681560759605790432925651829010142238885465432986934188773387333063191179043518532967222682268619950930891634495999980360901112871108170526917184461734484868797239344251269283136585976831188208243712782247621369335880996004013352941918468346213814338336306723128440836110424700163308105469724800105292414708519607399315840039444549597865293047241236195607948570038771105765249398160600426331075676072053490394943883100218166677359861666564656065617124394144300787626038091622184828981604450175785445045048097283044054821680902819239697381340988575373134425463631241203919886104532948879064050119952898230223692271790255941120686176742473585814935237738196325466353914001701480604595695204239060363095445278105355873899424975992907144290795525529622934976599584510381437812970452453775200208662343802935657793783309747906034772012818283375403659668986469529252752635291707269024017995495255565741015805228166045931903277195519724005428194138262330511340452055790722614187299978742809310643674748273752173781167735622761728637662011428969771466182797548730751916783897830754629350243350321222478247204734751556900945688424913518818097089598287559916546211566229202769529497481634786212034799015772527698227682966543214210055630157256977585467756486311415243319341364689554075683841886416631923871138938558263501331515273013833037793106647516392084433116807258986500947594847901055313653911120401470151558909422795041372178921900158822652174360014481640803739300251067965525672287367071826798627093088862442239294423149540367549461785791529328403272111304432886602221083471526919094029894466288166566708083198777504071152126238195038203472771701088613542204507192717122142924775259055819928443853232905018857894790027206453550905622190968254587954615915056838061750400914815127783549201529939251298252199766919105177113881861622321562470479122400208647255016685926353935853701557794505505912590943236384507814330183066817040932259997239779951220128402280912425069950826504502130381636744357201817577797623201268253544)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [168830211346840948811235116390183083015,2308629782568823608051042810886903964113929,1128900803579411340753125872679970821454420297947256820072445403570226014729922700231695180997073799912469,745382652656170145819648412218088093757336299173583930,1600855086957507625270487288325249211407543,291121296498029971516866750780102515896,291121297052634362819298826292182228153,207379932694181875549610112120989162682,207379932694181875549736223905671814331,60669120781149981170811736658143068284333162174370542426102972,291121297052634362671688844905486851261,3424323005175000243146251004505214057657624520154017869745171060759801,28051959691997847932707919545370942698493642299939202907993336519237967115,126335341702677306999640425679860510412893039372629743060676608262985112705913263625444621,15421794641440100952104544150373597462511357334395370186556674606464153011046645341457,126335341702677306999640425679860510412893039372629743058972856111866768487995559295163669,3424322992117083773265362235325033650718774530943589862088289650220310,10080223764867015636434416023464348139205027839317109226573094636660212409186719769581646694685977,271182714648601404217673491620494581019,453161253772665065348125969260794355428831474502594612572007978232310895932033378989496542146025661337186922108395007]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 111015209831940382111367702264217381676436628979621669887571764091055423091593053668038816357200120689990829534921972370465817441328756544923374264893323371310607037466832581136602354725964345503428598856254895762626212367813925021598004769784671320027259321469249956457760572744561575628290614016494348988518295193848030752853622726185122367772138048731584211413747281429750631488634019119803330034340567053060627843301256237816444019578060745167055631840390750589887417912727582769578267688623930589669255450780477087235006218937450139713004010623743741210841091300043045302302276230518037262360529911041462776658026389321362071894456783919004908144637266757104575073539488408500727685942471463769547752382121251988716042719592683410535117638210337112198779914886806131440038254432741665876459925866630177633741519467564395068055842481676430465417018928429553402374562283985382514208924105486041553094985233438678660228976601292529581684599491001433357872359629884610859495290133624272195503782993760393253275009979360806254093957246190270463691956802297310574146713743927055810139665814228424846754361812876384621966456432862850078184321649556329454645200065730700475627996906317564281192646098233956589472343632444169581978940136700945484302301614995762465574556816408852455398588248776892929503631459615630235783371364065281388119151891159182101578706306038264228526503932199699098284560992833081912701019672001316000839603503599508892501983191509962314785103511230618883032671533798669894953466266048161425722098967746240382079624313277452182917279033204490226528343801716891519104870449215520395677820837744590232027602721715001934691913278444465073345895958212684086921411501998122055910753106766243969560198322175319145324000343060444904211882168865563924283659318512918259708462898306737630945904136527822369455143955808317171632676286326863591971861051807718701663708539475007331873195258350604182099061253846197453904576640032297653572038427643722085729177989260181411088978511023774058050361587321087097903748742326981253490642192478355503734049614897299772927625200794219873694989337862642517266504899264784529825297206582427285878042154294882349662916330790968006058657402625920436346340919527540204756118870859081388068056357605056651230232560477125465427563989162490720464366368155472850249723697650351853028378427108835539454983783069820838129366505088308587951982252469003432849579630498595959349096860436066977038734749377823553025358326452809300748396496179247490893076588157753384119888081007419999994567121162849585795537277808474961742858582334748720521198807735574449224741732103666309592254661587339673698592180809870289535480036988033911785271321790016417289548492927839048024711174020034596969529456888474894945176033260689037554942329854959929113745774609365778950440132423653957270925462524107941894770767077600913425048212633089047355587158890111536109401504088556)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [15421794641440100952104544150373597462511357345291716682003522474593111387694770003542,168829237791150955326400902743401569879,3186981901060069659763736572058584710791366147876033329094503424812291202984713818,150207039190337294883048802781220904472775614030936569653755289265721518078244037450636896,1254395962863243965316350203451558167833182393970544185994504136166271541082825974476285562474530040356463,1548867523698593519353958023343659752487568419114530872584080787045654071756329833340538816420454521969601772678258352653913140893458610824257179,383589347679610131234538517733486579950848346462485644252464078978119290330781,189067744395864975504338395760685907977293435383030636709501293273476656521637665653024670633340788596610306900455505063339026284687613075131,126335220122834473098452178796206272910608266259750534829936928211178136313488471964622525,19358429906701496672588539889772793392808173246,10568849602991096748021856494983375937882746106703236046533,1383022527774171007991382559384325200453327,1383023196039002629106619687598365403946881,1034939119228332498941054367169417301302419777808761491813767293753544581171939047183487180727,38182514128550851166048506843124315609265969217561519755329550396467499941769282864671870416423145523922178514895,6228807255979116566900464729381147946334066474155701215184,315254232085284384824273392497821818520937568076841903635438390723887342797554836997697970745463204659084306264727542,23079924638534347793172780565460557351243956440911005436643571806457327007363954949998289099004488201893019467207670006829782567722524667,32291804761448299699128570707681276,5500493954965688809139332261801342126540345189852400439096938249068543]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 25973574774679913284981700157688009308649413739863930452684622075979921686241926227036388689559456199904822785785200900392799703121128923011161330291334804627024637684385383968808329486033497223663471880647354671415634349711907213737965663566247243280149219077702760861186315399782130151899091942091876173111951691462474609717903021274085205371431886768759674631748018105423540288837519131056563283044886372342546523112849091547533492996728769900398124204797672368325856673766100713605841948097197861369332071121814457674545407276518902419253482967940495488087832185370288543859243219553157972256584406055016730250647116508627817913082782122821152343289920644619051194887239790753073471163734593393187005123177476956849290003351217547950486681103316660092586033191327400310841015482968239657645415853341193072608102510747701629419006623801801585890511306380322339772854312945301712246713642533340976767748435272213207336314138679501697643227214532775097749553288292730494980900904106386645380429720648399581953139566692139675754105965239678705364617895743513429634426646657699709578795362787183991278599778614142920058476257200120059730447943226524809553225944707428336755220207282218251156930959423349828693392471817958232169906960822870479276276295132900957548661989203089378891318286121087572561976198152273203832448811836211082558281388446083712637176492542104163494157745774879483368914194272639257684248480073590192550069794588023867262702489088020478123079010900235604925414593225065762357722651883367977775091477137403663388007188798977005268556985047249230401848309256016987739826412155363298257561065938005436815159553807785006177665456943324155446524367433401527946500624997278356196354552416494437713191716406238477077881251873424620963206618718867960926909570283425556170553997089587762931285738500791370605615062913448748942711468017076095026618963737019711137928176098001227492406590654164463665530698145913416025946366023984439154384683053984156533111571109111766100368657342521646971357916451127745445567162509949968131059013647054066074904275104688599806062876593694159247243477288120579471736626896080738799764673917100550013839422662801691028832301820004931887558871731755604252972383570465521487117221929171932090965516631510674539823849092443465899223536096920346032527159717590078982238190278081067973302245142379342386821081597705590264307511092637644575537587829116573665940350603037351660843248970739476912642002678061687389585620198105216656550173841981726651899100791852096252483745963879952903023313173364914161261860659109450788665978610325954671578490315888615174061177607587085250667300323862864300122078762449602483190887991747475116606690790114268095049052397343493934734153234446301994355066508913788971252803219087489287094739585697041840467013121184054833586418053663621849441844100261823573761216564394242235803579843165)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [126335341702677306999640425679860510412893039283296080543672765350774485006340215720222883,126335341702677306999640425679860510412893039283323316425306398277010284013005359980585409,126335341702677306999640425679860510412893039283296092506724727415017341140603758243324411,16822853589744618321050434689422451387019566111789981672140602885336485933012461177339300660322815]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 7278794703871191125848580281924889038123410246862022610782819394320775839583281387284769957275106227470038571695850077664241873694445844962760964021208923927974927525312524865502145571477791834191468040129519857162677786618844439359757778855331467031959111765389446165291824736175083683691159279738076236642707121860279255648407494961724331772776132042969474964003000270835377627678390953704323215438582888929684639444391542879846349062734152563679712113514111243827755972063336188829833596970215064230451870598576956043666669516133773011594388956204380080547257977542557073875623651305089281118551778484805225281912117595946598385747468743986100398760369737675089406972038636742641549836626583837972278587198000280982228542582587268312938761732119652142668473832089543247910412119728158847238795884942702753118851873195783031905399997997483576941865126705709492070818860196261116397118283709600627398784132132962932750145583268794366260068988137488048225793584428911146175263352822390131058153041943970414377777907657811855413834922536965672030643326027353503922786730170393872313787117082734780993798073180527109114800538601954315942046550071320873983592989613310324076789982246130253212026585441254403149612843746052028197080759397134655015672059585600627999447009727638014069278988758054782257118923862880269006318423069240487758771216698346804637117177992083001797640209524889762855727711804814752277500156831836351505355764122490894702594943186847618731462092486439746835562643981145937755802067878366658508794532946226542453632485910166543275692445354912972368422691556574000287419680703322468186609579428832606276554014450110264260093808835374968938826710671281788805412954904337646826215849279253950235992224054313130271166428056957994314238008082454002947890398354571885918285975151926491178213001971970993230298635994831150774558914795304179836867354747625384762035120403818917084457255866159609525730246911206560992983698589201688062896112393832018246892955879581706996044173445730917908931893210355179078575097182126530387418464818570026842941126208635441427585476463649911086590170789078185507678112300760761012970544091682306465452837109242639381887059613793676851771430822202841831507054746322589851015609098227725703579655433348099696020914264215657233261478453601350146286699333610682553532586388677347064011460127611048996872117445199756761040777176275010233284739686133080752426047136395305494630759502674065509965884770751893962868458993336713018509412394287519799083478264088589227596136482201397951265769572414442381234907427244035503756939519554188083564052165585567311928599042686286110551873632174440523390582320055934874348614780534386422117947082710089982239643165558878318300213406709914932384649093)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [1882543291191418573254949237106152033997968424607754924142168543180260858870735553]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 194 s9 8704 (Replay.Compact.unpack 194 8704 176126681546288707416469417167201367746823650100095138438551219597569038741339483134090715074189439850006271648585637383455087919013851711472307556857191992627206644410651232228433756193090773394318225675617209751657130096485426891728735393194045722296076734285248152880519825083879212636737019510915156222373085966523160652262411277735335202756718301904775185599023312622782036500383769609755846624103452006027576055726830509127486841793781992430126075029744561179953413936182322775262424280616245805309396670031060973273088689437373516978172157438088954020517015271027267845137952555429355885093345725370873085927615527053579932999840539963518400102964840158646896938037719212259888439864404842343889317999727385447135439021778965644838201985157435582693116457732091490321302630433219746427865077054794590578367902013288143351220575808231861750480626429056731729524487345859441210871612396386114190074508117817185439238720197216830926167251800943611194863059252166100614896112676421446368685805863530847320677689748792)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 33471151010841286076843378896704237409564968899539045833427402926266217922568 := by
  have h := step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))) 8897
  rw [show get s10 8897 = 33471151010841286076843378896704237409564968899539045833427402926266217922568 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 33471151010841286076843378896704237409564968899539045833427402926266217922568)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b36 : f 36 = true)
    (b38 : f 38 = false)
    (b49 : f 49 = true)
    (b61 : f 61 = true)
    (b63 : f 63 = false)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b84 : f 84 = true)
    (b86 : f 86 = true)
    (b91 : f 91 = true)
    (b113 : f 113 = true)
    (b124 : f 124 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 33471151010841286076843378896704237409564968899539045833427402926266217922568 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (33471151010841286076843378896704237409564968899539045833427402926266217922568 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=73 ∨ z.val=76 ∨ z.val=99 ∨ z.val=123 ∨ z.val=126 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=169 ∨ z.val=173 ∨ z.val=183 ∨ z.val=227 ∨ z.val=249 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b36,b38,b49,b61,b63,b65,b76,b77,b84,b86,b91,b113,b124,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
    exact Bool.eq_false_iff.mpr (fun z => j3.mp (eq.mp z))
  have b13 : total t p u 13 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 0) (portPin (p:=p) (d:=u) (t:=t) hp 12 0 (incl (by decide)) (by decide))
  have b20 : total t p u 20 = false := by
    have eq : total t p u 20 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j5.mp (eq.mp z))
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b36 : total t p u 36 = true := by
    have eq : total t p u 36 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact eq.mpr (j7.mpr trivial)
  have b38 : total t p u 38 = false := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j8.mp (eq.mp z))
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b61 : total t p u 61 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 0) (portPin (p:=p) (d:=u) (t:=t) hp 60 0 (incl (by decide)) (by decide))
  have b63 : total t p u 63 = false := by
    have eq : total t p u 63 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j2.mp (eq.mp z))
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
    exact eq.mpr (j6.mpr trivial)
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
  have b91 : total t p u 91 = true := by
    have eq : total t p u 91 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact eq.mpr (j4.mpr trivial)
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b124 : total t p u 124 = true := by
    have eq : total t p u 124 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact eq.mpr (j9.mpr trivial)
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = false := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j0.mp (eq.mp z))
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b36 b38 b49 b61 b63 b65 b76 b77 b84 b86 b91 b113 b124 b125 b127
