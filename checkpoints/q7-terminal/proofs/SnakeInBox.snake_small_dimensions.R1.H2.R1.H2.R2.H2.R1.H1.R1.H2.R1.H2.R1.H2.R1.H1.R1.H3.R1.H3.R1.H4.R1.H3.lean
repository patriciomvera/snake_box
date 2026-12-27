import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1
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

theorem bLLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 72018481422339) (leaf 72020360470531)) (.fork (leaf 72022507954179) (.fork (leaf 638797008801739530532833755139) (leaf 4210947)))) (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4374787) (leaf 4399639)))) (.fork (.fork (leaf 37933755179011) (.fork (leaf 37934560485379) (leaf 643768717489364360317315907589))) (.fork (leaf 4227333) (.fork (leaf 4243717) (leaf 4309253))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4342021) (leaf 4374789)) (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 21441080778755)))) (.fork (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 21441483431939))) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 39035280089091) (leaf 13745036271623)) (.fork (leaf 22541129293831) (.fork (leaf 22541666164743) (leaf 40133852209159)))) (.fork (.fork (leaf 40134925950983) (.fork (leaf 13745036271621) (leaf 22541129293829))) (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22541666230281) (leaf 40134926016521)) (.fork (leaf 40134926082057) (.fork (leaf 57729259741193) (leaf 14844279480323)))) (.fork (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043))) (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 42334217707533))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 43431850270727)))) (.fork (.fork (leaf 43433863553039) (.fork (leaf 43433863667727) (leaf 668530540958600925356459376646))) (.fork (leaf 668530540958600917659877982214) (.fork (leaf 668530540958528860065840054278) (leaf 668530539777937239348428750854))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 23, 39, 71] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 44535522664463) (leaf 61028197326863)) (.fork (leaf 4260111) (.fork (leaf 4292879) (leaf 4309263)))) (.fork (.fork (leaf 673482905652448238364382035976) (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364))) (.fork (leaf 673482905652376172523805573128) (.fork (leaf 673482904471784551806394269704) (leaf 673463561658670717739598970888))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 3 (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53331750035473) (leaf 4227345)) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265)))) (.fork (.fork (leaf 4342033) (.fork (leaf 4374801) (leaf 15944596496389))) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 2] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 683387635040142859982180859908)))) (.fork (.fork (leaf 31339638366229) (.fork (leaf 48933971894293) (leaf 64327134912533))) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4325653))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4342037) (leaf 30238650343447)) (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279)))) (.fork (.fork (leaf 47832447000599) (.fork (leaf 688339999733990172990103502854) (leaf 31339772583959))) (.fork (leaf 48934106112023) (.fork (leaf 4325655) (leaf 4342039))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13745439023113) (leaf 18143619768329)) (.fork (leaf 48929945346057) (.fork (leaf 18143619751945) (leaf 48930482233353)))) (.fork (.fork (leaf 693292364427837485998026162184) (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376))) (.fork (leaf 693292364427837485998026178580) (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 4, 44] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 44] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35737953378329) (leaf 53332286906393)) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505)))) (.fork (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4374809))) (.fork (leaf 85214231765019) (.fork (leaf 85214097530891) (leaf 85216110813211))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 85218258296859) (leaf 85216110829595)) (.fork (leaf 85218258313243) (.fork (leaf 698225385127853240133640929290) (leaf 4210971)))) (.fork (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043))) (.fork (leaf 4374811) (.fork (leaf 18143888236565) (leaf 51129237069845))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 703197093815532109814848192524) (leaf 4227357)) (.fork (leaf 4325661) (.fork (leaf 34636831121435) (leaf 17044242358287)))) (.fork (.fork (leaf 52231030431771) (.fork (leaf 708149458509379421723259224078) (leaf 4260127))) (.fork (leaf 35736342749209) (.fork (leaf 53328528793625) (leaf 53328528777241))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 14 0 1 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53330676293661) (leaf 35736342700049)) (.fork (leaf 53328528744465) (.fork (leaf 53330676293657) (leaf 53330676293649)))) (.fork (.fork (leaf 70925010083873) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 29140078370853))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29140078338053) (.fork (leaf 30239724216359) (leaf 25841275035655)))) (.fork (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895))) (.fork (leaf 56627600613383) (.fork (leaf 727958917284696619459446849542) (leaf 31339772715047))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4210983) (leaf 4260135)) (.fork (leaf 4358439) (.fork (leaf 57727112241161) (leaf 732911281978543932467369508872)))) (.fork (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064)) (.fork (leaf 732911281978507899821858521096) (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 4, 52] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441)))) (.fork (.fork (leaf 4374825) (.fork (leaf 32438747504683) (leaf 58827026571307))) (.fork (leaf 737863646672391243276268879882) (.fork (leaf 4309291) (leaf 95111044505643))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95110776053797) (leaf 95111849812011)) (.fork (leaf 95110776053773) (.fork (leaf 95115071037483) (leaf 95111044505637)))) (.fork (.fork (leaf 95111849844781) (.fork (leaf 95111044505613) (leaf 95115071070253))) (.fork (leaf 95111849812005) (.fork (leaf 95110776004621) (leaf 95115071037477))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95111849811981) (leaf 95115071168557)) (.fork (leaf 95115071037453) (.fork (leaf 742796666782183246296282071052) (leaf 4243757)))) (.fork (.fork (leaf 4358445) (.fork (leaf 61026049810471) (leaf 61027123585063))) (.fork (leaf 96214716899367) (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)) (.fork (leaf 747768376060085868192602603558) (.fork (leaf 747768374289135386171611070478) (leaf 69826437963823)))) (.fork (.fork (leaf 4210991) (.fork (leaf 26941189365801) (leaf 35737416622125))) (.fork (leaf 26941189365777) (.fork (leaf 62125695688749) (leaf 35737416605737))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [23, 31, 55, 63] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 26941055115281) (leaf 62125695672361)) (.fork (leaf 35737416605713) (.fork (leaf 62126769446957) (leaf 62125695672337)))) (.fork (.fork (leaf 32439284441139) (.fork (leaf 63225610018867) (leaf 757673105447744466510940487698))) (.fork (leaf 757673105447744465411428859922) (.fork (leaf 31339772813363) (leaf 4325683))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [26, 29, 17, 9, 57, 89] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4358451) (leaf 64324987412501)) (.fork (leaf 762625470141591779518863147028) (.fork (leaf 762625470141591777869394378772) (leaf 762625470141573763470884896788)))) (.fork (.fork (leaf 762625470141591779518863261716) (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796))) (.fork (leaf 762606125262424593148619816980) (.fork (leaf 66528305684533) (leaf 4243765))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 58] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 58, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4358453) (leaf 34638307680279)) (.fork (leaf 30239992635415) (.fork (leaf 65424633258007) (leaf 65425170161703)))) (.fork (.fork (leaf 65424633159703) (.fork (leaf 100609005248535) (leaf 767577834835439091427274178582))) (.fork (leaf 767577834835439091427274276886) (.fork (leaf 767577834835439091427274276902) (leaf 35738356228151))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 11] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 11] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 59] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [19, 11, 59] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [19, 11, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4210999) (leaf 4358455)) (.fork (leaf 35737953558581) (.fork (leaf 31339772813353) (leaf 31339772813337)))) (.fork (.fork (leaf 66524279136309) (.fork (leaf 35737953558569) (leaf 35737953558553))) (.fork (leaf 31339772715033) (.fork (leaf 66524279136297) (leaf 66524279136281))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 31339638497305) (.fork (leaf 66524279119913) (leaf 66524279119897)))) (.fork (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577))) (.fork (leaf 66524279021593) (.fork (leaf 32439015923739) (leaf 67623924949019))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [20, 12, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 21, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35738222026797) (leaf 33539064504365)) (.fork (leaf 35738221977645) (.fork (leaf 35738221912093) (leaf 68723839311917)))) (.fork (.fork (leaf 33538661785629) (.fork (leaf 68723570810925) (leaf 35738356244535))) (.fork (leaf 69823350956091) (.fork (leaf 35738356211759) (leaf 35738356211743))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 34638576148527)))) (.fork (.fork (leaf 69823216705591) (.fork (leaf 69823216672815) (leaf 69823216672799))) (.fork (leaf 787387291323400549822449958942) (.fork (leaf 70927023349823) (leaf 4211007))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 15, 63] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27, 23, 15, 95] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)) (.fork (leaf 792339658304644129070137081888) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)))) (.fork (.fork (leaf 792339655980340863884071403552) (.fork (leaf 4227393) (leaf 4260161))) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4374849) (leaf 4399639)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))) (.fork (.fork (leaf 54431396159491) (.fork (leaf 46734412161093) (leaf 55530505183301))) (.fork (leaf 42336097181701) (.fork (leaf 46734143692805) (leaf 55531042086981))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 46734412128261) (leaf 802244386511814691661852196868)) (.fork (leaf 44535388905541) (.fork (leaf 51132995575877) (leaf 4227397)))) (.fork (.fork (leaf 4243781) (.fork (leaf 4342085) (leaf 4391237))) (.fork (leaf 47834058006599) (.fork (leaf 43435608825863) (leaf 47833655336967))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 807196751205662006868798095366) (leaf 807196751205662003570263212038)) (.fork (leaf 44535523123271) (.fork (leaf 52232641437767) (leaf 4211015)))) (.fork (.fork (leaf 4260167) (.fork (leaf 4342087) (leaf 812149115899509319876720754696))) (.fork (leaf 812149115899509319876720771080) (.fork (leaf 812149115899509316028228730888) (leaf 812149115309177476872504115208))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 39, 43, 47] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089)))) (.fork (.fork (leaf 4391241) (leaf 50033081294923)) (.fork (leaf 58829174317131) (.fork (leaf 817101480593356630685620125706) (leaf 44535523156043))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4211019) (leaf 4292939)) (.fork (leaf 4309323) (.fork (leaf 4342091) (leaf 51132458688581)))) (.fork (.fork (leaf 822053845287203943693542785036) (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188))) (.fork (leaf 822053845287149898848545570828) (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53332555735117) (leaf 4227405)) (.fork (leaf 4243789) (.fork (leaf 4292941) (leaf 4342093)))) (.fork (.fork (leaf 4391245) (.fork (leaf 61029271330891) (leaf 52232104534031))) (.fork (leaf 61028197556239) (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 7] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 55, 7] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 827006209981051255601953849358) (leaf 827006209981051255601953849414)) (.fork (leaf 53332689952847) (.fork (leaf 62129856716879) (leaf 4211023)))) (.fork (.fork (leaf 44535523156041) (.fork (leaf 53331750412365) (leaf 62127843434573))) (.fork (leaf 44535523155985) (.fork (leaf 53331750412361) (leaf 62128917192783))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53331750395977) (leaf 62127843418185)) (.fork (leaf 62128917192781) (.fork (leaf 53331750395921) (leaf 62127843418129)))) (.fork (.fork (leaf 62128917192777) (.fork (leaf 53331750363153) (leaf 62128917192721))) (.fork (leaf 50033618231379) (.fork (leaf 63227757764691) (leaf 836910939368709853920291733522))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 57] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 48934106603603)) (.fork (leaf 4325715) (.fork (leaf 46734814781461) (leaf 64327672045589)))) (.fork (.fork (leaf 64327135043605) (.fork (leaf 841863304062557166928214392852) (leaf 841863304062557166928214507540))) (.fork (leaf 841863303177095435342177665044) (.fork (leaf 53332555800661) (leaf 66528305946709))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 34, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [46, 58, 10] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [34, 58, 10] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 846815668756404478286534066198) (leaf 846815668756404478836625424406)) (.fork (leaf 846815668756377456688769843222) (.fork (leaf 846815668756404478836625522710) (leaf 846815667870933741150711365654)))) (.fork (.fork (leaf 53332690018391) (.fork (leaf 4211031) (leaf 53332287348821))) (.fork (leaf 48934106603545) (.fork (leaf 53332287348809) (leaf 53332287348761))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 48934106505241) (leaf 53332287332425)) (.fork (leaf 66526963769429) (.fork (leaf 53332287332377) (leaf 48933972287513)))) (.fork (.fork (leaf 66526426865689) (.fork (leaf 66526963769417) (leaf 53332287234073))) (.fork (leaf 66526963769369) (.fork (leaf 66526426767385) (leaf 52233044189211))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 51133398212635) (leaf 52232909840411)) (.fork (leaf 67626072694811) (.fork (leaf 67626072629275) (leaf 53332555817045)))) (.fork (.fork (leaf 53332555817037) (.fork (leaf 53332555767885) (leaf 68725987057749))) (.fork (leaf 53332555767837) (.fork (leaf 68725987057741) (leaf 53332555702301))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 51132995575837) (leaf 53332690034767)) (.fork (leaf 69825498701915) (.fork (leaf 53332690001999) (leaf 69825498701911)))) (.fork (.fork (leaf 69825498701903) (.fork (leaf 53332689936415) (leaf 69825498701855))) (.fork (leaf 69825364418639) (.fork (leaf 70927023611999) (leaf 70925010313249))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [47, 48, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 64, 16] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256)) (.fork (leaf 871577492225609516479488327712) (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800)))) (.fork (.fork (leaf 871577492225609516479488393296) (.fork (leaf 4227425) (leaf 4260193))) (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4342113))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4366867) (leaf 4391265)) (.fork (leaf 124801751228515) (.fork (leaf 876496006111077417330701516834) (leaf 4211043)))) (.fork (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499))) (.fork (leaf 4391267) (.fork (leaf 59930430972003) (leaf 64328477483107))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 57731139264581) (leaf 881482221023039860632889884708)) (.fork (leaf 4358501) (.fork (leaf 61029942616163) (leaf 65427989127267)))) (.fork (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 65427854876711))) (.fork (leaf 56631493189671) (.fork (leaf 62129454243913) (leaf 62129454243881))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66527500755017) (leaf 66527500754985)) (.fork (leaf 57731273269289) (.fork (leaf 62129454227497) (leaf 66527500738633)))) (.fork (.fork (leaf 66527500738601) (.fork (leaf 57731139051561) (leaf 66528037642313))) (.fork (leaf 66528037642281) (.fork (leaf 62129453998121) (leaf 66527500509225))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 891386950410734484999266664520) (leaf 70926621089897)) (.fork (leaf 4227433) (.fork (leaf 59930565173323) (leaf 67627415068771)))) (.fork (.fork (leaf 61030076801099) (.fork (leaf 61030076801067) (leaf 67627146567755))) (.fork (leaf 62129722712109) (.fork (leaf 62129722662957) (leaf 68727060930605))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 62129722466349) (leaf 68726792429613)) (.fork (leaf 59930162339885) (.fork (leaf 68726792233005) (leaf 69826572574827)))) (.fork (.fork (leaf 62129856929871) (.fork (leaf 69826572574823) (leaf 69826572574799))) (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 69826438324303))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 39] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69826438324271) (leaf 69826438291535)) (.fork (leaf 69826438291503) (.fork (leaf 69826438094895) (leaf 70927023743087)))) (.fork (.fork (leaf 70926084202601) (leaf 62129856913489)) (.fork (leaf 911196409186092209084383756336) (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 40] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176)) (.fork (leaf 911196409186092210184164016208) (.fork (leaf 4227441) (leaf 4260209)))) (.fork (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4334095))) (.fork (leaf 4358513) (.fork (leaf 4391281) (leaf 65428794531939))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 67627817787491) (leaf 64329148555347)) (.fork (leaf 64329148555315) (.fork (leaf 67627952005219) (leaf 67627683438675)))) (.fork (.fork (leaf 67627683438643) (.fork (leaf 66528306159669) (leaf 68727329415221))) (.fork (leaf 64329148440629) (.fork (leaf 66528306045013) (leaf 66528306044981))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 41] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 25] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 26] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 42, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66528305913909) (leaf 68727329300533)) (.fork (leaf 68727329169461) (.fork (leaf 64328208916533) (leaf 921101138278638931019851006004)))) (.fork (.fork (leaf 921101138278652443468940214356) (.fork (leaf 4227445) (leaf 4243829))) (.fork (leaf 4325749) (.fork (leaf 4358517) (leaf 69827109511283))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 50, 42, 26, 122] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69827109511271) (leaf 69827109511223)) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 69826975260759)))) (.fork (.fork (leaf 69826975260727) (.fork (leaf 69826975162423) (leaf 69826975031351))) (.fork (leaf 926053502751125314043747418166) (.fork (leaf 70927023808631) (leaf 4211063))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 43] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 51, 43, 27, 123] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [59, 60, 63, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66528306077785) (leaf 66528306077753)) (.fork (leaf 931005867666333555936184696888) (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776)))) (.fork (.fork (leaf 931005867666333557036501631032) (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136))) (.fork (leaf 4227449) (.fork (leaf 4276601) (leaf 4301323))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 28] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 69827377979507) (.fork (leaf 69827377979499) (leaf 69827377979483)))) (.fork (.fork (leaf 69827377979451) (.fork (leaf 137997233135739) (leaf 137997098901619))) (.fork (leaf 137997098901611) (.fork (leaf 69827243696219) (leaf 69827243696187))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 29] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 137997233119347) (leaf 69827243630683)) (.fork (leaf 69827243630651) (.fork (leaf 137997233119339) (leaf 137997233119323)))) (.fork (.fork (leaf 137997233119291) (.fork (leaf 70927023841403) (leaf 940910596906454227163330347068))) (.fork (leaf 4243837) (.fork (leaf 4268551) (leaf 70927023824959))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 63, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69827243729007) (leaf 69827243728991)) (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 69827243532351)))) (.fork (.fork (leaf 945862961526514563876414799934) (.fork (leaf 4211071) (leaf 4235779))) (.fork (leaf 4358527) (.fork (leaf 70927023841393) (leaf 70927023841377))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 70927023808625) (leaf 70927023808609)) (.fork (leaf 70927023808577) (.fork (leaf 70927023743073) (leaf 70927023743041)))) (.fork (.fork (leaf 70927023611969) (.fork (leaf 70926889525345) (leaf 70926889525313))) (.fork (leaf 70926621089889) (.fork (leaf 70926621089857) (leaf 70926620958785))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 70926084087873) (leaf 74225961426947)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4407683) (leaf 4432411)))) (.fork (.fork (leaf 4440451) (.fork (leaf 4473219) (leaf 4497955))) (.fork (leaf 4505987) (.fork (leaf 4538755) (leaf 4571523))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 960700713901814876047806603268) (.fork (leaf 4538757) (leaf 4571525)))) (.fork (.fork (leaf 109411004637315) (.fork (leaf 109412615250051) (leaf 965653078595662189055595044870))) (.fork (leaf 4473223) (.fork (leaf 4505991) (leaf 4538759))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 82] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 110510650499207) (leaf 110510650499205)) (.fork (leaf 114912455172233) (.fork (leaf 85221614641283) (leaf 85221748859011)))) (.fork (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 95117487743109))) (.fork (leaf 95118293082253) (.fork (leaf 96216999387271) (leaf 113809185431687))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 96217938927759) (leaf 113810124972175)) (.fork (leaf 113811198713999) (.fork (leaf 131405532487823) (leaf 88520417992841)))) (.fork (.fork (leaf 79724190703633) (.fork (leaf 114909770817679) (leaf 88520417976457))) (.fork (leaf 88520417943569) (.fork (leaf 114909770817553) (leaf 990414902064898750246514917392))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)) (.fork (leaf 990414902064831194602836918288) (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)))) (.fork (.fork (leaf 990414902064898750246649168008) (.fork (leaf 4424081) (leaf 4456849))) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4571537))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 99516339626117)))) (.fork (.fork (leaf 117108525670533) (.fork (leaf 117110136283269) (leaf 1000319630567095617528907464724))) (.fork (leaf 134704470073493) (.fork (leaf 4522389) (leaf 118209782145159))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 66, 90] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 66, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 135804115935383) (leaf 120407194820635)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 4407707) (leaf 4489627)))) (.fork (.fork (leaf 4522395) (leaf 4571547)) (.fork (leaf 121506840682651) (.fork (leaf 121506572230805) (leaf 1020129090227928585098253926428))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4489629) (leaf 4571549)) (.fork (leaf 105014166282395) (.fork (leaf 122608365592731) (leaf 106113677910161)))) (.fork (.fork (leaf 106113677893777) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 99517413499013))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 125905692565637) (leaf 127005875364007)) (.fork (leaf 1044890913106860332580175134758) (.fork (leaf 105015642808487) (leaf 4456871)))) (.fork (.fork (leaf 4555175) (.fork (leaf 102816082665643) (leaf 129204361732267))) (.fork (leaf 97318390292525) (.fork (leaf 95119232770093) (leaf 103915460059181))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 66, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95119232573485) (leaf 130303739125805)) (.fork (leaf 97318390243373) (.fork (leaf 103915728511021) (leaf 97318390046765)))) (.fork (.fork (leaf 130304007577645) (.fork (leaf 103915460010029) (leaf 95118829920301))) (.fork (leaf 130303739076653) (.fork (leaf 103915459813421) (leaf 130304812884013))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 130303738880045) (leaf 131404458745999)) (.fork (leaf 1064700371882245078263190896686) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)))) (.fork (.fork (leaf 1064700371365736244199323451438) (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326))) (.fork (leaf 4407727) (.fork (leaf 4489647) (leaf 97318524526761))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106114751783085) (leaf 97318524526737)) (.fork (leaf 97318390276241) (.fork (leaf 106114751766673) (leaf 133602945179827)))) (.fork (.fork (leaf 101717107974323) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684))) (.fork (leaf 1079557465521065160616904392756) (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1079540540559590555808458506292) (leaf 1079557465668652625655670014100)) (.fork (leaf 136905640845493) (.fork (leaf 4473269) (leaf 4522421)))) (.fork (.fork (leaf 135802505322675) (.fork (leaf 135801968418983) (leaf 135802505322663))) (.fork (leaf 135802505322647) (.fork (leaf 135802505322551) (leaf 1084509830362486425114991837238))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 123] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 83, 123] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 75, 123] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830141125496230477217846)) (.fork (leaf 1084492905179650891422031331382) (.fork (leaf 106115691389111) (leaf 136905775063223)))) (.fork (.fork (leaf 4522423) (.fork (leaf 4555191) (leaf 106115288719541))) (.fork (leaf 136901614297269) (.fork (leaf 136902151184567) (leaf 136902151184565))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 123, 124] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 141303955857593) (leaf 105015911211163)) (.fork (leaf 138001528610971) (.fork (leaf 106115557187757) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139100905971885))) (.fork (leaf 139100905906333) (.fork (leaf 106115691405495) (leaf 106115691405487))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [92, 96, 124, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 85, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [86, 78, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106115691372719) (leaf 106115691307167)) (.fork (leaf 1104319288879598739917588643902) (.fork (leaf 1104319288916514748262704726078) (leaf 4407743)))) (.fork (.fork (leaf 4489663) (.fork (leaf 106115691421857) (leaf 141300197744829))) (.fork (leaf 106115691389089) (.fork (leaf 141300197744801) (leaf 1109271653573446052925511303232))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 128] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 80] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 128] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776)) (.fork (leaf 1109271653573455062324326301760) (.fork (leaf 1109252612881106658073752371264) (leaf 4424129)))) (.fork (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433))) (.fork (leaf 4555201) (.fork (leaf 4571585) (leaf 4596271))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (.fork (leaf 125908377215173) (leaf 117111478853765)))) (.fork (.fork (leaf 125907571875973) (.fork (leaf 1119166712108040132263515553860) (leaf 1119166711812874212685653246020))) (.fork (leaf 119311307448517) (.fork (leaf 121510330736837) (leaf 4473285))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 114, 66] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4587973) (leaf 118211393167559)) (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 118210990497927)))) (.fork (.fork (leaf 114912858284231) (.fork (leaf 119311441666247) (leaf 122609976598727))) (.fork (leaf 114912455614661) (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 103, 107, 111] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800)) (.fork (leaf 1129066605497276867736515969096) (.fork (leaf 1129071441495734758279361364040) (leaf 136904835801289)))) (.fork (.fork (leaf 4424137) (.fork (leaf 4473289) (leaf 4506057))) (.fork (leaf 4587977) (.fork (leaf 1134023806189555049689116655690) (leaf 4489675))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4506059) (leaf 1143928535577249675704961974350)) (.fork (leaf 1143928535577249675705230409806) (.fork (leaf 1143928535060736335292688089166) (leaf 1143923699357457876775989264462)))) (.fork (.fork (leaf 1143928535577249675705230868558) (.fork (leaf 4407759) (leaf 4489679))) (.fork (leaf 114912858284177) (.fork (leaf 120410953392339) (leaf 133605092925651))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 121] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 121510330671253) (leaf 1158785629363652716748094996564)) (.fork (leaf 1158785629216065251710269030484) (.fork (leaf 1158785629363652716749034520660) (leaf 1158778375661147563935220793428)))) (.fork (.fork (leaf 1158785629363652716749034913876) (.fork (leaf 136905641107669) (leaf 4440533))) (.fork (leaf 4473301) (.fork (leaf 1163737993836125587323841855574) (leaf 1163737994057491022557568221270))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 74] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1163730740281207899548793618518) (leaf 1163737994057491022557568614486)) (.fork (leaf 136905775325399) (.fork (leaf 4407767) (leaf 119311441764553)))) (.fork (.fork (leaf 136903762043093) (leaf 136903762043081)) (.fork (leaf 136903762026697) (.fork (leaf 138003542139035) (leaf 122610245001371))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138003407855771) (leaf 138003407790235)) (.fork (leaf 139103053766869) (.fork (leaf 139103053717661) (leaf 1178586625400023222798062420060)))) (.fork (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 122610245099727))) (.fork (leaf 4563499) (.fork (leaf 129208120270947) (leaf 1193447346517305449837751713954))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103] (by decide))⟩⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235)))) (.fork (.fork (leaf 4588003) (.fork (leaf 134705544192197) (leaf 1198399711211152762293703704676))) (.fork (leaf 4473317) (.fork (leaf 135805324288227) (leaf 135805726941411))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 135805190037703) (leaf 135805190037671)) (.fork (leaf 127008828350631) (.fork (leaf 136904835915977) (leaf 136904835899593)))) (.fork (.fork (leaf 1208302022488926717672722595944) (.fork (leaf 4424169) (leaf 138004750229731))) (.fork (leaf 131407411962059) (.fork (leaf 138004481728715) (leaf 139104127639725))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 100, 84, 52] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 126, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139104127590573) (leaf 131407411798191)) (.fork (leaf 131407143362735) (.fork (leaf 1223161534459014884902752075886) (leaf 4456943)))) (.fork (.fork (leaf 4530727) (.fork (leaf 138005287166179) (leaf 139104933028083))) (.fork (leaf 136905641320661) (.fork (leaf 136905641320629) (leaf 139104664576181))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 103, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139104933028069) (leaf 139104933028053)) (.fork (leaf 139104933028021) (.fork (leaf 136905641205941) (leaf 136905641074869)))) (.fork (.fork (leaf 139104664461493) (.fork (leaf 139104664330421) (leaf 141304224751861))) (.fork (leaf 136905775538391) (.fork (leaf 136905775538359) (leaf 136905775440087))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [122, 124, 126, 128] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 1242968575345848894931856703606) (.fork (leaf 4456951) (leaf 141303956283609)))) (.fork (.fork (leaf 136905641238713) (.fork (leaf 136905641107641) (leaf 1247920940039696207939779362936))) (.fork (leaf 1247920940039705215139034103928) (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 108] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 92] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 108, 92] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552)) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337)))) (.fork (.fork (leaf 4497955) (.fork (leaf 4522489) (leaf 4588025))) (.fork (leaf 139105067229403) (.fork (leaf 139105067229371) (leaf 139105067229307))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139105067163771) (leaf 139105067032699)) (.fork (leaf 139105066770555) (.fork (leaf 1257824460501553204927940493436) (leaf 4424189)))) (.fork (.fork (leaf 4440573) (.fork (leaf 4465183) (leaf 4522493))) (.fork (leaf 4432411) (.fork (leaf 141304224751809) (leaf 1089541))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide))⟩⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1155085) (.fork (leaf 1171471) (leaf 1220629)))) (.fork (.fork (leaf 1237015) (.fork (leaf 1286173) (leaf 1302559))) (.fork (leaf 1318945) (.fork (leaf 1351717) (leaf 1368103))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 5 (by decide)),⟨(Wedge.Fifth.gone h fit 6 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 10 (by decide)),⟨(Wedge.Fifth.gone h fit 13 (by decide)),(Wedge.Fifth.gone h fit 14 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 15 (by decide)),⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1384489) (leaf 1400875)) (.fork (leaf 1450033) (.fork (leaf 1515577) (leaf 1548349)))) (.fork (.fork (leaf 1564735) (.fork (leaf 1581121) (leaf 1613893))) (.fork (leaf 1630279) (.fork (leaf 1646665) (leaf 1663051))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 19 (by decide)),(Wedge.Fifth.gone h fit 20 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 23 (by decide)),⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 30 (by decide)),⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 34 (by decide)),⟨(Wedge.Fifth.gone h fit 35 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1679437) (leaf 1695823)) (.fork (leaf 1712209) (.fork (leaf 1728595) (leaf 1777753)))) (.fork (.fork (leaf 1810525) (.fork (leaf 1826911) (leaf 1876069))) (.fork (leaf 1908841) (.fork (leaf 1941613) (leaf 1957999))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 37 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 39 (by decide)),⟨(Wedge.Fifth.gone h fit 40 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 45 (by decide)),⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 49 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 51 (by decide)),⟨(Wedge.Fifth.gone h fit 53 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2039929) (.fork (leaf 2072701) (leaf 2105473)))) (.fork (.fork (leaf 96216998600721) (.fork (leaf 99515533533201) (leaf 137998441078801))) (.fork (leaf 98418035154991) (.fork (leaf 138000856997941) (leaf 138000991215671))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 59 (by decide)),⟨(Wedge.Fifth.gone h fit 61 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 7 22 (by decide)),⟨(uniqueC h sub rfl (by decide) 7 25 (by decide)),(uniqueC h sub rfl (by decide) 7 60 (by decide))⟩⟩,⟨(uniqueC h sub rfl (by decide) 22 24 (by decide)),⟨(uniqueC h sub rfl (by decide) 25 60 (by decide)),(uniqueC h sub rfl (by decide) 26 60 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138003004481621) (leaf 138003138699351)) (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 1204235)))) (.fork (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515))) (.fork (leaf 12080734260) (.fork (leaf 12214951990) (leaf 12886040640))))) :=
  ⟨⟨⟨(uniqueC h sub rfl (by decide) 41 60 (by decide)),(uniqueC h sub rfl (by decide) 42 60 (by decide))⟩,⟨(jointC h 4 0 7 0 (by decide)),⟨(jointC h 4 1 7 0 (by decide)),(jointC h 4 0 8 1 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 22 0 (by decide)),⟨(jointC h 4 1 22 0 (by decide)),(jointC h 4 0 25 0 (by decide))⟩⟩,⟨(jointC h 4 1 25 0 (by decide)),⟨(jointC h 4 1 26 0 (by decide)),(jointC h 4 1 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13422362635) (leaf 13825064971)) (.fork (leaf 13825564750) (.fork (leaf 14227767307) (leaf 14362435670)))) (.fork (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 16644137080))) (.fork (leaf 16912449547) (.fork (leaf 16912572540) (leaf 9866182672))))) :=
  ⟨⟨⟨(jointC h 4 0 35 0 (by decide)),(jointC h 4 0 38 0 (by decide))⟩,⟨(jointC h 4 1 38 0 (by decide)),⟨(jointC h 4 0 41 0 (by decide)),(jointC h 4 1 42 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 55 0 (by decide)),⟨(jointC h 4 1 55 0 (by decide)),(jointC h 4 1 59 0 (by decide))⟩⟩,⟨(jointC h 4 0 61 0 (by decide)),⟨(jointC h 4 1 61 0 (by decide)),(jointC h 7 0 8 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 9663963152) (leaf 95667175669776)) (.fork (leaf 98965710602256) (.fork (leaf 100065222246416) (leaf 105562780467216)))) (.fork (.fork (leaf 9664225296) (.fork (leaf 109960827043856) (leaf 116557896908816))) (.fork (leaf 117657408552976) (.fork (leaf 131951059927056) (leaf 136349106503696))))) :=
  ⟨⟨⟨(jointC h 7 0 16 0 (by decide)),(jointC h 7 0 22 0 (by decide))⟩,⟨(jointC h 7 0 25 0 (by decide)),⟨(jointC h 7 0 26 0 (by decide)),(jointC h 7 0 31 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 32 0 (by decide)),⟨(jointC h 7 0 35 0 (by decide)),(jointC h 7 0 41 0 (by decide))⟩⟩,⟨(jointC h 7 0 42 0 (by decide)),⟨(jointC h 7 0 55 0 (by decide)),(jointC h 7 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138548129792016) (leaf 1204259)) (.fork (leaf 11678146606) (.fork (leaf 12080799796) (leaf 12215017526)))) (.fork (.fork (leaf 12886106176) (leaf 1204291)) (.fork (leaf 13422977096) (.fork (leaf 13825630286) (leaf 14228283476))))) :=
  ⟨⟨⟨(jointC h 7 0 61 0 (by decide)),(jointC h 8 1 16 0 (by decide))⟩,⟨(jointC h 8 1 22 0 (by decide)),⟨(jointC h 8 1 25 0 (by decide)),(jointC h 8 1 26 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 31 0 (by decide)),(jointC h 8 1 32 0 (by decide))⟩,⟨(jointC h 8 1 35 0 (by decide)),⟨(jointC h 8 1 38 0 (by decide)),(jointC h 8 1 41 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 14362501206) (leaf 16107331696)) (.fork (leaf 16644202616) (.fork (leaf 16912638076) (leaf 11677319203)))) (.fork (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868))) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 12886237248))))) :=
  ⟨⟨⟨(jointC h 8 1 42 0 (by decide)),(jointC h 8 1 55 0 (by decide))⟩,⟨(jointC h 8 1 59 0 (by decide)),⟨(jointC h 8 1 61 0 (by decide)),(jointC h 16 0 22 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 1 22 0 (by decide)),⟨(jointC h 16 0 25 0 (by decide)),(jointC h 16 1 25 0 (by decide))⟩⟩,⟨(jointC h 16 0 26 0 (by decide)),⟨(jointC h 16 1 26 0 (by decide)),(jointC h 16 1 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13422362659) (leaf 13825064995)) (.fork (leaf 13825761358) (.fork (leaf 14362632278) (leaf 16107044899)))) (.fork (.fork (leaf 16107462768) (.fork (leaf 16644333688) (leaf 16912449571))) (.fork (leaf 16912769148) (.fork (leaf 98967723868206) (leaf 100067235512366))))) :=
  ⟨⟨⟨(jointC h 16 0 35 0 (by decide)),(jointC h 16 0 38 0 (by decide))⟩,⟨(jointC h 16 1 38 0 (by decide)),⟨(jointC h 16 1 42 0 (by decide)),(jointC h 16 0 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 1 55 0 (by decide)),⟨(jointC h 16 1 59 0 (by decide)),(jointC h 16 0 61 0 (by decide))⟩⟩,⟨(jointC h 16 1 61 0 (by decide)),⟨(jointC h 22 0 25 0 (by decide)),(jointC h 22 0 26 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 105564793733166) (leaf 11677491246)) (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 113261375242286)))) (.fork (.fork (leaf 116559910174766) (.fork (leaf 117659421818926) (leaf 131953073193006))) (.fork (leaf 136351119769646) (.fork (leaf 138550143057966) (leaf 100067638165556))))) :=
  ⟨⟨⟨(jointC h 22 0 31 0 (by decide)),(jointC h 22 0 32 0 (by decide))⟩,⟨(jointC h 22 0 32 1 (by decide)),⟨(jointC h 22 0 35 0 (by decide)),(jointC h 22 0 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 41 0 (by decide)),⟨(jointC h 22 0 42 0 (by decide)),(jointC h 22 0 55 0 (by decide))⟩⟩,⟨(jointC h 22 0 59 0 (by decide)),⟨(jointC h 22 0 61 0 (by decide)),(jointC h 25 0 26 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 105565196386356) (leaf 13087703092)) (.fork (leaf 109963242962996) (.fork (leaf 113261777895476) (leaf 116560312827956)))) (.fork (.fork (leaf 117659824472116) (.fork (leaf 131953475846196) (leaf 136351522422836))) (.fork (leaf 138550545711156) (.fork (leaf 105565330604086) (leaf 13087719478))))) :=
  ⟨⟨⟨(jointC h 25 0 31 0 (by decide)),(jointC h 25 0 32 1 (by decide))⟩,⟨(jointC h 25 0 35 0 (by decide)),⟨(jointC h 25 0 38 0 (by decide)),(jointC h 25 0 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 25 0 42 0 (by decide)),⟨(jointC h 25 0 55 0 (by decide)),(jointC h 25 0 59 0 (by decide))⟩⟩,⟨(jointC h 25 0 61 0 (by decide)),⟨(jointC h 26 0 31 0 (by decide)),(jointC h 26 0 32 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 109963377180726) (leaf 113261912113206)) (.fork (leaf 116560447045686) (.fork (leaf 117659958689846) (leaf 131953610063926)))) (.fork (.fork (leaf 136351656640566) (.fork (leaf 138550679928886) (leaf 12885450816))) (.fork (leaf 13087801408) (.fork (leaf 109964048269376) (leaf 113262583201856))))) :=
  ⟨⟨⟨(jointC h 26 0 35 0 (by decide)),(jointC h 26 0 38 0 (by decide))⟩,⟨(jointC h 26 0 41 0 (by decide)),⟨(jointC h 26 0 42 0 (by decide)),(jointC h 26 0 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 26 0 59 0 (by decide)),⟨(jointC h 26 0 61 0 (by decide)),(jointC h 31 0 32 0 (by decide))⟩⟩,⟨(jointC h 31 0 32 1 (by decide)),⟨(jointC h 31 0 35 0 (by decide)),(jointC h 31 0 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 116561118134336) (leaf 117660629778496)) (.fork (leaf 131954281152576) (.fork (leaf 136352327729216) (leaf 138551351017536)))) (.fork (.fork (leaf 13422362691) (.fork (leaf 13825065027) (leaf 13826023502))) (.fork (leaf 14227767363) (.fork (leaf 14362894422) (leaf 16107044931))))) :=
  ⟨⟨⟨(jointC h 31 0 41 0 (by decide)),(jointC h 31 0 42 0 (by decide))⟩,⟨(jointC h 31 0 55 0 (by decide)),⟨(jointC h 31 0 59 0 (by decide)),(jointC h 31 0 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 0 35 0 (by decide)),⟨(jointC h 32 0 38 0 (by decide)),(jointC h 32 1 38 0 (by decide))⟩⟩,⟨(jointC h 32 0 41 0 (by decide)),⟨(jointC h 32 1 42 0 (by decide)),(jointC h 32 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 16107724912) (leaf 16643981379)) (.fork (leaf 16644595832) (.fork (leaf 16912449603) (leaf 16913031292)))) (.fork (.fork (leaf 113263120072776) (.fork (leaf 116561655005256) (leaf 117661166649416))) (.fork (leaf 131954818023496) (.fork (leaf 136352864600136) (leaf 138551887888456))))) :=
  ⟨⟨⟨(jointC h 32 1 55 0 (by decide)),(jointC h 32 0 59 0 (by decide))⟩,⟨(jointC h 32 1 59 0 (by decide)),⟨(jointC h 32 0 61 0 (by decide)),(jointC h 32 1 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 35 0 38 0 (by decide)),⟨(jointC h 35 0 41 0 (by decide)),(jointC h 35 0 42 0 (by decide))⟩⟩,⟨(jointC h 35 0 55 0 (by decide)),⟨(jointC h 35 0 59 0 (by decide)),(jointC h 35 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 116562057658446) (leaf 117661569302606)) (.fork (leaf 131955220676686) (.fork (leaf 136353267253326) (leaf 138552290541646)))) (.fork (.fork (leaf 117661971955796) (.fork (leaf 131955623329876) (leaf 136353669906516))) (.fork (leaf 138552693194836) (.fork (leaf 131955757547606) (leaf 136353804124246))))) :=
  ⟨⟨⟨(jointC h 38 0 41 0 (by decide)),(jointC h 38 0 42 0 (by decide))⟩,⟨(jointC h 38 0 55 0 (by decide)),⟨(jointC h 38 0 59 0 (by decide)),(jointC h 38 0 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 41 0 42 0 (by decide)),⟨(jointC h 41 0 55 0 (by decide)),(jointC h 41 0 59 0 (by decide))⟩⟩,⟨(jointC h 41 0 61 0 (by decide)),⟨(jointC h 42 0 55 0 (by decide)),(jointC h 42 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138552827412566) (leaf 136355548954736)) (.fork (leaf 138554572243056) (.fork (leaf 138555109113976) (leaf 2236427)))) (.fork (.fork (leaf 2301963) (.fork (leaf 2433035) (leaf 2433163))) (.fork (leaf 2629643) (.fork (leaf 2695179) (leaf 2695307))))) :=
  ⟨⟨⟨(jointC h 42 0 61 0 (by decide)),(jointC h 55 0 59 0 (by decide))⟩,⟨(jointC h 55 0 61 0 (by decide)),⟨(jointC h 59 0 61 0 (by decide)),(endpointC h 4 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 11 0 (by decide)),⟨(endpointC h 4 0 19 0 (by decide)),(endpointC h 4 1 19 0 (by decide))⟩⟩,⟨(endpointC h 4 0 31 0 (by decide)),⟨(endpointC h 4 0 35 0 (by decide)),(endpointC h 4 1 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2727947) (leaf 2744331)) (.fork (leaf 2891787) (.fork (leaf 3022859) (leaf 3088395)))) (.fork (.fork (leaf 3285003) (.fork (leaf 3285131) (leaf 3530891))) (.fork (leaf 3678219) (.fork (leaf 3678347) (leaf 3743755))))) :=
  ⟨⟨⟨(endpointC h 4 0 37 0 (by decide)),(endpointC h 4 0 38 0 (by decide))⟩,⟨(endpointC h 4 0 47 0 (by decide)),⟨(endpointC h 4 0 55 0 (by decide)),(endpointC h 4 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 7 1 (by decide)),⟨(endpointC h 4 1 7 1 (by decide)),(endpointC h 4 1 22 1 (by decide))⟩⟩,⟨(endpointC h 4 0 31 1 (by decide)),⟨(endpointC h 4 1 31 1 (by decide)),(endpointC h 4 0 35 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3743883) (leaf 3792907)) (.fork (leaf 4137099) (.fork (leaf 4169867) (leaf 18858770448)))) (.fork (.fork (leaf 19932512272) (.fork (leaf 20737818640) (leaf 20872036368))) (.fork (leaf 21543125008) (.fork (leaf 23690608656) (leaf 24764350480))))) :=
  ⟨⟨⟨(endpointC h 4 1 35 1 (by decide)),(endpointC h 4 0 38 1 (by decide))⟩,⟨(endpointC h 4 1 59 1 (by decide)),⟨(endpointC h 4 1 61 1 (by decide)),(endpointC h 7 0 11 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 19 0 (by decide)),⟨(endpointC h 7 0 25 0 (by decide)),(endpointC h 7 0 26 0 (by decide))⟩⟩,⟨(endpointC h 7 0 31 0 (by decide)),⟨(endpointC h 7 0 47 0 (by decide)),(endpointC h 7 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25569656848) (leaf 30133059600)) (.fork (leaf 33891155984) (.fork (leaf 2236563) (leaf 2302099)))) (.fork (.fork (leaf 2433171) (.fork (leaf 2465939) (leaf 2482323))) (.fork (leaf 2531475) (.fork (leaf 2547859) (leaf 2629779))))) :=
  ⟨⟨⟨(endpointC h 7 0 61 0 (by decide)),(endpointC h 7 0 31 1 (by decide))⟩,⟨(endpointC h 7 0 59 1 (by decide)),⟨(endpointC h 8 1 7 0 (by decide)),(endpointC h 8 1 11 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 19 0 (by decide)),⟨(endpointC h 8 1 21 0 (by decide)),(endpointC h 8 1 22 0 (by decide))⟩⟩,⟨(endpointC h 8 1 25 0 (by decide)),⟨(endpointC h 8 1 26 0 (by decide)),(endpointC h 8 1 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2728083) (leaf 2810003)) (.fork (leaf 2891923) (.fork (leaf 3022995) (leaf 3088531)))) (.fork (.fork (leaf 3121299) (.fork (leaf 3137683) (leaf 3285139))) (.fork (leaf 3530899) (.fork (leaf 3580051) (leaf 3596435))))) :=
  ⟨⟨⟨(endpointC h 8 1 37 0 (by decide)),(endpointC h 8 1 42 0 (by decide))⟩,⟨(endpointC h 8 1 47 0 (by decide)),⟨(endpointC h 8 1 55 0 (by decide)),(endpointC h 8 1 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 61 0 (by decide)),⟨(endpointC h 8 1 62 0 (by decide)),(endpointC h 8 1 7 1 (by decide))⟩⟩,⟨(endpointC h 8 1 22 1 (by decide)),⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 8 1 26 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3678355) (leaf 3842195)) (.fork (leaf 3858579) (.fork (leaf 4137107) (leaf 4169875)))) (.fork (.fork (leaf 2236451) (.fork (leaf 2301987) (leaf 2433059))) (.fork (leaf 2433187) (.fork (leaf 2531363) (leaf 2547747))))) :=
  ⟨⟨⟨(endpointC h 8 1 31 1 (by decide)),(endpointC h 8 1 41 1 (by decide))⟩,⟨(endpointC h 8 1 42 1 (by decide)),⟨(endpointC h 8 1 59 1 (by decide)),(endpointC h 8 1 61 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 7 0 (by decide)),⟨(endpointC h 16 0 11 0 (by decide)),(endpointC h 16 0 19 0 (by decide))⟩⟩,⟨(endpointC h 16 1 19 0 (by decide)),⟨(endpointC h 16 0 25 0 (by decide)),(endpointC h 16 0 26 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2629667) (leaf 2695203)) (.fork (leaf 2695331) (.fork (leaf 2891811) (leaf 2891939)))) (.fork (.fork (leaf 3022883) (.fork (leaf 3023011) (leaf 3088419))) (.fork (leaf 3285027) (.fork (leaf 3285155) (leaf 3530915))))) :=
  ⟨⟨⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 0 35 0 (by decide))⟩,⟨(endpointC h 16 1 35 0 (by decide)),⟨(endpointC h 16 0 47 0 (by decide)),(endpointC h 16 1 47 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 55 0 (by decide)),⟨(endpointC h 16 1 55 0 (by decide)),(endpointC h 16 0 59 0 (by decide))⟩⟩,⟨(endpointC h 16 0 7 1 (by decide)),⟨(endpointC h 16 1 7 1 (by decide)),(endpointC h 16 1 22 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3580067) (leaf 3678243)) (.fork (leaf 3678371) (.fork (leaf 3743907) (leaf 4137123)))) (.fork (.fork (leaf 4169891) (leaf 18322145326)) (.fork (leaf 18859016238) (.fork (leaf 19932758062) (leaf 20738064430))))) :=
  ⟨⟨⟨(endpointC h 16 1 25 1 (by decide)),(endpointC h 16 0 31 1 (by decide))⟩,⟨(endpointC h 16 1 31 1 (by decide)),⟨(endpointC h 16 1 35 1 (by decide)),(endpointC h 16 1 59 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 61 1 (by decide)),(endpointC h 22 0 7 0 (by decide))⟩,⟨(endpointC h 22 0 11 0 (by decide)),⟨(endpointC h 22 0 19 0 (by decide)),(endpointC h 22 0 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 20872282158) (leaf 21543370798)) (.fork (leaf 22080241710) (.fork (leaf 22348677166) (leaf 23019765806)))) (.fork (.fork (leaf 23690854446) (.fork (leaf 24764596270) (leaf 25301467182))) (.fork (leaf 26912079918) (.fork (leaf 30133305390) (leaf 30670176302))))) :=
  ⟨⟨⟨(endpointC h 22 0 26 0 (by decide)),(endpointC h 22 0 31 0 (by decide))⟩,⟨(endpointC h 22 0 35 0 (by decide)),⟨(endpointC h 22 0 37 0 (by decide)),(endpointC h 22 0 42 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 47 0 (by decide)),⟨(endpointC h 22 0 55 0 (by decide)),(endpointC h 22 0 59 0 (by decide))⟩⟩,⟨(endpointC h 22 0 7 1 (by decide)),⟨(endpointC h 22 0 31 1 (by decide)),(endpointC h 22 0 35 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 31072829486) (leaf 33891401774)) (.fork (leaf 34159837230) (.fork (leaf 18859065396) (leaf 19932807220)))) (.fork (.fork (leaf 20335460404) (.fork (leaf 22080290868) (leaf 22348726324))) (.fork (leaf 23690903604) (.fork (leaf 24764645428) (leaf 26912129076))))) :=
  ⟨⟨⟨(endpointC h 22 0 38 1 (by decide)),(endpointC h 22 0 59 1 (by decide))⟩,⟨(endpointC h 22 0 61 1 (by decide)),⟨(endpointC h 25 0 11 0 (by decide)),(endpointC h 25 0 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 22 0 (by decide)),⟨(endpointC h 25 0 35 0 (by decide)),(endpointC h 25 0 37 0 (by decide))⟩⟩,⟨(endpointC h 25 0 47 0 (by decide)),⟨(endpointC h 25 0 55 0 (by decide)),(endpointC h 25 0 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 28925394996) (leaf 30133354548)) (.fork (leaf 30670225460) (.fork (leaf 31072878644) (leaf 18859081782)))) (.fork (.fork (leaf 19932823606) (.fork (leaf 22080307254) (leaf 22348742710))) (.fork (leaf 23690919990) (.fork (leaf 24764661814) (leaf 26912145462))))) :=
  ⟨⟨⟨(endpointC h 25 0 22 1 (by decide)),(endpointC h 25 0 31 1 (by decide))⟩,⟨(endpointC h 25 0 35 1 (by decide)),⟨(endpointC h 25 0 38 1 (by decide)),(endpointC h 26 0 11 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 19 0 (by decide)),⟨(endpointC h 26 0 35 0 (by decide)),(endpointC h 26 0 37 0 (by decide))⟩⟩,⟨(endpointC h 26 0 47 0 (by decide)),⟨(endpointC h 26 0 55 0 (by decide)),(endpointC h 26 0 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 28925411382) (leaf 30133370934)) (.fork (leaf 30670241846) (.fork (leaf 31072895030) (leaf 33891467318)))) (.fork (.fork (leaf 34159902774) (.fork (leaf 19932905536) (leaf 22080389184))) (.fork (leaf 23691001920) (.fork (leaf 24764743744) (leaf 26912227392))))) :=
  ⟨⟨⟨(endpointC h 26 0 22 1 (by decide)),(endpointC h 26 0 31 1 (by decide))⟩,⟨(endpointC h 26 0 35 1 (by decide)),⟨(endpointC h 26 0 38 1 (by decide)),(endpointC h 26 0 59 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 61 1 (by decide)),⟨(endpointC h 31 0 19 0 (by decide)),(endpointC h 31 0 35 0 (by decide))⟩⟩,⟨(endpointC h 31 0 47 0 (by decide)),⟨(endpointC h 31 0 55 0 (by decide)),(endpointC h 31 0 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 28925493312) (leaf 30133452864)) (.fork (leaf 30670323776) (.fork (leaf 31072976960) (leaf 31609847872)))) (.fork (.fork (leaf 2236483) (.fork (leaf 2302019) (leaf 2433091))) (.fork (leaf 2433219) (.fork (leaf 2629699) (leaf 2695235))))) :=
  ⟨⟨⟨(endpointC h 31 0 22 1 (by decide)),(endpointC h 31 0 31 1 (by decide))⟩,⟨(endpointC h 31 0 35 1 (by decide)),⟨(endpointC h 31 0 38 1 (by decide)),(endpointC h 31 0 42 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 7 0 (by decide)),⟨(endpointC h 32 0 11 0 (by decide)),(endpointC h 32 0 19 0 (by decide))⟩⟩,⟨(endpointC h 32 1 19 0 (by decide)),⟨(endpointC h 32 0 31 0 (by decide)),(endpointC h 32 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2695363) (leaf 2728003)) (.fork (leaf 2744387) (.fork (leaf 2891843) (leaf 3022915)))) (.fork (.fork (leaf 3088451) (.fork (leaf 3285059) (leaf 3285187))) (.fork (leaf 3530819) (.fork (leaf 3530947) (leaf 3678275))))) :=
  ⟨⟨⟨(endpointC h 32 1 35 0 (by decide)),(endpointC h 32 0 37 0 (by decide))⟩,⟨(endpointC h 32 0 38 0 (by decide)),⟨(endpointC h 32 0 47 0 (by decide)),(endpointC h 32 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 59 0 (by decide)),⟨(endpointC h 32 0 7 1 (by decide)),(endpointC h 32 1 7 1 (by decide))⟩⟩,⟨(endpointC h 32 0 22 1 (by decide)),⟨(endpointC h 32 1 22 1 (by decide)),(endpointC h 32 0 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3678403) (leaf 3743939)) (.fork (leaf 4137027) (.fork (leaf 4137155) (leaf 4169795)))) (.fork (.fork (leaf 4169923) (.fork (leaf 19932971080) (leaf 20738277448))) (.fork (leaf 22080454728) (.fork (leaf 22348890184) (leaf 23691067464))))) :=
  ⟨⟨⟨(endpointC h 32 1 31 1 (by decide)),(endpointC h 32 1 35 1 (by decide))⟩,⟨(endpointC h 32 0 59 1 (by decide)),⟨(endpointC h 32 1 59 1 (by decide)),(endpointC h 32 0 61 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 61 1 (by decide)),⟨(endpointC h 35 0 19 0 (by decide)),(endpointC h 35 0 25 0 (by decide))⟩⟩,⟨(endpointC h 35 0 35 0 (by decide)),⟨(endpointC h 35 0 37 0 (by decide)),(endpointC h 35 0 47 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 24764809288) (leaf 25570115656)) (.fork (leaf 26912292936) (.fork (leaf 28925558856) (leaf 30133518408)))) (.fork (.fork (leaf 33891614792) (.fork (leaf 34160050248) (leaf 18859278414))) (.fork (leaf 19933020238) (.fork (leaf 20738326606) (leaf 22080503886))))) :=
  ⟨⟨⟨(endpointC h 35 0 55 0 (by decide)),(endpointC h 35 0 61 0 (by decide))⟩,⟨(endpointC h 35 0 7 1 (by decide)),⟨(endpointC h 35 0 22 1 (by decide)),(endpointC h 35 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 59 1 (by decide)),⟨(endpointC h 35 0 61 1 (by decide)),(endpointC h 38 0 11 0 (by decide))⟩⟩,⟨(endpointC h 38 0 19 0 (by decide)),⟨(endpointC h 38 0 25 0 (by decide)),(endpointC h 38 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22348939342) (leaf 23691116622)) (.fork (leaf 24764858446) (.fork (leaf 30133567566) (leaf 33891663950)))) (.fork (.fork (leaf 34160099406) (.fork (leaf 19933069396) (leaf 22080553044))) (.fork (leaf 23691165780) (.fork (leaf 24764907604) (leaf 26912391252))))) :=
  ⟨⟨⟨(endpointC h 38 0 37 0 (by decide)),(endpointC h 38 0 47 0 (by decide))⟩,⟨(endpointC h 38 0 55 0 (by decide)),⟨(endpointC h 38 0 31 1 (by decide)),(endpointC h 38 0 59 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 61 1 (by decide)),⟨(endpointC h 41 0 19 0 (by decide)),(endpointC h 41 0 35 0 (by decide))⟩⟩,⟨(endpointC h 41 0 47 0 (by decide)),⟨(endpointC h 41 0 55 0 (by decide)),(endpointC h 41 0 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 28925657172) (leaf 30133616724)) (.fork (leaf 19933085782) (.fork (leaf 22080569430) (leaf 22349004886)))) (.fork (.fork (leaf 23691182166) (.fork (leaf 24764923990) (leaf 26912407638))) (.fork (leaf 28925673558) (.fork (leaf 30133633110) (leaf 30670504022))))) :=
  ⟨⟨⟨(endpointC h 41 0 22 1 (by decide)),(endpointC h 41 0 31 1 (by decide))⟩,⟨(endpointC h 42 0 19 0 (by decide)),⟨(endpointC h 42 0 35 0 (by decide)),(endpointC h 42 0 37 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 47 0 (by decide)),⟨(endpointC h 42 0 55 0 (by decide)),(endpointC h 42 0 7 1 (by decide))⟩⟩,⟨(endpointC h 42 0 22 1 (by decide)),⟨(endpointC h 42 0 31 1 (by decide)),(endpointC h 42 0 35 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 33891729494) (leaf 34160164950)) (.fork (leaf 17517379696) (.fork (leaf 18322686064) (leaf 18859556976)))) (.fork (.fork (leaf 19933298800) (.fork (leaf 20335951984) (leaf 20738605168))) (.fork (leaf 20872822896) (.fork (leaf 21543911536) (leaf 22080782448))))) :=
  ⟨⟨⟨(endpointC h 42 0 59 1 (by decide)),(endpointC h 42 0 61 1 (by decide))⟩,⟨(endpointC h 55 0 1 0 (by decide)),⟨(endpointC h 55 0 7 0 (by decide)),(endpointC h 55 0 11 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 19 0 (by decide)),⟨(endpointC h 55 0 22 0 (by decide)),(endpointC h 55 0 25 0 (by decide))⟩⟩,⟨(endpointC h 55 0 26 0 (by decide)),⟨(endpointC h 55 0 31 0 (by decide)),(endpointC h 55 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22349217904) (leaf 22483435632)) (.fork (leaf 22886088816) (.fork (leaf 23020306544) (leaf 23691395184)))) (.fork (.fork (leaf 25302007920) (.fork (leaf 25704661104) (leaf 26241532016))) (.fork (leaf 26912620656) (.fork (leaf 28925886576) (leaf 29328539760))))) :=
  ⟨⟨⟨(endpointC h 55 0 37 0 (by decide)),(endpointC h 55 0 38 0 (by decide))⟩,⟨(endpointC h 55 0 41 0 (by decide)),⟨(endpointC h 55 0 42 0 (by decide)),(endpointC h 55 0 47 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 59 0 (by decide)),⟨(endpointC h 55 0 62 0 (by decide)),(endpointC h 55 0 2 1 (by decide))⟩⟩,⟨(endpointC h 55 0 7 1 (by decide)),⟨(endpointC h 55 0 22 1 (by decide)),(endpointC h 55 0 25 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30133846128) (leaf 30670717040)) (.fork (leaf 31073370224) (.fork (leaf 31476023408) (leaf 31610241136)))) (.fork (.fork (leaf 32549765232) (.fork (leaf 33891942512) (leaf 34160377968))) (.fork (leaf 18859622520) (.fork (leaf 19933364344) (leaf 22080847992))))) :=
  ⟨⟨⟨(endpointC h 55 0 31 1 (by decide)),(endpointC h 55 0 35 1 (by decide))⟩,⟨(endpointC h 55 0 38 1 (by decide)),⟨(endpointC h 55 0 41 1 (by decide)),(endpointC h 55 0 42 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 49 1 (by decide)),⟨(endpointC h 55 0 59 1 (by decide)),(endpointC h 55 0 61 1 (by decide))⟩⟩,⟨(endpointC h 59 0 11 0 (by decide)),⟨(endpointC h 59 0 19 0 (by decide)),(endpointC h 59 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22349283448) (leaf 23691460728)) (.fork (leaf 24765202552) (.fork (leaf 26912686200) (leaf 28925952120)))) (.fork (.fork (leaf 30133911672) (.fork (leaf 30670782584) (leaf 31073435768))) (.fork (leaf 18322784380) (.fork (leaf 18859655292) (leaf 19933397116))))) :=
  ⟨⟨⟨(endpointC h 59 0 37 0 (by decide)),(endpointC h 59 0 47 0 (by decide))⟩,⟨(endpointC h 59 0 55 0 (by decide)),⟨(endpointC h 59 0 7 1 (by decide)),(endpointC h 59 0 22 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 31 1 (by decide)),⟨(endpointC h 59 0 35 1 (by decide)),(endpointC h 59 0 38 1 (by decide))⟩⟩,⟨(endpointC h 61 0 7 0 (by decide)),⟨(endpointC h 61 0 11 0 (by decide)),(endpointC h 61 0 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 20872921212) (leaf 21544009852)) (.fork (leaf 23691493500) (.fork (leaf 24765235324) (leaf 26912718972)))) (.fork (.fork (leaf 28925984892) (.fork (leaf 29328638076) (leaf 30133944444))) (.fork (leaf 30670815356) (.fork (leaf 31073468540) (leaf 33892040828))))) :=
  ⟨⟨⟨(endpointC h 61 0 26 0 (by decide)),(endpointC h 61 0 31 0 (by decide))⟩,⟨(endpointC h 61 0 47 0 (by decide)),⟨(endpointC h 61 0 55 0 (by decide)),(endpointC h 61 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 22 1 (by decide)),⟨(endpointC h 61 0 25 1 (by decide)),(endpointC h 61 0 31 1 (by decide))⟩⟩,⟨(endpointC h 61 0 35 1 (by decide)),⟨(endpointC h 61 0 38 1 (by decide)),(endpointC h 61 0 59 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72020360470531)) (.fork (leaf 72022507954179) (.fork (leaf 638797008801739530532833755139) (leaf 4210947)))) (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251))))) (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4374787) (leaf 4399639)))) (.fork (.fork (leaf 37933755179011) (.fork (leaf 37934560485379) (leaf 643768717489364360317315907589))) (.fork (leaf 4227333) (.fork (leaf 4243717) (leaf 4309253)))))) (.fork (.fork (.fork (.fork (leaf 4342021) (leaf 4374789)) (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 21441080778755)))) (.fork (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 21441483431939))) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267))))) (.fork (.fork (.fork (leaf 39035280089091) (leaf 13745036271623)) (.fork (leaf 22541129293831) (.fork (leaf 22541666164743) (leaf 40133852209159)))) (.fork (.fork (leaf 40134925950983) (.fork (leaf 13745036271621) (leaf 22541129293829))) (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981))))))) (.fork (.fork (.fork (.fork (.fork (leaf 22541666230281) (leaf 40134926016521)) (.fork (leaf 40134926082057) (.fork (leaf 57729259741193) (leaf 14844279480323)))) (.fork (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043))) (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 42334217707533))))) (.fork (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 43431850270727)))) (.fork (.fork (leaf 43433863553039) (.fork (leaf 43433863667727) (leaf 668530540958600925356459376646))) (.fork (leaf 668530540958600917659877982214) (.fork (leaf 668530540958528860065840054278) (leaf 668530539777937239348428750854)))))) (.fork (.fork (.fork (.fork (leaf 44535522664463) (leaf 61028197326863)) (.fork (leaf 4260111) (.fork (leaf 4292879) (leaf 4309263)))) (.fork (.fork (leaf 673482905652448238364382035976) (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364))) (.fork (leaf 673482905652376172523805573128) (.fork (leaf 673482904471784551806394269704) (leaf 673463561658670717739598970888))))) (.fork (.fork (.fork (leaf 53331750035473) (leaf 4227345)) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265)))) (.fork (.fork (leaf 4342033) (.fork (leaf 4374801) (leaf 15944596496389))) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 683387635040142859982180859908)))) (.fork (.fork (leaf 31339638366229) (.fork (leaf 48933971894293) (leaf 64327134912533))) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4325653))))) (.fork (.fork (.fork (leaf 4342037) (leaf 30238650343447)) (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279)))) (.fork (.fork (leaf 47832447000599) (.fork (leaf 688339999733990172990103502854) (leaf 31339772583959))) (.fork (leaf 48934106112023) (.fork (leaf 4325655) (leaf 4342039)))))) (.fork (.fork (.fork (.fork (leaf 13745439023113) (leaf 18143619768329)) (.fork (leaf 48929945346057) (.fork (leaf 18143619751945) (leaf 48930482233353)))) (.fork (.fork (leaf 693292364427837485998026162184) (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376))) (.fork (leaf 693292364427837485998026178580) (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048))))) (.fork (.fork (.fork (leaf 35737953378329) (leaf 53332286906393)) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505)))) (.fork (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4374809))) (.fork (leaf 85214231765019) (.fork (leaf 85214097530891) (leaf 85216110813211))))))) (.fork (.fork (.fork (.fork (.fork (leaf 85218258296859) (leaf 85216110829595)) (.fork (leaf 85218258313243) (.fork (leaf 698225385127853240133640929290) (leaf 4210971)))) (.fork (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043))) (.fork (leaf 4374811) (.fork (leaf 18143888236565) (leaf 51129237069845))))) (.fork (.fork (.fork (leaf 703197093815532109814848192524) (leaf 4227357)) (.fork (leaf 4325661) (.fork (leaf 34636831121435) (leaf 17044242358287)))) (.fork (.fork (leaf 52231030431771) (.fork (leaf 708149458509379421723259224078) (leaf 4260127))) (.fork (leaf 35736342749209) (.fork (leaf 53328528793625) (leaf 53328528777241)))))) (.fork (.fork (.fork (.fork (leaf 53330676293661) (leaf 35736342700049)) (.fork (leaf 53328528744465) (.fork (leaf 53330676293657) (leaf 53330676293649)))) (.fork (.fork (leaf 70925010083873) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 29140078370853))))) (.fork (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29140078338053) (.fork (leaf 30239724216359) (leaf 25841275035655)))) (.fork (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895))) (.fork (leaf 56627600613383) (.fork (leaf 727958917284696619459446849542) (leaf 31339772715047))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210983) (leaf 4260135)) (.fork (leaf 4358439) (.fork (leaf 57727112241161) (leaf 732911281978543932467369508872)))) (.fork (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064)) (.fork (leaf 732911281978507899821858521096) (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960))))) (.fork (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441)))) (.fork (.fork (leaf 4374825) (.fork (leaf 32438747504683) (leaf 58827026571307))) (.fork (leaf 737863646672391243276268879882) (.fork (leaf 4309291) (leaf 95111044505643)))))) (.fork (.fork (.fork (.fork (leaf 95110776053797) (leaf 95111849812011)) (.fork (leaf 95110776053773) (.fork (leaf 95115071037483) (leaf 95111044505637)))) (.fork (.fork (leaf 95111849844781) (.fork (leaf 95111044505613) (leaf 95115071070253))) (.fork (leaf 95111849812005) (.fork (leaf 95110776004621) (leaf 95115071037477))))) (.fork (.fork (.fork (leaf 95111849811981) (leaf 95115071168557)) (.fork (leaf 95115071037453) (.fork (leaf 742796666782183246296282071052) (leaf 4243757)))) (.fork (.fork (leaf 4358445) (.fork (leaf 61026049810471) (leaf 61027123585063))) (.fork (leaf 96214716899367) (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766))))))) (.fork (.fork (.fork (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)) (.fork (leaf 747768376060085868192602603558) (.fork (leaf 747768374289135386171611070478) (leaf 69826437963823)))) (.fork (.fork (leaf 4210991) (.fork (leaf 26941189365801) (leaf 35737416622125))) (.fork (leaf 26941189365777) (.fork (leaf 62125695688749) (leaf 35737416605737))))) (.fork (.fork (.fork (leaf 26941055115281) (leaf 62125695672361)) (.fork (leaf 35737416605713) (.fork (leaf 62126769446957) (leaf 62125695672337)))) (.fork (.fork (leaf 32439284441139) (.fork (leaf 63225610018867) (leaf 757673105447744466510940487698))) (.fork (leaf 757673105447744465411428859922) (.fork (leaf 31339772813363) (leaf 4325683)))))) (.fork (.fork (.fork (.fork (leaf 4358451) (leaf 64324987412501)) (.fork (leaf 762625470141591779518863147028) (.fork (leaf 762625470141591777869394378772) (leaf 762625470141573763470884896788)))) (.fork (.fork (leaf 762625470141591779518863261716) (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796))) (.fork (leaf 762606125262424593148619816980) (.fork (leaf 66528305684533) (leaf 4243765))))) (.fork (.fork (.fork (leaf 4358453) (leaf 34638307680279)) (.fork (leaf 30239992635415) (.fork (leaf 65424633258007) (leaf 65425170161703)))) (.fork (.fork (leaf 65424633159703) (.fork (leaf 100609005248535) (leaf 767577834835439091427274178582))) (.fork (leaf 767577834835439091427274276886) (.fork (leaf 767577834835439091427274276902) (leaf 35738356228151)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 4358455)) (.fork (leaf 35737953558581) (.fork (leaf 31339772813353) (leaf 31339772813337)))) (.fork (.fork (leaf 66524279136309) (.fork (leaf 35737953558569) (leaf 35737953558553))) (.fork (leaf 31339772715033) (.fork (leaf 66524279136297) (leaf 66524279136281))))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 31339638497305) (.fork (leaf 66524279119913) (leaf 66524279119897)))) (.fork (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577))) (.fork (leaf 66524279021593) (.fork (leaf 32439015923739) (leaf 67623924949019)))))) (.fork (.fork (.fork (.fork (leaf 35738222026797) (leaf 33539064504365)) (.fork (leaf 35738221977645) (.fork (leaf 35738221912093) (leaf 68723839311917)))) (.fork (.fork (leaf 33538661785629) (.fork (leaf 68723570810925) (leaf 35738356244535))) (.fork (leaf 69823350956091) (.fork (leaf 35738356211759) (leaf 35738356211743))))) (.fork (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 34638576148527)))) (.fork (.fork (leaf 69823216705591) (.fork (leaf 69823216672815) (leaf 69823216672799))) (.fork (leaf 787387291323400549822449958942) (.fork (leaf 70927023349823) (leaf 4211007))))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)) (.fork (leaf 792339658304644129070137081888) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)))) (.fork (.fork (leaf 792339655980340863884071403552) (.fork (leaf 4227393) (leaf 4260161))) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465))))) (.fork (.fork (.fork (leaf 4374849) (leaf 4399639)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))) (.fork (.fork (leaf 54431396159491) (.fork (leaf 46734412161093) (leaf 55530505183301))) (.fork (leaf 42336097181701) (.fork (leaf 46734143692805) (leaf 55531042086981)))))) (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 802244386511814691661852196868)) (.fork (leaf 44535388905541) (.fork (leaf 51132995575877) (leaf 4227397)))) (.fork (.fork (leaf 4243781) (.fork (leaf 4342085) (leaf 4391237))) (.fork (leaf 47834058006599) (.fork (leaf 43435608825863) (leaf 47833655336967))))) (.fork (.fork (.fork (leaf 807196751205662006868798095366) (leaf 807196751205662003570263212038)) (.fork (leaf 44535523123271) (.fork (leaf 52232641437767) (leaf 4211015)))) (.fork (.fork (leaf 4260167) (.fork (leaf 4342087) (leaf 812149115899509319876720754696))) (.fork (leaf 812149115899509319876720771080) (.fork (leaf 812149115899509316028228730888) (leaf 812149115309177476872504115208)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089)))) (.fork (.fork (leaf 4391241) (leaf 50033081294923)) (.fork (leaf 58829174317131) (.fork (leaf 817101480593356630685620125706) (leaf 44535523156043))))) (.fork (.fork (.fork (leaf 4211019) (leaf 4292939)) (.fork (leaf 4309323) (.fork (leaf 4342091) (leaf 51132458688581)))) (.fork (.fork (leaf 822053845287203943693542785036) (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188))) (.fork (leaf 822053845287149898848545570828) (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244)))))) (.fork (.fork (.fork (.fork (leaf 53332555735117) (leaf 4227405)) (.fork (leaf 4243789) (.fork (leaf 4292941) (leaf 4342093)))) (.fork (.fork (leaf 4391245) (.fork (leaf 61029271330891) (leaf 52232104534031))) (.fork (leaf 61028197556239) (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590))))) (.fork (.fork (.fork (leaf 827006209981051255601953849358) (leaf 827006209981051255601953849414)) (.fork (leaf 53332689952847) (.fork (leaf 62129856716879) (leaf 4211023)))) (.fork (.fork (leaf 44535523156041) (.fork (leaf 53331750412365) (leaf 62127843434573))) (.fork (leaf 44535523155985) (.fork (leaf 53331750412361) (leaf 62128917192783))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53331750395977) (leaf 62127843418185)) (.fork (leaf 62128917192781) (.fork (leaf 53331750395921) (leaf 62127843418129)))) (.fork (.fork (leaf 62128917192777) (.fork (leaf 53331750363153) (leaf 62128917192721))) (.fork (leaf 50033618231379) (.fork (leaf 63227757764691) (leaf 836910939368709853920291733522))))) (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 48934106603603)) (.fork (leaf 4325715) (.fork (leaf 46734814781461) (leaf 64327672045589)))) (.fork (.fork (leaf 64327135043605) (.fork (leaf 841863304062557166928214392852) (leaf 841863304062557166928214507540))) (.fork (leaf 841863303177095435342177665044) (.fork (leaf 53332555800661) (leaf 66528305946709)))))) (.fork (.fork (.fork (.fork (leaf 846815668756404478286534066198) (leaf 846815668756404478836625424406)) (.fork (leaf 846815668756377456688769843222) (.fork (leaf 846815668756404478836625522710) (leaf 846815667870933741150711365654)))) (.fork (.fork (leaf 53332690018391) (.fork (leaf 4211031) (leaf 53332287348821))) (.fork (leaf 48934106603545) (.fork (leaf 53332287348809) (leaf 53332287348761))))) (.fork (.fork (.fork (leaf 48934106505241) (leaf 53332287332425)) (.fork (leaf 66526963769429) (.fork (leaf 53332287332377) (leaf 48933972287513)))) (.fork (.fork (leaf 66526426865689) (.fork (leaf 66526963769417) (leaf 53332287234073))) (.fork (leaf 66526963769369) (.fork (leaf 66526426767385) (leaf 52233044189211)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 51133398212635) (leaf 52232909840411)) (.fork (leaf 67626072694811) (.fork (leaf 67626072629275) (leaf 53332555817045)))) (.fork (.fork (leaf 53332555817037) (.fork (leaf 53332555767885) (leaf 68725987057749))) (.fork (leaf 53332555767837) (.fork (leaf 68725987057741) (leaf 53332555702301))))) (.fork (.fork (.fork (leaf 51132995575837) (leaf 53332690034767)) (.fork (leaf 69825498701915) (.fork (leaf 53332690001999) (leaf 69825498701911)))) (.fork (.fork (leaf 69825498701903) (.fork (leaf 53332689936415) (leaf 69825498701855))) (.fork (leaf 69825364418639) (.fork (leaf 70927023611999) (leaf 70925010313249)))))) (.fork (.fork (.fork (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256)) (.fork (leaf 871577492225609516479488327712) (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800)))) (.fork (.fork (leaf 871577492225609516479488393296) (.fork (leaf 4227425) (leaf 4260193))) (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4342113))))) (.fork (.fork (.fork (leaf 4366867) (leaf 4391265)) (.fork (leaf 124801751228515) (.fork (leaf 876496006111077417330701516834) (leaf 4211043)))) (.fork (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499))) (.fork (leaf 4391267) (.fork (leaf 59930430972003) (leaf 64328477483107))))))) (.fork (.fork (.fork (.fork (.fork (leaf 57731139264581) (leaf 881482221023039860632889884708)) (.fork (leaf 4358501) (.fork (leaf 61029942616163) (leaf 65427989127267)))) (.fork (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 65427854876711))) (.fork (leaf 56631493189671) (.fork (leaf 62129454243913) (leaf 62129454243881))))) (.fork (.fork (.fork (leaf 66527500755017) (leaf 66527500754985)) (.fork (leaf 57731273269289) (.fork (leaf 62129454227497) (leaf 66527500738633)))) (.fork (.fork (leaf 66527500738601) (.fork (leaf 57731139051561) (leaf 66528037642313))) (.fork (leaf 66528037642281) (.fork (leaf 62129453998121) (leaf 66527500509225)))))) (.fork (.fork (.fork (.fork (leaf 891386950410734484999266664520) (leaf 70926621089897)) (.fork (leaf 4227433) (.fork (leaf 59930565173323) (leaf 67627415068771)))) (.fork (.fork (leaf 61030076801099) (.fork (leaf 61030076801067) (leaf 67627146567755))) (.fork (leaf 62129722712109) (.fork (leaf 62129722662957) (leaf 68727060930605))))) (.fork (.fork (.fork (leaf 62129722466349) (leaf 68726792429613)) (.fork (leaf 59930162339885) (.fork (leaf 68726792233005) (leaf 69826572574827)))) (.fork (.fork (leaf 62129856929871) (.fork (leaf 69826572574823) (leaf 69826572574799))) (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 69826438324303))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69826438324271) (leaf 69826438291535)) (.fork (leaf 69826438291503) (.fork (leaf 69826438094895) (leaf 70927023743087)))) (.fork (.fork (leaf 70926084202601) (leaf 62129856913489)) (.fork (leaf 911196409186092209084383756336) (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568))))) (.fork (.fork (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176)) (.fork (leaf 911196409186092210184164016208) (.fork (leaf 4227441) (leaf 4260209)))) (.fork (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4334095))) (.fork (leaf 4358513) (.fork (leaf 4391281) (leaf 65428794531939)))))) (.fork (.fork (.fork (.fork (leaf 67627817787491) (leaf 64329148555347)) (.fork (leaf 64329148555315) (.fork (leaf 67627952005219) (leaf 67627683438675)))) (.fork (.fork (leaf 67627683438643) (.fork (leaf 66528306159669) (leaf 68727329415221))) (.fork (leaf 64329148440629) (.fork (leaf 66528306045013) (leaf 66528306044981))))) (.fork (.fork (.fork (leaf 66528305913909) (leaf 68727329300533)) (.fork (leaf 68727329169461) (.fork (leaf 64328208916533) (leaf 921101138278638931019851006004)))) (.fork (.fork (leaf 921101138278652443468940214356) (.fork (leaf 4227445) (leaf 4243829))) (.fork (leaf 4325749) (.fork (leaf 4358517) (leaf 69827109511283))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827109511271) (leaf 69827109511223)) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 69826975260759)))) (.fork (.fork (leaf 69826975260727) (.fork (leaf 69826975162423) (leaf 69826975031351))) (.fork (leaf 926053502751125314043747418166) (.fork (leaf 70927023808631) (leaf 4211063))))) (.fork (.fork (.fork (leaf 66528306077785) (leaf 66528306077753)) (.fork (leaf 931005867666333555936184696888) (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776)))) (.fork (.fork (leaf 931005867666333557036501631032) (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136))) (.fork (leaf 4227449) (.fork (leaf 4276601) (leaf 4301323)))))) (.fork (.fork (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 69827377979507) (.fork (leaf 69827377979499) (leaf 69827377979483)))) (.fork (.fork (leaf 69827377979451) (.fork (leaf 137997233135739) (leaf 137997098901619))) (.fork (leaf 137997098901611) (.fork (leaf 69827243696219) (leaf 69827243696187))))) (.fork (.fork (.fork (leaf 137997233119347) (leaf 69827243630683)) (.fork (leaf 69827243630651) (.fork (leaf 137997233119339) (leaf 137997233119323)))) (.fork (.fork (leaf 137997233119291) (.fork (leaf 70927023841403) (leaf 940910596906454227163330347068))) (.fork (leaf 4243837) (.fork (leaf 4268551) (leaf 70927023824959)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69827243729007) (leaf 69827243728991)) (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 69827243532351)))) (.fork (.fork (leaf 945862961526514563876414799934) (.fork (leaf 4211071) (leaf 4235779))) (.fork (leaf 4358527) (.fork (leaf 70927023841393) (leaf 70927023841377))))) (.fork (.fork (.fork (leaf 70927023808625) (leaf 70927023808609)) (.fork (leaf 70927023808577) (.fork (leaf 70927023743073) (leaf 70927023743041)))) (.fork (.fork (leaf 70927023611969) (.fork (leaf 70926889525345) (leaf 70926889525313))) (.fork (leaf 70926621089889) (.fork (leaf 70926621089857) (leaf 70926620958785)))))) (.fork (.fork (.fork (.fork (leaf 70926084087873) (leaf 74225961426947)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4407683) (leaf 4432411)))) (.fork (.fork (leaf 4440451) (.fork (leaf 4473219) (leaf 4497955))) (.fork (leaf 4505987) (.fork (leaf 4538755) (leaf 4571523))))) (.fork (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 960700713901814876047806603268) (.fork (leaf 4538757) (leaf 4571525)))) (.fork (.fork (leaf 109411004637315) (.fork (leaf 109412615250051) (leaf 965653078595662189055595044870))) (.fork (leaf 4473223) (.fork (leaf 4505991) (leaf 4538759))))))) (.fork (.fork (.fork (.fork (.fork (leaf 110510650499207) (leaf 110510650499205)) (.fork (leaf 114912455172233) (.fork (leaf 85221614641283) (leaf 85221748859011)))) (.fork (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 95117487743109))) (.fork (leaf 95118293082253) (.fork (leaf 96216999387271) (leaf 113809185431687))))) (.fork (.fork (.fork (leaf 96217938927759) (leaf 113810124972175)) (.fork (leaf 113811198713999) (.fork (leaf 131405532487823) (leaf 88520417992841)))) (.fork (.fork (leaf 79724190703633) (.fork (leaf 114909770817679) (leaf 88520417976457))) (.fork (leaf 88520417943569) (.fork (leaf 114909770817553) (leaf 990414902064898750246514917392)))))) (.fork (.fork (.fork (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)) (.fork (leaf 990414902064831194602836918288) (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)))) (.fork (.fork (leaf 990414902064898750246649168008) (.fork (leaf 4424081) (leaf 4456849))) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4571537))))) (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 99516339626117)))) (.fork (.fork (leaf 117108525670533) (.fork (leaf 117110136283269) (leaf 1000319630567095617528907464724))) (.fork (leaf 134704470073493) (.fork (leaf 4522389) (leaf 118209782145159))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 120407194820635)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 4407707) (leaf 4489627)))) (.fork (.fork (leaf 4522395) (leaf 4571547)) (.fork (leaf 121506840682651) (.fork (leaf 121506572230805) (leaf 1020129090227928585098253926428))))) (.fork (.fork (.fork (leaf 4489629) (leaf 4571549)) (.fork (leaf 105014166282395) (.fork (leaf 122608365592731) (leaf 106113677910161)))) (.fork (.fork (leaf 106113677893777) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 99517413499013)))))) (.fork (.fork (.fork (.fork (leaf 125905692565637) (leaf 127005875364007)) (.fork (leaf 1044890913106860332580175134758) (.fork (leaf 105015642808487) (leaf 4456871)))) (.fork (.fork (leaf 4555175) (.fork (leaf 102816082665643) (leaf 129204361732267))) (.fork (leaf 97318390292525) (.fork (leaf 95119232770093) (leaf 103915460059181))))) (.fork (.fork (.fork (leaf 95119232573485) (leaf 130303739125805)) (.fork (leaf 97318390243373) (.fork (leaf 103915728511021) (leaf 97318390046765)))) (.fork (.fork (leaf 130304007577645) (.fork (leaf 103915460010029) (leaf 95118829920301))) (.fork (leaf 130303739076653) (.fork (leaf 103915459813421) (leaf 130304812884013))))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 131404458745999)) (.fork (leaf 1064700371882245078263190896686) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)))) (.fork (.fork (leaf 1064700371365736244199323451438) (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326))) (.fork (leaf 4407727) (.fork (leaf 4489647) (leaf 97318524526761))))) (.fork (.fork (.fork (leaf 106114751783085) (leaf 97318524526737)) (.fork (leaf 97318390276241) (.fork (leaf 106114751766673) (leaf 133602945179827)))) (.fork (.fork (leaf 101717107974323) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684))) (.fork (leaf 1079557465521065160616904392756) (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)))))) (.fork (.fork (.fork (.fork (leaf 1079540540559590555808458506292) (leaf 1079557465668652625655670014100)) (.fork (leaf 136905640845493) (.fork (leaf 4473269) (leaf 4522421)))) (.fork (.fork (leaf 135802505322675) (.fork (leaf 135801968418983) (leaf 135802505322663))) (.fork (leaf 135802505322647) (.fork (leaf 135802505322551) (leaf 1084509830362486425114991837238))))) (.fork (.fork (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830141125496230477217846)) (.fork (leaf 1084492905179650891422031331382) (.fork (leaf 106115691389111) (leaf 136905775063223)))) (.fork (.fork (leaf 4522423) (.fork (leaf 4555191) (leaf 106115288719541))) (.fork (leaf 136901614297269) (.fork (leaf 136902151184567) (leaf 136902151184565)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141303955857593) (leaf 105015911211163)) (.fork (leaf 138001528610971) (.fork (leaf 106115557187757) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139100905971885))) (.fork (leaf 139100905906333) (.fork (leaf 106115691405495) (leaf 106115691405487))))) (.fork (.fork (.fork (leaf 106115691372719) (leaf 106115691307167)) (.fork (leaf 1104319288879598739917588643902) (.fork (leaf 1104319288916514748262704726078) (leaf 4407743)))) (.fork (.fork (leaf 4489663) (.fork (leaf 106115691421857) (leaf 141300197744829))) (.fork (leaf 106115691389089) (.fork (leaf 141300197744801) (leaf 1109271653573446052925511303232)))))) (.fork (.fork (.fork (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776)) (.fork (leaf 1109271653573455062324326301760) (.fork (leaf 1109252612881106658073752371264) (leaf 4424129)))) (.fork (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433))) (.fork (leaf 4555201) (.fork (leaf 4571585) (leaf 4596271))))) (.fork (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (.fork (leaf 125908377215173) (leaf 117111478853765)))) (.fork (.fork (leaf 125907571875973) (.fork (leaf 1119166712108040132263515553860) (leaf 1119166711812874212685653246020))) (.fork (leaf 119311307448517) (.fork (leaf 121510330736837) (leaf 4473285))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4587973) (leaf 118211393167559)) (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 118210990497927)))) (.fork (.fork (leaf 114912858284231) (.fork (leaf 119311441666247) (leaf 122609976598727))) (.fork (leaf 114912455614661) (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520))))) (.fork (.fork (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800)) (.fork (leaf 1129066605497276867736515969096) (.fork (leaf 1129071441495734758279361364040) (leaf 136904835801289)))) (.fork (.fork (leaf 4424137) (.fork (leaf 4473289) (leaf 4506057))) (.fork (leaf 4587977) (.fork (leaf 1134023806189555049689116655690) (leaf 4489675)))))) (.fork (.fork (.fork (.fork (leaf 4506059) (leaf 1143928535577249675704961974350)) (.fork (leaf 1143928535577249675705230409806) (.fork (leaf 1143928535060736335292688089166) (leaf 1143923699357457876775989264462)))) (.fork (.fork (leaf 1143928535577249675705230868558) (.fork (leaf 4407759) (leaf 4489679))) (.fork (leaf 114912858284177) (.fork (leaf 120410953392339) (leaf 133605092925651))))) (.fork (.fork (.fork (leaf 121510330671253) (leaf 1158785629363652716748094996564)) (.fork (leaf 1158785629216065251710269030484) (.fork (leaf 1158785629363652716749034520660) (leaf 1158778375661147563935220793428)))) (.fork (.fork (leaf 1158785629363652716749034913876) (.fork (leaf 136905641107669) (leaf 4440533))) (.fork (leaf 4473301) (.fork (leaf 1163737993836125587323841855574) (leaf 1163737994057491022557568221270))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163730740281207899548793618518) (leaf 1163737994057491022557568614486)) (.fork (leaf 136905775325399) (.fork (leaf 4407767) (leaf 119311441764553)))) (.fork (.fork (leaf 136903762043093) (leaf 136903762043081)) (.fork (leaf 136903762026697) (.fork (leaf 138003542139035) (leaf 122610245001371))))) (.fork (.fork (.fork (leaf 138003407855771) (leaf 138003407790235)) (.fork (leaf 139103053766869) (.fork (leaf 139103053717661) (leaf 1178586625400023222798062420060)))) (.fork (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 122610245099727))) (.fork (leaf 4563499) (.fork (leaf 129208120270947) (leaf 1193447346517305449837751713954)))))) (.fork (.fork (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235)))) (.fork (.fork (leaf 4588003) (.fork (leaf 134705544192197) (leaf 1198399711211152762293703704676))) (.fork (leaf 4473317) (.fork (leaf 135805324288227) (leaf 135805726941411))))) (.fork (.fork (.fork (leaf 135805190037703) (leaf 135805190037671)) (.fork (leaf 127008828350631) (.fork (leaf 136904835915977) (leaf 136904835899593)))) (.fork (.fork (leaf 1208302022488926717672722595944) (.fork (leaf 4424169) (leaf 138004750229731))) (.fork (leaf 131407411962059) (.fork (leaf 138004481728715) (leaf 139104127639725))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104127590573) (leaf 131407411798191)) (.fork (leaf 131407143362735) (.fork (leaf 1223161534459014884902752075886) (leaf 4456943)))) (.fork (.fork (leaf 4530727) (.fork (leaf 138005287166179) (leaf 139104933028083))) (.fork (leaf 136905641320661) (.fork (leaf 136905641320629) (leaf 139104664576181))))) (.fork (.fork (.fork (leaf 139104933028069) (leaf 139104933028053)) (.fork (leaf 139104933028021) (.fork (leaf 136905641205941) (leaf 136905641074869)))) (.fork (.fork (leaf 139104664461493) (.fork (leaf 139104664330421) (leaf 141304224751861))) (.fork (leaf 136905775538391) (.fork (leaf 136905775538359) (leaf 136905775440087)))))) (.fork (.fork (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 1242968575345848894931856703606) (.fork (leaf 4456951) (leaf 141303956283609)))) (.fork (.fork (leaf 136905641238713) (.fork (leaf 136905641107641) (leaf 1247920940039696207939779362936))) (.fork (leaf 1247920940039705215139034103928) (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584))))) (.fork (.fork (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552)) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337)))) (.fork (.fork (leaf 4497955) (.fork (leaf 4522489) (leaf 4588025))) (.fork (leaf 139105067229403) (.fork (leaf 139105067229371) (leaf 139105067229307)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139105067163771) (leaf 139105067032699)) (.fork (leaf 139105066770555) (.fork (leaf 1257824460501553204927940493436) (leaf 4424189)))) (.fork (.fork (leaf 4440573) (.fork (leaf 4465183) (leaf 4522493))) (.fork (leaf 4432411) (.fork (leaf 141304224751809) (leaf 1089541))))) (.fork (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1155085) (.fork (leaf 1171471) (leaf 1220629)))) (.fork (.fork (leaf 1237015) (.fork (leaf 1286173) (leaf 1302559))) (.fork (leaf 1318945) (.fork (leaf 1351717) (leaf 1368103)))))) (.fork (.fork (.fork (.fork (leaf 1384489) (leaf 1400875)) (.fork (leaf 1450033) (.fork (leaf 1515577) (leaf 1548349)))) (.fork (.fork (leaf 1564735) (.fork (leaf 1581121) (leaf 1613893))) (.fork (leaf 1630279) (.fork (leaf 1646665) (leaf 1663051))))) (.fork (.fork (.fork (leaf 1679437) (leaf 1695823)) (.fork (leaf 1712209) (.fork (leaf 1728595) (leaf 1777753)))) (.fork (.fork (leaf 1810525) (.fork (leaf 1826911) (leaf 1876069))) (.fork (leaf 1908841) (.fork (leaf 1941613) (leaf 1957999))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2039929) (.fork (leaf 2072701) (leaf 2105473)))) (.fork (.fork (leaf 96216998600721) (.fork (leaf 99515533533201) (leaf 137998441078801))) (.fork (leaf 98418035154991) (.fork (leaf 138000856997941) (leaf 138000991215671))))) (.fork (.fork (.fork (leaf 138003004481621) (leaf 138003138699351)) (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 1204235)))) (.fork (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515))) (.fork (leaf 12080734260) (.fork (leaf 12214951990) (leaf 12886040640)))))) (.fork (.fork (.fork (.fork (leaf 13422362635) (leaf 13825064971)) (.fork (leaf 13825564750) (.fork (leaf 14227767307) (leaf 14362435670)))) (.fork (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 16644137080))) (.fork (leaf 16912449547) (.fork (leaf 16912572540) (leaf 9866182672))))) (.fork (.fork (.fork (leaf 9663963152) (leaf 95667175669776)) (.fork (leaf 98965710602256) (.fork (leaf 100065222246416) (leaf 105562780467216)))) (.fork (.fork (leaf 9664225296) (.fork (leaf 109960827043856) (leaf 116557896908816))) (.fork (leaf 117657408552976) (.fork (leaf 131951059927056) (leaf 136349106503696)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138548129792016) (leaf 1204259)) (.fork (leaf 11678146606) (.fork (leaf 12080799796) (leaf 12215017526)))) (.fork (.fork (leaf 12886106176) (leaf 1204291)) (.fork (leaf 13422977096) (.fork (leaf 13825630286) (leaf 14228283476))))) (.fork (.fork (.fork (leaf 14362501206) (leaf 16107331696)) (.fork (leaf 16644202616) (.fork (leaf 16912638076) (leaf 11677319203)))) (.fork (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868))) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 12886237248)))))) (.fork (.fork (.fork (.fork (leaf 13422362659) (leaf 13825064995)) (.fork (leaf 13825761358) (.fork (leaf 14362632278) (leaf 16107044899)))) (.fork (.fork (leaf 16107462768) (.fork (leaf 16644333688) (leaf 16912449571))) (.fork (leaf 16912769148) (.fork (leaf 98967723868206) (leaf 100067235512366))))) (.fork (.fork (.fork (leaf 105564793733166) (leaf 11677491246)) (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 113261375242286)))) (.fork (.fork (leaf 116559910174766) (.fork (leaf 117659421818926) (leaf 131953073193006))) (.fork (leaf 136351119769646) (.fork (leaf 138550143057966) (leaf 100067638165556))))))) (.fork (.fork (.fork (.fork (.fork (leaf 105565196386356) (leaf 13087703092)) (.fork (leaf 109963242962996) (.fork (leaf 113261777895476) (leaf 116560312827956)))) (.fork (.fork (leaf 117659824472116) (.fork (leaf 131953475846196) (leaf 136351522422836))) (.fork (leaf 138550545711156) (.fork (leaf 105565330604086) (leaf 13087719478))))) (.fork (.fork (.fork (leaf 109963377180726) (leaf 113261912113206)) (.fork (leaf 116560447045686) (.fork (leaf 117659958689846) (leaf 131953610063926)))) (.fork (.fork (leaf 136351656640566) (.fork (leaf 138550679928886) (leaf 12885450816))) (.fork (leaf 13087801408) (.fork (leaf 109964048269376) (leaf 113262583201856)))))) (.fork (.fork (.fork (.fork (leaf 116561118134336) (leaf 117660629778496)) (.fork (leaf 131954281152576) (.fork (leaf 136352327729216) (leaf 138551351017536)))) (.fork (.fork (leaf 13422362691) (.fork (leaf 13825065027) (leaf 13826023502))) (.fork (leaf 14227767363) (.fork (leaf 14362894422) (leaf 16107044931))))) (.fork (.fork (.fork (leaf 16107724912) (leaf 16643981379)) (.fork (leaf 16644595832) (.fork (leaf 16912449603) (leaf 16913031292)))) (.fork (.fork (leaf 113263120072776) (.fork (leaf 116561655005256) (leaf 117661166649416))) (.fork (leaf 131954818023496) (.fork (leaf 136352864600136) (leaf 138551887888456)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 116562057658446) (leaf 117661569302606)) (.fork (leaf 131955220676686) (.fork (leaf 136353267253326) (leaf 138552290541646)))) (.fork (.fork (leaf 117661971955796) (.fork (leaf 131955623329876) (leaf 136353669906516))) (.fork (leaf 138552693194836) (.fork (leaf 131955757547606) (leaf 136353804124246))))) (.fork (.fork (.fork (leaf 138552827412566) (leaf 136355548954736)) (.fork (leaf 138554572243056) (.fork (leaf 138555109113976) (leaf 2236427)))) (.fork (.fork (leaf 2301963) (.fork (leaf 2433035) (leaf 2433163))) (.fork (leaf 2629643) (.fork (leaf 2695179) (leaf 2695307)))))) (.fork (.fork (.fork (.fork (leaf 2727947) (leaf 2744331)) (.fork (leaf 2891787) (.fork (leaf 3022859) (leaf 3088395)))) (.fork (.fork (leaf 3285003) (.fork (leaf 3285131) (leaf 3530891))) (.fork (leaf 3678219) (.fork (leaf 3678347) (leaf 3743755))))) (.fork (.fork (.fork (leaf 3743883) (leaf 3792907)) (.fork (leaf 4137099) (.fork (leaf 4169867) (leaf 18858770448)))) (.fork (.fork (leaf 19932512272) (.fork (leaf 20737818640) (leaf 20872036368))) (.fork (leaf 21543125008) (.fork (leaf 23690608656) (leaf 24764350480))))))) (.fork (.fork (.fork (.fork (.fork (leaf 25569656848) (leaf 30133059600)) (.fork (leaf 33891155984) (.fork (leaf 2236563) (leaf 2302099)))) (.fork (.fork (leaf 2433171) (.fork (leaf 2465939) (leaf 2482323))) (.fork (leaf 2531475) (.fork (leaf 2547859) (leaf 2629779))))) (.fork (.fork (.fork (leaf 2728083) (leaf 2810003)) (.fork (leaf 2891923) (.fork (leaf 3022995) (leaf 3088531)))) (.fork (.fork (leaf 3121299) (.fork (leaf 3137683) (leaf 3285139))) (.fork (leaf 3530899) (.fork (leaf 3580051) (leaf 3596435)))))) (.fork (.fork (.fork (.fork (leaf 3678355) (leaf 3842195)) (.fork (leaf 3858579) (.fork (leaf 4137107) (leaf 4169875)))) (.fork (.fork (leaf 2236451) (.fork (leaf 2301987) (leaf 2433059))) (.fork (leaf 2433187) (.fork (leaf 2531363) (leaf 2547747))))) (.fork (.fork (.fork (leaf 2629667) (leaf 2695203)) (.fork (leaf 2695331) (.fork (leaf 2891811) (leaf 2891939)))) (.fork (.fork (leaf 3022883) (.fork (leaf 3023011) (leaf 3088419))) (.fork (leaf 3285027) (.fork (leaf 3285155) (leaf 3530915))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3580067) (leaf 3678243)) (.fork (leaf 3678371) (.fork (leaf 3743907) (leaf 4137123)))) (.fork (.fork (leaf 4169891) (leaf 18322145326)) (.fork (leaf 18859016238) (.fork (leaf 19932758062) (leaf 20738064430))))) (.fork (.fork (.fork (leaf 20872282158) (leaf 21543370798)) (.fork (leaf 22080241710) (.fork (leaf 22348677166) (leaf 23019765806)))) (.fork (.fork (leaf 23690854446) (.fork (leaf 24764596270) (leaf 25301467182))) (.fork (leaf 26912079918) (.fork (leaf 30133305390) (leaf 30670176302)))))) (.fork (.fork (.fork (.fork (leaf 31072829486) (leaf 33891401774)) (.fork (leaf 34159837230) (.fork (leaf 18859065396) (leaf 19932807220)))) (.fork (.fork (leaf 20335460404) (.fork (leaf 22080290868) (leaf 22348726324))) (.fork (leaf 23690903604) (.fork (leaf 24764645428) (leaf 26912129076))))) (.fork (.fork (.fork (leaf 28925394996) (leaf 30133354548)) (.fork (leaf 30670225460) (.fork (leaf 31072878644) (leaf 18859081782)))) (.fork (.fork (leaf 19932823606) (.fork (leaf 22080307254) (leaf 22348742710))) (.fork (leaf 23690919990) (.fork (leaf 24764661814) (leaf 26912145462))))))) (.fork (.fork (.fork (.fork (.fork (leaf 28925411382) (leaf 30133370934)) (.fork (leaf 30670241846) (.fork (leaf 31072895030) (leaf 33891467318)))) (.fork (.fork (leaf 34159902774) (.fork (leaf 19932905536) (leaf 22080389184))) (.fork (leaf 23691001920) (.fork (leaf 24764743744) (leaf 26912227392))))) (.fork (.fork (.fork (leaf 28925493312) (leaf 30133452864)) (.fork (leaf 30670323776) (.fork (leaf 31072976960) (leaf 31609847872)))) (.fork (.fork (leaf 2236483) (.fork (leaf 2302019) (leaf 2433091))) (.fork (leaf 2433219) (.fork (leaf 2629699) (leaf 2695235)))))) (.fork (.fork (.fork (.fork (leaf 2695363) (leaf 2728003)) (.fork (leaf 2744387) (.fork (leaf 2891843) (leaf 3022915)))) (.fork (.fork (leaf 3088451) (.fork (leaf 3285059) (leaf 3285187))) (.fork (leaf 3530819) (.fork (leaf 3530947) (leaf 3678275))))) (.fork (.fork (.fork (leaf 3678403) (leaf 3743939)) (.fork (leaf 4137027) (.fork (leaf 4137155) (leaf 4169795)))) (.fork (.fork (leaf 4169923) (.fork (leaf 19932971080) (leaf 20738277448))) (.fork (leaf 22080454728) (.fork (leaf 22348890184) (leaf 23691067464)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 24764809288) (leaf 25570115656)) (.fork (leaf 26912292936) (.fork (leaf 28925558856) (leaf 30133518408)))) (.fork (.fork (leaf 33891614792) (.fork (leaf 34160050248) (leaf 18859278414))) (.fork (leaf 19933020238) (.fork (leaf 20738326606) (leaf 22080503886))))) (.fork (.fork (.fork (leaf 22348939342) (leaf 23691116622)) (.fork (leaf 24764858446) (.fork (leaf 30133567566) (leaf 33891663950)))) (.fork (.fork (leaf 34160099406) (.fork (leaf 19933069396) (leaf 22080553044))) (.fork (leaf 23691165780) (.fork (leaf 24764907604) (leaf 26912391252)))))) (.fork (.fork (.fork (.fork (leaf 28925657172) (leaf 30133616724)) (.fork (leaf 19933085782) (.fork (leaf 22080569430) (leaf 22349004886)))) (.fork (.fork (leaf 23691182166) (.fork (leaf 24764923990) (leaf 26912407638))) (.fork (leaf 28925673558) (.fork (leaf 30133633110) (leaf 30670504022))))) (.fork (.fork (.fork (leaf 33891729494) (leaf 34160164950)) (.fork (leaf 17517379696) (.fork (leaf 18322686064) (leaf 18859556976)))) (.fork (.fork (leaf 19933298800) (.fork (leaf 20335951984) (leaf 20738605168))) (.fork (leaf 20872822896) (.fork (leaf 21543911536) (leaf 22080782448))))))) (.fork (.fork (.fork (.fork (.fork (leaf 22349217904) (leaf 22483435632)) (.fork (leaf 22886088816) (.fork (leaf 23020306544) (leaf 23691395184)))) (.fork (.fork (leaf 25302007920) (.fork (leaf 25704661104) (leaf 26241532016))) (.fork (leaf 26912620656) (.fork (leaf 28925886576) (leaf 29328539760))))) (.fork (.fork (.fork (leaf 30133846128) (leaf 30670717040)) (.fork (leaf 31073370224) (.fork (leaf 31476023408) (leaf 31610241136)))) (.fork (.fork (leaf 32549765232) (.fork (leaf 33891942512) (leaf 34160377968))) (.fork (leaf 18859622520) (.fork (leaf 19933364344) (leaf 22080847992)))))) (.fork (.fork (.fork (.fork (leaf 22349283448) (leaf 23691460728)) (.fork (leaf 24765202552) (.fork (leaf 26912686200) (leaf 28925952120)))) (.fork (.fork (leaf 30133911672) (.fork (leaf 30670782584) (leaf 31073435768))) (.fork (leaf 18322784380) (.fork (leaf 18859655292) (leaf 19933397116))))) (.fork (.fork (.fork (leaf 20872921212) (leaf 21544009852)) (.fork (leaf 23691493500) (.fork (leaf 24765235324) (leaf 26912718972)))) (.fork (.fork (leaf 28925984892) (.fork (leaf 29328638076) (leaf 30133944444))) (.fork (leaf 30670815356) (.fork (leaf 31073468540) (leaf 33892040828))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨bLLLLLLL h sub fit,bLLLLLLR h sub fit⟩,⟨bLLLLLRL h sub fit,bLLLLLRR h sub fit⟩⟩,⟨⟨bLLLLRLL h sub fit,bLLLLRLR h sub fit⟩,⟨bLLLLRRL h sub fit,bLLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLLRLLL h sub fit,bLLLRLLR h sub fit⟩,⟨bLLLRLRL h sub fit,bLLLRLRR h sub fit⟩⟩,⟨⟨bLLLRRLL h sub fit,bLLLRRLR h sub fit⟩,⟨bLLLRRRL h sub fit,bLLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLLRLLLL h sub fit,bLLRLLLR h sub fit⟩,⟨bLLRLLRL h sub fit,bLLRLLRR h sub fit⟩⟩,⟨⟨bLLRLRLL h sub fit,bLLRLRLR h sub fit⟩,⟨bLLRLRRL h sub fit,bLLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRRLLL h sub fit,bLLRRLLR h sub fit⟩,⟨bLLRRLRL h sub fit,bLLRRLRR h sub fit⟩⟩,⟨⟨bLLRRRLL h sub fit,bLLRRRLR h sub fit⟩,⟨bLLRRRRL h sub fit,bLLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bLRLLLLL h sub fit,bLRLLLLR h sub fit⟩,⟨bLRLLLRL h sub fit,bLRLLLRR h sub fit⟩⟩,⟨⟨bLRLLRLL h sub fit,bLRLLRLR h sub fit⟩,⟨bLRLLRRL h sub fit,bLRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRLRLLL h sub fit,bLRLRLLR h sub fit⟩,⟨bLRLRLRL h sub fit,bLRLRLRR h sub fit⟩⟩,⟨⟨bLRLRRLL h sub fit,bLRLRRLR h sub fit⟩,⟨bLRLRRRL h sub fit,bLRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRRLLLL h sub fit,bLRRLLLR h sub fit⟩,⟨bLRRLLRL h sub fit,bLRRLLRR h sub fit⟩⟩,⟨⟨bLRRLRLL h sub fit,bLRRLRLR h sub fit⟩,⟨bLRRLRRL h sub fit,bLRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRRLLL h sub fit,bLRRRLLR h sub fit⟩,⟨bLRRRLRL h sub fit,bLRRRLRR h sub fit⟩⟩,⟨⟨bLRRRRLL h sub fit,bLRRRRLR h sub fit⟩,⟨bLRRRRRL h sub fit,bLRRRRRR h sub fit⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨bRLLLLLL h sub fit,bRLLLLLR h sub fit⟩,⟨bRLLLLRL h sub fit,bRLLLLRR h sub fit⟩⟩,⟨⟨bRLLLRLL h sub fit,bRLLLRLR h sub fit⟩,⟨bRLLLRRL h sub fit,bRLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLLRLLL h sub fit,bRLLRLLR h sub fit⟩,⟨bRLLRLRL h sub fit,bRLLRLRR h sub fit⟩⟩,⟨⟨bRLLRRLL h sub fit,bRLLRRLR h sub fit⟩,⟨bRLLRRRL h sub fit,bRLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRLRLLLL h sub fit,bRLRLLLR h sub fit⟩,⟨bRLRLLRL h sub fit,bRLRLLRR h sub fit⟩⟩,⟨⟨bRLRLRLL h sub fit,bRLRLRLR h sub fit⟩,⟨bRLRLRRL h sub fit,bRLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRRLLL h sub fit,bRLRRLLR h sub fit⟩,⟨bRLRRLRL h sub fit,bRLRRLRR h sub fit⟩⟩,⟨⟨bRLRRRLL h sub fit,bRLRRRLR h sub fit⟩,⟨bRLRRRRL h sub fit,bRLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRRLLLLL h sub fit,bRRLLLLR h sub fit⟩,⟨bRRLLLRL h sub fit,bRRLLLRR h sub fit⟩⟩,⟨⟨bRRLLRLL h sub fit,bRRLLRLR h sub fit⟩,⟨bRRLLRRL h sub fit,bRRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRLRLLL h sub fit,bRRLRLLR h sub fit⟩,⟨bRRLRLRL h sub fit,bRRLRLRR h sub fit⟩⟩,⟨⟨bRRLRRLL h sub fit,bRRLRRLR h sub fit⟩,⟨bRRLRRRL h sub fit,bRRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRRLLLL h sub fit,bRRRLLLR h sub fit⟩,⟨bRRRLLRL h sub fit,bRRRLLRR h sub fit⟩⟩,⟨⟨bRRRLRLL h sub fit,bRRRLRLR h sub fit⟩,⟨bRRRLRRL h sub fit,bRRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRRLLL h sub fit,bRRRRLLR h sub fit⟩,⟨bRRRRLRL h sub fit,bRRRRLRR h sub fit⟩⟩,⟨⟨bRRRRRLL h sub fit,bRRRRRLR h sub fit⟩,⟨bRRRRRRL h sub fit,bRRRRRRR h sub fit⟩⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [35421459800942293979137,43893531317140859200334999466348547,37192959747954937597957,244597423605445758851319034609527066630,1862084285640941804983915515915,168167544608841383135934990779227934735,244597423575720689470342858365197520912,2436488464164506157716462047252,2416720113589386319141960028183,2416681423240792168138723168283,244597423605448176702958263867608043549,25828090138671026999328,29858083935002714665165517558812708,15659842670925289361162544214577190,26611551472501694385986224773140521,186104251986542214890497141950568992821,186104251986539797038821883895200616502,43974660955555465882030788471492663,4476666847251496850742612987960,252573765106094788093570493781053444168,26611551468874179003327384360587337,180786690887054981592196098807461843018,30402882629360525217867,22717804197570936019325552790081613,2795589178279578608743152335584827031729545696354209435729,43567507215594198805125342282715219,227315350190570389196951895310477332564,42512821916204311943080085215842389,3763488851832612090560235606107,19180040270022906191279623248289334568771031160,17525943174941840493959206415011965,32886730854116157514563312765433374896712696565889,252573765135816229811517976824885186692,334986226631124635566015799560618381445,249914984625695158228618696732784169094,244597423605431251298329449129104019591,145239412872,22717804196366732980586534314741900,204715716399240931661029344854877540494,141474762895,180781498580256658232740009300354928785,43567269502090665129625028923592851,128285836808391481409248368598646034646,124843250509943229442249209709875588845576140130634017832090401070002455613790112429740327,18012919138707878290834009507959142,124843250509943227675294272231115826104638815594103629991083678710960908226292639275782525,186104251986542214742670987781759832447,128284863252730501849459414029552095624,1047161335086435791569656378114651490606559393159885336458298125483004164850195137437750104480,68633302792517311017282032814484383715562277129714523456391844864605984225777119996612773506011206073,5885405523763750187488253988388637153463976257793915621829,196739373710084838569004015051107209670,244597423595527730689204753130610758088,233962301535226727747133575536386150858,180786691055414826934773596026428461515,180786691055414826935007800800579949005,22717804196366732980586532435136975,20446124838219156074047722805957076,165508764346261160528914994855826330070,233962301555033768375663631139632320984,3169205089899514502266808701401,139864740314,334986226631124635566015735788138664411,204715715240452891677689824394535899612,140940972509,145237709278,143085244895,110339658209,36602664120129122505190,337644439194149424428049649083057312233,233962301564954213651349202958898172394,337644682622678749505226878858565652972,24989711405599679413259709092336110,147387617775,244597423605445758851427121000583959024,2951377208353343733151826252273,149531234802,129667011059,146314007028,139865002485,3347527697054309484932488565238,129667797496,146312696313,25963385923326578785330459764068859,142011240956,3288099320137791868688260272637,3288099321908733349556975440382,249914984625695158228834869514629452287]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 364184433796015061761869621488432705814137024642394980694777338215223281368818942715112551674630020961631449217180328070490829985299754104106652710736363427612980619424471562444834982582337490937357444673586675301640997127644201158497422572011702489894272692585927756785218806493994780703217176476700224221921919108779350462122076396926633200810889098413366279485208450454672667926422245926293136356408628255367390172721715021878197789174832090935240314371212658318632349050230293272902590214449490142656735354380609675569826573358955492185340914298590231752026683943185717819147788647570632570363859014351761873256629470445980694116030887066138196341789849443699400513964308500006534788060683718707448867198593344834224272013826185711228479147700461684880475944560285548999081486074980615718361327127206396702941892565266538844256164713085422355256440270166207031564640940989435956344477723567996223501582559492387350111501708638438402528710533523734247419890517147655762301761841063761176362243487832668876667650961371557171900516259252616881157841357971331949711112160917330399958509003742579001842972030964972462569036073160787791162860644481551769297872271447302126777236884958377320932163856549073192927933128786529444799500601077146499817702662498339896952231130007372236715014131485511464659615593897564172409193475783372781609808316511923423125422433753696276659315821052395052641585294644476030673361165891686008249205515806734517410842870178467657527936007592848591478184589150915892934496707393615278512556734953728345981667859685036928558584010874082033780285805675718192140238422133156895209694757403208332854228312643488384303233540424778387945254670497552968484210259326025421350632275128444357758613869499046435532679993216240461161343895029252165020174966579410134467828438116387949727915749183613830894116607386961973436045442574665535271654588385784365882782524521342550206113058631840142974825319099066540401912258301770169941277366593123290602610103914690548277380856834017680780165328910445249633380714321082163398987245958980260910694181654919057563320401278311661510966678617110908408924050145413326088904370074987539429380680440699503401516062260177775927047965073758656840524036636033596581522363824256908787558996195297332536011629320855593666911178900580161090143246398724867144519372047155349262853066250657195261300475157226912675539607071315301302013234414828246416330331437277419273489265912557906054928620302649794438757384233082440547576198159823996409604613768790144340000221515030385710562202290147150288668497794057243039608805042190326851440464935920023888167071071961940636625196135213922760024236179129476404367116636078884044107586601110742071894001317887428036967218530831492440899190177387173550805980509817927645218543970604953351682475577281946831330994432876132008628308644255496268872325560903911046898574095179629358178593807523337142060010794668680213124166899390688240418665120044775659802736774397288361923841090063122471566656723463965933298906736990560341597063495885248881034406217234649635980847117079731123190857483904078637819966045396220308474629981230)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [30506011848043778176203174583112192,3268289863133344097525284803073,26854801702185222375792807223038467,233962301564917945434128989302559871492,310729356866632843668230662,212692057929625910616795628322530792015,233962301564954213651349200758264304208,30402882629356229726801,6154882267793533346930356730734165266135311712500276597332,11062258637036134266610160329435721189924049494,162180745131974368052331511499049046619,39674790119581311752153971198857821,3169281252668872079474821173855,26611640623527778859129845882032742,196739374274607258476056057037340283497,206045106109543777467506054760994902634,19797345269583599251689457998795380,212692057335377215059369014069516309111,24015492156778941549673108508283513,15578346529713615791571942555554429,36348613611995264012430942070116998,24015492156778941693797094019338947,49819812236136158502283003638228225771919817652014678939013832,1644360053834124851057981014944967000494793,742363917589714256436199464882610402486648451896578766,186104252075675106644611919399380095708,162181475219470175152569332468890637030,244597423605431251003613933502228599545,1860301256414351676964856526005700545131926309806514225632736267750109319285281564,196739374185455023761037313553412002590,24016036828635119678110564402598688,20528264717921630841987060077302567,112546911607397776044286712184767738778019303297892,24015571433298488652639064568370071,196735561181581219780415100482062914477,15421794633298138312901260398924891128678934470893550491419005287758853251063422751692,3169205088866370713557492831181,165503815042186733374693632004379284432,27748455931736395234254251935601618,209004190203027195483829063202642501465242642108880671530757198825,126335341635978348617332714535873869400048911824279386808859406575554119907890668037575677,26936109646286007343011323707790334,26937060402370065809281883855787007]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 539370400501971375908022432840641178584332048132176249558645028346617685695979402744080286851866700327361759073918427693569449570008906305832437325355782544107789925956213399305786009025438805438729000651732598832658508652933351144668806497351411509468155830704628676102314475416170804843153099609473861766846520060509829315582102404973445988936727990168738471963690476114923776416055085716433938445874329011275076301222856109225956198632824110509366030324909343238776255619305295836935666088488347083245190964432733687701096241505021685146835551811791177592942178494916816298580994676561721262424804240210113455087757182251568854179129053344097296744403862403032570055183375140151070914993281587190160118698974191057988333444409280875123749081107992788004252406670003966553060327058144187501811894820835737693348872705085890995409611418863824350125223976408006141933002382854759090233770509681582053123757249420619101039564090638497786999516844851093302354948552028284126365337912578054933239927581862389544504527108712934167927401678383514037408172401344468219721162747836931827356597097645707420164795885899974168373800337338718142821096487125813482762482185845949521903802851788584066337144750699196148946332173669144621335382879286162143400610937362152598020492455317686793675876517330830384171977411966330681013693090651221586097589886638219005953682771844002102740347439502321082002285102586879192304992268683407384178313134873091739233618046331325078188439716162464977800170992540229784591583968077715649751397276943201201162805659089451107351011178346399784728047071167153492805528299556844919943840237069407280951923593083006218760754792926574234763443204451215794517038784042019737507639016116695235776885755765003893426202901910633757226598649483050547674286920778118125029587849526679408545417754911575781893199237814688318546855104558207591307163405773897974282057619120947031123796502688215967008409214852584303696147791593843703259678325413301088569808889815928912593262063750037285248746943823441491563741506078517005212700800852653672841141842568619430883640475776413981256719377689465051894005217831811321312119737272507686352009621739831890748344600030075671311039403434889964861662035309169800762994995156602188544951144081539822551041729424503780969368155695812119627549267571322011285503355656970124969902085452105483183716376440934993228290873191563963905277325129995185481846670450602886025315028610498722699308370649974518629766555922382815594789967879320989212511056370350252446682329817000589638675967586929752792455032312634542749003148634362523071752126675969271374313516587316176092904327371269400838284724185953916454147535955089114337009698617427421151870951206569567359198498642509105131220666415634511669319151994093142953382993612173383434976825575716948675495094051994753439156010958244041938634296560007410086715376341849133570951835201327723557890856455899907045554236885480982502264866615714659682405646035205589046710811520966812562384292927203393042511396275967505990772)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [220668399459944399538034935507264640001,186104252075671479867369263687937561602,68633302792517308467188182763760281434824688259149177598168766533190266742739701582364393672294896656,25680516146490880005171,43162096766047774152942870219265076,24989711368122979023220606944547894,186104251986539797038821883895201076279,71113090119177476215336168031871535701540534975923435265561672,751328401830199965595201289394025873053751355124290661,124842704015725380326451824858801074734858218794345582700348040857540810466840012820419692,244597423605431251298635693903765214329,126335341635978348617332714535873869400048911824279386808453837616481370113588281590519162,206045106198743160141951853787515393403,220668398865760987745790957904384791933,43242750948432238402841872903017855,253903155380969617994779996593158067585,1807715528375983369304425462182405211592068,8478221260242408504305169182538782622721644058872483074639150387841570112414472475417460026217872,8578357880238586484249382228434585588939610548279213621097864420437725244872434861789168227423657,8478221260242408593249777862878025033479612623451578077654281852147641664892717384017818169742835,24461633232849955398149794054953367923822055732579193022057060682809803965180789157007370069969367005888294706602655311042047]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 155218587014628232859444818838040056206127038826649658338494013682454816053853486079404827590505527397292936077074535389477919312562402286388203901241154152664465251107807999060948143261671861734452415407771131650240175789962249617024106480155720114156793524209038792597622364120012785466286288330347280025963001457135488420884752478234285806746790387756825943340664005037651819806177156988087754507199372785017300506015811894469878420892514430856528738390836109486593936596677976111212474220567757606749206598298874269025467510002167393761384961450912080049309609282358844064992515956120663780921093008406403571326822865217870993279359675256526201315462605671878672498524785341907477282728192623753690991620632161894770789839847957332111206970192596450685903205130147769209966701395051950960084430864070597002592280740368778440024230267825666865946667154862143832770837025597795184175859827842753134315033880905352180571846894944312203709865357251954301792455296545831034655800126356467294814495940076365162481523954931379735536160205053329680349965967267745094738712784882066603099053689453528615433787365061208699527501758762672858082636920354834199323834807633164758446483769916611531373466845392780156862160141342148182766213745147284418811714638766576177776057076518672977097251095370870019939086301450719843281287637982736525826866694786584404212433317184817572995425926196957216411710706571836786629092772212104454188835328284612779944817951056153396575423615537496548752184638849581896390743693372021330791778055284187353279331966551551613773315411648749110745153761450611952535376016276780781361387610351812506852098714389358223301513735541477768275580218991462694791043981171048149094655441389724411158576347928302421884295469103918453800235384406226317728906877708868998422180152054996096429473571859128251001356042029523684608279846526834434481482847511617806414732513133783775306015091797060508438052581899689083748336160715225604938542746889037530926655062254517624080952599296743484469715032732706317717209650837121836627256717339592151737763569999973017280995528140927317869636122223769433973296978362323940024387915212382178096809817874101834949357915534201993936347678319179073927545761403521123822377796999719566164948188805577812483918477237079492261772061865452166007203506004900387865397748354562781789135529244689770708471815771249605643071366849237205428973608974985458381078254475554924384262252872744353408715029519659083275331490211207208470765515410229112786626074321216564060787792306678251717252397713941411169699782138139602826820143496082712920359974309196122699328560573686831655568845812723537457776292200622386194715886642952818936621527306769873140969197534932596162959131908498384416667437961088485745602519692930498006491081086362422072361089403157774898148616789478168255923574764889936651236086382992)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [29858083935000943687662457752917801,289792231345834419250932274953537066794,3723878398533908730527130326832,244597423595542238536909876226799474481,265862476172014914599720371986606069554,244597423575720690355786573903256000307,285803329829594543882776625237187827508,297767842154862020708585894520412968759,244597423575720689470342787995647121208,212690516010896621932307325074059302715,244597423605431250413191978365706737472,2911758290802637286683556648769,2341300877963929563555027474510490168104770,4575694797429831507103958144837,289791500535351403257753963260164872007,312791155612681780884099649215030539755055774271201915299243761865774381591189107993971268466095822755033446522918729,148459853642,38182514108392329435629949554477282060137068918026861818497420527441244793973408316750620051496480581314767066956,180786691213871151963536491380830639949,34887794776707811614253449079101263,4536095224758220198756466628432,41657524977320113908159717963498964063937754142548,122047429718497046194311240301905140033911867414361,42594189297145527381072347183257435,35374632025900666463176820036081501,13484453103369426829785730099739151317732699244564555106515136327371221800117227953577679078397790,65541145386211719817669997565936501609017683205012536606649902002926670675299957372532757875011432499233004033892,4575714140242945341170752362341,244597423605431251298329449129104021350,2003742094175831463547092304792865820022631,244597423605440923147914468705386665833,152295809934277447643095413584548815599407368435401247185259487983533417279229910925442351368375474026,44542568424457712653901311507502956,196739374274643526250824648695112406895,200727545010123037155373195676716570480,206045106198739534249954757431967029106,41945152189828673927506035142104947,220668399459952862018772237913366632309,1807715528375983369304425462184607456073591,334986226591504507170974256626002564984,220668399459952862018772224714126825338,20991079307323585828876675705117804972737115589293984826132639299675225217808891656475082985157759808426797346902589845903227,30830530399281991810323858977593214,200727545010068633427437175704557557632,150108559209494435718722911357431194234054199004508034748833717377123464280030535002218838191352420226,30506011848043777671793419247851397,1916619174420104918231852760711298420086662,2674044785497858175912212895623,904031575804392245143645056591249485087655456158095241,253903155380969617994779963607809234826,24502874109260193320881697697503116,115659360294161997909856001280328657729741780467939938875127830326166704542640364211448505653239322511,110356576607101797108096338200095887757124739274642,30506011848043777960030392468936599,380176407275923842260080016913644009504578146004178840,1807715528375983369304425462182401990367130,30506011848043778158188776342067101,206045106109543777467506061348937242527,25962752096817538833002882751960994,42837340469862738669863241236420520,43486615319706200879726026239842220,149835152868896559228354216989458820208022328931601651022343063846517324989408392674668762509967726513,150928778231288065190540468103017630890698913647048257240555949149722301489008080636280519098479253426,45434994447018386152554990564087733,138791065526,138791327671,138792376248,138790803385,138791589818,138791851963,138791983036,138792114109,138793424830,138793686975,41944676733798531495709248820713408,41944914447302065171209562179835841,139867363266,139863431107,139863955396,139865528261,139865790406,139867101127,42269195287456958222492404841289672,145239021513,145238235082,145238759371,147921308484711423794350409130313572868701029573614822312407946770713511280831159078995325014329366476,147921308484711423794528277540730901513338305679570090140470514565908616115108938741848188480072554445,146312959950,149014933847102929756536660243872383551377614289061428530620832073918487780430847040607081602840893391,44218049870799285927118155486926800,140937828305,140938352594,140939401171,42593713841115384949275560861865940,142010914773,142011307990,142012094423,142013143000,142014453721,42918232394773811676058716882442202,5239090400952726481165407819739,42918707850803954107855503203833820,143087671261,143085311966,143086884831,143085049824,143084656609,143085180898,143086753763,143086819300,143086950373,143087015910,43242988661935772078342186262140903,144159053800,144158791657,144158398442,144159578091,144160364524,147385391085,147386439662,147386046447,147385915376,147383883761,147386963954,148457953267,148459788276,148457625589,151202184571885941680909162470990004916730783719954640967046602680328440779630222963830594779863947254,44867086978116139380684467528079351,149531301880,149531367417,150607009786,150605436923,150605043708,150605830141,153389435296668953605281664698107626282083953150847853403472373286738393778829598887054107956887001086,153389435296668953605459533108524954926721229256803121231534941081933498613107378549906971422630189055]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 609451228151528360408697008541994436195850546569111461462291973326282696588870035606280404025727870047965694785796664986320913718078674830374421623632204659466343790010505242307458489740609998056328656420755000292092066431992715395610082397313165424707831579810104050828313639262563226084202514696528441324109147064027266207931751738545285239840374771545024837221293585965399443014873033564439954893530575442879844730461565736479164813019770254870524019076834339491153625968818810863827402720415160572985273035114476245840782405579416169041856083099964234967406982534291933544642163221489215253972663476761400841636939787245763576127130340052325954886913326197733471373682564538493320510427251292091140436727434511742631984502750706263258682875206894516924262627746769054124855032647665467174357993711991900397689676899224304558000569796297495671588056443340077568155269196997102536824834585008504926560743654796547067631431668847954450793856364497931656561540398291647779301700648615970704954779578024820591932448747992985952955674936314734233982410621920741209461749674282331604266899670604648252688469670885536000039570732236262596452791652518615916277738107614772438775394933491540488580952826610494751744091837992855280498636212638845072276759642400858393246188778006522823774725030370364035888636079178945942115727212376780514914822088075936034645477852041754359024252426427197154136686385264490603805737388294303489223497147757186458530388083249712652277612931486406098011770441196024741094734837190064632300464087809127133774042444467073333901923875450845283026157660679221692134318735617043826403569454616334125660408121178529855156884787108958725259378368701040570254681923173668813268428123330231420064016065379091862459488111991473300555265079948202601854141160797692968065555300420488508217619978512310669541154944936838099993558325018993706515970384829807547406201355804712964112082188612256233823185469223459192721683322189625804293181655659366254248938894035437117626626732568627465612614696280583947212245962680910889486319696529166711050784593690583731711994220181699980074089711825828034401018457215989742914295383558976426435115050694757970573377583910103788656551960253249341723636096749413427642721817860466394496325576996234689412699893273979181472062697261356572457198816016472004430290502327079944791536398177828621719415943625890394282487835778855602865984964741319643671229450918532393615153943418788526762963044480942159639293945953437334513337763113846447763816118319278359353086260079000628375188564402554170064003750622494674216155645997733116919334395985768999670316282501491602767496313998754020738558900718882804686833418160927550452079425547542882474068160714977337663441585067855911293099647260640173762816502435359140399930329119945446864385846826231688858715696773103886276596398135388742871240716718069207611178358950032267435669836817734370225353793462280780231011936719523980352766000681903188702749679397406101552422704317869104634339276636537766581525810692490289092778627918243209245011961531310880731583058191406943277678908862140148777194021437159131992477569825635439453921166159111225489443998480436859409574931706531212709331578572378588247970820472816497966192482621127939873640527966747554299226844337001199432955588508750299596028456476523855704813052301137606920120020808539565972035430623824099355493157030898151900254573807488283793122662821076661028280248047061727884191666194576922736167223916)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [41864200768830801872999792976762880,42269848960903835281478738002483201,42918886068220688735045050043635714,43243404621879115461828206064211971,43567923175537542188611362084788228,159518069715737120298897820064782915589,41864438482336106327835994766055430,42837994143311386508185462827784199,42188976845453308407842385458305032,43162037289307330768059620097660937,42269611266746657269405941041076234,43163225779453746131677400647473163,45191149885203199064922868645238796,45515668438861625791706024665815053,44866651141003547727387346268788751,45191169694661974454170502289365008,159523424806761728873311335728447428625,45515906152365159449172146427664403,44542588233916488025066368329193492,162185288936490540856786329507153975317,25963197756440607443559670334101526,26936753373896771997326899487873047,36672854840490146402280107889760280,2931508511770125558515583162393,2931578632419250345192301828122,26936753365434291260024493385881627,29858083932583091976360202806532124,37159692081219339868212979138926621,26936753373896771997313700248066078,3169281252668908119266956417055,3169281252668872081673844430880,4417277155666058993050818910243,3723878398533908730527935633445,3723878398533872701730916669478,3723878398533908756916214700071,3763492480381300689683561191465,4417277155518394959670354581547,2674044787859293618926168250412,2674044787859041417347035502637,4516285764802221305012859181103,4516285765982939033117443495984,4516285765982939033116906625073,3307908780684068547398021355570,3307908780684086572792720857139,2753282622960706511864854681652,2733473164185317259833700915254,4991683760158784831759117457463,4991683760158820860556136421432,2931567749578026538715247286329,2931509719957967308410813945914,3248480404358026903089242708027,3248480404358026903088705837116,3347527697054273456135469602877,5031297842006212819711761979454,4991675297235325671585865275455,4991683760158820886948710455360,4991683760158820886944415488065,4991683760158820886948711503938,4516285765982812925730270484547,4516285765982939033117445462084,4516266421989107470946063882309,3704061686203565761924177795143,3565412400770423373424914339912,3288099321908733349558586054729,3288099321908679299764377229386,3684259481425906158219733637195,4575714142308998702820921645132,4575714142308998702819847903309,4971874301383395579727426820174,4892646137836059539611008309327,4714346501600092891192249686096,3684259480983130226464554358866,4437086614293820249297305213012,4437086614293820249295157205077,3149396840492666722633322010710,3169281252668908119269104425047,3307908780684086572791647115352,3307908780684086572792722692185,2674006099871630507778622298202,2931567749578026538715785074780,2931567748397308810611199842398,3248461060364195340917863094367,3248480404357900795702069696608,4476666848432160529054062221409,41216362206317068411627154429089891,28559851265248772635984480359684197,25962603507745050016945417319618662,36348613611995264012428742509992039,220665883688486002845391156710414391400,24015492156778941549673108507727977,24015571433298488742719854550980714,26936159182022499016046890506033259,24015571433298488598595869039925356,36348613544294680262278551577204845,244597423605448176702507897308069664878,220668399459958907385740074008964405359,41216391921713714539212265485670512,24015492193046716318264766279850098,220665883688486002845391156707193165939,29858083935000943687647064321693812,40891873368057206489992163032307829,28559851261624356414445016544876662,40891873368057206489992155247581303,40891873363220765035519318435797113,30506011848043777960030392737831034,4549711394572603867728902718383357571207633020,999812544253998590460794385441513639343217746919921789,35374939035030261663501614721931391,233962301564954213651403246153889749121,354244615838900883189965544579389298819,244597423595527730098548584423843469446,265862394982955378107340423002442963079,1101589331823574772453306981191031110503151055152486538,37484250250169572950358638939543692,37484250250169572950358639744850061,34238985495089327314007140776122510,203386082170886125924148074849304647827,36347989610424589072672802137446548,27098557114181036642074973939636373,1227449572302000613198677797468787773514939578160554687100194622279556173533651152266357713045576623429783,2901992500205377798580240939466977393842328,91714892801540740355956259979051239932860737853596,244597423605431251298761838672990476446,233962301564917944548451073376853661855,36997412993724048735567014506141857,36997244631460116396829827500611750,5531221893601067047596593882825090231511881896,3479275619725248328983523385117586881175984298,2003742097826675095729135023214598039181483,163707363415856724000925370810305104239307542403246,212690516020836410021178806148493482159,212690516020761455292052988652118087856,353584951541336113086410922290035366066,149835152877050174660671579262727977045163061275051419092484654874135098493069099209900428446218164403,233962301564954213651421258353375975605,1229689317044178417408203204294770312057487940178024046281681932248071366354454780076738326891026020669622,13470597561009150779875443102776468853170018487,312791155575963403666791955476569779156528002610720629544593173578084423881289581894510971931530497243617650056206522,37159692087263968966286125012457659,110356576607101797108096338201424233487612941473980,1256566253950312067934892511661591643394947686144839840700481801459636868808616711421308856810285306058942,3288214172222996160144994605248,2874765254821437176441764097971618922698945,25962752094399687139712835882326210,29858083936209869435160109865539781,26773880095735248403402004212553926,233962301564954213651349218352329398471,372204367015233805325378681560091400393,233962301564917944105729211220783798475,26936109651121710621469840138180814,8141604095638547892120304075643675190909192072249525737684,2068999877609126981555367684919829447743701,196734749390021057261558246488035039446,28559851265248772599960081387231448,40891873368057206489985562741315801,26286993318060046824709804441835739,204715715834672574343773432228915321052,312791155575949962736914202931373235424085717519723142722566159560141801393165086778742259372522090066715316827822302,4516285765982921018718397143267,40891873368057206489992157663500516,3288099320875715681430851164389,43486476661956663344217073532377318,41216391921715633288841700593539304,285803329859305104825625751834766809321,1341090720299871455868478214488672755377476238050760939,233962301564954213651331188558778079468,10544832519685995402344480995411874415589267173789083834605,212690516010896621932289288684243523822,372204042546194121397460360335843203312,372203474559489802933572223882201471219,233962301564954217783582020451196475638,24014927625896553688260121381279991,4991680133381362016668612303097,265862476172013705378482625205320030458,180786690887019922300633359198328101116,2931643923858296550699624962305,353595011675925481313622101479824365826,4991683760158820886940388956420,34887794776707664004217072038156549,2931567749430452586125570873607,2341300878207407611690897538955623165008137,285803329839493228493781202322612230410,36348613616830967308897256181635340,36348613616830967416983647238527246,24015571422418008684149211246237967,10073614885225909595410984589001217116227873499428258272980726265690847830948994884476709824526928439744239888,244597423536106608213210682971355781393,36348613544294680244259755021211922,36997412993724048735567014504175892,233962301564946960096377471987784620309,45191318289781158529746954191280407,2562385146779089149002544292982505059420726147010254446941405186941148835738164265370800615393510276882281886399126935833,36997412993724048717539406822775066,26449272401930183902095359579625756,25962752021863252519134941309999390,36348613544294532688325962169227552,244597423605431250855607595758121294114,2931567749430542671314674817315,2931530272730134617810258925862,233962301257902770176578692055997323559,337644682622688423272516633379289798952,36348613611995263976402144514283818,30830520495764334128664042811562284,1687921509249808483641026407172188303300909,26611393006504373730557868005103918,40891804032532165086738498650347823,862311080207371770828475226045567417779263266879826537581291837746,204715715527663444600999124053932513587,41945340308347576014570147870251316,26449272401930183902095358774319413,3248480404358008888690196355383,312791155575949962737114451715990820744308441442813812180173287479351063102786263593792434349844564547426311995496761,99064256826,22150887264465697867448992724982077,397739251164516792961964352,245263012109722632767888566563999062340,446096283949101959950211399,52093929536524157819211,147926214592162242019860101290669496948844351359090659733175005107242956250497887471553152921116973388,138253991962742876746046859520825104718,86177519951,2562385146478182094738887038986430127567150442904845538322260025873487691411328224349629878656970656777098258335731390800,10794867515916378994874088363897275330103155025,354245183993966258135752028319805184339,244597423605431251003613933501154859348,26449272401930184010181749831211349,28559851264039846780347651235780951,289791500574969112473386972039515609432,269408099157023010857464874322448136472502234062625117,337644682622696886934710375181049502046,3836087548218650282393803440915119821295819104,285803329829580036330057194135986018658,24015403000916416018380015402785124,121319087369427989526499044688662689905019254315366,40891873363220765341772897511545191,40891873368057206489989958640245098,186104251986539796595883853344057596268,36348583901434321181318742463748462,200727545634048443732645679314963470704,353584951521513355536728045205090015602,206045106109543777319787973784808135028,22717804196362452921568692107745654,24015403000916416018380011912567159,3169205089899388377286107470201,24014917728420868575359661779753339,22717804237470210811408947867818364,2901971893925831704530549098773975979366781,3723877189608053087101741963647,24016086405474498940258565040118145,24015403015424706445376282910923138,45367528243377288285163209580672740038720545778037565249256372872386346669889034791093835901084078975163704361709232550156676,244597423595539820685468820750049220998,3723869935610413561348873787784,1287202962679106736687261877917840783126101621098420617,24014927634359181999515119844039051,674797538627363848839781039040595308135081261299474593501525646358391623543365282295131941582014612207860548198570383,25962752021862366931282223063636370,212690516020836410021160769758677703059,3723878398533908730527935535509,24014917718748576448615305640974742,29858083936209869507277086659189144,244597423605431251003613893911219837337,196739779833647096794409754901029820827,24015571421209230582608956893567389,353584951580955029456525739244800514463,24014927625896258540359344638302625,244597423605445758851427173776336656802,34888101768912445249923405085907363,353584951561122601090581810463697344933,186104252313394660267135303733100157351,244597423605448176703030380850574793128,25963197680277837977869680838187434,22717804197571231167230731606038956,4660951429247110539044449770803257143378862635461684581978469946250740781187083621567993113381593278190819758,350936555684355638941192705867319155120,40891873368057206742228926537701809,244597423605448176703030380844132342194,36348613611995264102518327780743603,24015403004542750683297541253536181,24014927634359919941346655232825783,354245183993957794326849152608494524857,180789044280397931634582743388680100283,24502874167286566609022247913331133,40891804034951787901624815785351614,289791906767859638938543304787067804096,24014897915335315691232747059419586,24014917721167018437698118224189891,212690516010915964745421141548668557765,1611636444846032052761212015524481206032839,36997412994933269685059215350307272,2341309521597240974910751986740209737210314,212690516010925636152086164764332399051,40891873368057206742191543141800397,351586159847331051444157930458828609998,353583896776796470836774495817057769936,32360009696984051234906279172535451403477441650796014766847060884399286815635510761943,212690515951494842859830994535776786904,289791500574969112473224703885473126874,312791456391268757415960367100206091415883345322733568595609135742345486420879923517898192413431178699206741574392283,212686864563100137711684613937781184988,186104252075673897719044521743305939421,346274602856122751956330644648507906526,359053624936848659371366881,41468604950067456088550,233962301564917944991317048532981881320,455767690506018993347860971,2703702151933648721566110947820,220660610242190476886619678899851106797,24015403004542750683273349849848302,26611551472500956462171267321207279,214361736687251340907228700698659330742916966080383653837886075742113916832887216871152115,1756051346941962984712017516123419447108386285511402871106507464017400295668619640067848247800,162184233775764140360870569237741705722,25962752021862366931282220647487996,244597423595527730689204753122289228286,233962301555033768375591571344690518527]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 3395698286277488774917379738772750253462187232092987064750245941732681316991986666026165443822281932704343541941309033502775037573118601834679477366081942597873628582207203302703993412920330857306245882029143339559417412710700103554643982612754009485422873240479959791443279554525388926357624559750576946400785065642603516440568107645497874997862788181397002392527207602061138599512493371048244236933996034865931872055961211441836122734229670378758262901430884247409864859338640970125128539369334430656471618788127578802811327893088113804144818078183675562590295154309621392783796333934823588376809440888279427178514860498575807785635068598743259734903966542728652478758949981190938152029829559757122702476680484708115221866750478355631397857267270196091670915208975019384472239477882087165380695050197186645094023704840297116105138381375206004888549357409903126194510589033990678838414608120448425280621240409462712031297638085825476815542694571002027769533456681799406439924975535561510593418792492162579152255226411981724458993459554061134658614125384295025484493993591420320514272989118307220611580045309894520980135258373431962092614751391507806882913746032525432161501042316934927287250951436292129737013175220399141434389799219278471674836790210787136783931330622080126675349640944185936470695102690989362421744848932331036366517253203714691143091765417189345890829640774741407303985780989917817337829202968618813558474600421339107096094675780548035084440806903913541479908383153907405823857674493294009458331445990277224042414960546391208695732477971494071891571579121800852846159709668044227392485154229848096794162677267397243960997530404344805959296475066062639573740608860844388208400535877694284295015695746365544947127152689313540488355770431337297393205699334592556008674101012947901738529311578673157706833951054986902087473813822342645621381528125457202611882260405472210089376070811395755745347442705142325906551086323325973524033766091693457478503492619108840562764285549359818182109263527950809420026641937092041938987533891911647342684552238842303577941086241946109622655160877750992864668184167265195741106884487487986030232946894223661020733417178247405397433377121639751978425428322459122309150795023181225395097365274856105039541891179523028761124824186301851295400987381110586281432018636543116255163705595647895343118186489641987999967579984336747380562350551171941849234255677954536184823534045137230861744381737573362646960722539437854153010806892188032117189365219676420017361438370844032352676401302665400251897770096155487620644354464957292242075493750379795708138842914008811302223136583436495258023606686784711295492315799477266194620128293113121384148927364989259365261551781897459090337688632358112665366406660737501856841133793548211147133758091255444333585684580864025671900247461255095349184861503904587525905608807471022916096716088572271411312937598799674211830163933448116238531069081345397625981487404403108824118014098514956405106646665899893249348395843628646157514209929540925313197821073174087438983087147978886105176130730765055460250480164103402429530672343612022820971689263846642817726981996034959439944067566075859551322746385310241911917832075735859875051959117091420269887764905357902283828830111861004784569388465908641271132466780472540273165978238384733524530696364068627512267488561538057876647507556187410796309964948733761073478029021914375970778283389207774711012051388157550150174472263722949135377033154892294626654980566727273851834360692325595178175979220048881415944661593112611208675912869720343293658276093831680790299643663321527906410924352994478721691913551903603124407195378156950569394745922768540227786606540561986167976454559170655549539541554974073815834090988830047452354884206206953116376228120716442794667876493646385781923926444455513644907778355869199352267941724463510384545796738748077542282008343143739024713092634547957623418947456622668039631300701413323569225709988846388134127086884585443406199039845605043818024943727089372475193587118701568339294955121250786273645651160294878169053359190275573188511947118491587975739085077473613261046728217210883362690800059274453460799728628502118114446068355748719583108724753780710146)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [244597423595527730098908942763315075585,196739779833645886687998519554443844100,186104251986539796891247931305524664837,337644682622688420911333418336500750854,2931567749135250637747737106951,4991680133381361948492717267466,186104252075671479424431233136794540555,186104252075673897571218367574496778764,253903155390880393044860584262595713551,206045106109574001498440136028421134864,233962301564917944548451073376585030161,233962301564954213651421278132237015571,244597424051107799771622916636940868116,233962301564954213651421278145392122390,22068687851210498055109441380162072,206045106109543777467506034965490145817,40891804034951787901631408023181850,30506001937269170889537466087021083,40891873363218994166102640828258844,7258737028256486555223204376569227172493001124298788968990,40891873363218994166107038874835487,40891873363218994166107041290754592,285803330275256584802972368088396667425,30506011848043777960050183677712930,37484250250168539914656309943147044,886076297394590633977636705971720177801356552846809639,233962301564954213651331188547771996712,30994037522091017587401644041542186,34888101768912445249659520416193067,233962301555033768375663628940072196652,196739780002075849433127916062397176366,1774980624520086048980707485690487367637552,4991683760158820860555331115570,28559851264043978941089957041674803,24014927624687332720740317417151029,24015571418791378817263514471897654,110356576607101798486824804139141376371162039458361,904041075565377933208449875214025093337189220350171707,30506011840789780482614431218178621,73926997299144468403971718804496238191850376293399834875927105,116933333969600480352173641170382078465030152788546,212690516020814649356425727430185982531,27748455833809861944499745350949445,25962603507745050016945417319389766,3169243775968373949579543353930,5387822154583283352093532559947,265862394982954168886372903193915431500,34888101777375073651259213396515405,2341300877396022094652780702639967132097102,265862475835275876673440246468148992592,244597423536106608803632598522237819473,24015403025097441221909818387503699,212690516010915964745421159140854602324,354244615838900884223001227105633671765,5659251085161358565933149212905446756682376511879050952517104127901830866716097562033575730868878188390787663738406279770,40891804032532165068693313815288411,25962762000337853134059480454011484,351586728002387962581041538487933835870,373681720600139338772849042055808286208764482041591092952947756844243604768874859043168860235637442355191741743902917933249174118,42269383506330724808859309045881462,2941499083746621057438617541243,244597423595527730098908936165708307069,1236408551270711830040907566586538201123949072857484279653962536046406242919578442217219656025861896903295,30506001937267399876005604162312832,180786691055414826935007816193742740107,679723090070436844640151397572132348106584125849818403378340481064069166913114111619872949427690871267431210983463568,24097879607562540923470364672301717,42269383506330724898931301593291414,2814873565942712498890772699196012143680151,36348613616830967290882857672153767,36673023200336669877675822262917800,3049095516132774056459739129932759820212905,200727545178482882498184913062997465773,36997581374121425610610668426500862,26936109651121710621469832621759367,3049098175319061122623029178705868187835272,36997581370494795833821169830861706,227315350992784550201840776025352215439,186104251986504738041974677508349729680,665273642082166178447184412433996015742532738362899130423370712743342571091123509039279848078476050537463,233962301564954213651421278147269630968,24097879607561507545505470654749690,197409830705926791998260883558261758975]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 255963634673897093541106283191157465282664607726545200865723363736065025469673126195901403224850189302849294874008346572698010771147089813641974901832969130531256843277416908991390531209705169794401231730094428821738806944184742401664831594002149027489606783285908275583461044796814991905264331236309731368335550516406503252624092824359849357434742315591470270946274898840471324913683974317975917989851676334779730681356410078344411184026258544873968220664755711747259296147621321508389446772339642502041507475698936015475171648068815799321019279553352603037277113350410833578763128241022538271132508617567295384294236032225556654925165999428454221132352040437272647510702366019725766442142223898920526529608492762410858966360547179347160402757801423028483739865223629004772952464213036816244920196144430123118380871721934337610924689079989503695961323178321071838533558663305555050284010842107313612030459138381868725091318647667124530574200577668683478724709130757388062049556988993992004486613615573666622743976341495377983936464562297961215372482766962074115528994053862140374038567329415971798980098167910043765323130859743191463256501134926722510772597375222524788013932199195755995641220583520970831841505276684389034605840285791172673517279702281056673180984840062116412568311863482606176058005749070977947156338572450676916366387987281805384180852036575448700140952927051223707308598970153775398024600937441619486372195277527819302660778264090614892569703619592101267778145234242042600223108125075179983792877428271848995821220878960759847595125219464175498494037009613533700526806369889078646172144324470547562094253328386808710731609919512593052980307572580221579758356476076147159632203593798929815002284935946969980458199299438110331230998544863732657583050539843820633915839124154622092497484893737009350816193487108754864003014632448592814691801607384949478234935712265957977957087410470922033778141474454743961995803987276038278913318640388598157454982034192904618223149811139563330975436292881389296799701365598669155838126059090568902607036693682639690079171892158559903596144935334763107294566283142952687720083460026284436130294892297403370121701109095931958826617253294721901623152788536781066825590228949702581201052822479700802333295576140222531001468945216908053745013537562943081585960310315385091733101967247739232890253222762986828695471245582536983311754789268806778928361090374904677623969210070735476984618462853200496575317302532875160786205212214330863890860983080911694161365424822279131697090091556751685039804527224826822311496533257768517265707485111720859610641843132441518791885633424273712494224139088992755275319370760619564636971744828973835195215681859931875195906731707566764361718465433008285021875594652521723572943353684181252475063846072321705347969258475107604088327490015913766361814375263234675633545815329722072814177176890699710693407453146013529083137129594386492986382355815290918069577059676339322170050765244921578059749398723785209480030241100751499426634187843126881571873822421933235237554994900505025394353674278937651061319569362314242942544915458327077783199713867273261048754)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [265859879686846611030567468710196943880,37971087498152025915734948577942537,22068687892318255800852101250423818,265862476172035466043487901105787509788,54455112777958980426788,27422946905149826026989546490666021,21905774902142890622410794853309480,21905774882800077508576728058010665,23853123972658047252902510973787178,21905457970150020451226353882209323,26936753379942138965160792841165869,2931588309728765365812755438638,3288105366537777359709937376303,29858083927747388571756916077009968,26936753379942138965160789619940401,29858083935000943615545480690834482,4437086614293694133112160033844,24016086405474351366305971874012213,3169281252668745956693143198774,2931508511770089520916028693559,5268813058533514346204580944953,5239044458524485725745940962362,5110298694438806177156432043067,5476886125610784634690838174780,5437327665273008792122359422013,5229169955971864506967905410110,5110327712200468000577589484607,5556140887739887628072771787840,5556111869978225804651614346305,5516497788721093635854842371138,5149944211604387308210647145539,5159816296010221388152397012037,5318272621038750063339484912710,5278658539781617894542712937543,28559851265248772473837299709254729,22068687852418981315028874801880138,4991680133381109777699910097995,1666138785144305195157209197622216601214028,2931588308253061875310080957517,244597423605448176703012307063404928078,2931508511032147689380639906895,3723877189607836898917606005840,24015403025097441167866622859058258,244597423595527730689204753122020727891,19472222495993072064118043697126485,19798008903380192975681924988673110,19473074317231656356605387662171223,312791155612681780884099645139465949636319107423327637295218392956064031064622423608313817116254317621483083508325466,38182514108392329435682916469237160735389214043312232932150041547459048210940943574839471035763642366435877035099,82974010018363872636737231148941937024729507550031596881376184647949621681566548335924209240329711321311170632797,993848156205877428237179536917616913653569662451260510,163707363317855402327695093332853109212567240612959,110356576607101798487359603907814437536325272083552,48552154674371923909732,55635704398676391730277,27422946905149825990960749471702119,26773830569670458164952863059582057,42918628614172464879400884390435946,29858083935000943129147924842585196,233962301257901561250759077438902246518,25962752096817538832985289760185468,3169280043742926342063968492685,24989711405600417246976269611572368,233962301564937288689856594746522213523,28559851264042208053654481267596441,26611551472500956498200064340237466,30506011840789337598651277476895900,2901971893439123215611988925883110001843360,15700944276849499767464787981228489605051358371,43242770778445114142980012639427748,23773421985572761190621173329161529265876049069,43567457716127399983701145887612083,212690516020814649356227553649929002166,212690516020814654078954333288272796855,37159692092101738279995128829877433,4714346501600092891179362196666,36672854840489556052283616873847995,26936753379942138965162995085647036,37159692092102476149758077211942077,568963797515516423223199434896222277195674454172988664405322581903833960669252443134996791796892440829118,36673023200336669751432079271697599,337644682622688423272246417401647570112,233962301564937288689946673336139390149,180786691213895330036846605238414875847,1481004571746467187767210688394810408148168,4437010450491282843585693621449,4516285765540217175348414258380,2814859607020515796908202152946818590285005,24015403004543193477223899436588239,343610791872621557239770770623390915792,22392938997731771167368489814072529,186104252313359593744683089804950412498,116933333969616434252208668891460359412122296523987,2341268975356205881830385299460412090522836,343610791872621556206735088097146543318,4516285765835365080527230213336,233962301564954213651421284744609406169,244597423536106608803506484533162974428,2836646320513669412425570823782266377968861,21905774902142890748511584419683550,40891873363218994112033057020746985,204715715834702798374653448307358866669,40891873363220765539926882532465906,233962301555014423791446169010584722676,234619045958205058831635007349709675765,43243523518530599723453031593024758,1921986594551649649267268345641602916654329,1524566032273446814043693823226691079904506,2814904139241617774875387894919342241979643,4991683760158784831759117425917,116933333969617100732574493059120497116948065426686,1529966020113867289562653694375424157654272,1922051727291380289608230757603231918038289,26611551472500808888218682208197907,186104251986525289929022537142123076884,38182550829011752342815655742502660991173958345350437408891938382769253097861768994214069646782172702581394087189,446097317110909466358947102,690804904313168309420983189815539657913342350277670938105759940751684910000837468980069373970761943682945959873060128,40891873368057206688117553503116579,186104251976601217432669841914486496549,40288013329350044785958,1210125705284320713594282873105137004309950828990287935200906799456097463736082829068082453799,2297891170954439507351533886764,30506011848043777617684252483951917,4660953672000156910771558216264898379090710561517411524892696949292285306291105257192143448467608710003399987,25151990502771689855203334876339508,304684726525559599541820725,40891873363218994148061854039776568,225985959905795665316196373801070107961,22717804193944601282339434295205179,6866406190596648281700503618008618622245461514903246478655,186104251976621769466913340774120955200,42269215117471162128203851665415489,241810843826534379999763778,27098557114181036642074975015214403,4991680133381109779898933353796,18290423935186788899007759704704280736744928418775800806523082143687176369071832879845714595781957,289791500822561956476607513468725763398,227315350279727460353154930843316854087,47371563053654512606536,13732465152881297704364014811889153839608921599601142275401,26449272401930183902095367632690506,348932653486757012514218377358037032268,186104251986539797038605711113086737750,112496207391879945482244676823769701351642450470757402611752313,330042799611146500409761146,45191338096822082279769726995635579,351600277266116979067518307025558216060,233962301564946960096539601562290134397,186104251986539796595883853344057892222,426754503997075399563648383,2901987845311006421903693513874058344996231,253903155390880393044806541060623801737,186104251986539797038443574929431731595,102681195077173927384629112359878817753927272275345,3746884566095299774233286214715405658256154011,3268295909090913988742438034844,35421351767334236495261,2416733410593332912086616513951,2248356640289046589891889733024,552514816676287322310942113,446099678294150901181554082,25963197755236404044468907309571491,3169277632975053034082530237860,186768216868048416360783676347496111525,2009142084206316353665429595411869469875622,11195665625187754118371030811754408379378933160,3248457433439234608620227501481,4516306319640423952865722375594,3248491284247627533779473309099,3288099322646693184499247095213,10705577382286269970087613675701456843385609646,244597423605431251003487779927513931183,718439136589249073916065309387883592730574894490262960,25962752089563983933305315077922225,84326733843340955324629980923506348755063995372301407664762616179775142528309971549483478415191130820982801014194,75909593929379635107360213579136759485177640996399068172149689013920040467899973796951002178362378933709687594419,92085308451540149274065780860770653328317524778420,4549891071638355204385110300131858758770990517,12848960464113831284714535611809212740503681601742701698486,45615444409196696627545049079078159936598552649853006188530783012989155861740549419259704878113662084306936143872152974761399,22829086886738163274743919873221460387786751088022881072784573970554708805011179150776,2060145019929749903983484870073,234620424716309014562779574406723247547,14604483842678171126063670352780734,102317425452138002376975518778592140233540389445055,204715715834671364975213941032007900608,26694028038038880557350242817056195,220665883638975654828929671084488695236,539746387153924150805006531880291308184850249113023757987965148615,12533438077971378964404104006638171305441074633,37971087502988172222296006550789578,980554908393378670689491459533,3258340395667877285907342204368,194748884720298308927348689736665649560902680288721,341258444614200913996833975057638725687079334980984274,4549891074962398828745003356770494242674023891,26773830569671196034715811441647060,3288214185357366171002347068886,8141604095638547892118309990171948469500227379693858659799,4179560028158991884237173530072,8032388858218151860399957738626522,36541956938209240966662420811063165305217582472667,36541956938209240966662420811506031286971317460444,1069699889406013868998261841375,107065974425479329696018486509804909754617638751602254421269985,22068044119972070678404813124017635,5278706905079624831594767195620,128626952999588363535025632936630347485101756390886,7185405071093244253735507937963105002767228289870637864653794576768487,1125562338185324875795901649666545305303308992134127080,26936278010966315509361283783073257,27098339224645602340967028900699627,1644360053834075383029894745736218262576621,579284300198148244279009890291325492694439033891186931847733026287,233962301564917945434092967102612151792,233962301564954213651403263746882575857,5308116408388396391197324721401903049974324722,1028112290248176038459065434493672883258636041614661872908263549656773598899823474296798049151602435137011,28641258337634232403112113136508405,66263839466624786079222,3836114778784994564571212357823830638083546615,189999762744103641826122243552342881194195961355769,27098557114181479363932744042618363,16988806834177169933679780969513236029660658818645571431553481483084675427345494491238073454665213,50420795537760240583933042384109827473622100230594404563623422,186104251986525289929022521747618110975]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1033509637109306753027654140039191929976083344640665952155678018862760357524860471027226095778527106737069219649717930986935910319254798145913516227910091371185107586938895292106633871387850633774499937724160895930563500330492883153160926491276239386021316480369407215704665568351557753530449372168423061379661190457705178537133152555667030742064118942104002847290040168869935957579146655344291223811179332170339777863821077530098895964130390700548774553535007232550617270095917056848738928092476878627609370498835209865018783226656890813757627994544234499904331679781928765762049817744449750571790294060345679320489721189689698296539411200415621098465772495231345970952442912473415279416735599284028678504218245878525351248730403596569270966445842491715275426496609399432848416441378052754670850457520399481241248394771068547000464783110477250461034685252424742299177089944992924533426926022483632806565534870537389802273167863846476829860334652706927538989908507188872892957334228629003407585443744497974820973518709116348933406017606303284882981022985217213077181502835778644814029332826328113032106856061766493499326568507798569099039605210120290079490044220321524907700835573762487649508743330308187861757681539168373412402236366566862953508110773780387522682420581143876071170126521288817282936861690903841200053120966280912410927644205258196543609396591507897830529134992444826685382339049647130532350688747058762700657748585323703605716291509747456889623432895281676006925604229705920909811767770274878702787399911927582168277194608147297095663345763172951143354063274932744125177987088878481644769207920462374952855845571908069939880166837426679005009976557725864817375835319900886213250290682360390524938555624596896547374164992565476854576443553338604951468345164448439817983757351327196543773815694356406173917958759166757260544885972662873338383162629753750625287811133925363909727457029155766339209054810013089807094519423342844262745746604999178359736601103248386979991801607803971640737988971748047040623896384078330886196098803894763397624847247216005478659828759390509752143066015776535657552631733685969653827015352911624673356043829844262388840626766005782739694355813036058573925369869797311770669818644560597989615772753984667289106623241025825939244518405640306879709946250782719303740820848990149239813635503919468979435393230132445369990756156058370274435100871330421608211123323322145911590032521392555989313127307241087120941066398016753837735216452779884401148069955295375013072664393521802514075379723937999143910614234141258494811428844137682667399287252703508298068834013178049309569350121737976900617218322087861249362156106800101297310910700540101971826390647198939245382630245876824561011631165889474541734915831202640301774971426239181187816283285324028846438054966831406911237092504646401513764072232515450463339430826374455737506208776727288765398030408594905716587288590111440442642387978437877172229267595716011751848384914428399690261698254823991486550942052920773035323877679569475438370884574679005638966867173287040788092106490998354071050609332332259647496386029763078288372653673841711742200266963673274104580902063770518057550801422741961635342672170806566280602817531621451870014648999615286854786490512363295702256811638770474636872173827357440991255642519870627201727943255926954123728290943278636022814829398525964225299182277360312230364929780582278075716179209500296382418987726375299202556901441438541073310115264262709086000418961207068255900291869906369670747362589333410691445306435427337888264578039493030419244591639319691538779222501039044429833644408301384891301883971675954014104921921841472228270205157491276352133781403190589368842066659395274641860781511783999756631569699580093612628818747897687589933801958157189294905701651390366486652586165684458353136139058611382141253703521023525671082974809194656388796732922080902513316666157647981401351556488343068889131514854434472030928860158740793876)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [372204042496676520563914927684375879168,24015393153007870083274670648598018,30921872737681517312216408271469517117265674722441001374629289798364405253,40891873363220765035519320851717638,22068687872975442687037827812204041,28559851265248772635991076624145931,20203657043462478056943389569621517,353595012795028115630153512276848647695,460771810030783783324746473419504445033087859854243624913146584596,2193818652813007674980536757313333561052799980456984600639957927703496029072629273,43162116570670403235581058788662812,233962301495612646489965377941788433949,22717804196364962093129069918723614,233962301555014424824607952337401552439,233962301564954213651331181950702231113,134471353982399876187390820819227768379922891710124,1034939118681956910092332131672477899536136536309532466472296797908962272007882146441949454051,35339273541604490807566324430217932508003237424806448085807211201796611816,546329209269126762632302446688593689638892361587204096438724304620,5538208122126034725793027968371536091801332834658714878846887748828891467023938880693850975387742341713665652659367026418,27748455833808976500777612638625524,3169243775968500065764688535286,27098339224645602340964829340573434,204715715527662235232439632857025093371,28559851264043978941089957041184510,41216391921714895130745019278204671,233962301564954213651403263748224851712,2341268976410901087159471533793017685516034,312388539069637331913352153700063977220,1306812573839656387894855193821739746107145,2232717765404232728898833847657717964790028659344032285253721624804571663868744367882817871628,278644593320595867425281739901218278747926050733860478624069801983688388484878,1851276983629536490166779724021772994617103,19472222506878865271443247440502550,27423036036831769076487460338376472,356243407552692432836389369606797598490,25513157709174282682218376104739414928141933905928956340707102,196739780002063761798353350045605306144,24015571418791378817272311907098401,36348613544294680118145767288315682,3763492480381030438511077400357,25962742157029449979536206826610471,312791155575949962736680546751273208931536919299907902627229007058648051695139935697111252552119821255177731756367656,25962752060549764190503218990456619,290370052970161854091564477485846026588871671232438061,30506001937267399875972618813480750,7405826668990339655455143555888901741899178205972399234864,28502225811452361162832354720013255841776448675634,233962301555014424086594065402703126324,25962742157029449853411226125377333,1017796326450663813898155357799849828476367701811502904,26936753373896624423361110571654970,27586176753566502289896292148354877,26936753373896624423361109497651007,26936753373896624423361113792880449,44945903644966468406768773568964820125790593195842,24015571433296865213048790492389187,180786691213895330037134853208094940996,22717804208456286324611615256256329,40891804034950016707948960175267661,196734181541973276900448600354816368464,28559851264042208053669874430386003,4536115777825301100790985170773,50624433847565133432493304160874854285146205434133449334169527,921570136329438242433468261916099306944085352131808833627187748794,44461359549416339632616139292843963,14274088619337862504664399796668290998189957054,200727544703059504717698561060331888575,5797046794722860041518270341950853591735453546068115804003804304121793,169708030595536145949921919209617851353632815203700506092203973236695057133363109722470685887479362596279372712174831034267120380153685974980,168818248102473925805772363057609195775368490295238,112543654968936352920353586962009383450412436824008,1372178021089410326387652023653578288144330,13070103765463135331502226614322835946057890073998031691725,289791501060241607873256039778228805583,28559851227771629343926026264125394,233962301564954213651403263746077138899,24015403000916268444427422236155860,20447045875280971545509996415721429,4152318912337411259460969947567648728410972470607903557992263996153819,220665883688493256400344882080453664732,2003742097826675112654539129589789535674334,167502200889792690697444256385879810017,167502199840015907654503887590370090979,94525497964391564708066595493815424903618192953166450459931731533604629966511875860313757518127744901771226136763365779695242126340461689149109120901119]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 248154071294742981761939080519020059865497662196397731086207999862197211482372688325115172938669210678035165530839461697164348984424447890012725600525437765947346010801711027082329141909867824285645392162004600433931680799814705596685674129809529132265976165416109853256710868051891747003159689196039244878756090305081560440945071096582345348063015689376873726538840382154706701452919596938720215501557278523321538321290711650309701686000487807487468824795502983694194097308851426088731736364853210871906818265256456690064628929375743442956330743405468113352327457701926645317274249823133008791825373494691425732429289712624032246242591265552366868134395725678087074589428047733319671214042772510445874089172600146190743755027100124724691925307904539519636741035902382373248863557091280363054547414552100173718621324759807031753511841569374441601850554813476932193882273535580205489200043705903352954448470592118252574609615128685768174340760984623309375061086700982645705396732963465628794892454712176946203458874734896697780875259609690575900067492060174406645444841633157178489042549533191308367897914780770830117173767817657179702281160945044891564712411398144990231537413070785092928768709439225177980642549110005882434175232780142837064279397015978219783510903672850353770863386157015596931110045030387354936670016478212942624277788639378678881461454440985517776412287192988307344992916739378429735856411969564945639353773187502536320699462496672625734710455134353328128333998788174347908164687591556252917381244217869936284169771683386085438573197506066675763177152207575881848922262592753790169632601605700852733250384796972068622368746842565515997379922975469656246295096219466400916621232309572887020433368878161029950213565770322094394912819230233515970109667707818111796168811328212525449774013911599990758056653990707000260904507310521583266857606480071778745609476986200197674240211571667097985109346153521103456041279723325810431875518557704302573999227401787228675104372903922260399407929574072573967591687435883154801728392142443456320464653134851587744334462511252404394808615694967574366803331025073906201740613406594220546116003203690606050113093129764864294582242747644672058803980055478310372832534164355717454437900540988427506679802677520885948598352250284208560751194291533926683370473547720088646446965792707807785872043631365107385330134708954503412412901921716789880849910625929375457396282241888536773791636593828874362606921064762494369666277932560748245123502587737719803376222685664673255115031697753710172515174481650746891121962456711326038464498746506558791361591500911767936383495234355263024204487239618458979842398307032229202886396908571339722185595908208472878345021022085169214424413942007383483417183444046666830243832832300941601746684807924040061396041126775648824366195290972848921563666673308618297422072682393425204690260615529184059519463107399814614173439966281279971665417412099073078814506648516867494734399171499694937450827011049046474456500494473175666426050855863041387760954122086089187731336352822438401602665581557597131762572757073182416469851514806995043405896551602465892078110388377105312934566)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [244597424704740140514069455220837359635,30921872737681517483879854822070529824324481022484722605762145268655038568,233962301564954213651349196348943278271,3307929335227231365466130161860,265862394982954168886102676221156925773,233962301564954213651421275933482197367,200727545634010967032489831789606674821,26611521761939866039092088924283271,244597423595527729065458856503048184220,244597423595527729065585023263849226653,126335402425913341469630443215947343590863885042911127142332607323488732607028390529180066,180786691055414826935007816193742938532,5486522377953713192277177360387315661870834085,22068687892321207279888501615796647,579284300198148260720368032480215871863141414602268146634802176427,27748455844689161159221699807060399,1633829188361893819535910774818855351300952663930426359301734973849440670865391049421470409137,200727544703063131495139386151300014515,941986671073048572063879070445656477573559,36348613544294680118145767019422136,265861258920425936322660413900134556089,26611640623527778715005860907852218,2814902813746090523622507485805807757533630,26611551472499923282298785941791171,18032278199260245466114194268430818431970358876559962828779109590239706960216518140384,40891873368057206435948964282638818,128626952999588363940782770988299100594499393823203,2967429077461865220762482914508515754779109,180786690887019920381739585985157636582,233962301564954213651421278145123623399,3268310416200443119517873316329,206045106109543777467506041562559914474,26611551483380846044780974320132588,252563623901301425182015849711947096557,4575714141275981034693186757103,26936278010965872715445920715907568,28559851227770596326262297649488370,5516518345920857878089835913718,225985960717919391264304185298844951031,43242859934308968200162970861478393,10348721929557946407712505632402277769360351742,25962682735907564281258820534018559]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 15355820480033039498868143972173833644113905810584344064063923734392730567630303360288131513231933442684510278642066606207205874581078836345220860504217279374560165775304360258346526439599339142818252794153817371202284850319219369682423160866259399093245884745218188370369795598514224339652572751553463804193134433722594371466358925742838055622945154141147667471606814007273677014711669091488720309577011869861704267084065220223186512177235399313979879592386438296342875754526585660858755276803794900087066208046758603271689602745881140777557757819920072529110803926230084856855878638491394793958282083615220768298487365754036717284067011280944750738052546130260547869873762451240961231746526120146457968429965678767730547783928083926610647458717494416164463927671552844453253327706193730348665838106786733731392643219170514747863190090928488621041997188612921071207993093385888833244446910902241880194826671402071901645411031815442559931275486725584835868886888904574803953466992822774812524139903220016397109263756523859527429062118744132596334238275066589532488839158798813623250633698912221014330714043716688622855161202967350937647646174593405535180965635798661323201294943790521314868869287848709070426634633380846442894245712234001653878676236267849938705544469232052779089168560761893201880639378603659200079821683217713316807445415922911485130080395226912163350926607928466662356894259613659636927398403148764704533529084850579231688819672245006490620546975475090871186441379012732516818473225030728220931540510007077890782834636701574751141805969438118871656649986900259021311639488337258863309669818621889773930941940692950189044212625166766046794040175058160906153285991593344663555885066029997181463616537122356921638721392265754268545608012280552423522369689227290244749877970574486022561663410649208671205691615627023217308437758558429010966819756572952977625251287917770587511413167320870988645771641754389212453048289684113132309655750591519961127895557900360483082907716496437859105630220346626929913814879515854884065206375426283041976011825598828504120451093032726554452300270291242772569710960157122495870408619641705042414335719951406143040203083987927040313643155010847898459582881456562746229642251568524362775639354964450827982095742435208709525244596540311203050676610478799771598881917598359530363601286328471338887364167516345173940324307883492452291978230819530639663582705970094333279878348074155434273017307442402560266127282298905828218874253451180211774742816399427462213927833695573448685133674070475020297653542490956857587526835896955125883204919497686354383377270488261888243932082486152805883821138415742438324946861328816335196426184825075740398696299745343853547564828183476690083053223802440071593923826032168614630939152519541545650115723324510493325576462747574539372294664900364765523994947785379422343177038399727937907585668013420873866469651612313457731733109985226325532970587959506014789731468399088491158987495452561125843961122812)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [30506011840787566422932642013618689,2674044787859239593324167930370,1034939118681934631873189597451549861640953558568756064528242869054909586943823888316631196166,186104252075675110924526769274536337927,244597423595527729065567008865608180232,204715716399240931513455381263373738506,22717804208451710991607597218669068,8478221260242408504305169182323096466562495407332527255980195055130739132027674841002703207899662,233962301564954213651331188545892688399,8478221260242408504305169182323096466562274713008134158753331985871650830839041249675997779960336,8478221260242408504305169182323096466562152107371245736275773975137573297718216754334450130723345,1034939118681934631873189597451549861640902674927750751800943602503065048628568684997074067987,8478221260242408504305169182323096466562274713008134158709773848739228765922550368304387428819476,1034939118681934631873189597451549861640887708419341515100281676877752213132136841649103938069,1034939118681934631873189597451549861640953563684101107060213075932438905951671119481386672663,126335341635978348617332714532659895219840040689200443727396364729345518184193594012836376,8478221260242408504305169182323096466562691593700156269037267511880533205810526817061733037875737,1034939118681934631873189597451549861640929613325930035014831263251713730113160627021395632666,5541661620029528288451589558072908303179063120581646498956599274622586764639628648016109530569336397334946331,8478221260242408504305169182323096466562495404339371902726505879460928596478828624717927707419164,5541661620029528288451589558072908303179063120581646498956599274622586770621965984861963457960362106364731933,1034939118681934631873189597451549861640902674927750751800279637601709493978077283826691842590,8478221260242408504305169182323096466562691566761758089754064259098515373682489542111074875187743,8478221260242408504305169182323096466562274713008134158747887468000915815423627255957089488577056,1034939118681934631873189597451549861640902674927750751798950003937920628297198597137271726625,1034939118681934631873189597451549861640887708419341515094964278047451375171352070136143127074,1034939118681934631873189597451549861640887708419341515100281676877752213132136841651519857187,126335341635978348617332714532659895219836752310516449194369993714008702662698607224922660,8478221260242408504305169182323096466562691563768602736500375082698498474694148599551514032316965,69453588563905810467267945941590806254077150063621170609006034657254440751263995667883577940981686822,1034939118681934631873189597451549861640887708419341515096293830591500510413831786947607110183,1034939118681934631873189597451549861640887708419341504207922703119364555373935481919513928232,1034939118681934631873189597451549861640887708419341515100281514578844377404892668297664897577,1034939118681934631873189597451549861640887708419341520541476315324410801615916638643582771754,1034939118681934631873189597451549861640887708419341515096958444589392968350283690477478847019,1034939118681934631873189597451549861640902674927750751800279150804067127940071185729240277548,1034939118681934631873189597451549861640953563684101107060212426855713881063626540485049426477,126335341635978348617332714532659895219836752310516449194207734437179489299307031898989102,76562253588665659761541883118299070883827492355975443409551455290894097750381333638275767944991580719,1034939118681934631873189597451549861640902674927750751800943602503051750149278915907404538416,1034939118681934631873189597451549861640887708419341520540811701326515925827825505855630058033,676472365726260777398875678475696814352912978586357029716843040345784100865039523897431150244480556311090,82577193081818942553573691220177833783314572581375336294635569842986309606900096953362621170047885875,1034939118681934631873189597451549861640902674927750751800943845931598000483204785047580287540,2824648595313132219886593687842500722971847795747859948810693799730820401775918000051996529480397628960639205527875854902,8478221260242408504305169182323096466562250193079480304531598252319216425892103349850042842325559,8478221260242408504305169182323096466562691563768602736500375747231366728736150168141755213521464,8478221260242408504305169182323096466562691557782292029992997394350203292344861601326844522635833,1034939118681934631873189597451549861640953563684101107060212426855711463211987311226700014139,379286400184331598756739912441293452766010623623633136897304711778901882960674593359047518456027443724897722818470460,10680970118723232346606981720445212122875163514458191600487014964239582718819704468243803722064445,1034939118681934631873189597451549861640902674927750751798950003937920626673849074457965077054,100625282621472133052379068829796854850331073513031744199733283553621060525273136681258727663172952646,244597423595542238536909889421744448073,186104252075671479867153090905823683146,4991675297235325671585865572940,1034939118681956910094430478261221622820489531933689740717732339975665659354540942532420936271,40891873368057206183740785932608080,1034939118681934631873189597451549861640902674927750751812242689573677257148494589568407937617,1303829360195707073560422573296534682968159608698509716856325068876902186618015148454919119442,186104252313359591973633513748280123987,186104251956814728986173395150039130708,8478221260242408504305169182323096466562274724981487214730902277489018951955059324666833314882133,1193853401169333550037584003488922391045091128180517164736723144151457882035331682201943980284459192787561,9780047062379180441907888156581252227441386513826871601974639598820687538936091780796146821063409486681711220,233962301564951798161055375507745415798,149835152868896559410523878036097540776015926286109825791281526888874071197848050747085206115045188217,9780047062379180441907888156581252227441386522054796613523235997022585554443882606119584506157327342318494331,999812545012223927210835572253728060613262038123258494,233962301564954217783582022648610595455,194748527886597060954438363504550474099199276327553,8141586158628819130934744450660123121291832237798642000520,42837360299877385333459056964805257,1307705524235362103491457352333503247477071118604857828405319833854607,1193853401169333550037584003488922391045091131595603793781850144163604900926961802516480067951473232814741,28502225811452361162832354720013255848373518443158,8578357880239132978495277501475247122680839271230582822322392037167303541142675503741835065533079,16414655234823635191283593362581036003948405401,233962301555014424824607958922659930784,183036322817183414352966420913739960459037825283784399731945993493109260386418102919864996,29858084063149146692230194381988517,25962603507745050016921226989839014,38182514108392327933605159204893240201668856358693636605098811523967738473073810800295882466518323961946978755240,233962301555014424824553915727936791239,1595382863628683746732840535666752228087485845148377900,11330123517623202208156931598945993977303737133,289791906470760074139114065559625016113,244597423605448178474007875107308217139,28559851264039846654222670534550325,126335341635981068126491877572826842662249419178058215683546736125330076402577099578254136,1499384813923817737842193359383834986429100577778818280911926767119264543086849135942572286777,980516218044207988565208048442,36997412993724048609446432386327355,1034939118681934631873189597451549861640929613325930035014831263251713728784959009520636502875,6770976878200206630922071577782232754600082364249856139660907851911239139974687025313461743154705586458829690,2009122807885328968551752281799727373198204,20027555616769598372562069882227368344085373826,542829093806449887855223683,12316335193100179150718889246094900508251307408954483404060559274437388213703491937537650084389857,1829384642090004486537190720069194415148109820348080149904579564522381351320167544230256944103,2874765256281948949407918106289586020099048,9321347339181466577979137333637200934536311831807073578344375540999388407956588975738677840400912079030166505,67492380610018118747089655057717224504634326738842792147694499777514765755842446093164146843880582923325930578928,354257435183489100149089696519180559347,1034939118681934631873189597451549861640902674927750751800943602503051750149278907112116823029,8478221264719593005035391747718029802004972729102508035141925908595033568336129605991932553700342,1595389806252153703421801825166832420255186735115379703,12776226854801488610119259801968285851287942880127812215806,147921308492865039409089453935317662861537844849009826580202139158488783285745912470096486548272948223]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 3548968557016300622009108829054312851376507142249344169510646291562358389598597606100493605496015804507590167881243759523274778722545657178737810278379463026756472808866281176860068846461588950680221813211215928541049870602705564045248735924705992929070307917801736872933670183745646944417587653945004286591069906000892921195369312423406081284705658198046293933129697637136233674698592771542369710355525619507264465808263591618395104413660222491443683349157803987660443123335050096887622947383820300572870949935712410243791835616099932474932601613764849424299713377692645565008710396727247891787944275731246114645695862320483568301014868883774178826183427890958285310924561580671533539337533636686635319802210668424879895675979750040400163031258408029332321296558060995904455235073351473112993496471027851284749644248332709672907938276546745337893129583950928718704530906600763191815261101728442099749504164192194797696793337170015717406480902980151670980701511767734158745901375036702518001467750145314677741443103414997307502091550148277701667002416013042165476432138210818291511700513687633825722618974325699873782430373118851303546046703309222660315962579114451912257132592618109748038137662774034844955737963668138090643635646834666004884391198792931631138100664775425282025361164299342068660186131451522838543981060861876871713791318070817121244416000370279329678535166876568946090194880850783603000836201069135273379146222523861012830797294861373887533408508833485343327060442020624486997493232639789728604858034387708878605548845176339487353067396525611408160922570500591619966547043189685883702983305820132666634891469970370094561097149009549694064657015535387610736822923259808371335238093910689685507938215247566358769542551999290280760603534787973340967822387928587714661908317299464124244425867657372765606457229005908914945316421389318528950119004945860411027156097589762852110461352129599046480059947082728948683994438947965740582146018959225857010753453223409694277837022256139439216257728540382346206728534886225017892659465819956820758491296431790746812877560263837960996481489585581668805231490195129303067583981685648560118207526653705957552472722703229741012700539805656210474020611355087424917174885067858612587125140306448752136795686656679283540621962154903866266132445014932279370334468733548008775388397905539477757645933842175632991283089225050524479166612896831451172743090634998721683656219494392782084190666765435361081325913417624927852995555317272777149135112482015800679549587611606460253822042778913376736922840414755806298903090238523499260493090141232247790900725680384498134764665444099641585707073105530769598508836522107141634442557454656862886347724179911768725074602731551624367684398830873963818856354278068425436723255628611408363283346710276470213473916192576216368753322673957755058954645924185483353248366319657028170114718383560907466077081101178160196466660927849107267927185676029696305539816201105000698766880056446761196620225587991663538017563130109889601414265839824462349741053451208572222238412011914646933026790803092935459297898591052159740041639383353081787825682238776115420098308734522567950225380990973771032989625262313300751871487898393688346440857308985774133682806990566699267924511635571222638213340480672032243657970237767121684841144229682919206838422)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [670519418897289239574988980171868136772216545452598276,8478221260242408504305169182323096466562274713008134158753336638169636067163968762441086768620549,199442039594957741642567233254254705539903281556463222314672156435319131922511215605163023,1034939118681956910092221461076597495089147241907277334647504662238078395739400284003459245073,895967350459685591528510410735431019632660870394963735554456220709369475597942071923972488550456229995539,609280023460926652577157539432106114323968253497957762163151722723018878407864306807775566634892618998804,74375002863882648019672551200208265908687530944574922139056606777712265430647498389621040846569841685,74375002863882648019672551200208265908687530944574927254401632973470404131372617807595424530116486166,135287342098095265136494256148959295221516242135430588203337884666126557269001189606925335,29858083935000943489444691662251032,9078979841782549807088934472681673084556583367257681549609574337581836441817208603909096292328473,5159836853800137316764074812442,244597424051106590845695200223278048283,12316335193100179150718889246094900508251307408954483404060559274437388213704229843344790258820124,29858083935002714665163317998560285,4991221952191911137912074563027813288541947932655269987640538912546986988130022814251127345941248054766183454,7339764534965744365801557284766894754650565888842061251012218122673086729285429338828585390936996009362957343,7339764534965744365801557284766894754098385724723769848845685231618602338069825115510961999329473782557549600,7339764534965744365801557284766894754650565888842463083602997485658859154742724367099003693284745527322321953,7339764534965744365801555342075758687101686930814439689776945566038294101141683271283191146884793452780954658,9078979841782549807088934472681673084556583367257680925177806448350201084803946175068674394792995,7339764534965744365801557224243761026063263313290172955503716202181224525711682620730880493830069804641395748,7339764534965744365801557284996628070384358793760416846352524911956155880315401284728122757607250820761494565,7339764534965744365801557284996644353646961716182656764411602320018479211413115161193064540465681739815167014,3307929335227231365467203904551,7339764534965744365801557224243761026063195908484580999874222922765286485824435269017833241007453266316993576,28559851227771186676115851883586601,30994037522090575153813840025560106,3723877189607710745351482025003,4991221952191911137912074563027813288541947932655269987640538912546986988130022814251127345941248054497748012,7339764534965744365801556374140851523508780070698747100201927100224469192400460812027970321926256854887932973,36348613544294680100126970463429678,34888101789465955160890588653888559,74375002863882648019672551200208265908687530944574922139056590424884847286719971990534681750046614576,4991680133380803528527202460722,28559851261624356414445013590615091,84326733843340955424819565347220496645201770890830944347546025790880000191979639896576187331223871814343459972149,4460688102808745235149596245723932246663078966,3479275619725248328994404160306048305324991543,4460688102808745235149595802857950492928091192,38182514108392329435629949554598780387150502844227038894925397941416200138718491439014131460846071163768814019641,2967430407258006159068145383198879702983739,3479275611749555806009808925782865945187951676,41657524977319447509379147341180510025884494832702,5538208122126034725793848754789334051836155354622450883304306272478395817437402723368169114687769547602025706654703658047,1193853401169333550037584003488922391045091128180517164736723144162346917776801713032771967722275775554624,877085067204037062507775235080714422983138204694745652270370759746,2332246036804215900374415359562191453559487294068923375087175944217667,29858083932583091850206636682814535,253152949127214698995348516054111356270752545842576775798242265939780357599864820162733128,669741501215052879916647627000404743660617,4416015825037921780944661925077989312310649930,154207973622649109478481197839203607627,1193853401169333550037584003488922391045091127176131787350419739065776331382052027824397973882085711127628,539746387423667312336533672536162762918607707192265370283100185678,34014232583082358616608751840467900200392389016911309017167114818950374479,2727453750627985810532665564324557192013231296595373963520397295751165210670507088,1005714842826434670958601065410515245408673011395352854265493125602789773002042137534999097428484439516242,41216391921714895419078755432703059,8238815992433852410576707875050118587108006869583710941755688029576652439320901122888790881649331369811223680,20027463153023115217350916326247489691786323143,4991683760158784831758849025227,36429713539848189993225188093338830,36429673882246341224712476596774096,4991683760158766779976407327953,38182514108392327933605159204893240201668856318250423787526508333173732015834179967573667491566546153124604781782,1829384642090004486537190989698280771802986548712316228874929763406012136149604484555751925030,8238815992707625914687102798558592719367291524767120152810376476376484092573404450939309076075084933079606755,2911607141949179293932494905747298692206701660085490994166683302169117231612912257627975196076197864886957926563214670707198091437563,244597424645317809702551587395698468349,234615638037928365048125451579139663359]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 38122886976634649036714530922797201965939517349269287131054593264590275100063500581432258027901037184059237225923908024589166553712870386351931988480735310763338058246829805149374832937072680744703118652590194241748425720967125733297511505167496399837701256104248602332378281223105089724707397239558679877349364560141865718895683948929070265337080172342419623546425712919073163381883983177702392251589564447067307763838769784284695258139622399211380546699822451306553850537827272170471997669460693578051676470068378854507999696780974154507389434369919507074101730498804414538916328939660452003561426813202474950278584579330028790007859019078335469651687141552651011016810979911387827956799915761884577842763997398025808336833800431920333380923357579899167129139696896638227590810457799875570159532540173987993561266811270457247692026317738035215316474701232055819950205938038452178814954096514458537625922262963863808812103155311563784124743444879366818350934906488163264847058602782310746407950555684900859631862943516435975153203990618582861502551395362729546096550872212589565039257251015091470950668381980533064806604019375817442835277108493100008474465560182107071588928962538667264907639008917035825418517297281851254759529999657487052772561692003891948344728445142387003458955008210871376090024309522854616607396188495536926636128096113704386542329622389163829178291024888365530241752556438066586000813402248736162376275119852531560604517742307725008908325511196390713991833844140378474928411298283697795771327497099666665213449812691385736618060175276010962640384729656147904219808698257903859738859378369292341370657950305844051114370932623271348848524539123236781109934603606744193644715174663794334065497026795604442126073464051542013525607622917984510885091730522167118624062117072931683037142106312886204640862705730317015282439866200168955848787523683828812831297464894036831611410999558002932797810833782650126410785846054251260434576351969296858432213434220201435491502167386123771351525199691257284501086860902905578428805508620037755047686274298158096388784710717851500243575556040937249612562831724648696053281942437045083439326383051498463218931841418446357052950511613972159006607714881226005189112573562671697161223035361191701622667091486525768339657268903682443848841914375260775784009479903376883774809257747184358955828898551621917853118414151685431349884060301261285161017927027171918922200869604427967690119688452440434581775091428052239671005463794183640892951780538939256339432689101167023271730436960174772998098132608285598434066382502212485248491869081008157482059744414282285998774675222526062430673695405579134982821975687928496345539680450302543347553304317726739986190518826061311582294202022812124932836143193351168756681035382612017496778090526243402526333055727427691633184636297096441094322856431917910658367886840522171147748115487973057475567274288867640828823734706577131704311593771505081294736552097277961441387218479174199353050628497451931457719474650616586600704317265726011680030943082193298912485552938847071876979750093853016019260301302978067531479428724608759618)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [14986318988001316753712668587608316082610065807051295171375192509025445815985655323926421024384889,629437726140526890472174519957222112827063062973069607977251624631699651956500911487895088955465735972734,186104252075632792027027881556139222912,1916619174420104918232442966449664576759683,14986318988001316753712668587716185488963816845011657673896417413754590914423422127287155445311479,1698230207637645736399386365052785811821499986908943249490382272262651112703584054240423535995177897718082372823496175947306349464742273405265919]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 178573023944394033331160643801785948599020381636431802216079367850743338111971663303764246312210795428462529703500130792167907188229974535312996589477184794243572138669987408921285893857937169108223691326066828589922714970186291026774217069782911269822770130740420774464931392099844010462169790274126473532484374060191314187131865421854862290402099412842433430364540779444281379800512065928872063605729972869874876975184208826486063126790443379447645460971113284594104720888498980992755990170823725427461937328171842586741149161464617182746845285791512131370313484730656357022916271722313681741633712676154181113531051568173741128001212440162221631674586515167535714391759593357181321149331930182883438822358008607692166040462531389211166756160360162009225602324582787302210299954011150806908417543365478590818529457586624908013996471626248660624365837455989797237592573318907973713658372860611058342082129468701554412266720558475824364813428660152907760252792342525401026643599593569871895903728630966944813882875656383924033358108379444087055237729808203735951093330973754689528175916690826961763593745982501974245843768943147452801508358013764876008248202839513629659475304114382492354682134672608097419136910682481951988642842195903302636742951340865063306710811899668343215234481414290344663175490685857132973558882793053515672712967083838703197134971285501129018048555772960664952510658318901433591632608994096215133719852561240858810416327609651478491681527437501036122472018167934412534165467522316269204047339657703575915996010858704939862395133657592161133453401771698727557920613849368112554736811419356404761452795493430280975818951684033328307966998363879839482322482216892286477961525065667649584192334387612701732320714643046121878900376043019719880897587029745391089430761260697390061627683281491435699551644963243641262574358582137502669250429654473321907028743290894628425586281517246806889126744163582896601414780974846658518071352887280307228174203042026678594593404976454548810722767217531605881999948094688730879599500733069679708571865087504821286116147940504701132672227274579234630385878943534314709365587938879828234304855707003439328396633313495919018793539987264077430403900360153142699557399603497201102997858526586044902181461083358606914006652947975467920780474550227672785923491543931477428003876331600757011291583104622742460482656243776078462744381945403722511085641397161054464670560594978572999836195051275476097925557834468622879229401375595462527262741128432494085739641175410950739031792271820493292792203673475201477584306902896363351778575451225962638106073749463166110949212106641772445038160453808825226481627906039277202022585699831679226493419944215779902753820201481169)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [22717804208451268557986801947682880,9486479239532451288421703081982585099019426195213331618136228227156143067117018643431920869644629690795796588,8478221260242408504305169182323096466562274713008134158845894107397465236836523805325512283367535,21371818463357396012450744343435149243386933150416181640118522828452598734121383078276,8478221264719593005035391748149388948679382965817180276534239999373227879096778765689590317689221,27259955437332458593505482674676096665085998480723780840470381949730619856753847806425,9247955383469784289605601772041891385150690966377010996613199474019526807796578110744179434576943302995716570,37684225299269836510898393087850592481562805887051869740806645355357856330370120579362513896724550762888984368278536502487516,233962301564917944105729211209777719773,676472365726260777398875678475696814352912978586357029716843040345784100864930582755827249632657323174367,676472365726260777398875678475696814352912978586479647327084518806360908122170451861080622697068416313825,13384328711060634169674371175494691983671316119038919903541378921222758515211193613938542921230818,62275715339868768977339414839420044496422758440246152309877220,1034939118681934631873189597451549861640929615152896393552269660801848808759040282456754334181,36997412994932236667391087615388134,7339764534965744365801557224243761026063195908485585262592098830124835010931491192429568804179089647026153960,14318445150959878722273381726495422473007573495,23773422006842843012329847644470115439185373689,573444107586081785208238611188551104984749456552709235378976998362208308582211239453614227338703570840058,573444107586081785208238611188551104876904730759160390661323275350893713781758484457275171777660726651387,573444107586081785208238611186741411865168577565000901810465401559679635513512831788622252366614451300860,529502941446678410145816018242317611830569550912827679990757073073326236625092072230562323846786248663039124665641469,573444107652876201337630838227384431294819977657084478096165634129611423642167394961895358596932324927998,573444107652876201337630838227385093862469269551208071832728412724054858948628723319004654199257809660415]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 804819162205315059413682339030227925172443655533175404195374289333953644802466217666456632626715223990248132168040001323169079103994239439958486102454343374232058971065619008375823352985122404835937263450008141810375805003581616663440877772922345702643639930195106108481372416855404483490517955995163347549252914079300130289542672639883745462420473282696515206864038218511343931833311519219979310659338746381511481028940599043503412253149223096772665449950019489176363815079494504163499359143725894086592829371953406648249675748749840525007389446505185293113601073723460350937882205590059025403337814668377233193046595819891146276007904550309106551881647373358198177262300686126618415059203278495917855090262648398740591519338189384657905004086264669699983594257658995883636010537529216227093592578265529360788885860292894769147932149291713089993133867930952265964344754431849088062064964931886814026067591880156235442175363106313344748115984298285359802737600064209896831005573920301549987534524415677644447740058305908088775662185788217806346668266481295474284205753098670972783413056778597586492044305736924535172252703851226365286248918300661697622807735321236442373624194847257527020178492426558279584668882835353092235201042291622663010580659968771689704279959771581745245517134675867510173044710737919222160004261682539278329049332615669898034043758784486880902567157391854476573978853586543841386579489914649314112493244626773987934265499118351429299878817793917452787767495056350134808795238282599017586998396486660957017547895030985912557401336407693460480048285089764960096789720277995351030800114252957731856199771478464279329022919668560866780917735059820912639465574090313253828585717722949510886178322519070898733034709223647612926852176631804430367614428552207555100751066711896710178971928399649991352874382133358381016326206086927742238459709200527903825927873529035557985224582655629119236229837380753440996305179968492341307199434071420675612279026301100459592078321976680369551283164109062564741728074393680287102731827778607317934488651200651607474668184516727792192837129403897858012146216371464672678836093381166199696123239034975837920983248282713209834553467913954508709070862146822775616050935344908599861553416917823940692774811324945820380486478665944457947798577562921592085063951462296777557692735296860218874191496441880695396000800264566592179702764627575154094966722718712857231395011699024448233310619241429849167491743500135665232018788350267927684672644387178698156522151839452215385655540841301031621472697560053238528452685920403581031405193119781780422519854415285890794185590561146801795040449551527153185912914058433928496557344590982205224462377865702951500725177684041387023587794006169285597201594436491186585867846387993641619883695292143304945438929411842722118598682427818600533465720)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [573444107586081785208238611185836786168003690292811574696127182248758521108817497617929623571415978584577,573444107586118458321197060208194597950904503180424952801130676911196546488271042265384675900165502118402,568964344695422252023591629084279650975815188986838588948057534785164879155016484631187165775637902371331,573444107586118458321197060208195371040858450678985349108065312436669443125605125397881989843506258094596,573444107652876201337630838227384320866878429008063879140071837697204184424423840235710475996544744139269,69453588563907305533387356696216788526940153144058894273362973076802612211608799298232431431685089798,573444107586081785208238611186740417878868574699460992614834523315555267784610561030001504003196966775303,186104251956814728986173456724032465418,1747857074091782070587946346376044207188491,186104251986525289781196382973313919531,1017796326451197381301947653644053796473048024431569471,397742645635668722782939843,9247955383469784289605601772041890480524993799844234249964879093645246704124822910427272876314568241174391666,10981343295649610349222002888540415741360455493847396435916831328793911052978040344081855674428309,43567457716127400073773138435025817,568964344695422252023591629084280313503003168316581188914153818494953879155901717550408425738525168741317,10981343295649610349222002888540405867730338118607808547495753343548128072921040756086183494265851,3258548343454024223879561784318,23728684428092896170858748277006720628650224639]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 79811868577595114557884063178701158535818398867079757657161961189431052102613568726987313974938370452293438199555370367434775221434416823011273528525462147126305813737561361770777803452368689179183001248904827687647186122997381393796700109615672348617184561130912328907987635190979674229863687180837400263901038069300118415506293471962046586708457994156848885685184105904353885127154184915871432508731087864486700640679278678993011370111157715268066550107701545345324948611958533926366916417948500339300386999975882376052643723100795667618189415862398470275465999205910524118790881863652203491790820530011743497547545580934478270171977052733551968060560943525498362277815519799837117790824908301424805589846258783557597742986542125309191042575004549373710026566451329370204842476783698178774155207937387113578655329961163460050724066319973991754322398943434725657532555247792533642037447809487399615624698850921481726071257769140001963143359514600550067409449125753208215548298398775994067700376909055542789992937087563425350624372899714814209019143008567591713027919920158513691053694712417454741435505097300451649137507215724625870483236721520129828429344226826958757088720548047183700118047981842037541075569793530466907628499117946162701908070690102722248628078155796997691110070333921504118904698027380002738465761423896490897782609735210642802516888455042324362792150348008812367954258487146589470323857965715174433470906856088905050883898672977276242935587972948414780550727237390743371822360304206612667828231225633297534929074597218205528035034652319375372653357267570224759505115872715289511741265780096829002848515455723709697260724583512954456266860103033069731768002977722230002305684655108490456537518163345344406617277722644141098462472065246886822027558529841041471996638732027168004065278000542477035147606509376996327922316035079630413368948445619103707803819416629538620470070894333424772035789236227452324239488745743602602996599990434673179737748291247560368468381170116984928427351493030355930896732408420941202535783287809526675092553086620724801385516597795262831449269282760125483322541997761583467887395614838359489037568002775889305485858888986869744924618336447760408490872768872626624435109351400099864371424073676437691990309717835034579102452404545649311659434438209553851377478874562537315733868276977582177770557008967612629569429878906880905992985164108276071883645607705007252596981244703563470266065320543223315797844273076203960642316224047278930803696659435849534412492780662936003267445204360062845342367382153174271078595289033083676216388417300146108747370561132521340330442658718458706955506550442424717991482580109317410305936441328241966752576132266824444469406668193845779956555496658948948971141795888022551363180718564266251847775105549748063995253909855315270689860457985161242398189071084536002255495076409554)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [40891873363218994112033059436669978,233962301564954213651295157563810950194,6155220495810354048216226330652483449058019115572453715026,69453588563907305533239117489270499634442091489744406932458162865677345749226149736086310732171422805,1034939118681934631873189597451549861640929615152896393552269904190764053759713034734047177815,35535793400701528564293468792280085308887170903541535145301635712493843076574073473799814067387845524253338994257256110992472,1503458885876486712734239409923693909379874877361530349802797092625680343358033671240913366140,1034939118681956910093988658655240358135534528890443663010252774452869064452720616567656787081,128626952999588363940673825009220457645525449452682,5120268714971372010766963158155,244597423605431250413191978370270145772,4575686334949094072734982712558,38182514108393970207555974450058779446388349474430459274905602067482922534269864251093948763642845303867613228271,1193853401169333551532649974660470070738471492117435340871738494004486000696561880475757480353602614701296,50423566439365394738686995053943916502130522947185461261511921,8478221264719593027279233347209367748719108831389153422279254474352055252960420102531947484523762,8478221262729996435864204085858568065300774747755233427181863937422024981296330772576392471227635,8478221262730178642590481071029568343048512898769018281525094280113099422487882936423973726039284,568963797515528646928294850472103933005349613483986181590697270195628818405941210009699980720836112919797,568963797515528646928294850472103933005349613483986181590697270195628818243681933180486617329258102631670,8478221260242591007518907310814065464393135641928919695920021189692490691103025147561008424922359,8478221260242591007518906647707190911083082113002342136078264223305206750521254265058797157461240,9321351819491236721274338098620914726634063684601669667939720705986175590708097859526857525469497800343530745,126335341635981068127111985965856137085261871546339219031206683475552625634818909154684154,8478221264719593005037201330975826366849266578196890997370277029241863471412423086886946559077627,1034939118864178460476138787821320044782831177824787852736003353250617470992192756748891827452,126335341658224909726091084925894411031449843646823174614164599416148645254217955490770173,1034939118682031026986180051269873994300587530240675639337977849071024969095218965106351254782,1034939118682031021558425868270677333820697607958429958715947317869123529745644714735423302911,568963797515528646928294850472103933005349612479600837130199323154319392750187702168497795749249586146560,568963797515528646928294850472103933005349613483986181590697136369377561735009344930711650852865480699137,50423566304673038288325018038569438494036578560413420693236995,4660951429247210675636591415067475419179851024872671214693015508585682977090704786705637679119569656148503812,312791155575956683610644126697330758729082709342945765969245258619823835322238745671176337646282088512530355956329733,1158017485294488684163730898171374962288525164162048774190680250722315171169413944810850714939735188548870,1200572635395866964164322301502175403572836428609507115353780043640627216721837002773087387311895723748615,1191613656427155747322092532379901626460349846620568517214180087236772049237116358991563877338809295285512,1184894422200622334690420205538196293625984910128864568609480119933880673623575876155421244858994473938185,1175935443231911117848190436415922516513498328139925970469880163530025506138855232373897734885908045475082,146827683122319918014511687473479473614618905530563224976969873230135317886680360823354557290697043211,144640432397536906090139185246361852249265736099670012540544102623725364887480984900131044113673989388,143546807035145400127952934132803041566589151384223406322331217320520388387881296938519287525162462477,145734057759928412052325436359920662931942320815116618758756987926930341387080672861742800702185516302,141359556310362388203580431905685420201235981953330193885905446714110435388681921015295774348139408655,142453181672753894165766683019244230883912566668776800104118332017315411888281608976907530936650935568,75759287204082110081213655863152617703211632976087343753432301780569381435394791463419811878139438138509563637009,10275442763433102703227682481926461276750779222147124027960648376981275185349158417716689522169277545726455058,573444107586081785208238611183121694059073110336951309928286301514145789214689945998738353920592941526291,573444107586081785208238611188549448242072306997431199850568547194767819745891847438087928170963869478164,17756427175211247016818710153995478547518698075715813936446688427054120054003536356156850875510037,568963797515528646928294850472103933005349613082276196444202506744527879785328877397479679926248725916950,50423566304673038288325018038569438492827800440858768905121047,9321351819491236741644697861965775589318426208882116251215123308092733528362144623065191631099180999541632280,126335341635981068126680626819181726848547199304946904940428489164791976475121251390696729,751369691481665211688593491617158542143152902844198170,9321351819491236721274338098620914726523635743053020647340764612189743183468880115972131340586897412762742043,568963797815954788285123646858805539536091835731711877241703359676529774774884385090148331206275607145756,38182514108393149854814956872232758633921118416346235754917591071980942169906166487077692029763911191938438638877,1191613656427155747322092532379901626460349846620691116856718562914382538672660333127554666846255505845534,50423566439365029184817255561262030294481572152209447672884511,145460651419330535561778873581530960261273174636263947767371271603734543640943193124701020565148904736,75759287204082110081238104273758087070983603332736919717742693954163065455317237921749641141844751012846664527137,9247955383469784314054012073946989144123824787283072296226818141602939042093459210058301933777458116880870690,75759287204082110081238104273454522816350568097037890807672124318828884798278378795847170126347690234025380785443,50423566439365029184860811704227910417805769707805838647766308,6155220495810354124440807371650100761851403408211887041829,751369689429974859401394815753476245603781881135148326,50423566439365029184817255561262030294481572296324635748740391,8478221260242591007475478209139465287407481856340182247018335580585934520312716624124131357601064,573444107586081785208238611182217068361906577560204661607905927234042117459489629092180091545531120201001,144640432397536906090139185246361852249265736099670012540544255072884769436278411569316974955375734058,373681720600136875095241289401028924601152500056772166887044061838805426429861854171185219219671059572547776625717712135590620459,126335341635988305464040542740685048668179863467594819199585609536039997812823325493275948,679723090070432363236689142288067022712357081449784359161706638300074073526586291285673020239223382293900354618764589,5568291553856981919634957453623845050059629211236302199912967493452922385035923777532839504009000204017757534432241233198,50423566439365394738687001700246352788452938849522461545639215,751369691481665211688593491617158542143152902843968816,6155220495810443381876084959920677213321487214223136140594,75759287204082110081225882057596515887164995238791091509080049399088045176003404728964947876101555311131133848883,91719932791744977954271828094906732215789589376308,6155220512617846037437377325920888244888853726971454041397,20991059119949718750317745650929939050566763536824929061129268732375688256266976417409683485874187900150691417222173155241270,4660951429247210675636591415067475419179824030369805684915645743103421015372936376000828224404180384092368183,656327848222803937529377576624889300199493328342106442296156890353141649467524730553790189084170574640375078072724792,38182514108393149854814956872232758633921118416346234951448556966941209665430736515972336763306290023682629807417,38182514108393149854814956872232758633921118416346235754917591069057760451168488692289235509285170945924180061498,6155220495810354048216226330652485867500098276975728438587,25453217183571049296800879670392732338617167553658459271958256052290047820615581037588930344436931192000156479787605057187132,146554276781722041523965124695089770943949759351710553985584156897633463836557007055715603529605426493,38182514108393149854814956872232758633921118456791094077611269613577604228721984828540137782934155783557445954878,4660951429247210675636591415067475419179824030370006601270906935608006097102009597574291296803332034859740479,17789801972647511236856132368154377799309365333876540375824827627799113938852621198943213781626176,1137860329527738857577433783230353159585091146349818830693616480258585962302931234849321566943742728973634,4660951429247210675636591415067475419179824025432889812562315522791517101312894571000662716363575464499981635,38182514108393149854814956872232758633921118416346236357715573970111718138769801324027724247550581112588545928516,69453588563907305533239117489270499634442091416184620970895492219958817710995893508393113959872441669,656327848222803937529377576624889300199493328342173845457852011421239263893510259845139770050623304477058453062397254,6155220495810354048216226330652483449058019115572453485895,6155220512617846037437378137237103611871696636904597138760,1034939118681934631873189597451549861640902674927750751806925128484089916501718128993287384393,8478221260242591007475478209139465287407481871306690299312439984744873930694657590332080817024330,189558958430660028010243474864807042478650757463018480843775300738431047290066641349865407979993575546399179981137840622654303563,6155220496175907994180300053536308409768874471323079814476,69453588563907305533239117489270499634442091489744406932324358394486162010376935426450420563940846925,75759287204082110081213654371182908476565583601440197643209726440342051883662654407628831918335734226094901013838,126335341635978348617332714532659895219836752310516449195181290098154769479656497544801615,1193853401169333551532649974660470070738471492117435340874661675685109394777954382426936227579806527630672,312791155575956683610644126697330758729081802066708363304284906061667878255871317191611857619861985277797031884205393,136964037370091653161587267227143398254175134726708924267662693638109828955064017961478196629494510818136379920373607062620152306172954783058,91719932791744977954271828094906732215789589146963,751369689429974868706153243609631440655664702273924436,38182514108393149854814956872232758633921118483754331753876551824348638652375760418048071670856008102836376284502,9247955383469784289603114973667934848500054988221083151037628986508662105519294744809275521466401853603425623,4660951429247210675636591415067475419179824025432889812562315157237663692715125489538681922851614427961208152,1193853401169333551532649974660470070738471492117557946508626158224040154165082131433709886832172486208857,1193853401169333551532649974660470070738471492117435340871737601942010952247226126554542666166481415417178,6155220496175907994180300053536308409326152613554050477403,9321351819491236721274338098620914726634131084468337544539207373523893139784781952387913876900700559369153884,568963797815954788285123646864232962260018504983090799502459510268017782026712459350709947178761706384733,4337688096331189535914524821441065875630358538021452154159221656401658421580381136329633764636644039063520815755701628254,38182514108393149854814956872232758633921118618560647710534427869334439139387020804209824876381249872580313197921,1034939118681934631873189597451549861640902674927750751812243663099622834454381780615104146786,8478221260242591007475478209139465287407481922195446872686042269026858887389871688655676505173347,45615444409196395885649571460086538665009697434233065686803857278001906769484916637797079732681283758407752150103768550190436,87700089915679817700605974364813734154576490736999,70000501414316624170927564841689659911092322135833618282998457032251487909687831903620405051338632554,13384328711060634191916400099179676562941287259517869114630389214641208918905207150602764840709527,371671450881825721278938702271987373983805679785148052519169524968559267395781856843832802761102396765237766959775150245534608895]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 2184649147195997249904268710729299716482081427855721629734953460756325496085282402908499510439267981742280799843343014514940964754242518753382503609063463678259429573317330119710322288591336664759345684133947844289364881172199327799264221077888793396171975476700269644529309337978622500166558055398466929047684902883655650308545366284397181103817831021432746107140688407139334461409563514326814193777132452904422613890983180927929062876204379415190954621113837955993849565796385874537259440635192121218262778574881837797969225356616222701931206500789882688893474528026172451623619916701319099801958974674012257864589061650326289492741576523219609441096842338621113598036704522655848132468021167931170419546443254230752054303096825005176215856497672264631137683700193578699472194413261905259173487843781501006889457797091611510617815729978617000716761621265015594119911089962926603488222938403290623603989258420494004156037320347893438709926961960454288206009630640540414508781053202525906208752770983884989687776182990226306944738995966473645418210966126763236190571135939807604736648800483666929122406680658916400461690764571742330136105217932577528040802117791324949974733136174148697227641740277886303293316044606594058448168323126861276956222132012445837789764527846532663011281970040071172945962845117008547827993236593607477676336585163892065435911707298126000730321246348838866205194504220590044506656425761463262233517743080829591690686568078840554325516680290858297199366519474068613894634576948252416863159555983247756640346072550904980893556222285747901054256418965472121896183252469993987820763439722406795348121848293957631710553663627479535989305909782864723817084357673759419768771176653769129138173371141443460590287897375112067758760476478590806553564300986132473305128704674006406189120686823040145086605276213454857619545731077739335749061741317863737777520455919123779262623251457691106371297234848978880375492794328278001695429080622740146659197308896331047996110203986103141642685313237516722523564259069631109492674747475327950188116287945482545149998407675909400571716400397819628708557994594772398119571437876316646079270907568768103452250585355290305455687549232331822526233642346498416758367918636165054381046567527673639371727180026263098214537110342717918500868503218869063204067096196996690770168304122724662431394074140423384318910701992071529000101307248674005554527719153415386435160908611542354911336249893217774450081398240096987514682124557870064082132015999557460391084835402677589997204764783520720074711990558653057108816518045792721212581479213351903753180510162647423058972996442042650494779722751564201163235105648470423309281734615723392418373921226735993518450153333105952615690749469246753692098856064009264183148189478374914330905349893503803467264447013111347730150878507771750557444716344091197120303291857552346933077961983732856081865016245676324704388066276845874661054880177975635776723244977436585812785011731748412012221755890565103192205982602612659274967936483293189311643294235510432497257188708358732170303471075021031918246717991204730590598867429246988795630089044859502864007795272596023691883141677858892456498478757651037262866731983843456879814630369073499365406504027712489436816648979055774829920041416874197024901312387189552705520686756854068913907318202268617931919476)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [573444107586118458321197060208195260612918547534522071358013670973444761258366553407562740822982025915993,36997581353568505977331716269059674,12316335193100179150718889246094900505639934995337617652835533507754675891539729789509373433851484,81849756695105984045318501778322664595747835588305,1529960702877365596240735352364027015704356,1034939118681956910092221461076594883716733633080498858602012689617481733718362544985375616806,1034939118681956910092221461076594883716733626868492468177788083827709147866574300186669068072,1101609792847020088115727756833366619190928446237716265,8478221260242408504305169182323096466562691566761758089754076222799514545240870928323428411879213,568963797515528646928294850472103933005349613483986181590697270206520512846791725916093820860140003372848,36997412993724048609442018233659185,107067740045937040942628783519070908589411129642474086894513974,75759250501384472900449089716567152002311657692791125115323580111255455594801986900936714693492501070020889128767,82577193081818942553573691220177833783314572581384315760695330910515753046512305796235387219591933760,49004653398422503577029580832448481308526795913332312324321123706299634434791556740096146656663209590047606157122,159524073398165894686829432587018350403,1034939118681956910095865825792161037734678822121811405005616713671888458575241900551248654177,568963797515528646928294850472105368622516225090262387545598041042809761479871890766974373614560823324514,568963797515528646930419800216544101557923503561655051933836634933525802277953004526020984593812388163427,568963797515528646930419800216544101557923503963487642713199620705951259572981274944323332343330347528037,4660951429247210675653999003373929279962509349405806396287513373976482527821219103500478765271550414039396198,4660951429247210675636591415067475419179824025432889861602173561250779232901987137137310000460502179464195943,568963797515528646928477109080476552678965475940093816661280000140897658531885459131776932391255806160744,568963797515528646930359277082815514255347951673359543431916143071322228531234906821123877667607666601833,8478221260242591007475478209139486679770294205699300580406159773863457868717000021592827786014570,568963797515528646930420029949859835350828421917250392240625918002676832249898904063387654848623786700651,8478221260242591007475478209139486679770294205704415925432355532002158593836417995976511332659052,568963797515528646930420029966143097953750844157168451318033980326007929963775369005170513279542840373101,69453588563907305533239117489270499634442091367138770775232382744865837193171756741570754101601480558,15421794633298470230284653024026714192169118552009059531682951187174081592111461937007,676028851321001177135517235216286916808381130133251540228958513248615926097289084471875838473271668951488246602379120,568963797515528646928294850472105368622516225090262387545598041042809761479871890766974373614560554889073,568963797515528646929509174173312959772105360247504241642814186315988917309426203910951973854657913139058,8478221260242591007475478209139486679770294205699300580389806946445313941190600935233731262787443,4599945386497881893207762301518870191248581230021634225095731450969496567690051338054136581809556726911886671074117660532,568963797515528646930359277082815514187943147085666631814544086681807448339806605509434226687450051358581,4337685633254680228371288546611021064442206609016783382172809387876404765543734273389667817986479847432742815216158486390,1408686131696665362460088324866415291928600459756637861345523871777180734815028865501796987862821962093656494360207427425108616130429,1687921509249650027315997878490404950945662,23139521292805179200469174177832890927569672541876896499310973760392545792457359827094653139450274749928240732966172919705477,69453588600580418491836394433217630341738593817959164982198887051022752503041777376372798419388968852,69453588600580418491836394433328058283287242838558121075995319458261970246596503561255398806969757605,131008865859117080420072814018127274174189199747406917867166498214462841248144692410742362162906804539193370740455887313331495610413456928684,291097155236842214462686802650927180358810304269931723358668758706624376947242606956035666040746893442164233873367740574496567253,75294328139952403961298588915763647344850030724092371745592245564425394892781231666111327487876035700105159640930424696521353820705820150409970545963007]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 1786590089561893127221980847141362219266910604481159442227348884715923678618027424126299205956895597968607994269266730834487446935376324072407671215843735467270530506864894715445389284889239993048038289995846879098718434850353235568290108091406098347406267654799780905587318308166474246645583901286380920667396182074686838795562545850165269915440045192841634552285589753473464859953918248783503681917561822857590332081441091781096084685407760060521284209160812339663528278978338226121597287720286753094885466543939011298134453220741986845655995626261370400702379950480854411099533889450408708710295256636301446435069465161193173078148215309601992671775416669533082123956529437045998203816046837695216723241581059424967889390724723062629251404297176197806252283720488416951446098904536101737880749777344624629775741786025698013816944052412200455691928898658552077888743400119266659491319567311620502017539147257606794031851033269663932161015092518999863351921987136073394737544973251630105438399283381643193841061626494551571351370012657684637400604340171728670551359239269625950023368839951334845818056444242447109554816560510613444589713376339074853557735506340951763007342539011939950182193943494028261962167323326400608121056043808075969185828096802213379944351626228589588506649727087548073417685863900857049940429673049412635970170835308784674630563518795815455821093139444115518509178125639265459106466523355544642915589405615013928793321681181094254987520843441767428233070128045762169927935808841591484774354940598127974708064797548576934898117603974887162836660547234327846452674862326863007075619858000787838024749421501611270185520107649715788771372700545686111969850299667658897929175642090522037369787587623991193091963392233047073344441480440282291505781073156243768768073737625493529272822633688392623191119064766366922639907927855753141631435570905517106124656827107965296911741499839756703180650968410782806350415959579962594504779127928639976964468797013256034300383522600841080669893891231068723973910887773160656415747258855610264920040745191766421582820442428698097000908115647434639983495783169850680961961417566861217662843733810221898173451414148944742860837794584707456108666773395345637209850011525817225067070813242199005875352413088324347649862131347400094170221616101289191129896516072056868275382002736736781363365116626638424339162035417014246150233360783033140939852783993138038187846561359991456337776013406288203893663897620340966785076103007876644646919781952030562678266002944997819936914399341571817602121689535786011170731764783142751899152527276686325351781722829338900735032826304721394470748763497089524326746758549686040952232269642044975082698025810519927255916084798779387602024264100767161567013407053645593094991128068256777300506468183609444331690510327231570798029222381062127913466738142319027081979861030906717047318736245934764560826654200399849655434788994357333431037081814112618108144693771065665586246793)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [90505976959157360961919755125200723456774792685063004739006280115079028157296430800349092982353408053,22717804208455991140677638884470839,126335341635981068126936746312519657926596535903541431275099696468971339663114162304823353,92811854137237392914021373687980541631935842011524664400425023,17389304403412340596407065798247586777821358235939417951092975180326323027380825149582119444525121,29089025011917416591036411950127830286025314688550904123409779042182876478978864424399100524193874981502685343970025892065346,10705577351712890093617446534051083366760755269,50423566439365029184817255561262030294482457740040173806989384,8477339848496819880376808869580022825234744772427608665418798528724735196344734814324357794619430351944134730,568963797515528646930419792805849838189519586349003568685986773923081937718839681219217296616950625054795,126335341635981068126491877572826523891202836069396833325441002146944132691182077566103629,186104251986525289781412555755427704910,1922015837567576695439634137485287159345234,1922015836755943573465600201963621415235671,8478221260242408504305169182323096466562250193079480304624160373845030831889585905499557614170200,8478221260242591007500812587772675282849727513413100270654254912704114252873226723705053266423897,160032353497713027022888968098965858883642480574575705750045856640961946118170153781122832450160288254454607874182294274110198623470945939547,4660951429247310816352047662360690850389202816702936923206250252378280981702845146643289187797547099751559260,8478221260242591007475478209139465287407481871306690299366887822151604569924363380222651038543967,2057532671439466925479747572372758669640438442506941009984093193594660081560308627647760543842,4991675295168767875983320199267,69453588563907305533239117489270674880678250133088670354687260880782051426064164161200694168997965926,233962301257902770176578692055728697447,6155220519562387545715016380301478222615672205116649025641,29089025011917416591036411950328091303302788843573488802896357635336964013166744780522586796001805728637177195946737167085674,15992293195695151443138775140397312770523193556598474389032563366166705285475393457295432638547743318480597261475288036021906363637674103,8478221260242591007477289448277220707855876733157256574112899916914282304780018480321542043578488,9761699073451259882062582025256154123963185943516299894785160395996964863135571966287869520295552551166783609,7890204202803361528588153206880733049205770698354431833233284059714956762863377725987614810395340428915355773,8478221260242591007475478209139465287407481856340181979398484221785380516744599211617523693891710,312791155575956683610644126697330758729081804385924331579511683138303726459948197528470228728781710138071261686902912,5688445531452892865198660681263520160527286337875197995640867600360570135043973835167071416923658007385059473,1034939118681956910094430262561902632735650410524894734336522693432402428932834331078154104997,2562385147230009324895120272737275883648441127080025209963618448474399058836553190945977402865245835542020191389009162465,4991675296792387603650521903331,44045981176653214346998327473250291134804562496857727090134774891734933229553913418890126749871416738340045171792625818251575,1034939118681934631873189597451549861640953559299596195067504483600473115414101375455020036409,350923655655844257118882007346565787966,126335341635981068126855866472518206007212534858280372382997605879687539848764066503962951,628633764318536974414089148325885787075312225523684193754996126026,1306803929800607635855946626403788528070991,1306803929800607644321083694852806926446928,69453588600580418491836382673083594166378848410649576033013737568181988268716562862917718575325229394,10073614885226210033787486708735326913536600528702926726102815846192629257883373287126998771741755779246567764,6155220495810354048216226330652483448910445167381897851222,8478221260242591007508046721980882822264968524932259063876861152160570448532962065488102889206104,568963797515528646928416400677594498645489367920135651354471249887842755373056053353457856172116102197594,25077355767040583932151533384782684082064586725891830758820567547771920186725833150721285501327696702433533235558710065934317963905708381,8478221260242591007481812576763053368927076054497104643560401445590387469639111407100196045304169,69453588563907305533387353981456003860924537692123761595545694042349704531592480892799554654291735004,38182514128554406917175156039988752295280714181851283215785004691585015510979403575800226268364588140007685992959]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 121429014166305947228261541714074044076824561469617534995805859018176372759197510724098906066137263981231078198271993899369021949450076042387159643927047910027775004399753680175133328501679434901681163662713621176441913223111504037217574866129327780299963608823003555410091078416328585448069022869636818119700432704591015179381907252400135725406549300456456789242361728428848235546352986305675224930664749739158023569080359415684228476064660150316026147376223651728412109269990637868994728671722469814644895506884226765598324460473109999067874607983647188013664994228147193752729136068911159258562864121663030543551178842414266105366740375357759199956202208107601633626052203305150862871339390909398200907767519254353136851388186311181686704450767612411322420456152929619551599389614565505743168955683897228348179757759887200962543301919784789127067229338556965169947575507558383465749394001431144506943970547952590737420449711789207948141146792866261639500585253421795290466411639333261818295665943883051069722588810306442056085245887955882664258125864366125993347910577671367987021706852589885098330546059018165653510097048152814433759827635092338913294907012642067208509091104228519183271771805210281247790844328448656502499566494940791092027516536769010139770024988690081076501303799337429254155409027907596047822261503035008440637093944117438620824368234545891162448637630744753740538608309820760267773640732281308412649878866204702266368488892736300348340408004198827612183189900269028645641980904165697951711889856710258511026625275053868264763758355205437856894353849953534310511051764340456653402657074953707624788900004181243180638083892020554324082746227086213550513285079529020555905504853810560388289845696682079523855018807994733840371235798730338435543171426802709595204882863183736344150347105532190847957227106940142472192503976371613232400934063293605135105215029878203260050011253090320562203432429613884136538841322014795092306045019146831837353789533516588302870209697092928425979132878972084831853106591254213093129259920634907782140033974925633826560508089898869816835552653731406158085089623691844457787347093622658037154402744101245457583481108334634762870176717317978790614499608955321671962063469415958130467110048567223924142538989465831511560352186547101144391738042617108972345375426115816651192026142660304487765845596985434938495954395580952324853892647344425768868722733606067857449253019945105038660578079348753644808020561193818610348696242664303792303867015203772190234510184016335763795948507713766012290876926902416533150416370576976272131504638112340637659040321314726878468154533060162107600868343745520988147006889516063563942932301041024146588293140335349627966841323105477113468172813225784687132578604819819697019280098593244226000160178427921402257702942760381944148201150904668918818996623036104958925255377765689426020844528307423248751757717780582408848990210633215059318648241122430367287074958869364190023017563284517078075572329557416458044799574293262372152)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [126335341635981068126586267005846699609265864707410176076261036365055848463109046541595238,8925191253242001990347982154871400,4660951429247210675636591415067475419179824025432890106801463753547089898824278404820463319004537469790171757,312791155575956683610644126697330758729081804054478727506100762646153887706091335250567018964692323340666447805395572,8478221260242591007475478209139465287608447263423631212505774664857093336833436132773909430907521,233962301564954213651421258353375752842,82577193081818942553573691220177833783314572581375338121601928392388651564933858854992734690360799884,233962301555014424234168026778808660625,344805736732560086257296415833128853553081639735029449438625178589702968612766648462803778174443447358127394869326484,38133128897534620452414878149980822,8478221260242591007515288366313633138690066652823022968337817388991190480721102220174852463112855,38182514108393970207555974450058779446388018136657942800310345952499623287088301209782003873707146715807218774681,38182514108393970174168939877510959369693359599326730437766355330057831632619817630664173616597792621753419281050,413069856271281313699323863481908563985449617058310502177011708602,148890899370232367044355818962690257596,2824648595313132226619772238504991568306844792709582092201046601610418187555830057018390275811801116934599698848409563839,9761699073451259882062582025256154123963185943517103559978693570392386507906048900912342451227336658949092035,2003742099368593804466522975606169453114052,2003747420174977834469469388829062434435781,1503458885876546010044394950313582519982217904499576166603603052607004948720996753514397020870,38182514124074917432819548116318520961456366572884940380197518589903287552624373170174299454167964466125947908833,251163656181575552426726987061524072910350721239387384928480410032207719611814686660604651,3228667318805070720771186340590,1802583365057166528735990625007,976598161178102845861773325841509368574771416706630856448765932056791570662092337955990128076545312535281,751369689429974859401394815753476983509573626536178419,5651749553597051733255991405967029703431496202283503248388342590773773634901982829677237528898998911587431156,8000292136371018513299647085323297475632074984939516490463098687298574398403821587770750418445013811254637301,5651749553597051733255991405967029703431496202283503248388342590595335002883118876910447137616684362881938166,8000292136371018513299647085323296570454116776093348747203755720209302856462954084089955134769280708081988344,1034939118681934631873189597451549861640953558568756064528243031294374537759271356530147046139,82577193081818942553573691220177833783314572581342410854106816448459973250113596527810943558405436157,25151990491887668129843731958575870,80118145535010246280441598709092932153258462932386040319355089154436236507266202460179466440938790845256577430271,45615444409196395885649571460086538647601623482792754169815135826852404125683146369252837621166011650668143544556109376369411,35534320707622340632652197589224509321143835970450649824056244959304733514067701044427057814059575016503984939643931279340296,94535326041817084973353581025243756678891811195776907513432256360110258343179587249635963833251191320146972403666689790958284023898419868427,1952184227990130791398776262255531344058007025951962205692451582784021641293382990392508867010217255820142506468038286951946934924044,227292140833905793603268639150476672585528826001114694491338139141336063755213084635017998,5229161496000262736144474485519,568963797515516399347859013153511884833408241245901939086645579587630131410933706990584159221929346183952,628633764318536974414089148325885787075309807524398954312932373265,655096535529166610053993893297359386825047131922601020519197158623051700720156674819740009770594294281201674686149394,5376706686603175579467569271636998429541572570417203013932467638151236966498280446641861175521413175033846333064777675539,1952184227989868527949941367181051882716852422765000430750347647286397833349476641576623308153408198435408746659583847675303053865749,5982013354299622018680368753960996253482274896701113957998319212710399733053992115774905929010360301530493718,8292303217281564570396930400172710781108875626028398529203543306577035639844327116372365077255658535543837976546673643261000563280286157211154101043,42837409835612844186998080482456373,50423566439365394738686995053943916502129637305302740821127991,100895417901876667602689140704009424942202347481847670545583623400669581275312641371847811307489309501,8478221260242591007475478209139488326480251243484290773038722959178690091996819485686525784601411,8478221260242591007475478209139488326480202203626983064595255492073821282102943686034615909331780,8367251914929296423375057750547225453925464323700447709905128897923347370710493927779214679859600362926355269,8478221260242591007513477347533006741724082498209726108590012581265871298070508259978017186624327,8478221260242591007475478650891705961216095051131182675498991224355471904800313599165992269886280,8478221260242591007508046721980882822265115656478266174306022355195307493905193905211129372717897,8367251914929296423375057750547225454146630275804103009327844098000034172495452218193868680132655196196156234,8477339848496819880376808869476267685082214695936832500565267505856795039096918692824659710243688266535646027,8367251914929296403003205531766617578935796005612113120182764919646207789295527757394351903373322259074757452,8477339848496819880376808869580022824793033006233012583022974153539005567387863840105453055089028801620980557,4892646137836059539611004154702,8478221264719289366679248582447892751471998126105880323945689014160752444925127854499046260585295,8478221264719289366679248582474852698139148765900547339032708644834389589347668426980149870834512,8478221260242591007513477347533006741724180589898425510575706317195739533548864300049133794866001,8478221264719289411149744333885172716720017416116306106864769188935571096008569924813066455855954,8478221264719289411147935082490839651166524119475545358304561845425170462195453400062942813205331,8478221260242591007499000465009217492488829486404717476648371819182114026314625699508993631826772,8478221260242833863365228328506079990778784394624558085793664200305818922356606113908545120482134,8478221260242591007511667875282790578872597055488169460707217028144982980389502210446325115368279,8478221260242712446559465766753878185186852466395905332992849381976074968085780522787827385217880,8478221260243319560233776243343783765597716474015171213206743959312401173640905731746809310720857,8477339848496819835560525298991538663141903461286055347830116897303455919973922343718399355375572045623571290,68544527687100796300288473092422199580001954098768841978007149868917960574794840788302199199076729251965593301852,10073614885225909607641654942027100006755189128102018832770659242440157134493667193383357095894572010599199581,10293790752360956472756293747976100353071659367062173820649467771021301730598161734958078876993144076508443486,75759287204082110081213655863152617703209755552771690365605121874977593701018494595863281044641805064209860506463,68544527687100796300288473092422199579999414013468763318629563590650490854779805983625987441956388807943026488161,68544527687100796300288473092422199548335526869240801917498883033353447853013641168240314856219025093103970268003,312791155612681780884099645139465949606654620347040972692342135776585528753973825024818922016412829227844182460183396,84176427118043977344849322041200435903914393863992704358443819474614060323786836456574816202175947067109369033573,312791155575956683612146151487680342770938461469612092901239257315078599925493703724589127178614823999377728367342438,75759250501384473033980874524043772717254771302691748510104153752058036780587474997178591406859493866470199374695,8367251914929596829145554578536657927737563618017002023190701247150800677565999055438902403581767928095290216,8367251914929296423375057750524993373012755497276420121981373007208384348133126426593091193495281817197065065,8367251914929296423375057750539814760214276087193339166864572871820738091691892931680689394483093922629399402,1921983935365441814893565672358310819509099,69453588563909792331924375636266331685461629139285559061445896876572676511399934108678520386179150700,35419928594659025400685,578755148523665748603039043227200234148022061798065679103282184405141573987813687593609258297785804526626598557954926,68544527687103257224372605323230323450267267065170789658899933981776516984917018511371623659998664546054901445488,8477339848496819880376808869528147969256427116877848864134906346006470243214527841634680796983885269865444209,75759287204082110081213654371182908476563706178124544255382546534750264149286357540072301084838101151795197883250,8367251914929296423375057750547193787498234795660186211771143606369975416779848917929131252841321580653032308,69453588563907305533253955160286992019006877005011688857930900881178753187239335150074361541482886006,9247955383469784314054012073946981905793004287030716324814821976325756402064649224482480705317106915926455159,75759287204082110081238104273758087070983602955268046692485258047496188832197147029917813061895256055755147686776,75759287204082110081213655863152617703210749512115034560541550439818442613447274901490933583899171129395148600185,75759250501384472900449089716567151995073658115675598705688005291371045078854229733726086417007829798327261705082,68544527687100796300288473092422199569143905647470369997767875434785401479229480851090420041613280378317778826107,171958756310628096003428750592130957673364312913471654676865165922289334513131589162411023695180492330066629632039079246806758268,20989997063555553804566847527258013758020138187846245960088323781789352468897479527811381839476288511862282357121629966459174764578714494,10073614885226210033787486708735326910444375520880419594703328963095000588360824324718683747009218861892481919,11539956792213999549838554342780571227022864730676180297971865918692483503883448549912342474412532639313224978423767910795201000404792192,10794867515916378994874088363789131762828096385,1408686131862060496849503709674891237726982581907216853493776173364664928376958605652534384507581892347287275274654071436964490490754,1310985039853254017892256751897976290732346953837064508504079870912071095190663676745683373050300697046134575744303699893529041968127548797858691,22897948662031411636881962009765967401090897776259702881171298709399428442556071446299197039692406993497592134131982843980999375892624261,1419778842146258634430695620167334923007654508213771897357530506270204642051083104757728399320062153948852158345082511641380185551750,312791155722769713904710259881036861500605455703241143428728210474401795665116410276424342605723827821148793848574856,2582562669242649707358751802834985796847742771749642745820263664354403656042501286116244893669051025151893869195130155914,8477339848496819880376808869557790743659468296711686953901306075231177730332060851809877198959509480730112907,312765082548131070976259200481674944129559949771890864659438566544887667190913295449678882507169857368151729416827289489446646668,10739589446477856914573369294867436774672474513499772477138420244050659458282088339213913354749022990808892597079433321318364784613440296382042846093,38182514128554406917175150569008059572251820682148931658059263703515700495584299670224761220547053384205993096079,10739595544759918304728144932640695965219183372302600362135028463193764805541720474206284994331656275707428777579053424755333341787294151990763959184,8367251914929296423375057750547225451385379023621788209707233277197419927541187273131940352869750196068791185,233962301555043439782004355584941142931,124306776521134002221707983365830815771734312373533498294631050659061903755207281905522062944907745412515939588349818343613936804203994395543,8478221260242591007483621828157386434480569351140788975225548086945642187717213945471361519563684,3804506128912732023265150824910608154301385940405802202534472704329806328771703106581817408355820048171055871126602816205852574736722428716052374313367109218772055150932991]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 3550229897261966835392192122308144831728977276946803631852132169244505143460016828207727762863453865732769246484598203579470957924632632360404763254025479270649244973528436209231039698266579843685329794956725885925118123748403035780236883998806293595362758974779011632886525554926195542869250151381202268742080600944870129941240871924645635821064455764423804134914257002592438901549866193519915506960496593694413815908690599900104819576594221432287895991018469594958154846155106535429407963098265263488706895625490160737741225212606901360223921857102009885311892098388374036197587031895879671002201491491104025924207243772744235000892606686248742783711317152212982105176586035346916484758143937256617948405613918048884766125407037886441415973610222151437011199310937853056712600177709586450063928439655573399582895384187132091708654121019690292078345682670303544274287899115184507306761484543664701292290133411374399444577630049269347212211698716954208202637937532207692356148972420797976749578283734876813009372894902799678316717054434361420236495853942066678562703416125088038836004493938113362919752478406719252030622493963031242271920819607441174961981024323893414600755458284039983613267290399875721371619452240281621709076308298507932993795266424473447045986310365761683585117593917654870910885802212266088028777351087512626773861096790218637273843163363916097298417287603176235437206103644252952650593009109758313023807906588066295873212626487762535797083114268841086894952242605263288703627150015574905318599737903412693651303822982542571547489993373316504872121932792204237242536667447610916254043638717330953112515326923578989102189416660094815033274377119564122624365447227347252168459603603080187183163864808081268321551379555804190735615497326757446551251503902658878279283655512048931334735391903510857764482840942288732655246499562695638571528323859152326883119336013400816928491391877645120641651413088971289298547352460527951239752658107939800424411355869512112702503679228260470307282380192175035491744092925078268796662752423254798670883265870840086085497780120618025953755426180280749034064721167358808957122644216898471834377902343207318218806545905863635494703707309718729078877912941270888769214917257547320239881354531259435559707583380976686452221531845062928075687579572945180446312907713501414723768198560598532812159072904859771915992390802548207741453856499759118636355015649830555272853089771694277026364883053153853209420731004820033973819379999471371246009788125621334686527729354355799310569109031573197109540737605789961701917123977746811004530605488648748815632959942371093999654883731839213617433179012216669293285008629651506485500389693408965239643814663022536742396462712258891649572559983218911779282085761651075509291706355111183910886707627142204670470782414017462489727848942169114243235489596279723831789884118969448760919274871503208038146618749052905953816927475586693941274895428565015400765652412350796171226562581280433548363970403682559294261618840479712535128886089224783417582706949875427354275625407771702622548666216289483976235286561279944621424520287051194442892039696557461721235889931860720323086949157607253157054140902428199288575433324124063774923778156792111506727956071449296017228998584048841305167231702700158460389572139435558642345821863259479671080204580783994898244795234980104356903338862246229334817273781291316)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [69453588563907305533305830016265309694302691494150058296478423778394950750933459763508195915489981898,6155220519562387545691089951749857355019563430684459316684,2562385146478328898816216174635323558724102114896769170759134015764278952025175309020460222126099358726309738009063437799,4660951429247210675641068538518867421752571904557561415718622577528490287166212800036071466674144599586485746,1310985039853254017892256741797516010059309189796693841169819049328028943709850958802182421141347977654220244427133292849336680479175874816620031]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 5642305250056004420098237020012368269987460845138658523906769925578564739277083704220231864897113019657993835320794183330499126665899953614427060960900530179749369917756059373898071165542303026614048274817266500406958874454702800749015035140844536769229875132162813801199266392064251163866416642187060700116821797045281935603041359032767167085761557216204471505850419710399661684105979676147619423423672818892571126631371920420713933637916223317647711840731698793118241607924297241082054739791372079687426956084981021955317521838660717863504676268090599681503877174659117577934307147645488692546473141204773097854770990574330448465519600026244244844392127631054075981708580386402576290633611132459399612592331627678243203799730680072489727103210632991618471652355098545995681826161203633329560663786396399922921090748937270602540556922614442629021959376707340889564606388359682731803685025791107655673550809735259476631614142685425766811644158344009313301609690945979953995595157241032294225135643671305795541563160154913538021181055301344125079702978179026224533981007925980656365385385604253134116779286809693973662430331776266404069286690172116158925961802973141234629297986647720852033916040920988959179229677602838795495954837478918096533837332324251601949056470093528591654886226449129604812271894035250339145140627684321216827018561502643066626698551775398608869361522667971072490143179644146466037022366475683208198019820652875771746026573823322611800287850409318539978764134356911852999344447593337930512092793294261009574593750946940408380347996420552728019645489987652646761192228451297184640777296053248747052667604495222642169083114364811492373300921316397582530510668687070649499287265531222002265279461858670115736993304386351431162496687246151935119270908542442830846751998955257476435960786749371299921293985631654560469832184656139406944819903037834894818335709571875428422526437459970402490559138461878843968078577866377394022634521566793307591057934890935699827236991839610439300303630654300732826321902178586995544015863496209828633504715596881665641111342489280602952693364913048904569106004696597448325265250230927217475549788266325019244469733967369000120179665251785432006897425640693493450258103915884383228351109664697547368676670867474130046043469696287630511566080954079992606940556713047793390878931148753016993025537508133982801627161823584685994835726259588196829895990841317025538226720811993861116845310968731486282472262996205764353070544110534931049288126815896303759706196680834004060256673220992970932096452082923972833000788573322738892792551887256298689553746268934391508523090908619721924189664643005221255897714629793177474806870290582230021200995845572549917159500909388714899770496284660618154616972150781545332101998246835744933684)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [25077355767040583982591028520984675458860249763433141190732169083327688197957707551598574471736788552667269539074386345456934949845317213,8478221260242591007483621828157386437292809020281989538144338839973793559516184643823722114955177,312791155575967883156276396653432304139806624967681111131717885696926168750920628758108927942358933580100037926565806,1257883702847659410451693942705,1219714247640933647306163070120430125496243,312791155722769713904710259861141078615883332025977592976352570959332266398336988375190499955889472194604972795606971,20988876850167345740933929330059107854874750251545972951841123639170123672617466085850468556047361563698754806099395950997819408993335228,2562385146478365601514126828486024796167710844726774018417302293658069541369024192278781150590533744711804673984854865853,2562385147831236221604911775444807809195381214426758925538946864822472147462829775858234592861602703263323317393896355779,5492919024850757541156522167026218775076700107053924988868,244597423595527729065567008864802748358,100622011561278791112142586069238740192683086630108054064543761957537222122955806293714871106914072519,11539293689527656593483537746745369702497608272481863208641050560351760171258627337966823901397959809858491110660438976054681523756770336326100826065,453161253772662825603383958498010009412764868192973673025305231709076693115036001479358646327113336681435837126260725,3712296990905653867342921388121623867878763076721805572860227458126297802905013958484473563714857849400547937017546258431]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 1097834624438658025749616386585991615197583000923489015399532976088355969078576530807597254705602592706745750700568230020890649991921464227202468808670930963137774705045646504818438236254592590841077210461055136028760296346988428106299493546557433991554715228117602449022984846619852404234272491771677600814547339837402774705311883005690619809939141996954816638759437579648292785950647178367167829958914260483638457896826926487649568107989207976951605076087508196671181337944109754939322868108778249134017185808233138005113754520454920871591298683580780108771666969789868834920749745150358585783581843799399237980128926487022195166200943508111515735182985103037199893013315675065326107574436246638245485651705466999004098482204307934318123128327300327920449449877927556929676585042950391311932091855939577348876616428620744082239270348027963984858322358472639061469120784915724230450561959157183892579897529299834485152601985238945550677554991969809299479590003129052991694112183405342505012481520259801074654479242044618555479687049183441610686728018513732312158771303885730973704501972252145026624058644253931811053523278868848098871515105316754380390863137461095047332589494723044783845891804529366592550820868667212346043009180777378520366986481214103148877040771999831057178371571411449884680068471594237871842190116651371178181997441900208180860628988332005370475108856198794556674598955824155991661854113989637332181154197551456328434021285364768433087040013953397126872351125571703909904344187216606721139353789515707607532974742345260053305267471584827960222449625855349375061991505052958612853225113275178207536976132755262204244473720450539982856422138837173639587239833788905211727536362155935196538589134958509750261763259252578509729790098284199422326446821132129956196956713008106630641062514180159177261525803892982559543791820624571274181419962131171051497180023026953191663859717596175906281217769107039350240350690781291876949906150531732593505017740433278369951041024677634164547235744499701709333593584398579856716370536425946854388589622156306677666128925141780447802097591955327415455420913181943478587046836023133518712971689916284218027797056303035992779005098328217476837776064134916176582457533578061238156797157945775040061010195471593474196314289547979467540459653332487208579052446613057852569965088938433256106604247299675033943396198360104346551282413256329519866554519942588306045051512598623808002267173594271887977350795512123184877776331235314901102129957300226486614394964711505574609651711798058869477379477189060519541572994148613491307882516941118480231634634845152724020937453310858466905751989713356888705232611055350540183106595241394812052512150964837125629174810632132672870373987572639594283231340431137047180)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [1548849652913919811921363336745430533901605692804192007406409750661200592909609569886006089459454121663126613897531276627250899844883394546743570,824295518709995856790672065079204311838619030263815050960745998758081302220364651044839122248272500078936,43161997724797493052821381492029787,573444107586118458321197060208194597910443190616043959030664182026542111182694946827496640260727283759452,824295518710028455831677926649736053833673731763622825324211371476718882143008579831535467526330718992767,103942740081105565092266628471619538268491375456253310701842413981505135840114264790806258827306490688933755724434104732045894685728025188848773340707226,6975479207894658006315962807937182259556291389060198609770860068574563118667497351187280191903297584102402395973111767467754197112350475308300079529240266127794,100622011561278791112142586069238740192683086630108054064543761957537222122955806293714871106914073013,1089500885405517821086594611639,55317535860918567560814918369908130412363393148734059790877389472850784569071358139811696823462800248257579694533,11539956796952448754299651708842970951357970356864450424264266033166710986589746579125171960272194087669591435802781909063161596751231440,2040856853629230370902730766746040188760193233231241206230119586999301472637678427851457921513025883581712906511406577847837694999039]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 1480042502880860249646403739155656140348754808173774508930579959792650601036148444865095966266223008921653212499461416066468591263826431029441534369103057421065390694667092176252222173563028800654884436956421307072139064538942508844080345883012943771848935530720912067903554774459020571261447283565892105313483877137326820190739616500247068762831801372675811136286409976060662949856326924479639368225885126691512555596846736293144457840925099178037877236477306917288070061362084295328852752232325273708152156558547408759395755571697489523678595931726148032565057741182257315162854085994487040937377996074735590535734973463820238635780193901891808061840690724645290536769225506940131714289155326802200923157463671991128099627739278082932222763576183631928491228700516646336225441437997306433172267886944452992052752089324891805482288864433907200216628949158965868536669383167754035958849351600091443918232140562838197610886286555407786220903406411707583183193677443389084832152381779708414702733210907209838613425649126762140102036965847548441769004210119502957239493422904496177687567462976170562042892759698163630423723802275322066222035380894692675219748749432213936840525828975165448374431811363222836766764553597914632871180450671441424081503280089406316488108281962032087472710569829879228878832396830207526963502592670548547500254466776752943154036107220566388234511771610786923550900901123444426861148510463312095309096147084485322028962575312024012778931046694051872336368805589363388126143209893438429239271640613799743034523050447473580687920920882100250714524477301746870290608001657171620058931347545505826522289758210200889760335200849655264586252075788306952467589257889964644049061798594143618142300461314251176743357983858274907713012192106075275270665226546974720001255945899688838535772817427120760901181416931518151927876326182343867042168198992888296261260755207357644830430497839172105107551902506320987440318374880912521837989406532875279593229400228868552436993475369830798333153568285515473463530276818732526781419422094837367953732761304644021623169279410481289851118997258150279184118495387498967540203814782608883464120940477768050058673523882495425887303152351087956178976290754586123485923041187952189243511303740015377222963364827570140416208462290245130409548271751637781763070750604067818929216598311031899700876838442515108126585053993790653800313040094069268056410357008226594615799801769790601126578075491329846416776688679683386094220289952774557754293116081050500937527223279312714510741927827760343977801261883608074863779133100359257675850287116184314414816073490655310127900611626644777251771230928246104503090017346495398173452834375968583446144871548170316320812396300170083781694570010523580789449738977951323163076246875102957666975855749116724296)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [233962301555033768375573534943063357995,1034939118681956910093215555194993461583594851108641230262946942108184620073079117309645273988,19473232726402968975065963192695692,72020987489179559136018663514092114509957597623279734768158502615692975114805149051032385269697717632170846646321318335155403116503730883995338736253884,568963797515528646928841359493245417015727648720077304507899396498122904795593575365659149132483113630686,4660951429247210675641068416968666456192840898314873057828401883951851408248162713222136958839257183283166207]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 18412463901766352184850671731954764172518668694696774955869127707649548633513578070873929107667490491369516010442035687733525952786295096893950993743127481221785345384517451411941299004580001260481980083990781679516915784423343575802179836573402553416823941309068548932471688538567426946754707049363652326216126040259584966059648305227887197350392845744208260376590007605525057364736819287510910297092606630511638684938913520790342266072023274864918544055312600933784623060772617378010893547699846526900323899708962480390940328581079281154616699955274763132473467546201580669363321668932467380745445373282427859075820155489538911615539638524551793924344328049914914079588321336977632478961482160551256710908621735316768931129647029600204838317462976213821330665288613319527555319267842693089891963495095773613133850230657951833291177255049702034790055045178753138729049282296922082379254890400191098057963724759238464140241541972018166047012003598705038002402189962815237136471790049479007599567147593829365375223902491476776098998469913469853085428389238507129278453554738717075415298255098290288466743374580679434711684046758327254239859357155018322306667104898797081485402559218202485816419389994450189710688077772297906770810552959591683048666490359340136768744531596976147422115958675980291039373186602047932002516024904000626169236963054374731729568704240846140950432396884053299147939047627734984816792857239726927115292725357799478684540028271941260147932814246681828515407632867162737117908143816998294760707155166929643744743948898606712088360221912799904923992812401437841167815616692952157374336020171391180395831152331069607870393701229269874631258400892020034547174231236406972116473826358510747368185816086443168770425361108762733905045915283319354989852777191286292942272407695932785138665599002261918725753327951756567718079487493431866842751744909399838833545876222000236030689352984515998513156869979643729319622861321343557199199899656741488054363689055658363021372114682065796566266803959686070621475297404846009408687398360636886497007906140572717475866588089339085478649276488157524246692121867509030702839490124664480710397765181841624125147224980517730259270537172243031701612758847133535046722652828292666662479409756240885716224129669698697343535345029481764147846046615213528529945297541599972806042324825684491521459176623253145253978703629617728720004514008967837864221307216072257376558846492944321347147097894141915221016784559176044962907725423970327949596100365288826390582608210898861839506931007194035218613225090818856306831524097658739763520707035423199606464590339953994520618396034744416793841201568981529784924495302436194690240228965368175852551487553915692449131985667936543330520334252589132690664119973)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [159522937642649213702765804185961643153,126335341635981068126613226952513850290966168348222806428582390361423917702403215205710997,8478221264221966130269457191351795358389130256218356182717515595890914400591059940491168965573784,1034939118681934631873189597461423692551988625242947044904627629070948748348957123180643859609,568963797815954788285123646857900913838917074829061925818542334590954087115079546057290466050617326550172,75909593929379635107372438780451961635947193196967206288354580056538996934455602356166949951223700346416891280549,9780047062379180454155468592418570819489558463426030312421275531145956955468399424156057831357014746970832039,4660951429247210675636591415067475419179824025432890008721744388071437562583544964784302350206121803071470760,4660951429247210675646539579786602654708412879313686342724917960452676363902364696868697367582397485377764690,568963797815954788285123646857900582379852775545864261259796890307292079740310241004802110553328957111635,1034939118681956910092221461076597696103546294370640963505703486227834801283027892298361978196,1034939118681956910096860027775025237026865539332241956614991770174023913352569979003866299733,1021393056021642627319727237764479684928686035841322402366060170855249974279239195555965044968425770827094,1034939119228428877768462961724596283138671646253159219231651490986387334599471784975671606615,1034939119228428877768462961727887292253314058337469157596766191996352806330738944702368824664,1034939119228428883196990275132467372646486500990760022810640770133704064468056022074551024985,1034939118681956910095092830201320494688577818164638363848678200583721512015181971134112447834,1229689317044178418901569206790417481293358047864015970797199614555683243956746450925716655383617390886235,9247959863779554453273151168357288632393030539321843781174627262542756854160932316870715478342664694024748381,8478221260242591007477289448277220705445175415650840925040393173971748370040421662083470613134686,1128900803646213905524171395745481189671997593631679238868996823281952685798907343393871392861954171321695,38182514108393149854814956872232758633921118699453653757264609758093716608880395205844688582646796729626640104800,38182514108394516986850146075858435563941238399375135636196030968863057708852615815010667184995254274133726444899,69453588563907305533253955160839172197935713857438434003231353746074554831850120257881295117411794276,9247955383469784289605601772041888671273639906698681482627930333419317026227322965510093570648539772947119461,1034939118681956910096197109616806985139766665641144905258405902363318243243006234559296683366,8367251914929296423375057750539819280802676619780371327819687870282403302369829244137318721919437636079041895,21353416372903246903675038765404304384125311821856207180952156000939916424440564518957656247092607733274333592806624327789179405808549224,126335341635981068126491877572826523891202836024719118347501136371678107059489376101842418,844785200010327008397545631858440101828759801244859452688471809494951156742138986741362594647070225424394192759407697838228417207877125378282351782963297791]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 91686656586825747534632402670154758913375305154582349546396949266336452898797301173488569690578647832422413807285296873634324855269530899703001791636478534565012399411356184818860961168697267796933397712894497326833130001444427688867684237518180336456857513080565898363098342527570938179354445945409494990116028746745506240282169460167652278667873153040515450945330657088537904200594658673075581911975355672594921403497082023426593942351091147398038078756191411519031592249690401411086605207519696589246303267219933641582002008067940680631881588391563845007567132136319711624634970536041939711280108902817035122897446891035055882678881272346683749783443764492736094699383509635055200743658651108971602279861390861684799431379039611731809942592455669292254381215061323420682265481329583979163095986306985476823506853479328318741156651265633821011160983489276013163281922047071131466475714445871923868909526341767819386667321834533163092165658209206109250079433041648869455804084510199530926373171314596126895300310092811585826872614031275910669704394716039371368666006825474796808659586970588310034142833055983601256121324337571197748516797779554396612517807822630084471019018246011236962894339955045086549645718496144087506480316201652190505073809698965350513918492422436121037444869883258509702365517385924058135510796201355219813260782857979479821982337172650721726814363954778711041620399801438395321690988394193356490575592730966820031695062546786179570097511798013500810409971341956633240039414094189555683536820066424275753200788789917529098945792481240653859044113601313550377884381517339673546043772785215523974910063507186677233626299898108604290359034067265779247164186035948035237675956221132514940296988824643748262204899152586934249682872780849309974753857477394903516362683641945967878761232531072193346569798000885343016896571112969499625045519251743312424064930353726741683554971916647470722843475073381781558731590894484907149577187077817495580846326141435903216451995033617818086546615969311706140725077651245208247055468190333364394897513314404632250877426748994705618980378644619161507525524914577541180748568978125965310656379902637202989532112195719130613206343372888560544498734029064779674040382431026185294950745962167202725696582565898275755982772988486961902058627672299227082943731572911250957878265792654308454414339252585822094595473230516964463546317905331965260133699827180204473944428092291914009043723018263644768934440764831057067439338593389821960061262379341880599754457656464953418855961158976448146142514906852254585039150089262610485963233123125407882816322274773868403883612242941544063072174613664690906150046326312377548015794657998099318698081626991230686569203195610121183113799256188628287204733030203646788150533885849138447146299285637457905472276717546456814111749515655359251505722609088490732894105803119514664012726879298975280644851542573390193869794178281028637349670072085727621929950572274)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [15421794633298470230284653024026675279687846194423720501384101584150520909290583211838,1034939118681956910093325983136542110260902831965474774109576630680940711707364799470886830079]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 602540438082076218465992019157905487513565128089846513280003626290750294990532446603729591312825148593999245605683063319720791616702968693057286703021114465573175728695355448544969444988692520440823639180512062543700275235732980125027142985040387960351123873167015092973856580901322379319266981620905356196747969740836197254552651345834454053490143503341707990463213932317170467629696064534827266085185381227123209049421457599910493728047493633839400102736752107510421065444376639092532179827909718850252560957765403164290211098638259990024216714502466235083646021818608382054239842059922187415212991016795352179381062856847179510377412576878798225054472534715467165786766485459526871353111996394733690439256483601983982442649233850608412758052109837840164964169925132530947115776657569316983989268057625499579009518777073344436116218449127473079790323311530536793551436663523320491065564379456637810754760678590470363920872516237249717057111516793299632524262933564078783985936770410691286664764031840958719879855928335747814981265469027850537763903321882508310044639866947601240321110660058026654169997559904912522580350411062498190879971966153085966194771224851382390808123242535463706576990732795452267005242407307098876936094616698481214589428372797568432539983645716879751382288631664709691652255004679706071376436775388665370664570382458539611175546599809265199639142332260754529663887578283783043800829312080963171217888523485298633388224588910525925214167420790785416537485110289890636699403177674081271010971667481898651962995722726287271975144242113231461140415426414181076269800840766520907517647751666128645754045380293502799152098374171374381786231957819347519869507378458153154834370983697899431237700276248929169924000853362264937410372043183027607720690491784930288042722306233918444673133515861980651131290454608447740789072947934089002916435155481168454385141726864376494978822782691228218250932522662178816595643007228347517746713611169845241481991206456830102118506706519750328777258875178927499076911504403816370553759251663010087945052176745992178836769466099682256180922105890157355342038878200761454110548927385776753482060951416536799078230702768311044017022426640621600288905304266149975146599732829991200783972017986038128198172946832408471358215141991031695972826371381353710531034711374576872880747635464082169867355887759396297184151871761289285597808621762232700414542683063885566474328520838481238062909789147584739846461517142640592721784623177108857228120897921411346002158743884233204161287843260819442049073148138423853020586323144404138712768446525480307152810541177560400760146726181845393602482927045351314143347449748044785366407233301114464602246871180284856981238811947922689483446279723871090246448)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [1882543290197567166782794558597006259727520273448182905889075581619104968266072067]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 4 s24 16384 (Replay.Compact.unpack 4 16384 109377738146166522164)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32568292187699478351564692955870146720021841157733370007291683769468445786120 := by
  have h := step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))))))))))) 16387
  rw [show get s25 16387 = 32568292187699478351564692955870146720021841157733370007291683769468445786120 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32568292187699478351564692955870146720021841157733370007291683769468445786120)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b12 : f 12 = true)
    (b13 : f 13 = true)
    (b20 : f 20 = true)
    (b22 : f 22 = true)
    (b38 : f 38 = true)
    (b48 : f 48 = true)
    (b49 : f 49 = true)
    (b61 : f 61 = true)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b120 : f 120 = false)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32568292187699478351564692955870146720021841157733370007291683769468445786120 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32568292187699478351564692955870146720021841157733370007291683769468445786120 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=25 ∨ z.val=27 ∨ z.val=41 ∨ z.val=45 ∨ z.val=77 ∨ z.val=97 ∨ z.val=99 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=173 ∨ z.val=224 ∨ z.val=227 ∨ z.val=240 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b12,b13,b20,b22,b38,b48,b49,b61,b63,b65,b76,b77,b86,b112,b113,b120,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1.H3 := by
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
  have b12 : total t p u 12 = true := by
    have eq : total t p u 12 = true ↔ (∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 11 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 11 (by decide)]
    exact eq.mpr (j8.mpr trivial)
  have b13 : total t p u 13 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 0) (portPin (p:=p) (d:=u) (t:=t) hp 12 0 (incl (by decide)) (by decide))
  have b20 : total t p u 20 = true := by
    have eq : total t p u 20 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact eq.mpr (j4.mpr trivial)
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b38 : total t p u 38 = true := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact eq.mpr (j6.mpr trivial)
  have b48 : total t p u 48 = true := by
    have eq : total t p u 48 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j7.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun z => j5.mp (eq.mp z))
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b120 : total t p u 120 = false := by
    have eq : total t p u 120 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j9.mp (eq.mp z))
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = false := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j0.mp (eq.mp z))
  exact block27 (total t p u) result b1 b9 b12 b13 b20 b22 b38 b48 b49 b61 b63 b65 b76 b77 b86 b112 b113 b120 b125 b127
