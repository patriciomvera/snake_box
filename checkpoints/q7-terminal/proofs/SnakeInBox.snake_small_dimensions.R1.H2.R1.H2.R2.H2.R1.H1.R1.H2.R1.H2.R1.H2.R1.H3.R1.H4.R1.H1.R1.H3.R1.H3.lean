import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (leaf 4268551))) (.fork (.fork (leaf 4276483) (leaf 4309251)) (.fork (leaf 4342019) (leaf 4366867)))) (.fork (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4243717)) (.fork (leaf 39033669476355) (leaf 39034206347267))) (.fork (.fork (leaf 648721082183211673325238550535) (leaf 4210951)) (.fork (leaf 4309255) (leaf 13745036271623))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 40133315338247) (leaf 40133852209159)) (.fork (leaf 13745036271621) (leaf 40133315338245))) (.fork (.fork (leaf 40133852209157) (leaf 40133852274697)) (.fork (leaf 44535120011273) (leaf 48933166587913)))) (.fork (.fork (.fork (leaf 14844413698051) (leaf 41233498071043)) (.fork (leaf 24740152582149) (leaf 24740957921293))) (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 25840603766799) (leaf 43432789811215))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 36, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 12, 36, 44] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 43433863553039) (leaf 668530540958600925356459376646)) (.fork (leaf 44535522664463) (leaf 61028197326863))) (.fork (.fork (leaf 4210959) (leaf 44531361898509)) (.fork (leaf 79716807745551) (leaf 79716807745545)))) (.fork (.fork (.fork (leaf 79717881618449) (leaf 79720029102097)) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360))) (.fork (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)) (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 40] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [16, 24, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [16, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 673463561658670717739598970888) (leaf 4227345)) (.fork (leaf 4260113) (leaf 4292881))) (.fork (.fork (leaf 4309265) (leaf 4342033)) (.fork (leaf 4374801) (leaf 46731190542357)))) (.fork (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (leaf 46732801122309))) (.fork (.fork (leaf 31339638366229) (leaf 48933971894293)) (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 42] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 47832447000599) (leaf 31339772583959)) (.fork (leaf 48934106112023) (leaf 31337759301653))) (.fork (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568)) (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580)))) (.fork (.fork (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048)) (.fork (leaf 35737953378329) (leaf 4227353))) (.fork (.fork (leaf 4260121) (leaf 4276505)) (.fork (leaf 4325657) (leaf 4342041))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 28] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4374809) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (leaf 4292891))) (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 703197093815532109814848192524) (leaf 4243741)))) (.fork (.fork (.fork (leaf 4292893) (leaf 18144022437905)) (.fork (leaf 18143888220177) (leaf 35736342732825))) (.fork (.fork (leaf 35736342700049) (leaf 54428443107331)) (.fork (leaf 29140078338053) (leaf 55528894341157))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30239724199943) (leaf 56628003266567)) (.fork (leaf 727958917284696616160911966214) (leaf 34638307647527))) (.fork (.fork (leaf 4358439) (leaf 32438747504683)) (.fork (leaf 95110776053797) (leaf 95110776053773)))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 95111849812005)) (.fork (leaf 95110776004621) (leaf 95115071037477))) (.fork (.fork (leaf 95111849811981) (leaf 95115071037453)) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 3, 51] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)) (.fork (leaf 35737416622125) (leaf 26941189365777))) (.fork (.fork (leaf 35737416605713) (leaf 98414008639539)) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141573763470884896788)))) (.fork (.fork (.fork (leaf 762625470141591779518863261716) (leaf 762625470141591779518863261732)) (.fork (leaf 4243765) (leaf 35737953558581))) (.fork (.fork (leaf 31339772813337) (leaf 35737953558553)) (.fork (leaf 35737953542169) (.fork (leaf 35737953443865) (leaf 772530199529286403885239795752)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 57, 89] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32, 20, 60, 92] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4276537) (leaf 35738222026797)) (.fork (leaf 35738221977645) (leaf 68723839311917))) (.fork (.fork (leaf 68723570810925) (leaf 68723570745373)) (.fork (leaf 35738356244535) (leaf 35738356244527)))) (.fork (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 69823350956079) (leaf 787387293610796814962434359326))) (.fork (.fork (leaf 4260159) (leaf 70922862583865)) (.fork (leaf 70922862583841) (leaf 792339658304644127970357018656))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147440)) (.fork (leaf 792339655980340863884071403552) (leaf 4227393))) (.fork (.fork (leaf 4260161) (leaf 4358465)) (.fork (leaf 4399639) (leaf 54430859288579)))) (.fork (.fork (.fork (leaf 54431396159491) (leaf 55531042054213)) (.fork (leaf 46734143692805) (leaf 48933972287557))) (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (leaf 56630687899719))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 47833655336967) (leaf 44535523123271)) (.fork (leaf 44535120453701) (leaf 812149115899509319876720754696))) (.fork (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)) (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208)))) (.fork (.fork (.fork (leaf 4227401) (leaf 4276553)) (.fork (leaf 4309321) (leaf 4391241))) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 4211019)) (.fork (leaf 827006209981051255601953816590) (leaf 827006209980988204657079271438))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4211023) (leaf 44535523123217)) (.fork (leaf 836910939368709852820780105746) (leaf 4325715))) (.fork (.fork (leaf 841863304062557166928214392852) (leaf 841863304062539150880236142612)) (.fork (leaf 841863304062557166928214507540) (leaf 841863303177095435342177665044)))) (.fork (.fork (.fork (leaf 68727329235029) (leaf 47834326425623)) (.fork (leaf 846815668756404478836625424406) (leaf 846815668756377456688769843222))) (.fork (.fork (leaf 846815667870933741150711365654) (leaf 4211031)) (.fork (leaf 48934106603593) (.fork (leaf 48934106603545) (leaf 48934106505241)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 46, 58, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 35, 11] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 48933972287513) (leaf 67626206978075)) (.fork (leaf 52232909905947) (leaf 52232909840411))) (.fork (.fork (leaf 68725718556701) (leaf 4366867)) (.fork (leaf 124801751244899) (leaf 876496006111077417330701516834)))) (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4309347) (leaf 4358499))) (.fork (.fork (leaf 61029808365607) (leaf 56631493189671)) (.fork (leaf 891386950410734484999266664488) (leaf 4276585))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 41, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 20, 116] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 67627415068771) (leaf 61030076637231)) (.fork (leaf 61029808201775) (leaf 906244044492249402425136169038))) (.fork (.fork (leaf 4260207) (leaf 4358511)) (.fork (leaf 4334095) (leaf 65428660183123)))) (.fork (.fork (.fork (leaf 68727329300565) (leaf 68727329169461)) (.fork (leaf 4301323) (leaf 68727732068443))) (.fork (.fork (leaf 137997098901619) (leaf 68727732002907)) (.fork (leaf 68727732002875) (.fork (leaf 137997098901611) (leaf 137997098901595)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 39, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 63, 39, 119] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 41] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 137997098901563) (leaf 70926889607277)) (.fork (leaf 70926889607261) (leaf 940910596906454227163330347068))) (.fork (.fork (leaf 4268551) (leaf 4235779)) (.fork (leaf 70927023841345) (leaf 74225961426947)))) (.fork (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4407683)) (.fork (leaf 4432411) (leaf 4440451))) (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (leaf 4538755))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4571523) (leaf 77524764762243)) (.fork (leaf 81922811273347) (leaf 108311090339971))) (.fork (.fork (leaf 108311895646339) (leaf 960700713901814876047806603268)) (.fork (leaf 4424069) (leaf 4440453)))) (.fork (.fork (.fork (leaf 4505989) (leaf 4538757)) (.fork (leaf 78624276406403) (leaf 83022322917507))) (.fork (.fork (leaf 91818415939715) (leaf 91818818592899)) (.fork (leaf 109411004637315) (.fork (leaf 92918464454791) (leaf 110512261111943)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 70] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 92918464454789) (leaf 110512261111941)) (.fork (leaf 110512261177481) (leaf 970605442699177659059233914888))) (.fork (.fork (leaf 4456841) (leaf 85221614641283)) (.fork (leaf 85221748859011) (leaf 94018647187587)))) (.fork (.fork (.fork (leaf 111610833232003) (leaf 95117487743109)) (.fork (leaf 112711552868493) (leaf 112711552835717))) (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (leaf 113810124972175))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062)) (.fork (leaf 985462536780692576485103419406) (leaf 985452865374135659451705769998))) (.fork (.fork (leaf 114912857825423) (leaf 131405532487823)) (.fork (leaf 4407695) (leaf 4456847)))) (.fork (.fork (.fork (leaf 4505999) (leaf 4571535)) (.fork (leaf 79724190703633) (leaf 88520417992721))) (.fork (.fork (leaf 114909770817673) (leaf 88520417943569)) (.fork (leaf 114908697010193) (leaf 990414902064898750246514917392))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)) (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576))) (.fork (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008)) (.fork (leaf 123709085196433) (leaf 4538769)))) (.fork (.fork (.fork (leaf 4571537) (leaf 85222151577731)) (.fork (leaf 85222285795459) (leaf 98416693764227))) (.fork (.fork (leaf 99516339626117) (leaf 1000319630567095617528907464724)) (.fork (leaf 1000309959160538700495509815316) (leaf 134704470073493))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 66, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 90, 10] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4473237) (leaf 4522389)) (.fork (leaf 1005271995260933923337441165334) (leaf 4456855))) (.fork (.fork (leaf 4522391) (leaf 4571543)) (.fork (leaf 87421711769627) (leaf 102815008776219)))) (.fork (.fork (.fork (leaf 120407194820635) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (leaf 4440475))) (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4571547) (.fork (leaf 88521223397525) (leaf 121506840682651)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 88521357615255) (leaf 88521357615247)) (.fork (leaf 87421577519247) (leaf 105014032031887))) (.fork (.fork (leaf 122606218076303) (leaf 1025081454921766890906921844766)) (.fork (leaf 4571551) (leaf 123705863954577)))) (.fork (.fork (.fork (leaf 123708011454623) (leaf 123705863938193)) (.fork (leaf 123708011454621) (leaf 123708011454609))) (.fork (.fork (leaf 1030024147065341137164166103072) (leaf 141302345244833)) (.fork (leaf 4538785) (leaf 124805644050563))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 14 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (leaf 99517413531813))) (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 100617059377319) (leaf 96218610196615)))) (.fork (.fork (.fork (leaf 127005338443943) (leaf 100616656707719)) (.fork (leaf 127005875314855) (leaf 127004935774343))) (.fork (.fork (leaf 1044890913106887354177939357734) (leaf 101717107876007)) (.fork (leaf 4456871) (leaf 4555175))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4571559) (leaf 128104984289447)) (.fork (leaf 128104447402121) (leaf 128105521160329))) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792)) (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072)))) (.fork (.fork (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)) (.fork (leaf 136904835539113) (leaf 4424105))) (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4506025) (leaf 4571561))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 116] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [84, 92, 116, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 129204361732267) (leaf 1054795642494563965795006758954)) (.fork (leaf 4489643) (leaf 97318390292525))) (.fork (.fork (leaf 95119232770093) (leaf 103915460059181)) (.fork (leaf 95119232573485) (leaf 130303739125805)))) (.fork (.fork (.fork (leaf 97318390243373) (leaf 103915728511021)) (.fork (leaf 97318390046765) (leaf 130304007577645))) (.fork (.fork (leaf 103915460010029) (leaf 95118829920301)) (.fork (leaf 130303739076653) (.fork (leaf 103915459813421) (leaf 130304812884013)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172)) (.fork (leaf 4424109) (leaf 4440493))) (.fork (.fork (leaf 4571565) (leaf 105015105871919)) (.fork (leaf 131404458745999) (leaf 1064700371882245078263190896686)))) (.fork (.fork (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)) (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326))) (.fork (.fork (leaf 1064700371882249584611865968782) (leaf 4407727)) (.fork (leaf 4571567) (leaf 97318524526761))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106114751783085) (leaf 97318524526737)) (.fork (leaf 132503030849709) (leaf 106114751766697))) (.fork (.fork (leaf 97318390276241) (leaf 132503030833321)) (.fork (leaf 106114751766673) (leaf 132504104607917)))) (.fork (.fork (.fork (leaf 132503030833297) (leaf 102816619602099)) (.fork (leaf 133602945179827) (leaf 1074605100974805312646807699506))) (.fork (.fork (leaf 4555187) (leaf 134702859460787)) (.fork (leaf 134702322573461) (leaf 134702859460757))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 122] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 122] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465521065160616904392756)) (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004))) (.fork (.fork (leaf 1079540540559590555808458506292) (leaf 136905640845493)) (.fork (leaf 4473269) (leaf 105015642841255)))) (.fork (.fork (.fork (leaf 105015642841239) (leaf 135802505322663)) (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830141125496230477217846))) (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 1084509830362490931464203714614)) (.fork (leaf 4571575) (leaf 106115288719541))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 83, 123] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 101717107974313) (leaf 136901614297269)) (.fork (leaf 106115288719529) (leaf 136902151184567))) (.fork (.fork (leaf 136901614297257) (leaf 106115288703145)) (.fork (leaf 136902151184565) (leaf 136901614280873)))) (.fork (.fork (.fork (leaf 136902151184553) (leaf 105015911276699)) (.fork (leaf 105015911211163) (leaf 138001528610971))) (.fork (.fork (leaf 138001260109979) (leaf 106115557187757)) (.fork (leaf 103916399665325) (.fork (leaf 106115557138605) (leaf 106115557073053)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 89, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 85, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139101174472877) (leaf 103915996946589)) (.fork (leaf 106115691405495) (leaf 106115691405487))) (.fork (.fork (leaf 140200686117051) (leaf 106115691372719)) (.fork (leaf 106115691372703) (leaf 140200686117047)))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200686117023) (leaf 140200551866551))) (.fork (.fork (leaf 140200551866543) (leaf 140200551833775)) (.fork (leaf 140200551833759) (leaf 140200551768223))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 87, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 141304358510783) (leaf 1109271653573446052925511303232)) (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776))) (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760)) (.fork (leaf 1109252612881106658073752371264) (leaf 4424129)))) (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4571585) (leaf 4596271))) (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 117111747289221)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1119166712108022117865006071876) (leaf 121510330736837)) (.fork (leaf 4424133) (leaf 4473285))) (.fork (.fork (leaf 4587973) (leaf 127008023109831)) (.fork (leaf 1124119076801860423673539772486) (leaf 1124119076506712518494186946630)))) (.fork (.fork (.fork (leaf 4407751) (leaf 4587975)) (.fork (leaf 128106595131529) (leaf 120410416455883))) (.fork (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682)) (.fork (leaf 114912858317003) (leaf 4407755))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 115] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 116, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4506059) (leaf 4587979)) (.fork (leaf 130306960629957) (leaf 1138976170883411369896294056012))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)) (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372)))) (.fork (.fork (.fork (leaf 1138976170883411369896697167948) (leaf 123709890896077)) (.fork (leaf 4440525) (leaf 131405532717199))) (.fork (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535060736335292688089166)) (.fork (leaf 1143923699357457876775989264462) (.fork (leaf 1143928535577249675705230868558) (leaf 132507191877839)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 118] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 119, 71] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140203773386959) (leaf 4407759)) (.fork (leaf 4456911) (leaf 123709085573325))) (.fork (.fork (leaf 132505178595533) (leaf 114912858316945)) (.fork (leaf 132506252353743) (leaf 123709085573265)))) (.fork (.fork (.fork (leaf 132505178595473) (leaf 114912724066449)) (.fork (leaf 132506252353741) (leaf 123709085556881))) (.fork (.fork (leaf 132505178579089) (leaf 132506252353681)) (.fork (leaf 1153833264669805403740172337234) (leaf 1153833264669796396540917596242))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 111, 119, 127] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 119311441764563) (leaf 4407763)) (.fork (leaf 4522451) (leaf 1158785629363652716749034520660))) (.fork (.fork (leaf 123709890961621) (leaf 136905641107669)) (.fork (leaf 4473301) (leaf 135804653068499)))) (.fork (.fork (.fork (leaf 135804653068375) (leaf 1163737994057486516208356474966)) (.fork (leaf 1163737994057491022556762914902) (leaf 1163737994057491022557568221270))) (.fork (.fork (leaf 123710025179351) (leaf 4522455)) (.fork (leaf 123709622509781) (leaf 136903762043093))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136904298930391) (leaf 136904298930389)) (.fork (leaf 136904298930377) (leaf 1168690358493065901385463300184))) (.fork (.fork (leaf 4456921) (leaf 121510733373595)) (.fork (leaf 138003542139035) (leaf 122610245066907)))) (.fork (.fork (.fork (leaf 122610245001371) (leaf 138003407790235)) (.fork (leaf 123709890978005) (leaf 123709890977997))) (.fork (.fork (leaf 123709890928845) (leaf 123709890928797)) (.fork (leaf 139103322218701) (leaf 123709890863261))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100, 124, 76, 44] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 105, 77] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1178595087880760525202285363292) (leaf 4587997)) (.fork (leaf 123710025195735) (leaf 123710025195727))) (.fork (.fork (leaf 140202833862875) (leaf 123710025162959)) (.fork (leaf 140202833862871) (leaf 140202833862863)))) (.fork (.fork (.fork (leaf 140202833862815) (leaf 140202699612367)) (.fork (leaf 140202699579599) (leaf 140202699579551))) (.fork (.fork (leaf 141304358772959) (leaf 123710025212065)) (.fork (leaf 123710025179297) (.fork (leaf 123709890961569) (leaf 123709890896033)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 103, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [111, 112, 127, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 80] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 80] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 104, 80] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952)) (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416))) (.fork (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632)) (.fork (leaf 4424161) (leaf 4456929)))) (.fork (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (leaf 4563499))) (.fork (.fork (leaf 4588001) (leaf 127008962797667)) (.fork (leaf 133606166782051) (leaf 127008828317795))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 127008828055651) (leaf 1193447346517305449837751713954)) (.fork (leaf 4407779) (leaf 4440547))) (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (leaf 4588003)))) (.fork (.fork (.fork (leaf 134705812644067) (leaf 128108474425541)) (.fork (leaf 134705544192197) (leaf 135805324288227))) (.fork (.fork (leaf 135805726941411) (leaf 131407143526567)) (.fork (leaf 135805190037671) (leaf 127008828350631))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132506789404841) (leaf 136904835915945)) (.fork (leaf 132506789388457) (leaf 136904835899561))) (.fork (.fork (leaf 136905372803273) (leaf 136905372803241)) (.fork (leaf 132506789159081) (leaf 136904835670185)))) (.fork (.fork (.fork (leaf 130307900334283) (leaf 138004750229731)) (.fork (leaf 131407411962059) (leaf 138004481728715))) (.fork (.fork (leaf 138004481728683) (leaf 129207851638955)) (.fork (leaf 132507057873069) (leaf 130307900154029))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 101, 85] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132507057823917) (leaf 132507057627309)) (.fork (leaf 130307497500845) (leaf 140203907735787))) (.fork (.fork (leaf 132507192090831) (leaf 132507192090799)) (.fork (leaf 140203907735783) (leaf 132507192058063)))) (.fork (.fork (.fork (leaf 140203907735759) (leaf 140203907735727)) (.fork (leaf 132507191861423) (leaf 140203773485263))) (.fork (.fork (leaf 140203773485231) (leaf 140203773452495)) (.fork (leaf 140203773452463) (.fork (leaf 140203773255855) (leaf 1223157303181730225354450518126)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 127, 103] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 127, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 103, 87, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 141304358904047) (leaf 4588015)) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064))) (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)))) (.fork (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (leaf 4506097))) (.fork (.fork (leaf 4530727) (leaf 4555249)) (.fork (leaf 4588017) (leaf 135806129692899))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [119, 120, 127, 128] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 134706483716275) (leaf 138005287166179)) (.fork (leaf 135805995344083) (leaf 138005018599603))) (.fork (.fork (leaf 136905641320661) (leaf 136905641320629)) (.fork (leaf 136905641205973) (leaf 136905641205941)))) (.fork (.fork (.fork (leaf 136905641074869) (leaf 1238016210652010589123188785268)) (.fork (leaf 4424181) (leaf 4473333))) (.fork (.fork (leaf 140204444672243) (leaf 136905775538391)) (.fork (leaf 136905775538359) (leaf 140204444672231))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 114, 106, 90, 58] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140204444672215) (leaf 140204444672183)) (.fork (leaf 136905775440055) (leaf 136905775308983))) (.fork (.fork (leaf 140204310421687) (leaf 140204310323415)) (.fork (leaf 140204310192311) (leaf 136905775554793)))) (.fork (.fork (.fork (leaf 136905775456473) (leaf 136905641238745)) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928))) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)) (.fork (leaf 1247920940039705221737177874552) (leaf 4424185))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 108] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4473337) (leaf 4497955)) (.fork (leaf 4522489) (leaf 4555257))) (.fork (.fork (leaf 4588025) (leaf 140204713140347)) (.fork (leaf 140204578857179) (leaf 140204578857147)))) (.fork (.fork (.fork (leaf 140204578857083) (leaf 140204578791643)) (.fork (leaf 140204578791611) (leaf 140204578791547))) (.fork (.fork (leaf 140204578660475) (leaf 140204578398331)) (.fork (leaf 4465183) (.fork (leaf 140204310388959) (leaf 140204310257855)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 93] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 119, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 111, 95] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140203773386943) (leaf 1262776220732490710621275799678)) (.fork (leaf 4407807) (leaf 4432411))) (.fork (.fork (leaf 4522495) (leaf 141304358969585)) (.fork (leaf 141304358969569) (leaf 141304358969537)))) (.fork (.fork (.fork (leaf 141304358904033) (leaf 141304358904001)) (.fork (leaf 141304358772929) (leaf 141304224555201))) (.fork (.fork (leaf 141303956250849) (leaf 141303956250817)) (.fork (leaf 141303956119745) (leaf 141303419248833))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [119, 111, 95] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (leaf 1171471))) (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (leaf 1302559)))) (.fork (.fork (.fork (leaf 1318945) (leaf 1351717)) (.fork (leaf 1368103) (leaf 1384489))) (.fork (.fork (leaf 1400875) (leaf 1515577)) (.fork (leaf 1564735) (.fork (leaf 1581121) (leaf 1613893)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 13 (by decide)),(Wedge.Fifth.gone h fit 14 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 15 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 19 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 20 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 30 (by decide)),⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1630279) (leaf 1646665)) (.fork (leaf 1663051) (leaf 1695823))) (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1777753) (leaf 1810525)))) (.fork (.fork (.fork (leaf 1826911) (leaf 1843297)) (.fork (leaf 1908841) (leaf 1957999))) (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2072701) (leaf 2089087))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 35 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 47 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 61 (by decide)),(Wedge.Fifth.gone h fit 62 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2105473) (leaf 137998441078801)) (.fork (leaf 98418035154991) (leaf 99517546799151))) (.fork (.fork (leaf 138000722780211) (leaf 138000856997941)) (.fork (leaf 138000991215671) (leaf 9664815120)))) (.fork (.fork (.fork (leaf 11678081070) (leaf 13691347020)) (.fork (leaf 16107044875) (leaf 16107266160))) (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 9866182672) (.fork (leaf 112159850332176) (leaf 131951059927056)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 7 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 22 24 (by decide)),(uniqueC h sub rfl (by decide) 22 25 (by decide))⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 24 60 (by decide)),(uniqueC h sub rfl (by decide) 25 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 26 60 (by decide)),(jointC h 4 1 7 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 4 1 22 0 (by decide)),(jointC h 4 1 37 0 (by decide))⟩,⟨(jointC h 4 0 55 0 (by decide)),(jointC h 4 1 55 0 (by decide))⟩⟩,⟨⟨(jointC h 4 0 59 0 (by decide)),(jointC h 4 1 59 0 (by decide))⟩,⟨(jointC h 7 0 8 1 (by decide)),⟨(jointC h 7 0 37 0 (by decide)),(jointC h 7 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136349106503696) (leaf 10201751576)) (.fork (leaf 11678146606) (leaf 12080799796))) (.fork (.fork (leaf 12215017526) (leaf 12886106176)) (.fork (leaf 13691412556) (leaf 16107331696)))) (.fork (.fork (.fork (leaf 16644202616) (leaf 112160387203096)) (.fork (leaf 131951596797976) (leaf 136349643374616))) (.fork (.fork (leaf 11678277678) (leaf 13691543628)) (.fork (leaf 16107044899) (leaf 16107462768))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 59 0 (by decide)),(jointC h 8 1 11 0 (by decide))⟩,⟨(jointC h 8 1 22 0 (by decide)),(jointC h 8 1 25 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 26 0 (by decide)),(jointC h 8 1 31 0 (by decide))⟩,⟨(jointC h 8 1 37 0 (by decide)),(jointC h 8 1 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 8 1 59 0 (by decide)),(jointC h 11 0 37 0 (by decide))⟩,⟨(jointC h 11 0 55 0 (by decide)),(jointC h 11 0 59 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 22 0 (by decide)),(jointC h 16 1 37 0 (by decide))⟩,⟨(jointC h 16 0 55 0 (by decide)),(jointC h 16 1 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 16643981347) (leaf 16644333688)) (.fork (leaf 105564793733166) (leaf 13087653934))) (.fork (.fork (leaf 112161863598126) (leaf 131953073193006)) (.fork (leaf 136351119769646) (leaf 105565196386356)))) (.fork (.fork (.fork (leaf 112162266251316) (leaf 131953475846196)) (.fork (leaf 136351522422836) (leaf 112162400469046))) (.fork (.fork (leaf 113261912113206) (leaf 131953610063926)) (.fork (leaf 136351656640566) (leaf 112163071557696))))) :=
  ⟨⟨⟨⟨(jointC h 16 0 59 0 (by decide)),(jointC h 16 1 59 0 (by decide))⟩,⟨(jointC h 22 0 31 0 (by decide)),(jointC h 22 0 32 1 (by decide))⟩⟩,⟨⟨(jointC h 22 0 37 0 (by decide)),(jointC h 22 0 55 0 (by decide))⟩,⟨(jointC h 22 0 59 0 (by decide)),(jointC h 25 0 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 25 0 37 0 (by decide)),(jointC h 25 0 55 0 (by decide))⟩,⟨(jointC h 25 0 59 0 (by decide)),(jointC h 26 0 37 0 (by decide))⟩⟩,⟨⟨(jointC h 26 0 38 0 (by decide)),(jointC h 26 0 55 0 (by decide))⟩,⟨(jointC h 26 0 59 0 (by decide)),(jointC h 31 0 37 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131954281152576) (leaf 136352327729216)) (.fork (leaf 13691805772) (leaf 16107044931))) (.fork (.fork (leaf 16107724912) (leaf 16643981379)) (.fork (leaf 16644595832) (leaf 113263388508236)))) (.fork (.fork (.fork (leaf 116561923440716) (leaf 117661435084876)) (.fork (leaf 131955086458956) (leaf 136353133035596))) (.fork (.fork (leaf 131955220676686) (leaf 136353267253326)) (.fork (leaf 131955623329876) (leaf 136353669906516))))) :=
  ⟨⟨⟨⟨(jointC h 31 0 55 0 (by decide)),(jointC h 31 0 59 0 (by decide))⟩,⟨(jointC h 32 1 37 0 (by decide)),(jointC h 32 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 32 1 55 0 (by decide)),(jointC h 32 0 59 0 (by decide))⟩,⟨(jointC h 32 1 59 0 (by decide)),(jointC h 37 0 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 37 0 41 0 (by decide)),(jointC h 37 0 42 0 (by decide))⟩,⟨(jointC h 37 0 55 0 (by decide)),(jointC h 37 0 59 0 (by decide))⟩⟩,⟨⟨(jointC h 38 0 55 0 (by decide)),(jointC h 38 0 59 0 (by decide))⟩,⟨(jointC h 41 0 55 0 (by decide)),(jointC h 41 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131955757547606) (leaf 136353804124246)) (.fork (leaf 136355548954736) (leaf 2236427))) (.fork (.fork (leaf 2236555) (leaf 2301963)) (.fork (leaf 2629643) (leaf 2629771)))) (.fork (.fork (.fork (leaf 2695179) (leaf 2695307)) (.fork (leaf 3285131) (leaf 3481611))) (.fork (.fork (leaf 3481739) (leaf 3940491)) (.fork (leaf 4071435) (.fork (leaf 4071563) (leaf 4137099)))))) :=
  ⟨⟨⟨⟨(jointC h 42 0 55 0 (by decide)),(jointC h 42 0 59 0 (by decide))⟩,⟨(jointC h 55 0 59 0 (by decide)),(endpointC h 4 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 7 0 (by decide)),(endpointC h 4 0 11 0 (by decide))⟩,⟨(endpointC h 4 0 31 0 (by decide)),(endpointC h 4 1 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 4 0 35 0 (by decide)),(endpointC h 4 1 35 0 (by decide))⟩,⟨(endpointC h 4 1 7 1 (by decide)),(endpointC h 4 0 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 19 1 (by decide)),(endpointC h 4 1 47 1 (by decide))⟩,⟨(endpointC h 4 0 55 1 (by decide)),⟨(endpointC h 4 1 55 1 (by decide)),(endpointC h 4 1 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33354285072) (leaf 2236563)) (.fork (leaf 2629779) (leaf 3530899))) (.fork (.fork (leaf 3580051) (leaf 3596435)) (.fork (leaf 4071571) (leaf 33354350616)))) (.fork (.fork (.fork (leaf 2236451) (leaf 2236579)) (.fork (leaf 2301987) (leaf 2629667))) (.fork (.fork (leaf 2629795) (leaf 2695203)) (.fork (leaf 2695331) (leaf 3481635))))) :=
  ⟨⟨⟨⟨(endpointC h 7 0 55 1 (by decide)),(endpointC h 8 1 7 0 (by decide))⟩,⟨(endpointC h 8 1 31 0 (by decide)),(endpointC h 8 1 22 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 8 1 26 1 (by decide))⟩,⟨(endpointC h 8 1 55 1 (by decide)),(endpointC h 11 0 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 7 0 (by decide)),(endpointC h 16 1 7 0 (by decide))⟩,⟨(endpointC h 16 0 11 0 (by decide)),(endpointC h 16 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 31 0 (by decide)),(endpointC h 16 0 35 0 (by decide))⟩,⟨(endpointC h 16 1 35 0 (by decide)),(endpointC h 16 0 19 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3481763) (leaf 3678243)) (.fork (leaf 3678371) (leaf 3940515))) (.fork (.fork (leaf 4071587) (leaf 18322145326)) (.fork (leaf 21543370798) (leaf 22080241710)))) (.fork (.fork (.fork (leaf 30133305390) (leaf 33354530862)) (.fork (leaf 18322194484) (leaf 21543419956))) (.fork (.fork (leaf 22080290868) (leaf 28522741812)) (.fork (leaf 33354580020) (leaf 18322210870))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 19 1 (by decide)),(endpointC h 16 0 31 1 (by decide))⟩,⟨(endpointC h 16 1 31 1 (by decide)),(endpointC h 16 1 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 55 1 (by decide)),(endpointC h 22 0 7 0 (by decide))⟩,⟨(endpointC h 22 0 31 0 (by decide)),(endpointC h 22 0 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 31 1 (by decide)),(endpointC h 22 0 55 1 (by decide))⟩,⟨(endpointC h 25 0 7 0 (by decide)),(endpointC h 25 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 35 0 (by decide)),(endpointC h 25 0 19 1 (by decide))⟩,⟨(endpointC h 25 0 55 1 (by decide)),(endpointC h 26 0 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21543436342) (leaf 22080307254)) (.fork (leaf 33354596406) (leaf 18322292800))) (.fork (.fork (leaf 20335558720) (leaf 21543518272)) (.fork (leaf 22080389184) (leaf 33354678336)))) (.fork (.fork (.fork (leaf 2236483) (leaf 2236611)) (.fork (leaf 2302019) (leaf 2629699))) (.fork (.fork (leaf 2629827) (leaf 2695235)) (.fork (leaf 2695363) (leaf 3481667))))) :=
  ⟨⟨⟨⟨(endpointC h 26 0 31 0 (by decide)),(endpointC h 26 0 35 0 (by decide))⟩,⟨(endpointC h 26 0 55 1 (by decide)),(endpointC h 31 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 22 0 (by decide)),(endpointC h 31 0 31 0 (by decide))⟩,⟨(endpointC h 31 0 35 0 (by decide)),(endpointC h 31 0 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 7 0 (by decide)),(endpointC h 32 1 7 0 (by decide))⟩,⟨(endpointC h 32 0 11 0 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 31 0 (by decide)),(endpointC h 32 0 35 0 (by decide))⟩,⟨(endpointC h 32 1 35 0 (by decide)),(endpointC h 32 0 19 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3678403) (leaf 3776707)) (.fork (leaf 3940547) (leaf 4071491))) (.fork (.fork (leaf 4071619) (leaf 18322391116)) (.fork (leaf 18859262028) (leaf 20335657036)))) (.fork (.fork (.fork (leaf 20738310220) (leaf 21543616588)) (.fork (leaf 22080487500) (leaf 26912325708))) (.fork (.fork (leaf 28522938444) (leaf 28925591628)) (.fork (leaf 29328244812) (.fork (leaf 29462462540) (leaf 30133551180)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 31 1 (by decide)),(endpointC h 32 1 37 1 (by decide))⟩,⟨(endpointC h 32 1 47 1 (by decide)),(endpointC h 32 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 55 1 (by decide)),(endpointC h 37 0 7 0 (by decide))⟩,⟨(endpointC h 37 0 11 0 (by decide)),(endpointC h 37 0 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 37 0 25 0 (by decide)),(endpointC h 37 0 31 0 (by decide))⟩,⟨(endpointC h 37 0 35 0 (by decide)),(endpointC h 37 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 19 1 (by decide)),(endpointC h 37 0 22 1 (by decide))⟩,⟨(endpointC h 37 0 25 1 (by decide)),⟨(endpointC h 37 0 26 1 (by decide)),(endpointC h 37 0 31 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 32281034828) (leaf 33354776652)) (.fork (leaf 33891647564) (leaf 34294300748))) (.fork (.fork (leaf 18322407502) (leaf 22080503886)) (.fork (leaf 33354793038) (leaf 18322456660)))) (.fork (.fork (.fork (leaf 21543682132) (leaf 28523003988)) (.fork (leaf 30133616724) (leaf 33354842196))) (.fork (.fork (leaf 18322473046) (leaf 21543698518)) (.fork (leaf 22080569430) (leaf 33354858582))))) :=
  ⟨⟨⟨⟨(endpointC h 37 0 47 1 (by decide)),(endpointC h 37 0 55 1 (by decide))⟩,⟨(endpointC h 37 0 59 1 (by decide)),(endpointC h 37 0 62 1 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 7 0 (by decide)),(endpointC h 38 0 35 0 (by decide))⟩,⟨(endpointC h 38 0 55 1 (by decide)),(endpointC h 41 0 7 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 31 0 (by decide)),(endpointC h 41 0 19 1 (by decide))⟩,⟨(endpointC h 41 0 31 1 (by decide)),(endpointC h 41 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 42 0 7 0 (by decide)),(endpointC h 42 0 31 0 (by decide))⟩,⟨(endpointC h 42 0 35 0 (by decide)),(endpointC h 42 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18322686064) (leaf 18859556976)) (.fork (leaf 20335951984) (leaf 20738605168))) (.fork (.fork (leaf 21543911536) (leaf 22080782448)) (.fork (leaf 22886088816) (leaf 23020306544)))) (.fork (.fork (.fork (leaf 25570443376) (leaf 26912620656)) (.fork (leaf 28523233392) (leaf 28791668848))) (.fork (.fork (leaf 28925886576) (leaf 29328539760)) (.fork (leaf 29462757488) (leaf 30133846128))))) :=
  ⟨⟨⟨⟨(endpointC h 55 0 7 0 (by decide)),(endpointC h 55 0 11 0 (by decide))⟩,⟨(endpointC h 55 0 22 0 (by decide)),(endpointC h 55 0 25 0 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 31 0 (by decide)),(endpointC h 55 0 35 0 (by decide))⟩,⟨(endpointC h 55 0 41 0 (by decide)),(endpointC h 55 0 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 61 0 (by decide)),(endpointC h 55 0 7 1 (by decide))⟩,⟨(endpointC h 55 0 19 1 (by decide)),(endpointC h 55 0 21 1 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 22 1 (by decide)),(endpointC h 55 0 25 1 (by decide))⟩,⟨(endpointC h 55 0 26 1 (by decide)),(endpointC h 55 0 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30939152496) (leaf 31073370224)) (.fork (leaf 31610241136) (leaf 32281329776))) (.fork (.fork (leaf 33355071600) (leaf 33891942512)) (.fork (leaf 34294595696) (leaf 18322751608)))) (.fork (.fork (.fork (leaf 18859622520) (leaf 20336017528)) (.fork (leaf 20738670712) (leaf 21543977080))) (.fork (.fork (leaf 22080847992) (leaf 26912686200)) (.fork (leaf 28523298936) (leaf 28925952120))))) :=
  ⟨⟨⟨⟨(endpointC h 55 0 37 1 (by decide)),(endpointC h 55 0 38 1 (by decide))⟩,⟨(endpointC h 55 0 42 1 (by decide)),(endpointC h 55 0 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 55 1 (by decide)),(endpointC h 55 0 59 1 (by decide))⟩,⟨(endpointC h 55 0 62 1 (by decide)),(endpointC h 59 0 7 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 59 0 11 0 (by decide)),(endpointC h 59 0 22 0 (by decide))⟩,⟨(endpointC h 59 0 25 0 (by decide)),(endpointC h 59 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 59 0 35 0 (by decide)),(endpointC h 59 0 7 1 (by decide))⟩,⟨(endpointC h 59 0 19 1 (by decide)),(endpointC h 59 0 22 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30133911672) (leaf 30939218040)) (.fork (leaf 32281395320) (leaf 33355137144))) (.fork (.fork (leaf 46843117578) (leaf 8176315)) (.fork (leaf 8471527) (leaf 47111585806)))) (.fork (.fork (.fork (leaf 71949181631) (leaf 9077809)) (.fork (leaf 47380054034) (leaf 76915843779))) (.fork (.fork (leaf 9684091) (leaf 47648522262)) (.fork (leaf 81882505927) (.fork (leaf 10290373) (leaf 10585321)))))) :=
  ⟨⟨⟨⟨(endpointC h 59 0 31 1 (by decide)),(endpointC h 59 0 37 1 (by decide))⟩,⟨(endpointC h 59 0 47 1 (by decide)),(endpointC h 59 0 55 1 (by decide))⟩⟩,⟨⟨(missingC h 4 (by decide)),(Wedge.Glued.firstC (counters (t:=t) (p:=p) (d:=d)) 4 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 5 1 (by decide) (by decide)),(missingC h 6 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 6 2 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 7 2 (by decide) (by decide))⟩,⟨(missingC h 8 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 8 3 (by decide))⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 9 3 (by decide) (by decide)),(missingC h 10 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 10 4 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 11 4 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 12 4 (by decide) (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 48051224604) (leaf 89265382093)) (.fork (leaf 11191603) (leaf 48319692832))) (.fork (.fork (leaf 94232044241) (leaf 48453926946)) (.fork (leaf 96782492371) (leaf 48588161060)))) (.fork (.fork (.fork (leaf 99332940501) (leaf 12420553)) (.fork (leaf 12715501) (leaf 48990863402))) (.fork (.fork (leaf 106715816667) (leaf 13321783)) (.fork (leaf 13616731) (leaf 13911679))))) :=
  ⟨⟨⟨⟨(missingC h 13 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 13 5 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 14 5 (by decide) (by decide)),(missingC h 15 (by decide))⟩⟩,⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 15 6 (by decide)),(missingC h 16 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 16 7 (by decide)),(missingC h 17 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 17 8 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 18 8 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 19 8 (by decide) (by decide)),(missingC h 20 (by decide))⟩⟩,⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 20 9 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 21 9 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 22 9 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 23 9 (by decide) (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 14206627) (leaf 14501575)) (.fork (leaf 14796523) (leaf 15091471))) (.fork (.fork (leaf 50064736314) (leaf 126179762923)) (.fork (leaf 50198970428) (leaf 128730211053)))) (.fork (.fork (.fork (leaf 16009087) (leaf 16304035)) (.fork (leaf 50601672770) (leaf 136113087219))) (.fork (.fork (leaf 50735906884) (leaf 138663535349)) (.fork (leaf 17221651) (.fork (leaf 17516599) (leaf 17811547)))))) :=
  ⟨⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 24 9 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 25 9 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 26 9 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 27 9 (by decide) (by decide))⟩⟩,⟨⟨(missingC h 28 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 28 10 (by decide))⟩,⟨(missingC h 29 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 29 11 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 30 11 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 31 11 (by decide) (by decide))⟩,⟨(missingC h 32 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 32 12 (by decide))⟩⟩,⟨⟨(missingC h 33 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 33 13 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 34 13 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 35 13 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 36 13 (by decide) (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18106495) (leaf 18401443)) (.fork (leaf 18696391) (leaf 18991339))) (.fork (.fork (leaf 19286287) (leaf 19581235)) (.fork (leaf 19876183) (leaf 52212482138)))) (.fork (.fork (.fork (leaf 165376123659) (leaf 20482465)) (.fork (leaf 20777413) (leaf 21072361))) (.fork (.fork (leaf 21367309) (leaf 21662257)) (.fork (leaf 21957205) (leaf 22252153))))) :=
  ⟨⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 37 13 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 38 13 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 39 13 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 40 13 (by decide) (by decide))⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 41 13 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 42 13 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 43 13 (by decide) (by decide)),(missingC h 44 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 44 14 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 45 14 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 46 14 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 47 14 (by decide) (by decide))⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 48 14 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 49 14 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 50 14 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 51 14 (by decide) (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53286355050) (leaf 184840069915)) (.fork (leaf 53420589164) (leaf 187390518045))) (.fork (.fork (leaf 23169769) (leaf 53689057392)) (.fork (leaf 192357180193) (leaf 53823291506)))) (.fork (.fork (.fork (leaf 194907628323) (leaf 24087385)) (.fork (leaf 24382333) (leaf 24677281))) (.fork (.fork (leaf 24972229) (leaf 25267177)) (.fork (leaf 25562125) (.fork (leaf 25857073) (leaf 3157)))))) :=
  ⟨⟨⟨⟨(missingC h 52 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 52 15 (by decide))⟩,⟨(missingC h 53 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 53 16 (by decide))⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 54 16 (by decide) (by decide)),(missingC h 55 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 55 17 (by decide)),(missingC h 56 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 56 18 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 57 18 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 58 18 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 59 18 (by decide) (by decide))⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 60 18 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 61 18 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 62 18 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 63 18 (by decide) (by decide)),(Wedge.Glued.capC h.sh (counters (t:=t) (p:=p) (d:=d)))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (leaf 4268551))) (.fork (.fork (leaf 4276483) (leaf 4309251)) (.fork (leaf 4342019) (leaf 4366867)))) (.fork (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4243717)) (.fork (leaf 39033669476355) (leaf 39034206347267))) (.fork (.fork (leaf 648721082183211673325238550535) (leaf 4210951)) (.fork (leaf 4309255) (leaf 13745036271623))))) (.fork (.fork (.fork (.fork (leaf 40133315338247) (leaf 40133852209159)) (.fork (leaf 13745036271621) (leaf 40133315338245))) (.fork (.fork (leaf 40133852209157) (leaf 40133852274697)) (.fork (leaf 44535120011273) (leaf 48933166587913)))) (.fork (.fork (.fork (leaf 14844413698051) (leaf 41233498071043)) (.fork (leaf 24740152582149) (leaf 24740957921293))) (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 25840603766799) (leaf 43432789811215)))))) (.fork (.fork (.fork (.fork (.fork (leaf 43433863553039) (leaf 668530540958600925356459376646)) (.fork (leaf 44535522664463) (leaf 61028197326863))) (.fork (.fork (leaf 4210959) (leaf 44531361898509)) (.fork (leaf 79716807745551) (leaf 79716807745545)))) (.fork (.fork (.fork (leaf 79717881618449) (leaf 79720029102097)) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360))) (.fork (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)) (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704))))) (.fork (.fork (.fork (.fork (leaf 673463561658670717739598970888) (leaf 4227345)) (.fork (leaf 4260113) (leaf 4292881))) (.fork (.fork (leaf 4309265) (leaf 4342033)) (.fork (leaf 4374801) (leaf 46731190542357)))) (.fork (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (leaf 46732801122309))) (.fork (.fork (leaf 31339638366229) (leaf 48933971894293)) (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 47832447000599) (leaf 31339772583959)) (.fork (leaf 48934106112023) (leaf 31337759301653))) (.fork (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568)) (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580)))) (.fork (.fork (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048)) (.fork (leaf 35737953378329) (leaf 4227353))) (.fork (.fork (leaf 4260121) (leaf 4276505)) (.fork (leaf 4325657) (leaf 4342041))))) (.fork (.fork (.fork (.fork (leaf 4374809) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (leaf 4292891))) (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 703197093815532109814848192524) (leaf 4243741)))) (.fork (.fork (.fork (leaf 4292893) (leaf 18144022437905)) (.fork (leaf 18143888220177) (leaf 35736342732825))) (.fork (.fork (leaf 35736342700049) (leaf 54428443107331)) (.fork (leaf 29140078338053) (leaf 55528894341157)))))) (.fork (.fork (.fork (.fork (.fork (leaf 30239724199943) (leaf 56628003266567)) (.fork (leaf 727958917284696616160911966214) (leaf 34638307647527))) (.fork (.fork (leaf 4358439) (leaf 32438747504683)) (.fork (leaf 95110776053797) (leaf 95110776053773)))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 95111849812005)) (.fork (leaf 95110776004621) (leaf 95115071037477))) (.fork (.fork (leaf 95111849811981) (leaf 95115071037453)) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614))))) (.fork (.fork (.fork (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)) (.fork (leaf 35737416622125) (leaf 26941189365777))) (.fork (.fork (leaf 35737416605713) (leaf 98414008639539)) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141573763470884896788)))) (.fork (.fork (.fork (leaf 762625470141591779518863261716) (leaf 762625470141591779518863261732)) (.fork (leaf 4243765) (leaf 35737953558581))) (.fork (.fork (leaf 31339772813337) (leaf 35737953558553)) (.fork (leaf 35737953542169) (.fork (leaf 35737953443865) (leaf 772530199529286403885239795752))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276537) (leaf 35738222026797)) (.fork (leaf 35738221977645) (leaf 68723839311917))) (.fork (.fork (leaf 68723570810925) (leaf 68723570745373)) (.fork (leaf 35738356244535) (leaf 35738356244527)))) (.fork (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 69823350956079) (leaf 787387293610796814962434359326))) (.fork (.fork (leaf 4260159) (leaf 70922862583865)) (.fork (leaf 70922862583841) (leaf 792339658304644127970357018656))))) (.fork (.fork (.fork (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147440)) (.fork (leaf 792339655980340863884071403552) (leaf 4227393))) (.fork (.fork (leaf 4260161) (leaf 4358465)) (.fork (leaf 4399639) (leaf 54430859288579)))) (.fork (.fork (.fork (leaf 54431396159491) (leaf 55531042054213)) (.fork (leaf 46734143692805) (leaf 48933972287557))) (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (leaf 56630687899719)))))) (.fork (.fork (.fork (.fork (.fork (leaf 47833655336967) (leaf 44535523123271)) (.fork (leaf 44535120453701) (leaf 812149115899509319876720754696))) (.fork (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)) (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208)))) (.fork (.fork (.fork (leaf 4227401) (leaf 4276553)) (.fork (leaf 4309321) (leaf 4391241))) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 4211019)) (.fork (leaf 827006209981051255601953816590) (leaf 827006209980988204657079271438))))) (.fork (.fork (.fork (.fork (leaf 4211023) (leaf 44535523123217)) (.fork (leaf 836910939368709852820780105746) (leaf 4325715))) (.fork (.fork (leaf 841863304062557166928214392852) (leaf 841863304062539150880236142612)) (.fork (leaf 841863304062557166928214507540) (leaf 841863303177095435342177665044)))) (.fork (.fork (.fork (leaf 68727329235029) (leaf 47834326425623)) (.fork (leaf 846815668756404478836625424406) (leaf 846815668756377456688769843222))) (.fork (.fork (leaf 846815667870933741150711365654) (leaf 4211031)) (.fork (leaf 48934106603593) (.fork (leaf 48934106603545) (leaf 48934106505241)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 48933972287513) (leaf 67626206978075)) (.fork (leaf 52232909905947) (leaf 52232909840411))) (.fork (.fork (leaf 68725718556701) (leaf 4366867)) (.fork (leaf 124801751244899) (leaf 876496006111077417330701516834)))) (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4309347) (leaf 4358499))) (.fork (.fork (leaf 61029808365607) (leaf 56631493189671)) (.fork (leaf 891386950410734484999266664488) (leaf 4276585))))) (.fork (.fork (.fork (.fork (leaf 67627415068771) (leaf 61030076637231)) (.fork (leaf 61029808201775) (leaf 906244044492249402425136169038))) (.fork (.fork (leaf 4260207) (leaf 4358511)) (.fork (leaf 4334095) (leaf 65428660183123)))) (.fork (.fork (.fork (leaf 68727329300565) (leaf 68727329169461)) (.fork (leaf 4301323) (leaf 68727732068443))) (.fork (.fork (leaf 137997098901619) (leaf 68727732002907)) (.fork (leaf 68727732002875) (.fork (leaf 137997098901611) (leaf 137997098901595))))))) (.fork (.fork (.fork (.fork (.fork (leaf 137997098901563) (leaf 70926889607277)) (.fork (leaf 70926889607261) (leaf 940910596906454227163330347068))) (.fork (.fork (leaf 4268551) (leaf 4235779)) (.fork (leaf 70927023841345) (leaf 74225961426947)))) (.fork (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4407683)) (.fork (leaf 4432411) (leaf 4440451))) (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (leaf 4538755))))) (.fork (.fork (.fork (.fork (leaf 4571523) (leaf 77524764762243)) (.fork (leaf 81922811273347) (leaf 108311090339971))) (.fork (.fork (leaf 108311895646339) (leaf 960700713901814876047806603268)) (.fork (leaf 4424069) (leaf 4440453)))) (.fork (.fork (.fork (leaf 4505989) (leaf 4538757)) (.fork (leaf 78624276406403) (leaf 83022322917507))) (.fork (.fork (leaf 91818415939715) (leaf 91818818592899)) (.fork (leaf 109411004637315) (.fork (leaf 92918464454791) (leaf 110512261111943)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 92918464454789) (leaf 110512261111941)) (.fork (leaf 110512261177481) (leaf 970605442699177659059233914888))) (.fork (.fork (leaf 4456841) (leaf 85221614641283)) (.fork (leaf 85221748859011) (leaf 94018647187587)))) (.fork (.fork (.fork (leaf 111610833232003) (leaf 95117487743109)) (.fork (leaf 112711552868493) (leaf 112711552835717))) (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (leaf 113810124972175))))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062)) (.fork (leaf 985462536780692576485103419406) (leaf 985452865374135659451705769998))) (.fork (.fork (leaf 114912857825423) (leaf 131405532487823)) (.fork (leaf 4407695) (leaf 4456847)))) (.fork (.fork (.fork (leaf 4505999) (leaf 4571535)) (.fork (leaf 79724190703633) (leaf 88520417992721))) (.fork (.fork (leaf 114909770817673) (leaf 88520417943569)) (.fork (leaf 114908697010193) (leaf 990414902064898750246514917392)))))) (.fork (.fork (.fork (.fork (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)) (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576))) (.fork (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008)) (.fork (leaf 123709085196433) (leaf 4538769)))) (.fork (.fork (.fork (leaf 4571537) (leaf 85222151577731)) (.fork (leaf 85222285795459) (leaf 98416693764227))) (.fork (.fork (leaf 99516339626117) (leaf 1000319630567095617528907464724)) (.fork (leaf 1000309959160538700495509815316) (leaf 134704470073493))))) (.fork (.fork (.fork (.fork (leaf 4473237) (leaf 4522389)) (.fork (leaf 1005271995260933923337441165334) (leaf 4456855))) (.fork (.fork (leaf 4522391) (leaf 4571543)) (.fork (leaf 87421711769627) (leaf 102815008776219)))) (.fork (.fork (.fork (leaf 120407194820635) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (leaf 4440475))) (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4571547) (.fork (leaf 88521223397525) (leaf 121506840682651)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 88521357615255) (leaf 88521357615247)) (.fork (leaf 87421577519247) (leaf 105014032031887))) (.fork (.fork (leaf 122606218076303) (leaf 1025081454921766890906921844766)) (.fork (leaf 4571551) (leaf 123705863954577)))) (.fork (.fork (.fork (leaf 123708011454623) (leaf 123705863938193)) (.fork (leaf 123708011454621) (leaf 123708011454609))) (.fork (.fork (leaf 1030024147065341137164166103072) (leaf 141302345244833)) (.fork (leaf 4538785) (leaf 124805644050563))))) (.fork (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (leaf 99517413531813))) (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 100617059377319) (leaf 96218610196615)))) (.fork (.fork (.fork (leaf 127005338443943) (leaf 100616656707719)) (.fork (leaf 127005875314855) (leaf 127004935774343))) (.fork (.fork (leaf 1044890913106887354177939357734) (leaf 101717107876007)) (.fork (leaf 4456871) (leaf 4555175)))))) (.fork (.fork (.fork (.fork (.fork (leaf 4571559) (leaf 128104984289447)) (.fork (leaf 128104447402121) (leaf 128105521160329))) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792)) (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072)))) (.fork (.fork (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)) (.fork (leaf 136904835539113) (leaf 4424105))) (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4506025) (leaf 4571561))))) (.fork (.fork (.fork (.fork (leaf 129204361732267) (leaf 1054795642494563965795006758954)) (.fork (leaf 4489643) (leaf 97318390292525))) (.fork (.fork (leaf 95119232770093) (leaf 103915460059181)) (.fork (leaf 95119232573485) (leaf 130303739125805)))) (.fork (.fork (.fork (leaf 97318390243373) (leaf 103915728511021)) (.fork (leaf 97318390046765) (leaf 130304007577645))) (.fork (.fork (leaf 103915460010029) (leaf 95118829920301)) (.fork (leaf 130303739076653) (.fork (leaf 103915459813421) (leaf 130304812884013))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172)) (.fork (leaf 4424109) (leaf 4440493))) (.fork (.fork (leaf 4571565) (leaf 105015105871919)) (.fork (leaf 131404458745999) (leaf 1064700371882245078263190896686)))) (.fork (.fork (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)) (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326))) (.fork (.fork (leaf 1064700371882249584611865968782) (leaf 4407727)) (.fork (leaf 4571567) (leaf 97318524526761))))) (.fork (.fork (.fork (.fork (leaf 106114751783085) (leaf 97318524526737)) (.fork (leaf 132503030849709) (leaf 106114751766697))) (.fork (.fork (leaf 97318390276241) (leaf 132503030833321)) (.fork (leaf 106114751766673) (leaf 132504104607917)))) (.fork (.fork (.fork (leaf 132503030833297) (leaf 102816619602099)) (.fork (leaf 133602945179827) (leaf 1074605100974805312646807699506))) (.fork (.fork (leaf 4555187) (leaf 134702859460787)) (.fork (leaf 134702322573461) (leaf 134702859460757)))))) (.fork (.fork (.fork (.fork (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465521065160616904392756)) (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004))) (.fork (.fork (leaf 1079540540559590555808458506292) (leaf 136905640845493)) (.fork (leaf 4473269) (leaf 105015642841255)))) (.fork (.fork (.fork (leaf 105015642841239) (leaf 135802505322663)) (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830141125496230477217846))) (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 1084509830362490931464203714614)) (.fork (leaf 4571575) (leaf 106115288719541))))) (.fork (.fork (.fork (.fork (leaf 101717107974313) (leaf 136901614297269)) (.fork (leaf 106115288719529) (leaf 136902151184567))) (.fork (.fork (leaf 136901614297257) (leaf 106115288703145)) (.fork (leaf 136902151184565) (leaf 136901614280873)))) (.fork (.fork (.fork (leaf 136902151184553) (leaf 105015911276699)) (.fork (leaf 105015911211163) (leaf 138001528610971))) (.fork (.fork (leaf 138001260109979) (leaf 106115557187757)) (.fork (leaf 103916399665325) (.fork (leaf 106115557138605) (leaf 106115557073053)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139101174472877) (leaf 103915996946589)) (.fork (leaf 106115691405495) (leaf 106115691405487))) (.fork (.fork (leaf 140200686117051) (leaf 106115691372719)) (.fork (leaf 106115691372703) (leaf 140200686117047)))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200686117023) (leaf 140200551866551))) (.fork (.fork (leaf 140200551866543) (leaf 140200551833775)) (.fork (leaf 140200551833759) (leaf 140200551768223))))) (.fork (.fork (.fork (.fork (leaf 141304358510783) (leaf 1109271653573446052925511303232)) (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776))) (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760)) (.fork (leaf 1109252612881106658073752371264) (leaf 4424129)))) (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4571585) (leaf 4596271))) (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 117111747289221))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1119166712108022117865006071876) (leaf 121510330736837)) (.fork (leaf 4424133) (leaf 4473285))) (.fork (.fork (leaf 4587973) (leaf 127008023109831)) (.fork (leaf 1124119076801860423673539772486) (leaf 1124119076506712518494186946630)))) (.fork (.fork (.fork (leaf 4407751) (leaf 4587975)) (.fork (leaf 128106595131529) (leaf 120410416455883))) (.fork (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682)) (.fork (leaf 114912858317003) (leaf 4407755))))) (.fork (.fork (.fork (.fork (leaf 4506059) (leaf 4587979)) (.fork (leaf 130306960629957) (leaf 1138976170883411369896294056012))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)) (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372)))) (.fork (.fork (.fork (leaf 1138976170883411369896697167948) (leaf 123709890896077)) (.fork (leaf 4440525) (leaf 131405532717199))) (.fork (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535060736335292688089166)) (.fork (leaf 1143923699357457876775989264462) (.fork (leaf 1143928535577249675705230868558) (leaf 132507191877839))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140203773386959) (leaf 4407759)) (.fork (leaf 4456911) (leaf 123709085573325))) (.fork (.fork (leaf 132505178595533) (leaf 114912858316945)) (.fork (leaf 132506252353743) (leaf 123709085573265)))) (.fork (.fork (.fork (leaf 132505178595473) (leaf 114912724066449)) (.fork (leaf 132506252353741) (leaf 123709085556881))) (.fork (.fork (leaf 132505178579089) (leaf 132506252353681)) (.fork (leaf 1153833264669805403740172337234) (leaf 1153833264669796396540917596242))))) (.fork (.fork (.fork (.fork (leaf 119311441764563) (leaf 4407763)) (.fork (leaf 4522451) (leaf 1158785629363652716749034520660))) (.fork (.fork (leaf 123709890961621) (leaf 136905641107669)) (.fork (leaf 4473301) (leaf 135804653068499)))) (.fork (.fork (.fork (leaf 135804653068375) (leaf 1163737994057486516208356474966)) (.fork (leaf 1163737994057491022556762914902) (leaf 1163737994057491022557568221270))) (.fork (.fork (leaf 123710025179351) (leaf 4522455)) (.fork (leaf 123709622509781) (leaf 136903762043093)))))) (.fork (.fork (.fork (.fork (.fork (leaf 136904298930391) (leaf 136904298930389)) (.fork (leaf 136904298930377) (leaf 1168690358493065901385463300184))) (.fork (.fork (leaf 4456921) (leaf 121510733373595)) (.fork (leaf 138003542139035) (leaf 122610245066907)))) (.fork (.fork (.fork (leaf 122610245001371) (leaf 138003407790235)) (.fork (leaf 123709890978005) (leaf 123709890977997))) (.fork (.fork (leaf 123709890928845) (leaf 123709890928797)) (.fork (leaf 139103322218701) (leaf 123709890863261))))) (.fork (.fork (.fork (.fork (leaf 1178595087880760525202285363292) (leaf 4587997)) (.fork (leaf 123710025195735) (leaf 123710025195727))) (.fork (.fork (leaf 140202833862875) (leaf 123710025162959)) (.fork (leaf 140202833862871) (leaf 140202833862863)))) (.fork (.fork (.fork (leaf 140202833862815) (leaf 140202699612367)) (.fork (leaf 140202699579599) (leaf 140202699579551))) (.fork (.fork (leaf 141304358772959) (leaf 123710025212065)) (.fork (leaf 123710025179297) (.fork (leaf 123709890961569) (leaf 123709890896033)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952)) (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416))) (.fork (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632)) (.fork (leaf 4424161) (leaf 4456929)))) (.fork (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (leaf 4563499))) (.fork (.fork (leaf 4588001) (leaf 127008962797667)) (.fork (leaf 133606166782051) (leaf 127008828317795))))) (.fork (.fork (.fork (.fork (leaf 127008828055651) (leaf 1193447346517305449837751713954)) (.fork (leaf 4407779) (leaf 4440547))) (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (leaf 4588003)))) (.fork (.fork (.fork (leaf 134705812644067) (leaf 128108474425541)) (.fork (leaf 134705544192197) (leaf 135805324288227))) (.fork (.fork (leaf 135805726941411) (leaf 131407143526567)) (.fork (leaf 135805190037671) (leaf 127008828350631)))))) (.fork (.fork (.fork (.fork (.fork (leaf 132506789404841) (leaf 136904835915945)) (.fork (leaf 132506789388457) (leaf 136904835899561))) (.fork (.fork (leaf 136905372803273) (leaf 136905372803241)) (.fork (leaf 132506789159081) (leaf 136904835670185)))) (.fork (.fork (.fork (leaf 130307900334283) (leaf 138004750229731)) (.fork (leaf 131407411962059) (leaf 138004481728715))) (.fork (.fork (leaf 138004481728683) (leaf 129207851638955)) (.fork (leaf 132507057873069) (leaf 130307900154029))))) (.fork (.fork (.fork (.fork (leaf 132507057823917) (leaf 132507057627309)) (.fork (leaf 130307497500845) (leaf 140203907735787))) (.fork (.fork (leaf 132507192090831) (leaf 132507192090799)) (.fork (leaf 140203907735783) (leaf 132507192058063)))) (.fork (.fork (.fork (leaf 140203907735759) (leaf 140203907735727)) (.fork (leaf 132507191861423) (leaf 140203773485263))) (.fork (.fork (leaf 140203773485231) (leaf 140203773452495)) (.fork (leaf 140203773452463) (.fork (leaf 140203773255855) (leaf 1223157303181730225354450518126))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304358904047) (leaf 4588015)) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064))) (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)))) (.fork (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (leaf 4506097))) (.fork (.fork (leaf 4530727) (leaf 4555249)) (.fork (leaf 4588017) (leaf 135806129692899))))) (.fork (.fork (.fork (.fork (leaf 134706483716275) (leaf 138005287166179)) (.fork (leaf 135805995344083) (leaf 138005018599603))) (.fork (.fork (leaf 136905641320661) (leaf 136905641320629)) (.fork (leaf 136905641205973) (leaf 136905641205941)))) (.fork (.fork (.fork (leaf 136905641074869) (leaf 1238016210652010589123188785268)) (.fork (leaf 4424181) (leaf 4473333))) (.fork (.fork (leaf 140204444672243) (leaf 136905775538391)) (.fork (leaf 136905775538359) (leaf 140204444672231)))))) (.fork (.fork (.fork (.fork (.fork (leaf 140204444672215) (leaf 140204444672183)) (.fork (leaf 136905775440055) (leaf 136905775308983))) (.fork (.fork (leaf 140204310421687) (leaf 140204310323415)) (.fork (leaf 140204310192311) (leaf 136905775554793)))) (.fork (.fork (.fork (leaf 136905775456473) (leaf 136905641238745)) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928))) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)) (.fork (leaf 1247920940039705221737177874552) (leaf 4424185))))) (.fork (.fork (.fork (.fork (leaf 4473337) (leaf 4497955)) (.fork (leaf 4522489) (leaf 4555257))) (.fork (.fork (leaf 4588025) (leaf 140204713140347)) (.fork (leaf 140204578857179) (leaf 140204578857147)))) (.fork (.fork (.fork (leaf 140204578857083) (leaf 140204578791643)) (.fork (leaf 140204578791611) (leaf 140204578791547))) (.fork (.fork (leaf 140204578660475) (leaf 140204578398331)) (.fork (leaf 4465183) (.fork (leaf 140204310388959) (leaf 140204310257855)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140203773386943) (leaf 1262776220732490710621275799678)) (.fork (leaf 4407807) (leaf 4432411))) (.fork (.fork (leaf 4522495) (leaf 141304358969585)) (.fork (leaf 141304358969569) (leaf 141304358969537)))) (.fork (.fork (.fork (leaf 141304358904033) (leaf 141304358904001)) (.fork (leaf 141304358772929) (leaf 141304224555201))) (.fork (.fork (leaf 141303956250849) (leaf 141303956250817)) (.fork (leaf 141303956119745) (leaf 141303419248833))))) (.fork (.fork (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (leaf 1171471))) (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (leaf 1302559)))) (.fork (.fork (.fork (leaf 1318945) (leaf 1351717)) (.fork (leaf 1368103) (leaf 1384489))) (.fork (.fork (leaf 1400875) (leaf 1515577)) (.fork (leaf 1564735) (.fork (leaf 1581121) (leaf 1613893))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1630279) (leaf 1646665)) (.fork (leaf 1663051) (leaf 1695823))) (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1777753) (leaf 1810525)))) (.fork (.fork (.fork (leaf 1826911) (leaf 1843297)) (.fork (leaf 1908841) (leaf 1957999))) (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2072701) (leaf 2089087))))) (.fork (.fork (.fork (.fork (leaf 2105473) (leaf 137998441078801)) (.fork (leaf 98418035154991) (leaf 99517546799151))) (.fork (.fork (leaf 138000722780211) (leaf 138000856997941)) (.fork (leaf 138000991215671) (leaf 9664815120)))) (.fork (.fork (.fork (leaf 11678081070) (leaf 13691347020)) (.fork (leaf 16107044875) (leaf 16107266160))) (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 9866182672) (.fork (leaf 112159850332176) (leaf 131951059927056)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136349106503696) (leaf 10201751576)) (.fork (leaf 11678146606) (leaf 12080799796))) (.fork (.fork (leaf 12215017526) (leaf 12886106176)) (.fork (leaf 13691412556) (leaf 16107331696)))) (.fork (.fork (.fork (leaf 16644202616) (leaf 112160387203096)) (.fork (leaf 131951596797976) (leaf 136349643374616))) (.fork (.fork (leaf 11678277678) (leaf 13691543628)) (.fork (leaf 16107044899) (leaf 16107462768))))) (.fork (.fork (.fork (.fork (leaf 16643981347) (leaf 16644333688)) (.fork (leaf 105564793733166) (leaf 13087653934))) (.fork (.fork (leaf 112161863598126) (leaf 131953073193006)) (.fork (leaf 136351119769646) (leaf 105565196386356)))) (.fork (.fork (.fork (leaf 112162266251316) (leaf 131953475846196)) (.fork (leaf 136351522422836) (leaf 112162400469046))) (.fork (.fork (leaf 113261912113206) (leaf 131953610063926)) (.fork (leaf 136351656640566) (leaf 112163071557696)))))) (.fork (.fork (.fork (.fork (.fork (leaf 131954281152576) (leaf 136352327729216)) (.fork (leaf 13691805772) (leaf 16107044931))) (.fork (.fork (leaf 16107724912) (leaf 16643981379)) (.fork (leaf 16644595832) (leaf 113263388508236)))) (.fork (.fork (.fork (leaf 116561923440716) (leaf 117661435084876)) (.fork (leaf 131955086458956) (leaf 136353133035596))) (.fork (.fork (leaf 131955220676686) (leaf 136353267253326)) (.fork (leaf 131955623329876) (leaf 136353669906516))))) (.fork (.fork (.fork (.fork (leaf 131955757547606) (leaf 136353804124246)) (.fork (leaf 136355548954736) (leaf 2236427))) (.fork (.fork (leaf 2236555) (leaf 2301963)) (.fork (leaf 2629643) (leaf 2629771)))) (.fork (.fork (.fork (leaf 2695179) (leaf 2695307)) (.fork (leaf 3285131) (leaf 3481611))) (.fork (.fork (leaf 3481739) (leaf 3940491)) (.fork (leaf 4071435) (.fork (leaf 4071563) (leaf 4137099)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 33354285072) (leaf 2236563)) (.fork (leaf 2629779) (leaf 3530899))) (.fork (.fork (leaf 3580051) (leaf 3596435)) (.fork (leaf 4071571) (leaf 33354350616)))) (.fork (.fork (.fork (leaf 2236451) (leaf 2236579)) (.fork (leaf 2301987) (leaf 2629667))) (.fork (.fork (leaf 2629795) (leaf 2695203)) (.fork (leaf 2695331) (leaf 3481635))))) (.fork (.fork (.fork (.fork (leaf 3481763) (leaf 3678243)) (.fork (leaf 3678371) (leaf 3940515))) (.fork (.fork (leaf 4071587) (leaf 18322145326)) (.fork (leaf 21543370798) (leaf 22080241710)))) (.fork (.fork (.fork (leaf 30133305390) (leaf 33354530862)) (.fork (leaf 18322194484) (leaf 21543419956))) (.fork (.fork (leaf 22080290868) (leaf 28522741812)) (.fork (leaf 33354580020) (leaf 18322210870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 21543436342) (leaf 22080307254)) (.fork (leaf 33354596406) (leaf 18322292800))) (.fork (.fork (leaf 20335558720) (leaf 21543518272)) (.fork (leaf 22080389184) (leaf 33354678336)))) (.fork (.fork (.fork (leaf 2236483) (leaf 2236611)) (.fork (leaf 2302019) (leaf 2629699))) (.fork (.fork (leaf 2629827) (leaf 2695235)) (.fork (leaf 2695363) (leaf 3481667))))) (.fork (.fork (.fork (.fork (leaf 3678403) (leaf 3776707)) (.fork (leaf 3940547) (leaf 4071491))) (.fork (.fork (leaf 4071619) (leaf 18322391116)) (.fork (leaf 18859262028) (leaf 20335657036)))) (.fork (.fork (.fork (leaf 20738310220) (leaf 21543616588)) (.fork (leaf 22080487500) (leaf 26912325708))) (.fork (.fork (leaf 28522938444) (leaf 28925591628)) (.fork (leaf 29328244812) (.fork (leaf 29462462540) (leaf 30133551180))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 32281034828) (leaf 33354776652)) (.fork (leaf 33891647564) (leaf 34294300748))) (.fork (.fork (leaf 18322407502) (leaf 22080503886)) (.fork (leaf 33354793038) (leaf 18322456660)))) (.fork (.fork (.fork (leaf 21543682132) (leaf 28523003988)) (.fork (leaf 30133616724) (leaf 33354842196))) (.fork (.fork (leaf 18322473046) (leaf 21543698518)) (.fork (leaf 22080569430) (leaf 33354858582))))) (.fork (.fork (.fork (.fork (leaf 18322686064) (leaf 18859556976)) (.fork (leaf 20335951984) (leaf 20738605168))) (.fork (.fork (leaf 21543911536) (leaf 22080782448)) (.fork (leaf 22886088816) (leaf 23020306544)))) (.fork (.fork (.fork (leaf 25570443376) (leaf 26912620656)) (.fork (leaf 28523233392) (leaf 28791668848))) (.fork (.fork (leaf 28925886576) (leaf 29328539760)) (.fork (leaf 29462757488) (leaf 30133846128)))))) (.fork (.fork (.fork (.fork (.fork (leaf 30939152496) (leaf 31073370224)) (.fork (leaf 31610241136) (leaf 32281329776))) (.fork (.fork (leaf 33355071600) (leaf 33891942512)) (.fork (leaf 34294595696) (leaf 18322751608)))) (.fork (.fork (.fork (leaf 18859622520) (leaf 20336017528)) (.fork (leaf 20738670712) (leaf 21543977080))) (.fork (.fork (leaf 22080847992) (leaf 26912686200)) (.fork (leaf 28523298936) (leaf 28925952120))))) (.fork (.fork (.fork (.fork (leaf 30133911672) (leaf 30939218040)) (.fork (leaf 32281395320) (leaf 33355137144))) (.fork (.fork (leaf 46843117578) (leaf 8176315)) (.fork (leaf 8471527) (leaf 47111585806)))) (.fork (.fork (.fork (leaf 71949181631) (leaf 9077809)) (.fork (leaf 47380054034) (leaf 76915843779))) (.fork (.fork (leaf 9684091) (leaf 47648522262)) (.fork (leaf 81882505927) (.fork (leaf 10290373) (leaf 10585321)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 48051224604) (leaf 89265382093)) (.fork (leaf 11191603) (leaf 48319692832))) (.fork (.fork (leaf 94232044241) (leaf 48453926946)) (.fork (leaf 96782492371) (leaf 48588161060)))) (.fork (.fork (.fork (leaf 99332940501) (leaf 12420553)) (.fork (leaf 12715501) (leaf 48990863402))) (.fork (.fork (leaf 106715816667) (leaf 13321783)) (.fork (leaf 13616731) (leaf 13911679))))) (.fork (.fork (.fork (.fork (leaf 14206627) (leaf 14501575)) (.fork (leaf 14796523) (leaf 15091471))) (.fork (.fork (leaf 50064736314) (leaf 126179762923)) (.fork (leaf 50198970428) (leaf 128730211053)))) (.fork (.fork (.fork (leaf 16009087) (leaf 16304035)) (.fork (leaf 50601672770) (leaf 136113087219))) (.fork (.fork (leaf 50735906884) (leaf 138663535349)) (.fork (leaf 17221651) (.fork (leaf 17516599) (leaf 17811547))))))) (.fork (.fork (.fork (.fork (.fork (leaf 18106495) (leaf 18401443)) (.fork (leaf 18696391) (leaf 18991339))) (.fork (.fork (leaf 19286287) (leaf 19581235)) (.fork (leaf 19876183) (leaf 52212482138)))) (.fork (.fork (.fork (leaf 165376123659) (leaf 20482465)) (.fork (leaf 20777413) (leaf 21072361))) (.fork (.fork (leaf 21367309) (leaf 21662257)) (.fork (leaf 21957205) (leaf 22252153))))) (.fork (.fork (.fork (.fork (leaf 53286355050) (leaf 184840069915)) (.fork (leaf 53420589164) (leaf 187390518045))) (.fork (.fork (leaf 23169769) (leaf 53689057392)) (.fork (leaf 192357180193) (leaf 53823291506)))) (.fork (.fork (.fork (leaf 194907628323) (leaf 24087385)) (.fork (leaf 24382333) (leaf 24677281))) (.fork (.fork (leaf 24972229) (leaf 25267177)) (.fork (leaf 25562125) (.fork (leaf 25857073) (leaf 3157))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348552,36348583872420101510567642270797838,186104251986539797038821883895200616466,204715715923834479875035254791665913879,22717804197570936019325552790081561,2795589178279578608743152335584827031729545696354209435677,38944762041267400733681391961640992,42512821916204311943080085215842337,180786690887057399296261342489443831843,180786690887057399296261375476134842412,32886730854116157514563312765433374896712696565809,4496476306026850073976747790386,2177945403340812686520137377560824216293428,22717804196366732980586534314741816,204715716399240931661029344854877540416,180781498580256658232740009300354928706,4753999269073820604872522731589,22717804196366732980586532435136583,3169205089899514502266808701000,145237708873,147387617359,139865002069,20122051957483014270628282619662423,281811264772426257750606996552715341915,307072357253233727294579514814862135390,28337441763843861024864,34388352219162156208226,2206991148294064896001969964121238533673771585601999573091,25962752021863400093065534578921637,25962752094399687139706233443356838,265862232723678548598829126245079847081,3169205088866370713557492830384,34401264525765547754731697400451253,43162096766047774152942870219264184,186104251986539797038821883895201075385,2308641084901010426155525582032168899842234,43242750948432238402841872903016636,329669314608361220000863092695000158401,4199373111202938668743448072386,34401432955729768821830085427597508,37889938074459964754846613085688016,297767842154862020708585894520412967123,69726694506885316142734592112146083868913660579093961049835903802691803615056285995759811767169355989,265862395022569459364472591800288678102,2700651025758472944734267859712008238141656,32454242362093741088905258800255195,2341300877963929563555027474510490168103132,22717804197572706780649241734025437,1039008714361270012598255159102313669984494025191975712043323817496346194407290433116178911455,40242836246231324739646833957540064,148459852001,334986145461866096401557601740264313059,37321971159045143031472553543995621,36348465030176330186136438178844903,126831086290850802873367683210563818752150135109779207597647808957517649273526185130103017,2504627776457083889428273678758212391047405,334986145461866095073265998020944335086,27586176758401615272575240493469936,36348603640774365979220955191316722,34887794776707811614253449079099636,1481023850744702943302068360190755915174133,7405832655303098032860190200639126858159774909499028279542,3961659608259324773984574607610,34401314102605517420796239815282941,35374632025900666463176820036079871,44616326149135379526449862042310363587648497414669525916965605013838008576,4575714140242945341170752360705,329669314529129430118844100839923421443,334986145461851585601670849906387718404,503904675480166924840882699118977093382838928675510459115922411819245858361605,44542568424457712653901311507501319,329669314667782341886975683652945973513,38133366589275718217158620500136205,3268289863133308068728265838862,40242826342711010456606833787801872,4199313873395037688543783948563,496667669902834662626909512555934099142009554633907923863456312818751287759126,11280364530980378038400388012060403033425221266563219853595,305741587804222453912633502745214980381,15482310321955360673384064274523969209406518663056139275658976663834426019759426801952,38944613459448024221507322953863459,2911758290802529200292499755300,3941850149484205748954369036581,291121621541477460303176515840265359655,4476666848432088471460024291624,24502874109260193320881697697501482,24502874146735860711267074377716011,297767842768886324675532517439380132141,200734117808355358642840545602935656751,126831268467950589822649477230774663051809269640886092813355941033861856479843314700816693,29775706427637671673137684370493750,115932799932142482258364324186231351897827748424709977245380489129573603827311360866748671617924337977,265862475865002157194043504385235358011,180786690877146625427060612515202601276,1039000258166148931698471293267747267174485560855624675955522906274444021105079514661629923648,1644360053834124834132871930343372253204801,493049167114208026240671050808082713426952346432251905307780814334882917814595,281815158995077412869076046160164294980,32453915510862602248077773164024134,4199373112531194322840518398281,455856722261,484851290454,583647596891,612642165084,631971877213,651301589342,700161626464,719492518241,42837340469862738669863241236418922,495763044205707624570910995769223836267263361697852856027455601460068381790576,499381546994373755677897589050745333387678048718654123653688650960315667091825,44461359499843887198057040104984947,45110475893359959425771834543509877,45434994447018386152554990564086134,417491071888430053462392,50950777357238407545,49617549139278893434,138792374651,138790015357,138791981438,138792112511,41944676733798531495709248820711808,41944914447302065171209562179834241,42269195287456958222492404841288067,145238495620,145240330629,145236660614,145238626695,145238757768,145238888841,489430664325502400412936325992891104901180180592305388610990213818256717156746,489430664325541895133684457526561216306537659411450637681547764834635632513419,146312434062,44218049870799285927118155486925199,2273827090665872,23277204359028085137,37870727537732227474,45041333361668067731,140937826708,140938875285,140939399574,140940448151,42593713841115384949275560861864344,142011306394,142013141403,42918232394773811676058716882440604,42918707850803954107855503203832221,143085310366,143085048223,43242988661935772078342186262139296,144159052193,144158790050,147385389475,147386438052,147384996261,147385913766,147387486631,147384340904,148461097385,148458738090,148457886124,500286172691500793733896105837455596262424241654709191489689362318998573060525,44867086978116139380684467528077742,149531693487,149534314928,149532217777,150606156211,150607008180,150605435317,150606221750,150606418359,150605369784,150605631929,150606680508,507523178268833055947869292400498590503253615696311726742155461319493143663037,507523178268872550668617423934168701908611094515456975812713012335872059019710,19962229575693832639,1945209154793306274258913510884559703058514089602617247665343762880,24610511742898672065,27313001374957048258,36537499319772713411,42269848960903835281478738002481604,41945350216704183943947613135671749,42918905877679464124297081197400518,42513475589652959781402306807206343,42270086674409139736314939791774152,43811946032154885476094455557788105,44217594224227918884573400583508426,44866631331544772338139712624660939,45191149885203199064922868645237196,45515925961823639690518998765474253,43812342201985809133755960339599822,44217990394058842542234905365320143,45516064608692549449367529447625168,159526507950930367488157768059916390865,1743472768396169768967606739,29294747940331786708,33871042882779812309,35204271100739326422,34401264526974030852492955592593879,44837182032233079302158839708222932559430867549333770281887959953465315800,3216471776935094288938853827450315764882365846446507846195046270345922822870045145,44616326149128951774272826081208195739279132764259437104990473842496803290,37159692081219635016118158491750875,3453613975693117857172755741658642455907244156532178961913140551247954831155302876,3453613975693117857172755692618785148198800689065074093103246675448302921280033245,30830976061325863755319075576123870,37322020676646271670718814619046367,32291636424574613711617968346075616,3169281252668908119266956415457,3169281252668872081673844429282,4437086614293784211702045217251,4437086614293820249297304687076,3763492480381300689683561189861,3624840776211147409582807519718,2674044787859293618926168248807,4753961791930654664802058637800,4753999269073784576075503768041,3941811461496542637806823084522,3941850147122770305940413682155,3307908778618033211142551572972,4674761433972263605541853204973,4952064842608042356492755145198,3248480404358026903089242706415,3248480404358026903088705835504,3347527697054273456135469601265,5051104882929962842485103202802,3565412400770423373424913289715,4575694797429831507103957062132,4575714142308998702820923478517,4753999269073820613670764810742,4753999269073820613670763237879,4575714142308998702819847901688,4753999269073820613668615754233,4199315081582879438439014732282,4199373110022220940639400628731,4199373111202938668743985861116,4892629212726920901417802076669,4120096588261364548656664416766,280485769175771770241790212776003834367]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 2525422321003141353409937383193211199201664572831229742189641620301995171977632893447922345744710700624029076354333247052666012307826381633061462090253388440562388989475294182157734856691641489687075217319314065199369023471685416341935006956993156574461075034813662157689155386831967522730730698646202111454794799766368771117323502267218944154951796856744294668749232074846663213978843535401364661947338445989760592443496114073099818666646957887548853913223968224341191513277113073957586975886960728268154425061490579203201144765346117217428232661248582945731031718193497647425258824100383878343515100410005956233401957551056522672893594557258095291492059783012138217891177569730387899660108834325872385689739158644668516750549216946425171505594529817748574368777562022876230640774422338507143776809880600075714356664505191222867818113736017073549553416946014623203360817437819929320988742886587003434003940724453983985296678872099022038051666691743935164687517878961891504476440434936521451147704428231468400876291440090586617346227002961690711504245429898396776012230010616520745912775191407690978681408864482660654953450329866367382461439504931283251473628116817406359121084844231905925479765007460958185409229974279306555694299375483402374691203223194397490915936592542161732895323182050490365708334365171153829687168388716962490964818402009005178684611715227935320621760013046363835149697620865616509259370331359259187906673161738879311983615491379868684748041972534865669588996771415912151402908740141593780919228371308616587743408107427387171904155510166367358100022866509582626988611176709689305315268250411039136548042529665908754334860067675822527387030617074869834200958656976398379542955050457199281980783565115235463185814727051482330190085929556187141747216354522551225672778668730573589831192800991756562102927307324373640240965045359264097555069888174509119110019496122797056000559434807018354933104889411445433456429856376553062912309215114659712166987214032888709208979837058386046632784018934483852947188716619462392731581672209844925619417197828620114740303197295539984466739033847976060869323620265522985809654103786505504667593775801680825084297542328180939966001116582757755695136699096117279591259568364063868650295420751094775478822424556568786583836381746594371629446989033264234522423336921095169836795683590107863013085395826176615193204617576546819112268916084238925964218527643563579858290453036086789164181341925174256413924561300386656496573180547697122655418357588280105248447624098563535816015476729419741502385766371123014953399347920988635139526246861845798299341684521159542410889831257347846119804584244455401519055459776755141384377467802715551442997245948792920696410830542104946672850721150348097078752612690476174849689439209523527823454230203522796152244845148320359387408111651845909184158089485883316972997039240061058389120449555318857875003649098608747509461607540340327042943345810560509775712213998128659713754763177910537056422480148573438755142539529235798266170224366817003891994825212930770058759328742552050373080943179011516520428717636146863113250548364269164458986484900373790510815436924046956543450508875901941005727697731317671240189381980652055165486109000470034543580338789628574116128227604392369200667637172473396494985841072672649466681366933142343358316187433951961491969578961271901137457736810757902714958202366730199012331112414866305150282263643670053380069041775025514485306754060242632497878012239045262432713519002555612200572775606431771351981790813802217255078256021392592375402364546568158278734479306438501819693585403011052849533880405804222177530092073486238530391334321074275599555847417340818104568793143596396757468948073132224809499271551628293217648009339816170801224011065830872421577436442048923503533319901685156041736656328767118164961769477009483397592950195129450198773229400938382650138920053158981035311169254262932148962324449851007338811340077245756545994884921667469988357799028742348814652032619340503242659841670191624010252235514480227609553573192613234935731137370886043535569190129192135826768126495508468849518186494)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [4714380351523042100809141457408,3090043418600422826864725463553,4437086614293820249297305211395,4437086614293820249295157203460,3169281252668908119269104423429,3149471793893482829642153792007,3248461060364195340917863092744,3248480404357900795702069694986,4496476307207441694694159094283,281816538684205374286563181400411247116,34401432955729768767786889899151885,329669314667782337311174340452933964304,4437085405367964597072870511121,305740695368295163999969028906449015314,4199373111055364716153771659795,34401264525766285732600836907078164,4753981135186526394226968138261,329669314667782341886975677055876207126,37484418610013882726389100929552919,40891863459700451058748290502496792,126831268482783738704264858611392100671869519256472962572050430672253310994397895402623513,36348613619248818930118715507741210,40891863459698679883016460899717659,126831086201922477013973546541473055075010444440362092175809792357669760823203159869952540,26611551472501989515868194491077150,5620457541502900817219817707998975871757128224,2341300877963929563555027906908830953804321,1039013190027549266857549076241240220965851974794850420333034663029870883798555738508824580646,285803330275256584802972368094839116327,489430664325513923163148041284296314391893924361680756383355735980748620337707,2204283806928513914305713685426322688230851346263837526715276436444808422390526195560500073007,265862395022569459069324686621476655665,305740289611161948329642283204863234611,69726994880062242520714928910417094827431509374184633752100407218928183926505180065663093889060737590,495763044556198447164398126981275821313093479055441293765656043798077961048632,305740289611161949215212099532488086074,372203474579307724337596985681841820220,38944762012252443301271329315492420,38944762012252295673273344550507077,1341079759840499971006083916684386130050996685400183370,36348613544294680244246560344674891,19983809010724697684683687476414479662195315278,25962752094399687247816819930993233,297767842768886324380384625457659941458,2700651025758472939899007879572004011414099,3961659608259324773984574411348,25962752094399687139712835882324566,41378641290187205579067107781087833,41378651200962255605644567039119964,41378641290188386404914592797889117,1287211731689061390534399006215223190654449637381280351,38944762048524497642419495325667937,41378651200962698327502338215842404,334986226650931676194744017943636218470,38944762048524497642430492320993896,507523178268833055947869292400498590541367899653096596554832633444916769755754,2945653665003042088581688901435088437088875,200727544564406592507241439458740343406,26611551471292768548348385963545199,32453885830526723783090145503744625,34401432944849288871359028661457524,34238985495089327422093531833012853,37159860451945310204367207345001079,126831268482783738704264858611392100671869519256511076856007215542065988166523319028716154,500286172691500793733896105837455596300538525611494061302366534444422199153276,499381546994378696008366178833114439310321709334216366206343725590352116486782,334986145461851586930250754379193520768,372204042546194121397460360335843201666,32453905642403350847595833979310727,265862476172013705378482625205320028808,751327671079381300143742187551609514912241527158018697,1727533339442945752417509618191421242680676713824460184838419691775442909128012502428841939596,36348613619248819002193903611187854,1481023850745019875295676635358312045744783,269408099156990343750078204944663368059641247310123666,3666789717468756055520180534594975302442822852179804280407148453794454,36348603708474949747400941826478744,38944762048520955777469957113123481,38944762048520955777467757552997018,41378641290188386170687825192129179,3248592836820578435619356938908,24502874215657620054023736814539421,36348613544294532688325962169225887,2439425823195878592472441344927449115693731,4199393671353677495840956224167,13471038612160898995457470462353581359141130922,180786690877146625427060645501893612206,3049099504547007381474554782094345973371567,334986226591506925170187436274468262576,40242836246231619401088478442164915,36348613611995263976402144514282165,334986226591506926498353009581555978934,3248480403915305045320213467832,329669314529122175530854708355058373308,169494825344733405566500893265773728451,348928272010818129802198241841128772293,329669314667782341886561350289278374598,38944762012251852897356984680977095,25962128096456232452716146101064393,334986226591504507318584238012697940682,329669314529127008725411999445253886667,334986226591506929154738201590283113164,3049094187148236516265884678856758157972173,4753999269073784558470430495438,38944762012252443247225932884710095,3248480404358008888690196353745,1039000258894746123395314702439338535189664288545558040126293538104021930373460946704752087763,2373975299431296984963444996492678089282260,397739251164516792961962711,26611551472501694385977413647635161,265862476172014912386093068744028066522,19148843016445345784024781799428829,4575734691981878789866722366175,41378651200962255605637963526410977,34888101768912445249870633092190946,289791500535351403996074101564446773988,281816538773338266926427943360865178342,362234832558000212017263669949102101224,25962128096455789640779783964758762,285803329829580036330057194135986017004,269415772397458143863466829732639541073837354066744046,2236876382549865697117186400440975092005156555798527223275774679757485789170979712519311364851,289786957275600186021736869247859725045,41378651200962255659665772335010550,157129178440825475785569305188822543174088672088826,6866343359911445854111929337127834120139460369638089822973,329669314667782341886561420658827858686,10794834846150292915268020629002363708123714303,904032306555553959089378854991524403604803207920096004,2700651025758472939898859693068292361458438,904032306555553959085484315401121974477038676600951560,122151211785,6866343359911445854111929337127835329065279984267801400074,36348613544293647100473243922862860,372203474579310141894088338353777873678,6866343359911445854111929337127835329065442091863617311503,1287202962679106736687261877917840783126101621098418962,1377018814961397298710094143134070100016189727008232211,34401432907372293315395946845311766,27098388727737259745465289083917080,329669314667782341886993695853505942299,252563705030939839788697532302248219420,22124778546456907211651537655579851583191946018,186104251956814728986137381747525161763,329669314667782341887047811617607127846,6866343359911445854111929337127835329065261969868755047209,305741506674584039602324779197553578795,1727533339442945763273018105522739405917587868176218650358601134930442622696316515107783217973,6866343359911445854111929337127835329064847616712804406070,421583737267226300924408653884129046410986412239388927380767416423365469442871,329669314667782337606862684192157209400,4437086614293820233901189403449,354245183993957794326849152608494523195,180789044280397931634582743388680098621,56249084804394564436884925129751217112184968519672996217230144,289791906767859638938543304787067802434,4437085413632196022885269640003,41378651200962255605622568215614276,37321971167507476194809173950993222,348267877318712142683245419468543038280,11280538133259982205459231384879482356524236259778277806921,334986226650931677965451300632585311054,289791500574969112473224703885473125200,1039013190027549266857549076241240220965851974794850420333034663029870883798555738508824580945,34401432944848993723449451261203282,56249084804394564436884925129751217112184968537691789551997781,212686864563100137711684613937781183318,4199393661761154389335370634072,210883752501062153223989096979193854307227692639755576257652854487397726378927216200258397,507523178268872551673002753429985875083221558283198695184725958427480662905695,41468604950067456086884,25962128092829455029901055595909990,2703702151933648721566110946151,40242836246227044608562604036068200,4199393671353677495840957207403,34401432943640510751799977752793965,25962752021862366931282220647486319,56249084804394564436884925129751227026586057901104627012277105,6866343359911445854111929337127834121467986281501761213298,291120890849837898483404235236615852915,204715715834672573900997489475398570868,22068687851210498055109441380160402,38133366589275865827166378292646808,285803330275256584802972368088396665796,34401264526975211570229864595395526,334986226591504509679947687204558214087,154206999769849879935613096073354286058,230707273251118795203213546430579621224146597555039591715522721596165540189163,36348613544294975410161736666747885,15482310327383114869869817693050910043336235893598888205054906293660859475488666981359,2020962504876962864735811356029303454213093037490385598817933968829622745585011522641188099071]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 57695990893763139979695034678504735339363797375964221152623426508102760971410593869835930796394827800018672653647265720580413116603630094032514972275172641757796765344652784759505669864968956677855658243552788637301206796191685196930248177161300426227614329084164374916022176800664813527967316577338912599578125957821991618713020782762628703080002915738455997495110325574496171918178666669320486746321193629211878205472461674638477032227480547398150491706930806165948473309628293183311113311381548831901772821069627115850185487773186217657033488704682427411676845770898303728338007587245708109086021290506690203837358222383539326387605266505658200843856343000468320177755133548855650320009529224541114246210316104700550687901697219682120932514364236484953681940239093291784771054379928121934864973096777873266574044814835237539944714144741523113174181297171212652624251066038894277232752315810627637919711533701818376605055772677365032349440503959430507383470871402761933756606337877134011567912436013268768439747180470134832529727648301538739258356630009982966353685571487647700451682807724136070715545228464802415704868425900729109085866425319317770949392540722408393014288777193491353473021282089504333544824144085883628016612391978580022742307961529033270573741902778206946219757005549237994818035631877122229903175233369283559572347895099997260492602633881200380643747389937538223778985414982128168404364718682858987476879322347342540382195058085305142193796744285152766704143250431799401024652856429085563917987202378836721641135801862719376807637423975689010760410827865235436226091208418336066990763278781893954099451564021591476879650110145404527573636567863989082438472381693951309790762607954578041918463296500069015229426709429224131710693987479595444190350239156689207265800088587905295091760322772464155311808351936869443314732765003912307790647319986704227726390667009573505238512889594030230689099461011190707594290182236455774225412322542396031446858115827204036929896391837360833740339089131490981674857738516468077484517985209164021546394829310120499179958474335929852196658353172198622592913394809832257713656731353224952527113456785261547342087752368388170097064822311346420894587148332771509556456326199372746691171605133154060355208558437404699331890672792133779991444418332189445120117383393383008639681373815307869103454917498664881149376741530350655662218089847057372689021651602263926268944809053776572129701297081893955718895018973789004896456922776047934666563999449809638035521482038669025073446951278702842598103964099160398665924309347094917419362490331669598834798882261082827285069264524159440011171391325954169715598898245501943615548354150783855402502611626901330922602128524280003129845320446126145809150403360158003554264124993829974267036853981685995712177830817529159958288167629688020117753653336748547224172754977993210651557589236162140193217097224460567282775834714500104587996627106908190939852932062476264988431029105045882491242779380916621699823490681750982227050604281274485148079491827410514980316770135186442370258209699614492540513978862720075917281667898527417302056048295058079534988383233771707968568118714704508117525020930184739236007056612167090810409547923756190804478549789932499089374090327281727624720977621067359229034714360443877543234860156713356235887939166918749044507773467529262066217310382793507169437201125995977619002000347980627542357821795931707893391719683749681664509895022432498660555842749577944968250808791129494511651529462943374124371124529314272673821030209966988700632653544753192613074005884219895018156630691140756850968446828423528027864899443829915568319220475348398546277951677611745168135624565850310)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [334986226650931673685770576366206194757,180786690877146625427060645504041391197,7405832655303098032860191580090577586179988845245466154093,2901971893439053865579837921443282954589294,2700651024622628290324645054591385770300531,334986226591490001536878406972133348471,40891873363221060489669272447751289,5051103673118321141768980501631,147921341859509855069545695861062099988862982356960545655599920642734516436036111266229118923101869185,329669314667782341886867665433489052802,227315350190566762419493051415436924036,40242836246230291289558373325345925,957909102869360940312429130533429382574964507863979144,329669314529127012267511122962165535881,329669314529127012267511116365095769226,5051103672675887553964964517007,7405832655303098032839588059269133716424428897701885908114,329669233399483760924209034749625668756,34401353716686922271041619294885013,4753998062509238274873430643862,13732644744760477662855892079464864343780991724931266286744,265862475835275876673440246468148991130,372204529363633854591404245344308794523,319035490701512684686790588708388574365,3169280052597579674625787073705,4753998060147964961446329062584,334986226650931677965631449019753174202,18724891117356381246606741446471168861432383798433365425248831949321949405812405122211511431337151,1287211732179710479923571814735222447685150040179250368,334986226650931677965757481639330190529,41378651200962255371417799433360578,334986145461851586929980538401551291587,4199393661761154389335366472900,56249084804394564436884925129751197305144340133739185633268935,1287211731689061390533749889876116159907812948879774920,334986145461851586930250752176412169508,4753999269073820598275452966338,28162508941786962305019913316893664739175376015832369365247991233058280927,351586728002387962581041538487933834721,334986226591506929155026502343768937954,37484418617267437644061476641084901,25962128094038233131441306458691048,4090933632977909818035484708516204797665687166451289086892074346182021533482259946,186104251986504738041974677508349728235,56249084804394564436884925129751197305144339953588597831243245,36672854822355668758200520307480046,493049167114208027647183210227109123034793070124234754461350906087468732683760,42269383501496202284133504157652469,1874199930892569947447004827468383324880018200234940454907703131937180775337780076524879058422,4536115777825355249546074101239,37159692092101738334143883918808568,421583737267226300924408659870439752918364765201682002186662664934065165473273,21905774902143333542426947486848506,32291319492581300620417374741435899,23853123972658047144816119916893692,36835133924361464071286379633546749,36835133924360283479665662222243326,36672854840491326993900825301063167]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 59965098549744385144846501539125658654086602368409149130372908980202255347298083514433806568417619276765273217159600420153268440871116535914615904012654141808317053715447317348278604380059879084534843958433019483298920921505664582796088818688501744867583086093110000115585611403112208803039856613128520574347536310490725390457731733344964903873887664503893726548289232109874206254124323958350372028855006895517484368013666524370526124642061171230031993862419945768086484593308700526262626214698704122848569582283346714950771365210514476751402478331138177874016060054560375971807217704200437125935653646510930258090413816333657190139275881998841035543692665979232197509278591793502745947892704430337157921818926547315853480700720197783522285802908287323954589385880031891634009386078850958431821220946977624502313095929188514285839994367351416460039784089742447363710377712840801141304985209267036949153302174415792835413955060646460855826639918503197289908805192035456768057637331611060319069468181087332509588995110459720785577766595864681225291337613862293619071526530689096342829676111382811934290297492446277910314064169099164626735837114934687941980277085657374343448888014495349798146159747188686838194745240325167759820569249707042076357776547969086378358144594884208522553801187038044338560366527251128412834538153684137952916543604617428365417293858560460548610665002282782375947947347845789426709345275648014985901807961688395328709742319379458024685156238450287319422617668399516167679490570142731850804641704935024996343595370110732568644537269189351945250755650744981444488866283845008551397974807893966893506573050641791420461456769321817981158970915104664231413385723629361140710633399968668130438813671473740771116288086447741325279434887071017946443546981236866912769174514889720347758700853724551026999606357032687745558917671500242952324483008328309992435781807688080752500672299655237754567995166879720238002719084453294341035664019053411385308694024819669450589078981233373920390263702341672333971012542085733201512785334277039110140631196056554343333469854792673337281877790945081890448815753560985603285232143180993095100403430422353551707451553805930106856617767697296795996260517996126469685662713992327874334094799482807773205703073376725647558578173760697836005159455247839646817909015547244576617647580789979435958595576093414139362893793045975524484065701782359590550632809507324066978750722749226614321685396319555530099486993948009935911799878709539665307046172471251851724511058935103576898272938624169860665699667652398449700488598646363245788475660807352875015132045984088657026682178882722426948877689968217861058574494152575914482547822341102370884025774680909962130166477427417917982915126953133600633365505597966048228324794111132944724264491737957663024316138746058379797273887957083082476237841540975439010516689935337767967217979421604639649804209015956350955369758874110382481853284773036927725027140121470940713871441704667816806157242599452)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [4199373111055454801342875604481,4437086614293658086721343985154,36672854840491326993900826643240451,5159836853209985630387390551556,6866343359911445854111929337127835329065279984267801794053,6866343359911445854111929337127835329065279984267264529926,6866343359911445854111929337127820819003533189369179674119,6866343359911445854111929337127835329065225941072272954888,6866343359911445854111929337127834121467986281501760427529,36348613619248818930112118437975562,32453915507237153225034192329905675,5239046876671308893378708739596,5159845313771883211573554451981,5189555874714732338171133433358,5397655544949697129464526444047,5348137943378281918468561475088,5516497788721093635854842369553,5120204632899912386988392814098,5476883707463961467058070394387,5556143305886674766909057472020,4753998063689829893392087127574,40891863459698680045194426265114135,5051103673118555368540612793880,4753998063689829904389082453529,24502874092334789106400322591856154,36348613619248818894087720539559451,4199393669877974005338281743900,34401432944849288853340232105465373,40242826342711010330503845198173726,15482332578464811853543015038876752724688629270757407393843461345082438766174313813535,35374988619123491063346348387079712,56249084804394564436884925129751197305144339971602996340725281,38944752137747086576750978258146850,126831086290862563891029626762614567283894566472846440444617403921826367242679609097360931,1676260544721728072397509576487847205041532556463740455,163706025371154781616953599482190788302644208735784,269077613150453358679896690115316989970815235133479280182882728063583472122532114432693801,32886730854124797821054468377034102546341315057195,116932263533857536659232071598319016421005533419053,2285681196533510132657742840356426635910542473591420154500192979996732795001595335875441989166,904032306555553959089378686600246694100966922827077168,904032306555553959086863776766251526758219632680900146,447606166683197760683615782468577704922341420401486074406953391667,593311274548,48552154674371923908149,330041766593454182076880438,27422946905149825990960749471700535,10794834846150292915268020629002363706244437561,1039013190027549266857549197595557827789783842051594758358410147335835827035048169123435943482,2236876382549865697117407674203245730881271282767092190869677442031416146958640710873062479419,25742252758785273915790164741745907704244207051760855091121299668592779899270392616509,4753999269073820613670762747455,135576196673,137186809410,37159692092102476203906832300873283,21905774932368840270103697900541508,56249084804394564436884925129751197305144340133732581047309893,36348613582981044467807019990554182,388070205934956382462776905,25962128096456084878763556424652362,38944762012252443301253734980392530,999834466600130817667909504981141722675341968474740308,230707273439841717100987346455871345035117030475108727258969259954703810008661,154937996649304294823732040184644721864048277296728,289786876145961771415217476801295685209,230707273251118788975740086768518782995656377490154302481597709495844603795034,1889953982473165185115069808220457087089605751869238589480918678711106740140480091,1955681867512130592520255190524013982426964112161152853530084068895450457231599075401149552221,230707273251118796207893097105829669960222849271444735891172198209756295173726,230707273251118798618594402638161333933970790412401499037731486795404799743583,230707273251118798617466473943078121807469632321221667368648748721110478853728,230707273251118798618447283066238208603568389097795069356104087839675173934690,230707273251118798618349203351622791716633454888057449568352488535855423395427,230707273251118796207059407553861823833278226071491964046778524614566184064612,230707273439858172548687388439502131160172863904399684399182741414314507081317,1889953983577471580299103255327327598059247862359443638680360047293860998479189606,1889953984019183346491288342166498058527754940890127260273106467658252718814631527,1889953982473165194990106560312854430293153643732207107967528236253732681133430378,1889953983356615697198993219671534100609515016620725723446175449688496065481643627,230707273251118788975740086768518604546138646279289046872539578557686224885356,230707273385925115177927539201830861232673143753085533667176527813200497710702,230707273385934988205271466438083791047768487856115430082370329292380589364847,1882348074797841193738763954119327337541085787209497304040647047193344543449528295769347298928,246687868500345964360820297260536580319476739906898486964317466250672126687174045196981873,1629755613732468670563346814188417931078639798540574136427651310797321944866281397202784360050,198944777066939077031187562737681308775439505268927200734849140441957477498860924238829176,274537909001226646639075285315032517754802000679597822085237329912348750656834849618105977,1629755613732364919040151108562907668919827199219108359919806290216959953622848406866696345210,246687868500345964360968580268258386257378182021952723124855746776231599814122296971204219,246687868500345964360887700428257007909757879341944863115909321561453296875669573184886396,246687868500345964360820297266964406068276399374319534216756602879250257441295803582617213,15482503032562021488622329129915132619625400772485770573905256957289202665123725809278,246687868500345964360820297266964381548347745520097800483204168474303319541469848644982402,13350957987695533416776917991775281172440245014959029971571749750244614101818389103737883316819588,13350957987696383349254937433169279041223006055359584966824259190080759671116269350126653973304965,1955681369945986444366298704045180610168605565949513548648144957372900732786247002976110352006,238730635979741911936153435970648148894270774579643446071542779398473079529604076654139015,238730696717789376540316031441338973423697038667211384533086759769365032559015933036566152,329668746621658110020739245842059761289,507523178268872550668617423935264783518780668732673162914016534822455141111435,38944762048520955777494148786427532,36348613582981044305644446177334925,34401264526974473574346326309705359,329669233399488596627505512079257245328,279024077878642755719709696697513541184453992792174733425359280468092221342875963278923409,2700650360008570969491268022784478535915155,246687807762291260211210745733510035304010528794997693901584392901147209647458114010453653,2814859607345034342104000622520375800075926,2020867018754834140044392041908281408796736547569212394872767198797993038295594462637812717208,36348465030176330060011458282919578,38944762048520955777467745472911003,359576863403677153798818078271645521564,25962752021863252519119547878774430,32454083870705731396463146419361441,460792502717600271866961306662922051712648005312907646005254788770,329669314667782341738987399898625218218,460792502717600271866961306662921970583019262260771166402768017068,1039013191181045975085131653282206270857519105744292527415335508753627128507912690050901907118,2880264943523918858817294818103130658674352,38944762012251852897356972601284273,6866343359911445854117913459336553896412344241803829188274,42269215117469833962630544577697459,73348596419527750457012,291385510537071221578340021,489430664676032717727171588738613201352367776769039075419748207172645211772599,18056804426208970589512275409364290375377104613987189057550360992488180204985529276761888590829241,15482503024420169290840571579912259400738842483502143932889106001618008550204131612346,126832664842748080034794131755416712667278062279104322453918531149979555510306836153472699,126832664842748080034955901308446960433282317299441535582063383912929992746672637906622140,126832664842748080034955901309652163966476560006098007151319255864821644992009732533098173,1889953982473165194990106217033853276334049371462473026298271105656169312006543038,15482503037085149974463221942505768978354538145356336254624109453406270594234763286207,126832664842748080034861541496317136727195225453293438443961525859342752988325869897225920,126832664842748080034955901303826915434417833099531345403434260169645657452920445713880769,109371047835208773125612147755670303055944366605230959374334404539569850616575989567649242578799826626,15482503024420169290840570374537086705919156274894439809976319481400464431424941692611,15286696238999404621287686225371088935849489473096431474788639023563046836313332430001561477682884,126832664842748080034955899662942403112076275144472353024712878930194127113092774558013126,15286696238999586761317719809847960649620340259105981405648358198845156390777316205291180059891399,1955681867512130572618268916102292109013236935871580710621785322919092681845972817638253762249,1955681867512130572618268956540567609542673012352724807428715248530858103105968899630780225226,38944762012252443229207136328718027,54886124713160943964457022879617278806393567091634496792363453611985245901,15482503032562021488642077795877309012990458152920340963619263470842676801613975099087,269415041646639487052476478322663701749358368716330705,334986226591504508646749811319785658066,18323802805699812865468530040060983043129763607815642176090413896246556726183212453199666647766740,1012434350459255712563682767634589962052278249488466834170121748001577425701566821049643523655109696132823,2200125687106087721249955867971629420631066808896705299612846521042081425342453426278802233049,246687868500345964360820297266964822907063514896089007687147987763348201738337037522409178,149024512430268896561314660318282477552450409838320573705589195849082726816767909907025905304150120157,126832664872393569088178559363450891047236339573715342464866215464215701538773471159817951,51227035617169662233426120782694757415700399369971969697552103,1306821211143746760271351067943078090807024,1121691652802420556894952824491749973464818,1350377354109706111757177282031937965823732,1039013190209667062997214616854786713614348689447010653532327256773659323240458069226690221817,40288013329350044784378,13069553010992042246355860416995210182237063697913593566974,334986226591490001536878426763342649087,1889953982473165196635811788730163615398791701682680783036003874062927754085373706,15543241091788857899228242073125494578018727932432115205876951952143637463402061600524,4697656369089957557399391200375314434337171648605806939954982806742067284078952823680241694286795826780804895,34401264578959464535507890432218925,19262645973352650170227800919204501702477379998986758069346296193944933192009194705524853244604359007497198419730162209516322190529501005,63734730825567820144780518708429354877008549509811414667468926282671083275250651305386842953706507195813959931728,35038548909783730849254422164920091577582686254202051822529350759158703963690478938824078030661936272691580935049792740759399,51227231776598893067199990651114232655275902568579609198335851,101249357518984266873266172052357242889152594116431092716246894,6253255344155504495702049634099725372119407393266725328755,7780118508980313275456053392321287636159718599688584625833962230081310523399129145185734475382307674437556085,246687868500345965244432552577452135218199554616391188841360538107466221307068198081632118,15543241091790624813696187977015412624285121487245939963393905529480535655731986012024,25802968593170301959376427006583628527412284968051809488849756042094858239761009448895,287035792668948325071079655242854368792929443973630615320074562682428621014373837812182156595084851580301382005067862606791350271]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 490605235009110586202227761317476882523841553764502582226303928209638166237361401628713107852332807293894775745141840624773312037855127473055153553407067974361310496974190823418059147778622082722902319071632357197085326262471599168322864621883843235694092492486836358238079355800608609267377367527655087978295327305447338028411845858671484926255561552382856280766934858462718012409540715490038395306657351718023031407004468717632565975366198337680362212669944374684940704861393606210432613218017046362656314761343695719280696053424372700461590822672852412272500822720272124432151566343139755437624740380831847678045661814939309094226045342286931941240121429418782719241601182773028766506564881558176987483576417294787920422447295846610625186169683636890990826261916051506530233744337405563945818239202897063810951178727721971681445143876393416840666471908113498249807516186038950447868695637741586225037358444174940540754870744843283296735691262493715408705263015739937734724224761411620945135949574255615555813518442547527628579498044986719833297905680392876155336806632136201975659359527546140832055565586617881617732720370320269550044342074446100213268337005285148321887121718224593314225692603935054024942823888695479841228853916729389708468547096697960464238186404004617310205308516897844355309573316596999941573542311715900180141339233235996905417797595742777592029138369743754929459774160092366847817292678703936042142468470560139104062669494485273155031449504623636022469443474717855242460601434982595794010207380784280798996471407594486926381826966412225396934173706201888855155845838435039614930226314003622711588211671894404973314285412686754604134612016844422142313564198491469673504283063391372121201463633275039603054821036468749462972960055413318059997517486576281294750516335683848491066397269294320441455300592959062847072006330530756210279947557956471377734373985467417297048686816923691827901027371502292694163846466531105361392832837627435712174716145984889943368590557641204945245237338024165532972132993089057696655466409236999797906128727299390271616366520146458457204469879334415061142597299404848798917933107217199313262796479405450812369033924533048279289783167340414737297652636286089678985543267809483229663867118453197908816113150665238556343975016747566664117361640894691568962162963872668397789678067102158265824325828110509796948668195428546192601780131091230561483235177601198256460262050846837808208843972127083798104660020127541329945578308906458104144035788211564900337324257765959123539641552980356532490794394881794942064859097104803456871378618373042378242659763797737049780905038934921344062962768690208079506561903012437331224804389155230503239500751426693357598396844285257065265237136098065253909992443442593771761949088999875981071045687870081071810567784019474912999268935883679053601798948138131137002736417683189159954594474511485134715556141893836336840517255668616463620396211911851268862007588336602396892848995873743229786213676851409007018471384985418762878807312023763998142390623718445914519827090642658032291703084237691304689665977380868251189574962505216632777894694419643708100365076880891222165008931368389785969355738576005631647323665398078063788964355090372171193916448140681297647958632687281561758019088304973191373893601664891341147995811671997587165739124017244472674707066376270268779652792475933664236372781519196905105596253246123171828527744953715531345347476344716687003149916212078082233683248144978740021638491107944181472973649719430530144146266445924621310654619299512206089926240598014392579525974085751278215407879830143003195641005444936575876751759771970319144240301114)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [15543241091790624813696187977432251411400643256719410354778789627424832696965925804105,1955681867512130572618268916102293515108545591141926031572349673870774835711492203536922286159,238730696717789376540316029797643079611761155261686341241445811328094873921165759685171282,127330231023949702547329642777800747793515738103844665596327716091109027094697567155230804,5051103673118429267748898937056,238730696717789376540316034734155893365900487037134457001671577662674242194181301673498850,38944762012252443265240331392653662,8511596051213531507648406466407787286653125137742925257676168323802712796787940544424052944640414,36348603708474949729382141777058209,246687868500345964360887700428257424748544994863714336586300706445551241172710807124679074,127330231023934323910477768936674095398582680574113175639205599851303928664358070757726628,127330231023934323910477765645664980756170596264174810524504589885832197397193946013997477,127330231023934323910477818301810815034763945223188652359720749333381078317459665597602215,29202639154565327604325938671959710642443533601246719247223741865530280218931432888746,127330231023934323910477787036822491420784396709888693246975864010767899885273277197556140,6866343359911445854111929337127831702287821140380277283249,30659640823734624407515535102077349822425338730535823888162601172834458432835339262387,1481023850745643818839830568894928259389877,99392816817882364414091347086537147279870076918198,70000534789114557758391435409569237740869134492842756766196149666675230847040884951404262675666803128,290172598959535248812579257,2297891166231496493352251136442,82977532836718069683546602859978324262161917225490111763216654262898580359264116639569206243162189099144829573566,297767761342142300345193644895234988503,37021716816154476572707013106378620773140314888987035447035542004783729419573911442320289488176125560872026171995551244524003,8220470243250240123543538936321549504460584507838876196297849230894604918595406072495159673747382126973655551]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 88262899139337160169989553880871093579661791874579229723579768630496351855270912419379143984011816961504624437367382594193653264561347783132335209101397608412014027606482186603414833339888020563962826839495964884050861769984992057318811357505589436677287549311042016598270727609412338708077861899431534634828532442278592887581620004626933677464097424012651863467790963200809176870665003703874757860208531930496187809874703598513990579008725153251011612481307771982619407414474862565100863253372549597075757442324851356350358918943624187269256396459620527532720263661728918261394815404861168560541399072292140029181256059490257099723909805010260688508356885649322927857464490842453408215537602983551794302492557314618732106316383254092345325383555034522148344266576087278189180884945671969536866456011337272000573021582719281354847397460576595019594764137136929965955803520414725141440051796436853685477678901424103093285095850862848316786078198408551913093754396375309074384390859668971681458058192074138420774039002219938628682442063994527269036767099786531595463885882957779837362784941674934784784907430315222171991895221756219157828925470979765274070402778950768731900393485248087596900903658243630794435144416307975144367005165856658258444108015775123729762737347648410123429260096627419924675375767975353351925802329031430869879183822331247599609580283900280713756868670633999151158662983731646736939098071922240706064771493602466046262052192984522546845396997460300096517566661053012754767219047425391188437857608152656444050941710368097070103839657753967815685719996507497254383633073716995491490810107255337211789676531285629142777440579494862152181688268550531024459987991694982233879097582872560395891690255975425626314433901179009526205999459441283392747405505755422906816863194794647001182574055941495316274227748564185165079595453820869322778483347701600208260940190333101402011199020480816234263685610874255155223893687986855039143332615457110520253504271782853298512203406853622418711390417315075258499865946413751729749370603303770372096488149260044069592779175645053933475915970894957417960048467798210900763731019789859764412268899618139051931831314899609343609620703115871718982821932771044932294078112582811294639212405021227742949124876297746671037263376691823803982997524384023379765738540815042397804512917045287802178155200705631768689749650060477599147598836127402662366331071438718264103349557259689750964439756609002633276514216789747389902195220305998725856565705083235595694846561553219615643183899737757605970933921622381529181502212243389936279871455207898486769139714030854398053962463737862034986372110144716950632761389411346932250677671558477370560626081166476152524466201754112472151994342887935624739372283135286584064466804180587981378487860448199111562453675146389026159571388128361264289351231708355577395911935497343594986171460168705355691237971086093)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [42269215117471162128203851665414659,2341268975356205878203607750531360696507032,850780496270947030184693009000118460968403774504092543313112046236,4753999269073784573876480514725,29141923337370838670670810288063274942514719345698910870496412116785474368089206135463,3248480404210434936088977513148,19179936792280429835188866617227190443259108029,1039013189845401795367237117481419346515274064665884430868672891089198339156180714345262586566,22068687843956943137421666868927176,334986145461851586930250752179633396425,204715715834702797636837746145348459210,47371563053654512605899,495763044205707625575492484694271843215743693885069814974971746159316486757071,42513168572060736269791727601457872,15420195428744582925653832901450577836379199958256361728523312918340296665272083457137191477418713,449627133650174958236083799896154636576618623363491444722426669315536578845402,335650840510161551546911232611184974558,44616326149128951774272827908085242402907780518865478000344248412412484319,338973910638288843731310175021873175264,38944762048520955777487551446162145,47375868976515513850601,38133366589275865827034436899281642,42512841725665005829744579718978286,281815158925743098524559968990955739887,19472836585592316709219217208810228,24345959509686692751832053838419564623742133954554229635959319426257009819187910908663,159525615574431453457948290685794261753,2572472060365292743725176078346795897862215241206465748714922350891430534246266378140908199684148962975450755567895550717,180786690877116401986188172019386981120,290170532924128617082428161,1039008714361270012598255159141813614213101523791985394368557579010097657017376678709074238210,104664517309658822036273337643376474000225201743930151869422341,2902094853357657266989951594485163613297414,314022468306305668797338186331449893429382704909584480669255333846825032196070919169970949887104815056604976431078153,3169281252668854067275066940172,246687868500345964360887700428256934337994180976691664232834835342963978096678986140457741,30113257783482819850001311734974039967748232500087428774091397029909360601470939798286,30113257783482819850001311735464450518562119522759782239962499617172436633291924019983,1629755613732468670563346814188417931078639798540841772596610878226449265049719026473503660816,238730696717789376540316029797643055091832501407464607507893376923147936021339804747537170,40891863459697646595110361531947796,273045939151197724923731110766862651771543540743856135875286637417124755623574155633793814,56249084804394564436884925129751227015704102211048292068072215,1399390641070818124469932353759919488375576,279013817936219498615447124066946610828923641795827654249003134974350818916085165971741465,999834471996911155712320305232785544656245452922002202,10275850398070104835829083850608863104553492526473443470353870291240241756778357262324718468024820074644609819,7780118508980446795017153162650067734009832703834401204525015415365122465470585737788743070228802967415135004,791538918739162686340244091067337628676010901587120967235453491998,3675934788022913012067072867348231285705587374842095033061574354312852569632643871,41378651200962255659681159054859041,41378651200960041708103350944766755,37484418636612759533123763828103973,275045491987375322287660596227499063659452017948557418419216334946382478306515358382988070,38944762048520955651366955906538280,12849466351946026002420297100849654852886534267307815148330,1023782637246374174374468139226923248000974142375566127,36348603679460730058631044003797808,36348613582981044413735236354480947,126831268482783738704264858611392100671869519256532854927246766688483824096311585178819380,89687360013203643877465227140255337353665070400406266985797098257817967395552156759303504346837261120,54886124713156122831553195671749318009051666401030278822914167023770966849,449627133650174958236083799896154636614732907320276314535103841440960204938050,6866343359911445854111931689966606531164231969888994073411,169496529740660502482443517802074086212,56249084804394564436884925129751227015705282820733988744960838,285804709479109633116561196507926567751,1629755613732364919036727815408369055973426524818363858359325717017127194695238137923525679945,40891863459698680045194425459809099,18190303615953845322208566467660919110938917806435498412280840378822449361031800789146198428457804,230707273251118789176705463920779368260966834042339010381850317497944115092303,30113257783482819850001311735047611731446597753286311848577615519228139592057984228176,291121297022968533017237208294028417874,1481023850745019889802343514673519327124307,4660646640270243614555805137221947414607766940561890657429766684460488529025237409905625890060448102136217859151885081438,3515203827222173510582773055868717408528869098670518788954346125164067444533595081744204374214916709500830810607443467238039866028988487882555176807845624650751]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 21057239629480891538841365600171088621535228395199695250502286823165168218895486689982261705756276879928416086944378190316035870918677772768525315933217600864888161491452736308747612109561525506956172383041985731105551799605564054715284480680891430497546244414093191815436050229888406096805417865022118862727969379345770958457361659303140144517103317738592571522377924132439333568148255847353947207272185684874605533882537078184611559086737847230029561210632085170175444183275859669777550727403317354810857674665981833954728062643391243796190318726246110539411617153375840497300657818384864124937279900143756076729121481790563443847033016914713487267010478412405695723254032403745560535097431980341361312873805191999669034310241763537389901613705092035377084498170754308954707202576243725075374279598787376119393890114017496546675433803192678527327895805805376232573474163151899464349986476398058075253399317498062985410314672670161240694063084027275225834075781353620355337050260859426717963110150748565440566586125640190487561681144311729865647868732495719884329600538496219021322339411062773917258795239507231168498168198910274724143433550616204555502202577720253178442668792534958674318058933490537075961102404959545557456281911090784594901350295379919177261433753425597646727514078683040165829484299326397767900233327701133161891938638601732045821567408391313280253581792964037638126435296860563990924777671540456527754087612903584189592558931206994536228648848570253226326739108224625961621579390339225757232476854072573149792256065209981739894755670481388462010242311431866668479780193760744738085790029966277100903444093263640440574430769423690860658036121167065542850210309455271908250360005073526887149996114897227842958730012957922108883366326875834348534882980516598510566997635667379679940268813956075813103646472695011953893566278750922607992929472081177948769659707667742210125248756856297041274535097402378892627391558275007423500384001406311714950019732295616589957475632220509681845049643064275285665656869344076741187554983325703137533084675243405608639719517711979535484001225710521796224351424876679029312755984679295162578042029909866751262794582203832979928211061374294394175307339962746972499248115365839637094688483746457611742367597631750515539735947580451488728700408009694425296343851019809121001133631836075215563232874065147966738840621240715147655412008727009739303928930629148416578510123380701139010035460326000027122175857859963998008634759990343407570720076893167509368485769227298620839053354117444009044498629164566597396167590848731382697631433291786396213662187931840577704074200501826422191180599004171425573934371713821419006123710767579664509336124526281618808932207550988185351897606549905801280033099481050109128115661483115329134033833080896453543160289140802195152355961660319323669275271687388441333023830626759551194768802070350976811928493948053096145792472829900425774407015247708899407246242834178753347878700958361338662717202419792908280610083423636571783277504329279042364809198273289342532126617636126484952366788147989552968099201666225001846340518269993759838434290686588465991398152682416448754166931955781363338)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [571203542257730897065694986172802423685820895887808794072730823185837061229609428399436017208145811185078,1583734490105746534289711314589793222595873572528068025680073287309329491697091419520747418854815802776514717468510638950429328931387246483973668201718156188843087331327505958360665386176222601908328200865190582062304135482352540425678,216849931317404409338251358259421851318716996276667744455104789985161837923931950638439889,4018393888473679466764356731990116648600831674146644001134998480239492578903652658440960525851793863893169380656991025444514712820627888622058933793133836381061985797575772605709842295573190953603196474338489684487365428750727816385211884097347071]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 4041160520007356070723967266520068012305249955397056658355103297240844561696665470352216543326542493741775873425145692144023200463718022775998293777971692330522916364929052810825018838189089776920531390651890893372242890005727667981276606641705934620604708960558894519768359785942674636069447085961187986372737307315845677079226850584559768590304063751316715503505643024146629125671182951307956309739091295649069268509145087101499078742282179402518327301477601188900778914812992893435838574978197067170074405204538979291539022412679562828906002624866180232602224028638327279239394397931524164551154178830271781685437452291846813580593130350524670822124323852457255550950504298451993369345034279821422033762772645343080757022030853267689445297756807064078645758386987200387060889377557098976824738853303221700018317519607405240991059194923950889906775098457632807086861401802250559941847066156439692958669672386284649091327631007239569260063440220889705449332641827833746747889756830748134116902329778936094500614160640889668243920167748316552550302318555773944439001460027855199444225127914724232943935652246238834007875608073240182482661613098435867616247492893938075289575557492802323673677111888552536054039656725221345440754992431335240067959177337341279401465187601650979931578601959163007742131878215522713278070483548826714264942598351053099097435806830536689652842311240594768828540738740932687025657691340990434096128904822517942577735798281416407392859592273513582295744162782733024839532089109927218864629490345009218357891784170488641302545860971917454429416926143435241749668914725502678070134411527387950571053866286685310065401067293937419674117764133033733683113164261454550450097837071296806372077436896901840652412938814993801148630208220317961868171052693941410559382124420216581515335052772408439013140813985469465516158264377820747984233940893408308497974336212621913785557126977871324144906213353631268208368167411349212873287682547827696855609916446936340528738363129604567340960131215382738251192035663782040540259597758091577978352269835563213719364943635637174995660370665825983458264203891281942628513246442611469218962018899505009273744104546119838219727100856164811640332174199495676912768914739074893376603539674159329996567346370374692125353515081076482861878356282406474277964294748549411507974839030965325998324937653952469622577365301221509562811031683990397132213973204114006769550777252480035825677284326266260457253928564283903311790210014236239022472124376325609239730768767929019289031226551890392917522542861294004755719134918484688232566454455435606046124117902767539425656186623350047129374196249400335862504617929649679231703697089040287441296444401777017227401759668)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [69726994904505182084494095814805563013471669283169617012833267530021365902963722018149429557684444803,69726994904505182084494095814805563013471669283169617012833316532676693628115313921112471032784068232,495763044556223140177953345395400034987600021761446148563282467809547513142921,15482503036180855601584296797296251348539592233119548072763846749982167849145516596877,3387302585072822131430645243571,126832664872390854879344830458791235407084668806867661615556591385063767489593256750194358,200728275761249002707384825279825780408,228286848015116488918624736237378179625459578655444484363274180061284917434669245693533881,334986226650931677818183599426451021498,460792502717600271867362894306386325653102579839483032020640341693,1955681867512130572618268956540567608684463531731024458750358496143681311774395478485731483332,334986226591490001536878400371842358981,38944762048520955651369154661359303,314022468196217734682968689626332866320229888100062493868766713706098930972897284304522434189100870097495574256131788,289786876145964189709578563828674338524,1252389994361261591570544992900283451416287,334986226591503298392764623382986366688,289791501060241607873256039778228805349,29141923337370838670670809887162453427907985697906566058519970167525453820484117176042,334986226650931676047007867593627016940,34401432955729621229871894677823213,285804709479109633116561196501484117742,1039013190391792271646358810938410222433902702490422418121051718913759032641961103057983741679,51462858561355733348682598877810798089194893615786304993685087007817506547,896899620176666431362707861996946441581986797663126349316273741557,204715715834672573900997509266607873783,204715715834702797636837746147764379384,238730696717789376540316023215021390350859243588132696870663468244414253690756613928754937,3675934788022805149242937501784670587195698563315786403827604627413066623220555514,4199393669582826097960979570428,56249084804394564436884925129751197305144339971607391165980414,2700651025758472938690081447459029421301504,329669233399488596627487493281627512577,3675934788022805157470863248898198238250516653303245939639261401320709385054166786,40891863459700450932625502382071555,230707273251118788975740086768518738339716813875281513441527029755647487385350,198944777066939077031079727888330067881366343097839840958797381210615525797330583592378119,1955681867512130585283249613206562716521266252178005002661136568275675397401948707443192995592,25962128096456822784548699386715916,6866343359911445854111929337127831702288127457731027705618,126832664776050023848539687192556072572665291096909720565023546275536906635275966106148636,1629755613732364919040261509537925824632593118723723467392803496158114808074269085584161513245,1108274403790736480951674381407990294370850936081116763945807896101222366198587313043636756254,198944777066951742012127296653859610727373021881344288612389861173529220899415301114306335,198944777066939077031281922551016336014720839286513884677471915050579130958984110731173664,198944777066939077031268445869495565053689843654600086228736662218619704229407504896368417,24285251106804086551658638029502112887626892656796101896886696583816028070890401439522,9078983915853713251956116532494256491486010868376508530244058284861213627527523278781606483205923,13350957987695533416777822617472447705216991663277583201169020833784630685363868574709104503168804,13350957987695533416777822617472447704212581795898199183753201560602635469917201761563495688052517,13350957987695533416777822617472447705216991663278314130393647873488717660065972897405824517283622,13350957987695533416748874263825359306534310082334032392595980069281175531260910870579377305296679,13350957987695533416777826040765602243829815455326690585522102463494145885079081410127318452018984,1108274403790736480951674381407990294370850936081116763945807814971583951887287709614070832937,1108274403790736480951674381407990294370850936081116763945807814971583951887287720613214199594,1108274403790736480951674381407990294370850936081116763945807814971583951887287720613213642539,1629755613732364919036727815408368051563559143607469395876423887267305707133071217744794885932,1108274403790736480951674381407990294370850936081116763945807571552927923683521037560669675309,9078983915853713251956116532494256491486010868376508530244057620247215735069586826878079832596270,4575734696852143495494330949423,198944777066939077030850563404341925778006167178926041777877459589032791435176622003068720,13350957987696383438185076630330847541008833814115107345423578003610143712713458617200575662006065,153389468671459924728240546486559880394261691567327043638653323355591639706132341266173852346072178482,126832118452303468334747944231178419703740071541473776979803282114810388940613207167770419,56249084804394564436884925129751217112184968699821379358564148,87499107975236330688152045201237348870618263246596873965561068314682981181623118700342336558547640119,7890531206629712017982485036166951203023283228657233651181753787742652759549488099958781797958015266641682232,157130338433506683903088477199329891199830707314490,10948164064111772934260891873536382422156553378034289634441712040317614475310108190343031886552892,198944777066939077030837083431008227849481713790999312659519172042308403382684555156135741,74560943678225587726758521093732994481741478918279095520865883807598477935626510149993476949335846485882420338494,1269252068551100783196661989536552886299556817265598271,18191468802523058632625271789281859893938432547865920179052978696387186682305203867994140257460033,13350957987695533416777822617472447705216991663277583156567530436723384402292432029412381491208003,397747368002151592428150597,25962752094399687247799226938990408,126832664776050023848539687193761349689590738192260906746785893741492953574133724329647946,279017824913152240510141927389381649079620012666791943862918680545612320799485285469953872,334986226650931675751265480666391519059,42269215117471162128214846781693780,1043089252548032926193292934377080965247900554544462329979456323387321890111482765993134890837,127330231023929800560704707194461307336263073394716424945324324441760639545002436569440086,109371081226307469704356500381537163395563362738962347852440552254130508202979312948506392147884777303,1043089252548195963267724231437789829551891891422026941358268656073787346177064333374875606872,15482503037085149974430307633146978679488976353301141775611186278413686014233589686105,1889953982473165152202166520218884838018978247720006914019935581670713582194368346,127330231023929800560704702256139830072851755858934923474462363002552461330560107592654683,15482503037085149974430307633146978677661965464054696848972623115310740317136598441820,67943319133899349641683526379307080124260280246989889031093081245143367957975297905991131167234503512767945613149,2285827428749707384236885849894699253836888484802550428921488809136557939998319076726554402664,19489287279121817907813055423679920577136573906969357366059326584048979741695472934766,19489287279121817907780141515614231738126497973713766608266277432800645015244925738866,10714348990230660033799756350849642449159985309126329065175566191327607158298657078063101519175648,60629267401297251748124961046779644648899489029131741895131880505738698731,87771946927969566996887604026160270943515988230915407512405534060810832403350186331920413813423316986,2285765245982019354026976268648748177868703175980460368459127036317076222252007620743662051323,135620259285535976174625672373741714457030648511535934212955293787410988728933715843610526667863662591]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 9238419113273289022668549782585425893732603302711420487791464528924863440809392521798939895908742856216048399279208322497887452254944400952503832861103540780662865518542208807497923791838226143052670886510531195576805864995485867064160367051266532173534026476081865042656064992754125114206666848217731760293682888068733361732193022941584200844007887372694770229446718579857987465454613191172866566051908389816530098543648866125770089984772170681819059031340492105334284126750084147828982399903620191695998583870087651970104516441037448651582498340524986518578469254872382254442184311427245216126615777693371654291674778707886467948572760107431433865967459486691922896419896376361088351418541804430292016022308751780701097785789987198340448115759229610679182703954801862887799428345242250596078898476458433079147158165678714576297589107858411547216824966545575160014757359887875103338728025395625943854551235547699230515554196134151229995109083651783644905843968657085527155621695262698499799774929298845886592325163825872876891044014731410779483662032167071854542799454741123295060954372171741115128220885459383478535725177675766208255983156773326875222748303527061809986224596262347771222866960015913918697224678216935347969792967883565526903772528746727678326525105421237542397142788285115696094699721782465217384127758900348571367888870744426230258125907089763833297816830121759734357502762369573372860523922520067994164654956178081949876090160503098448913559477471610575254483147501326755073468892625160088500476289501717653393029977438743337196066873667384825234629520869070196906807479002164420587188264354928158322160750978004745967311394553769448989186177489195547173197642846340862257850969345231763591718326252422101345979052835917654144776744135867128950327879840911846662452119415580790587892974655396731945843796989747143079078619318022606307338589088746076416616630991608011184342145517607435585765801008683729353108954154771803890140670053187417469750103701643312303886101035817985504388119110522018598648500920626169148833866714169981112701309877231349366183731604600584154026847652085684598568334329245265874765200810001469278256645988713874563467960833916398545682109479111857828097216146013167764316983827520026685316850548436021019490471374782275487275679135178583868168859301086472382451679926677538204065000769534902403408927130812900973163242548942719414487989136648406246712642336487764352550693492827101143537149776741927860528631982857434529967346946927779413492150998699652375347294850249231091164427302481032842953472480644170003874503651465745679413900636690006367537223635164067528521957531253696617168214539482033554452759175066517140961499124240456463275475698123267289969306823180110568992844045276824043931025181641831634198637699749445266568187805802113532163051599933800759105484769675640344962897523137806923133437381169179481097102111615458260673587201471050828913467219871349995979116502055381884212891200660540599063487232943840291822919911753513384864382042341603943911059652881658661244195215774412795817139404423430820174012167346176174657001832014270553663876960980958390944457931465628646910718035869475009905038988632156489249989854452566864694402193955671559214925803439480)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [19489287279121817907780141515614231733010974623222193794446120804097474017653474566381,1039013191181105260634821145707455248425634172936120577793219085272144533047856040481305501954,157130338400843564443795387540773098955725361029422,19974954502178250175510006992320111459671576332985228674759073906532200088954776691175,2220496046869365884058662898884389539909535865043217379983904450821870171428155845403340546536,38944762048520955777485351886037481,28162508941786961544890147310610126768514796799707735495164603183833915884,571203541823825910959784203811191553349707816510730697939473040335536561177925198288344773175754964967917,69726994851541248896458032691795843914759254945157557728717542739583516234597556495275164797021299182,69726994851541248896458032691795843914759254945157555901349836122785529480558769977271546922487882223,69726994851541248896458032691795843914759254945157557728717542736924816824401919986573336711866196464,571203541823825910959784203811191553390151028123369264989333420567178088962990916223650988256836571996657,69726994851541248896458032691795843914759254945157555900814580119083484901360271834596958042161521138,17756431249282410461685892213808061954448076542970220984723522384825145327266515964069313342448115,17389308477483504041274247858060170184750736703190171200489869234124774630663745618301979694572020,571203541823825910959784203811191553349707816510730712913654065548402351371684087034128389343762809201141,38332820804573445018276267602913535631694286297955579141109604901761258453566132970188032908856766305083878121974,571203541823825910959784203811191553349707816510730697939473040335536560609938497594887726663694473601527,69726994851541248896458032691795843914759254945157557728717542738918902236705098558823261266881126904,17789806046718674681723314427966961206238743801132043594854939535591440829248648883223398331818489,69726994851541248896458032691795843919696170425215974730143239815329356523237719980567275505126056442,571203541823825910959784203811191553349707816510730697939473040335534567011403063735794407639809330881019,571203541823825910959784203811191553390151028123369264989333420567178088395004219159627857855858824290812,4991224191936219435176106052381152376162319247510741088264103867981185480472521936149349476155672748254929405,17656306856973617801573625571331364199076074768484752796733249435102552096387358848846963201384958,571203541823825910959784203811191553349707816510730697939473040335535231544192085987913903206013010551295]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1289920186293329441327194550591406868647150611656180843984867616574657563141865203320239518346319439827673735643340474380046199889453535434390886875629498029163908649416384102704809327658866790142853196851433735239489282822191926454510786613898552508974323793909905915247352102979945080811840326187512932466673822579687892633964288013937562156949287487345587832954460970647495164451977160011390135218310298249410979024409720721976839765788022853393971974300534204277995140206301126387935861521340188325179333398513086114934580003726893769362895706966343854068294791656433396307825494874297611731544298882937940482023422919613073004325207321596461298836030736473954157647481969978693022238762379537375950996431331205013963344183261056171753107633195732063988110506977151550658640394160690004592679028112905859653514711042457055324101340714609916274689638057425819467684907987262546718420564099951854768191791607879223744376458142058901285253527592638274780999897202212388255604298210823613947203292189830987265982586979369609753961377082790109664481372870688399153738306606990332086051700431964371796453094747902663587915328253911712246657918180453883225706485430861459186831891923136390452889037300922981168129324154050921892041920671767354357533627830361886641782992955596482812539261117618232537236732853047504343105505878081846758669518068461513537440656212559824086432251505211532061162050828748829908683206110788990279388164252032951042681276594564788431143020017395540899887276008812054467274440540598340948073926599972068172163070743324356347800191791830260817459701271110059705372821300351452633963658741627088427257197705983136632840058280703332764808592674243198432794945722852885824311531884742029074341269967345711427204046349973312616863705515077961237272122532780694185831085716643619319501417376395812150199672359145354317724655893039340215414854015907326270037188696667143473975008754499014477540323870426139301167410345520053249007582196014712639383263085200606021801031221922996857017058769504708173772559352963421059963263625936549024394066830369281804658386069733166836759301775388392782401861924407754472570153455560730324727612868427009204207942527842881015374690715787741226096858207018383077315331847056519491284167442493134259767428845236678813203695188491729122875302545574410692706109701454395547045126177172625790404759881638262464521653528244739108538033182483109679693512780090619648096801179549260094458261656361484098299151266233079390784852555536834494091316103494041591163086086275889764752174480477762406743162336854925259357045541323319514057406208906339540562728013818454146411586187756820374018030485476044422607031965578042315791838960372281864130825861213009085832012392659290922945154044787556985104392701122712024869236704621093254469635191142545851902144401039908385794021308426782110448600953759852438106449773355687444305391524676065121552948599589953073523850201374827073766252)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [69726994851541248896458032691795843919696170425215974730143239815329356552961582059271522578822439424,38332820804573445018276267602913535631694286297955579141060565044453550020995012847543901370454867314772921131521,69726994851541248896458032691795843914759254945157557728717537294401031501661875194611230478793024002,4679299414620781862582552197621281205040806432855905656840805261428416898702286581595180708817955551545762307,571203541823825910959784203811191553349707816510730697939473040335536561177915291138596574022473028313607,69726994851541248896458032691795843919696170425215974730143239815329356582662471300091563392433758728,15286696238998858178961885283447390398859218405337712895099193558804210836088367512111199650947596,281816538773337057115110561193148195341,102678206864398370514776579167725922212526281564691,329669314529127008577261581697711350292,69726994851541250353489357301028727295802374983572194553334478833291512434393901786047595678886109717,126832664939099763261086565638117022183320424923603529534451776620432297308161713105642006,571203541823825910959784203811191553390151028123369264989333420567178088394994315639313574813659631297047,22168296570486207877932238640481003492485800532,1677026496120563267219174400007322886513610,571203541823825910959784203811192988993831080561363011110553475241302102599621547078572023437564003328974,1039013189845401808936953912746988950088398548503389000010784895757399234865137065591459816399,126832664776050025504958810423295791418403790974466883891136674609768263599720637443613648,1039013189845401808936953912746988950088398549234318224637824599844373936969459762311473931217,69726994851541248896458032691796019164286020576338258192206234770666760541516586917078730845796279250,1039013189845401779988600265658590267406817604952580426970020392302245131907432935864261944275,1039013189845401808936953912746987945678540148585208305138619155096316303394562242980677657556,15482503037085149974397395131274687190561562405201636204270416265422094401950901085141,1039013190695423216190966771146824741930549386027533254567954721270426584455179557062618653654,15482503024420169129023292287999974538378967574797701286324293315332153970760517952471,8544987156873485731389025656095127904891194301726031152021933632858243010516787330733296732087256,1039013189845401808936953912746987945678540148585208305138619155096316303394562242980677460953,15482503024420169115546610767229013507383335660999252551071461355905424394154683147227,69726994851541248896458032691796019164286020576338258192206229326148889826323928167306082117115552732,963159966131352167577879596189180011443315283263625010495179924666979561235765026279401583981053107250141,69726994851541248896458032691796019164286020576338258192206229326148889826323928905338003242069631966,571203541823825910959784203811192988993831080561363011110553475241302103978993788989104588039254312068063,126832664879801548590263460915402237465083608092772087698518742944225239049661526785762272,1889953982473165165364194208126554596807168644357881239041462079724505825295213537,69726994851541248896458032691796019164286020576338258192206229326148889826323928905337987846222488546,126832664776050021971264680865522722384428674720395367511527783800667322401852798076986339,69726994851541248896458032691796019164286020576338258192206212990599407366817186284705749898155369444,4679299414620781862582552197621281205040806432855905877532137960584862537653242353235734995835875984100402149,571203541823825910959784203811192988993831080561363011110553430639811705538375264007135604254823891968998,13720495152550747719153422925023767187049283087357867751649865885961995745237884610573929295047839941125983708053152632899971901573669863,15482503024420168697664145613589737823706859986954801691868831768992630163271789847528,9101677655451844012672058922260997331776295783642863889440410650604245619868741150124537454746334653124715497,15482503024420168684184172279891809299253472060225683333581285044604577671204942914538,15482503024420168926828629601731841183882778900753982611790453351726992317233379156971,1039013189845401808936953912746988950088398548503344398520387834511116163428591768868447855596,230707273251118795604457640956740470428815203406989420470957494636863965471725,69726994900431110132084517826244894459151132532761119611565066979546149115607064905523038536308630510,2122718320005406892746599482546979333100154282380636827474347463101429253501271389459615687664,6699966395648425844856615714741566300295103373341851140292155654185969,1889953983798327463387160814280485162263760560281205265535304740262165919197668338,30173966186363327797837182003266194349953318777099806840941358423725595505701799076856,1039013189845401808936843484805439296657926225253143966954594613416392148050140862761847497721,4068920474576086428187012400393591144375132041018325045050686216767501375594996735]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 1743119285201391679080831135577308913940498175642303441475824258236127484079320556114649336720845098223096779233554658288899450136214357822741113565035366022025023973535994468155952583576049254396909130347728304476681928685416850536491570433192504820047099838626822249298398319590073842546696401145253645078716419763807417464703284743006813049030765079233623036582907378322097846658966774399028703435363527590052307994672590207889057696489064126916740964092436628783597008346146488203781952104667524499284655815927558818613077088794752173256528697925790135073852760807721432756476769424194723770807808065483930227549075087147906446090908340595171932850078562024177516993168340664359283536404189912616979778196074157776754348990377638404693441580727050371528783297689636470729844662583015141772210639543072867169967871613616238370567909296941219941522858378496185970308576831897423626652578838866308674009649051428793578239668443267579676412127496837311815092602764749937750687599524287285187213104642871266133567481517347010589862264327282871029194554500405422349116116709811896227886361501912677825472931777383913775090863014785477140324892684578170985052724564150399122437590883159596982595787497473218823501558943048471518990940500705038214981648298448257639053590540303775253013587975818638456421895463023794502816168477798150285513737312550008232699851947577417491259673769266488224860653167446776385805856555368340547480969624999246359037935863712942289937454547414782646870089567595745743547709794417949568477250816231959709774061697943428309223687392418943369419240216943507103841749992625309890248676277085425428744900103233178656414816599887822841121485153801545456985960432337446121519863525719127201795750933729615066824430660946337216977771619277075312610570834639162827070248815289886945795766860557298142745033508939414368498360807618639445927828405798997630470567774320590110875791816529042685363802568243515129198697996310001558423598769574049167764172078165959650870318972357483428884592105424506501050971736268881391405619663239990365174521033332993798880514867800215311238365302847827796911672838156599629594142529248356644903738231362040357642988429877739144987129427643347152908251846349639337286821449842373668347731638591178976204125184188753531459359808249991989964539541939000153434528454306289879155558208176034021096844932271283577123575302830898671150097509313254973541520285860144997393796855331007896071007955424026667202590553051721107478562025420157619290335627401544310544843213838723192478171868392964921840926063006913633692541635514345750956052943583768415012466356025139833389929562328322846428889086543466471323612425259384499394987999614639438735570188469421988354225479165618476742322348873276827470299628722645539753259154582194607894173861475375111326530213018062733256747113616316020676938213475019605337869888853378560079569925697605148956268845634866024779217141597199486135555823916246447663574520548970870063359124003437590547700772352321577652565441443322618526974444944545636421762278911026)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [15482503024420168684184172280014417926373129403324564352944782282370574996242396881923,4679299414620781862582552197621292965837464211958685787017654069310567645856245604874570979005231456231465988,69726994851541248896458032691795843919696170425215974730143239815329356493527159037718148907547075589,253650333072035509654796692668474971871218677609927695584729715026998816827264769672979646,2077903528526114905043198597238669399117283565617148751336550515087710268237119176690973386107,10397712951781954973112995359402818712173626983854420108676,126832664939099763261086532725615027283201088804529752756752042128696170476300517846918533,6866343359911445854111929337127820821512722750948676085128,211377857977196408066011852857530009121254016946152304276273066874135073084479722932512137,573444380992426462627966180060990031941452610156562764976114209729190677565538399191919612540416224765322,8544987156874335730567815381690898722276289901016176079757484996942892217436638064138917523858827,8544987156874335745385584079721857309911987113257726165212114144149646820403786275237427199190412,8544987156874335678689340679499534397440680387675614643267635840553715423089442747803432311170446,8544987156874335700921421812592438267260728869921569549556440032543670229252074016198785417454991,1039013190695371341334988183835860351861621457079258154659235015546232373682383622627777422737,8511596058176724861827753074563322696421660025314504990139616801574016896022355730687974313141650,126832664879801548590290427445895422689488691773693763958094853183786187713769764554909076,1039013190695400984109833125501515456088262243852774200912724134990637432607897016114236990869,573444380992426461632773316777803932241503800754251050945263346534430032428283987180065248682041944417687,6866343359911445854117913459643593254023623987307407386010,571203541823825910959784203811192988993831080561363011110553475257637652082061231063790528813587864069532,38944762012251852897356971795588509,8544987156874335663866138594287786782362510979745714975534918383543923844970036704483234921162142,291121134793357533458217373533487179167,1039013190695334286053646992431022484090116673184420188907359490548488160979298241278403257760,36672904358092898409111822608213409,230707273251118796207059407553861823757050988034925396416783617305411278710178,571203541823825910959784203811192988993831080561363011110553475241302102599621543451794690707660185118117,318176156190744408206328968636210696862243411376266115039702486769440991481302258656864376293427557509629127574256396654606558632,4679299414620782005193473868588077302973716127097345538355112307660420122594603600140617693274235222847137195,8544987156873849996643085695983820499537701935069922706764192936010885979407777110874900555900333,126832664776050022412976447060118804747322859809315151140859075714569511050779374378919343,371894766299277471012069863650931601855066691239587107243488795986364506758663772969896971841629438798209509177009584,8293864439801091012441885100051207093227320300708307890985038779323217469330308255166863885057206058165052858,38483200975584932143333668932720890613829511397900082709689827667936666887925098550524987435568667183570728625597,38332820824733610190792076370401961220731187512214659896089686731701440451348200361441821242591076324599753713086,230707273251118799019200985007094805955484649631959950830638856425298740487622,1955681867512130572618268916089127870853722205019721276717886702919696798354802057789240616391,1039013190695334286053536456643102336022473616604638665267779738922006797698435495994868213192,591068425766753118604142688451202775468879675784838953115100200609284960215711885991647088796131056212696218055321035,1039013190695334286051438271818975129313923007109081552847957099975333530542931476577358292465,4679299420362849231924675364860404487750887251636466185428989444647366321540012940195758262538931646417184255]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 2005517504484206332585817200107380587085947272649236321838202256560373366910748386700724028764053674787968473911722781878611436123984573867047387698394825562430600568014541998666134646330767643586374298923374641889415819397963725691965877582012055089691137620171485001413212424074415917329782666872717982507518437685478255649769464284456492327793178774059680481813437238724039015645538268729534139440720046309474851956800409453834952454246592653247314820493325733096763876373899662287599807000796488170182711997880581507973553616161752655190281942783784873065443991720764916705381095406474964630166786302388036617878492821507665111333300154295699329006777615159355094120254217033917421482380426144070675397680698568090436438804860241557204884500563421030420649685959058501821794112796481602314881796011247813813334513845771804542489869518014383158039746384796564515226534521403231814348457562222476175648670963102949586191946633613920175784615028825496086437398227551858526357719276148091814093682120605280263211662871516163261638445354539247860926124544284407562498462096928837080507317307629623000773749676619569362647530297079077327822238029169633811381717007661538187468669224514150698811943025663414529769298591479909530879926363825457390199544034306967236014199963638094270888071670317535446292010710911948186964333485093347553547070674906634955200869268056280387996242426005842010548371731342038416556600532731021425866665186871722295010307514002305782892358855973296254093265920361084869818409379443998177624793184697963024604793765610341762378688148376061786347163260316783377258983956252704897384486480802491609066046946119974929815683631901641949321960062783882115555671741603919163097685419464041132976311863341644722886782612645659772610949562987580888383815270241664501025865254406839672107445349942583037234925511491538768214338945128786921209904897310601887331204547707668552291498462618751945537555619134172044812298237032873132927816713603249200450913422926003419162444404235500033088534315268232483329668545589190782922750907504687613711555707768404002461990431979708545645063203128082258695442276919355353901588255744188720557122177817254812324632709846904445705743935890196302108123444796968716223170628388619972655395757575556610942329171005780300529846868224239067419112294247582249309947799931316283871265778454788781313188844955408804461497022865524654136251982488371708857452227543197648582844943339814675138652498057629639216251270813307721125127086185973612658867649131120105282846034891541764043460225197103080506967974940645284980969126840959029785002188861101661246392412055232295896606842338001975854135754352771113986039361577255709690189412915362824418214548009808771942138115585791484532155063977778695975468465024025610708478320125786816011805826138161269308722783410839806428925976616686242032378373560224320251000949259724443477939274072167690783910395674706962447266670111475555614288760073808914380599145016180077722992466724117)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [126832664879801548590263460914397827564772206833863590509581881690414942563637103314445832,689911107585615238101013668923386947819836651385255634526058057391680842187352612531567461326319773656586,689911107585615238101013668923386947819836651385255634524595975858751527282657025908422913749090761287180,5651751793341360030523503975820385876540101848148014158037467606152649459199117179839428241327717868330133005,5651751793341360030523503975820385876540101848148014158037467606152698461854850513576265475376651080975885839,34059303947290873125129433435638078417154999142355913584348752908938202815774403765779,69726994937104720899348270035981407649333768039280286778328008328752981310023608689271925620393223700,299846810304397763133056534,4892629212726920901409209034265,238730696717789376540316031434509388628941489389022434435133557121438291764830843207263774,29141923337370838670670809886328763875940139494734704822000630693136872916139100710431,1039013190695400984109832667175837284082900812695592978425184843844643971218665118464347317793,4679299414620782005187504896985085693805369379075925234957737060771363924696762686429076281059543991515096613,591068425766753118604142639551895312591119891858853383121187027234067696381768307192511300798210969028766841773860390,238730696717789376540316029789004831307735447234053251877783052138702426131250979858654760,126832664872390854879075224407289284524216180731254311490980885591891428074561739134445097,145460684794121506502130829015515643530838643040012050306855122597747634872550639082414115597730031150,2572472058110490000538329148224185995117357127110016641338351016788018740217826273946096032985707376604162833546658457138,126832664776050022633832330157416845987141414689406930110109513710951820550927052565489589,1039013190695334286052432177227615845816484055666674341195387561486459534521443918811972609997,1039013189845401785416354448649558801983365508318658278353261302073038441325679311078104868833,1039013191120293106226810411491248137934128816494700837238043081760293499151829231200611968994,72151907442232792982962569049506084975944969291175375422566064772155847005821005775358859047198092313932698068991]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 45575716852123906791353303041857551984381828047279654535658429925856910032204782325464918829723694480239533884529922425549655863855586850875987897538959542217398354725640622314901433346997935951439899741074801954097569429172286392073830353736634521744740649695197054113555103603802554416066446863134300147045050317502237274361452233062160145428323905834768037599863033322073247687351804176895802486497293680111451424056880154440765946547832793804211617329397096114411696708007725316241275142259133609293711783815109898481675101778567157495420121046554224519180604459388149286076483234570236783937692562330509358019971746518715055339706306558352320762211832023170652102714384110258887382345706847774953288613062487762213003846599117463454709200479076122712428845714305324561665363334251442168869272736542890326050815071890328363593612512073498057171850979412193827653881869969123302022081642700427627984419004519055428607263879511521483575448809750650619120115801840868714520660379530000616675500023096851793915047131500042931167883680449061002120024651350702078425144055983244616324847854048094585027788710911517553824002727024051208913511251446026388259774685058511815604145292006493215727965135744511753747284324113601698461954652763078804083093600974934213338823382128369719454713848698752092394156081965936596390707477758632621069464077445169678982834773051227924864189958206262765557064413762484777345333281443723716146952335848587998424282616292517389314454300037669126292008241958905804371103799226250145445060340525336019926589475112343486657426844289070894224798873333925510960973853315964824128235994087671201844913525190675935065425123501326323920643282186323845941761929088668622524919643956547286336840438998289030363097040369663387767184053965265687700181906054216259189173353554300012719588397301222977188230804313567138373050926961282862283196757058145236833571810297371609881562986198112208570010765299508591376403457546920499956331133843031882321203415183268128127730025567505534698860672513480002983549228119129964649271293463146976052548104874319471822221989555701528597572331549032111089232605318971449526930680465039766228276329160529818784412150706969371401921742171645094271636385908631492101889271233474033999282285451419558705036997779221604038124580623488388485219824773626846506377753125978854299955035850893495012189882508708690999910441928334460581158280028145697254888163366252267760627564655906749479705991278525606934721308473013126953642319311437380191107593967454051204548389563513908121612262769045395927139566501285280152290919835205498424607583300650651753715130211262718434315765486838880116532443391771209475253193458601576690988830750388892868890788486391591713082357553003474186759213646516858687699093929648823380833688401614646341386697375694403440293374508812192055331092781010319880640685331800985329680500559860999554206978441366183810483512895532154872894149891741880245)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [15482503024420168657217640782296684579479707487594265713685044465260414924811967506942,1039013191120293106225816506074379295871555640028000322605906372747443243224614870493494880767]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 669406715140187000910017009782836112780190279128939545767490105618519854205339517407267157969070929363133551699277965113048087519743161942750078827177174666326661480366333391347562529538818387104343059640568762249999827274154153906431705114885512927377617293043281647952671169178650763268829880730241728169103092853404076647332221964259193998312763949631241105748914266350788692035514006088964534090513060911195656310360234818278918716202781208263440572196458776491855873403065631067445521077939315259435765102458800459562330916656706035219520223335871683703248563162482994679087239243066341499020547652455844505608801248768348800852119539120296925633110211309885160209101660731314698766462080611931938851503771670966399858283140094381517023750132816472681909312832917414522577777746116508189455847542122094035924965350010489830745403646835574409841518283678932459215989729763377948575507720366942224053411657378806361961118964872089577610857770293678531299920421212807450043757219467547666221716475806203040608710700202692331028485657699302817244581662148286888941997956070661519218169605808982203134910615987474678156004684066980126444767618142812466685958008351358772018381869640958903745714839788858463698097283545491322237978201195543741328992948106177187458625155970154286763905709511186489978039246120122675991192943533384871416247544001553185561212913778182317133608717056249697808176574595657524416505494214558032532744697743650387222707916639647030879769894525430149992359327740622893626985432623069202323216123992195088514996777398871060368913522097217513546629180257766129212715933513603888589453169073070319863539652858375051526660776354973492479004051257726726659028266971134864295269950871802150809479076016045180869663721807556971345571518405984656970407722131258052123941225537495999562177600416435939088295885253591473137631181474115047801838787140748670966376666271571266746449245568345709498548865721053627090730244443444657635634832240465937796773261059324458841869988903587958060763797345625640794436996634588494901667117334021161825685572797007497890112284195567701714361141693604096913792986481982881903548931687800774670319261920026576863966789245608988703977575531189534150689634429776515251830722619482116624856566536974892331324950229360012740093731200519721741725262319475957699018687406298419593305320185160010879441116091690700687817859424700115028955563451826423393626968990507648189084889808955000894641703231477053161669057243158735281639979474750146721058845906664529296627354267510751496096995963637524387662961937322839795563781711421249815977300853060393457286822369169072203632060437096814832296753912475818876140601639440999949165884708602245867883959878625856032277532235734212387924191230614170506611342610854507305286159549076429948855733197943523112562699506353869201289)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [1889953982473165119289262790807700754331018980419221888877568904090406688726821382]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 7 s13 10752 (Replay.Compact.unpack 7 10752 7147313442619397644503719403839984145940)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 61514547676923695490278496453497234165139163166709249307235544132395026612232 := by
  have h := step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))) 10758
  rw [show get s14 10758 = 61514547676923695490278496453497234165139163166709249307235544132395026612232 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 61514547676923695490278496453497234165139163166709249307235544132395026612232)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b22 : f 22 = true)
    (b36 : f 36 = true)
    (b38 : f 38 = false)
    (b49 : f 49 = true)
    (b56 : f 56 = false)
    (b60 : f 60 = false)
    (b61 : f 61 = true)
    (b62 : f 62 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b84 : f 84 = true)
    (b86 : f 86 = true)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 256 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 61514547676923695490278496453497234165139163166709249307235544132395026612232 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (61514547676923695490278496453497234165139163166709249307235544132395026612232 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=45 ∨ z.val=73 ∨ z.val=76 ∨ z.val=99 ∨ z.val=112 ∨ z.val=120 ∨ z.val=123 ∨ z.val=125 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=169 ∨ z.val=173 ∨ z.val=225 ∨ z.val=227 ∨ z.val=251 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b22,b36,b38,b49,b56,b60,b61,b62,b65,b76,b77,b84,b86,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b36 : total t p u 36 = true := by
    have eq : total t p u 36 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact eq.mpr (j6.mpr trivial)
  have b38 : total t p u 38 = false := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j4.mp (eq.mp z))
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b56 : total t p u 56 = false := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j9.mp (eq.mp z))
  have b60 : total t p u 60 = false := by
    have eq : total t p u 60 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j5.mp (eq.mp z))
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
  have b84 : total t p u 84 = true := by
    have eq : total t p u 84 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact eq.mpr (j8.mpr trivial)
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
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
  exact block27 (total t p u) result b1 b9 b13 b22 b36 b38 b49 b56 b60 b61 b62 b65 b76 b77 b84 b86 b112 b113 b125 b127
