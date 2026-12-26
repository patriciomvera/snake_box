import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (leaf 4268551))) (.fork (.fork (leaf 4276483) (leaf 4309251)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))))) (.fork (.fork (.fork (leaf 4374787) (leaf 4399639)) (.fork (leaf 7147429601283) (.fork (leaf 643768717489364360317315907589) (leaf 4243717)))) (.fork (.fork (leaf 4342021) (leaf 12644987756547)) (.fork (leaf 21441080778755) (.fork (leaf 21441483431939) (leaf 21442020302851)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13745036271623) (leaf 22541129293831)) (.fork (leaf 22541666164743) (leaf 13745036271621))) (.fork (.fork (leaf 22541129293829) (leaf 22541666164741)) (.fork (leaf 22541666230281) (.fork (leaf 653673446876986924340606976004) (leaf 18143619719177))))) (.fork (.fork (.fork (leaf 4227337) (leaf 14844413698051)) (.fork (leaf 24740152582149) (.fork (leaf 25839664226311) (leaf 43431850270727)))) (.fork (.fork (leaf 25840603766799) (leaf 43433863553039)) (.fork (leaf 668530540958600925356459376646) (.fork (leaf 668530540958528860065840054278) (leaf 44535522664463)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 8, 12, 36, 68] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 61028197326863) (leaf 4260111)) (.fork (leaf 4292879) (leaf 4342031))) (.fork (.fork (leaf 4374799) (leaf 18143082831881)) (.fork (leaf 79716807745551) (.fork (leaf 79716807745545) (leaf 673482905652448238364382035976))))) (.fork (.fork (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448230117843501064)) (.fork (leaf 673482905652376172523805573128) (.fork (leaf 673482904471784551806394269704) (leaf 4227345)))) (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4342033) (.fork (leaf 4374801) (leaf 46731190542357)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (leaf 46732801122309))) (.fork (.fork (leaf 683387635040142859982180859908) (leaf 48933971894293)) (.fork (leaf 4325653) (.fork (leaf 30238650343447) (leaf 47830836387863))))) (.fork (.fork (.fork (leaf 30238247673863) (leaf 47830433718279)) (.fork (leaf 47832447000599) (.fork (leaf 688339999733990172990103502854) (leaf 48934106112023)))) (.fork (.fork (leaf 4342039) (leaf 18143619768329)) (.fork (leaf 18143619751945) (.fork (leaf 48929945329673) (leaf 48930482233353)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 4, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568)) (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580))) (.fork (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048)) (.fork (leaf 35737953378329) (.fork (leaf 4227353) (leaf 4260121))))) (.fork (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4342041) (.fork (leaf 85214231765019) (leaf 698225385127853240133640929290)))) (.fork (.fork (leaf 4210971) (leaf 4292891)) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 34636696870927)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18144022437905) (leaf 35736342749209)) (.fork (leaf 35736342749201) (leaf 18143888220177))) (.fork (.fork (leaf 35736342732825) (leaf 35736342732817)) (.fork (leaf 35736342700049) (.fork (leaf 53330676293657) (leaf 54428308889603))))) (.fork (.fork (.fork (leaf 54428443107331) (leaf 54429248413699)) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477)))) (.fork (.fork (leaf 29140078338053) (leaf 30239724216359)) (.fork (leaf 25841275035655) (.fork (leaf 30239321546759) (leaf 56628540153895)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 727958917284696619459446849542) (leaf 31339772715047)) (.fork (leaf 34638307647527) (leaf 4210983))) (.fork (.fork (leaf 4260135) (leaf 4358439)) (.fork (leaf 57728185999399) (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256))))) (.fork (.fork (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)) (.fork (leaf 732911281978543932467369525284) (.fork (leaf 732911280207620468745741565960) (leaf 66527500378153)))) (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 28, 52] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [20, 28, 52, 60] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4374825) (leaf 32438747504683)) (.fork (leaf 58827026571307) (leaf 95111044505643))) (.fork (.fork (leaf 95110776053797) (leaf 95111849812011)) (.fork (leaf 95110776053773) (.fork (leaf 95115071037483) (leaf 95111044505637))))) (.fork (.fork (.fork (leaf 95111849844781) (leaf 95111044505613)) (.fork (leaf 95115071070253) (.fork (leaf 95111849812005) (leaf 95110776004621)))) (.fork (.fork (leaf 95115071037477) (leaf 95111849811981)) (.fork (leaf 95115071168557) (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 34637770711055)) (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766))) (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)) (.fork (leaf 747768376060085868192602603558) (.fork (leaf 747768374289135386171611070478) (leaf 747749031476021552104815771662))))) (.fork (.fork (.fork (leaf 69826437963823) (leaf 4210991)) (.fork (leaf 4309295) (.fork (leaf 4358447) (leaf 26941189365801)))) (.fork (.fork (leaf 35737416622125) (leaf 26941189365777)) (.fork (leaf 35737416605737) (.fork (leaf 26941055115281) (leaf 35737416605713)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 7] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [23, 31, 55, 63] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 757673105447744466510940487698) (leaf 4325683)) (.fork (leaf 4358451) (leaf 762625470141591779518863147028))) (.fork (.fork (leaf 762625468075538427215415115796) (leaf 762606125262424593148619816980)) (.fork (leaf 4243765) (.fork (leaf 4358453) (leaf 65425170161703))))) (.fork (.fork (.fork (leaf 65424633159703) (leaf 767577834835439091427274178582)) (.fork (leaf 767577834835439091427274276902) (.fork (leaf 4210999) (leaf 4260151)))) (.fork (.fork (leaf 4325687) (leaf 35737953558581)) (.fork (leaf 31339772813353) (.fork (leaf 31339772813337) (leaf 35737953558569)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [19, 11, 59] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 31339772715033) (leaf 66524279136297))) (.fork (.fork (leaf 66524279136281) (leaf 35737953542185)) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 31339638497305))))) (.fork (.fork (.fork (leaf 66524279119913) (leaf 66524279119897)) (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577)))) (.fork (.fork (leaf 66524279021593) (leaf 34638576115739)) (.fork (leaf 35738222026797) (.fork (leaf 35738221977645) (leaf 35738221912093)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [20, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 25, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35738356244527) (leaf 69823350956091)) (.fork (leaf 35738356211759) (leaf 69823350956087))) (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 34638576148527) (.fork (leaf 69823216672815) (leaf 70927023349823))))) (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)) (.fork (leaf 792339658304644129070137147424) (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)))) (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 47834057990151)) (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590))) (.fork (.fork (leaf 827006209390692394298373619726) (leaf 831958574674898568059785117712)) (.fork (leaf 831958574674898568059919368264) (.fork (leaf 4227409) (leaf 4260177))))) (.fork (.fork (.fork (leaf 4292945) (leaf 4309329)) (.fork (leaf 4342097) (.fork (leaf 4391249) (leaf 50033618231379)))) (.fork (.fork (leaf 48934106603603) (leaf 66528305946709)) (.fork (leaf 846815668756404478286534066198) (.fork (leaf 846815668756404478836625424406) (leaf 846815668756404478836625522710)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 3] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48, 56, 8, 104] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 56, 104] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 45] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66526426882133) (leaf 48934106603545)) (.fork (leaf 66526426882073) (leaf 66526426865689))) (.fork (.fork (leaf 66526963769369) (leaf 69825364451407)) (.fork (leaf 69825364418639) (.fork (leaf 4366867) (leaf 876496006111077417330701516834))))) (.fork (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (.fork (leaf 4358499) (leaf 64328477483107)))) (.fork (.fork (leaf 57731273482279) (leaf 65427854876711)) (.fork (leaf 66527500754985) (.fork (leaf 66527500738601) (leaf 69826438324271)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 39, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69826438094895) (leaf 4334095)) (.fork (leaf 67627817787491) (leaf 64329148555315))) (.fork (.fork (leaf 67627683438643) (leaf 66528306159669)) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909))))) (.fork (.fork (.fork (leaf 69827109511283) (leaf 69827109511271)) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440148023)))) (.fork (.fork (leaf 69826975031351) (leaf 70927023808631)) (.fork (leaf 66528306077785) (.fork (leaf 66528306077753) (leaf 931005867666333555936184696888)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 25] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [59, 60, 63, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 44] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 28] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776)) (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104))) (.fork (.fork (leaf 4227449) (leaf 4276601)) (.fork (leaf 4301323) (.fork (leaf 4325753) (leaf 4358521))))) (.fork (.fork (.fork (leaf 4391289) (leaf 137997233119347)) (.fork (leaf 137997233119339) (.fork (leaf 137997233119323) (leaf 137997233119291)))) (.fork (.fork (leaf 4268551) (leaf 69827243728959)) (.fork (leaf 945862961526514563876414799934) (.fork (leaf 4235779) (leaf 70927023808609)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70927023808577) (leaf 74225961426947)) (.fork (leaf 89619258433539) (leaf 955748349207967563039883952259))) (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4473219) (leaf 4497955))))) (.fork (.fork (.fork (leaf 4505987) (leaf 4538755)) (.fork (leaf 4571523) (.fork (leaf 77524764762243) (leaf 81922811273347)))) (.fork (.fork (leaf 108311090339971) (leaf 960700713901814876047806603268)) (.fork (leaf 4571525) (.fork (leaf 78624276406403) (leaf 109410601984131)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 70] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 109411004637315) (leaf 965653078595662189055595044870)) (.fork (leaf 4571527) (leaf 110510650499207))) (.fork (.fork (leaf 110510650499205) (leaf 970605443289509502063450554376)) (.fork (leaf 970605443289509502063450570760) (.fork (leaf 970595771292620742025836265480) (leaf 4456841))))) (.fork (.fork (.fork (leaf 4473225) (leaf 4505993)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 111610833232003)))) (.fork (.fork (leaf 95117487743109) (leaf 95118293082253)) (.fork (leaf 112711552868493) (.fork (leaf 112711552835717) (leaf 112711552966797)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76, 84, 100, 4] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76, 84, 100, 4] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (leaf 113811198713999))) (.fork (.fork (leaf 985462537371051437788683649038) (leaf 985462536780692576485103419406)) (.fork (leaf 985452865374135659451705769998) (.fork (leaf 131405532487823) (leaf 4505999))))) (.fork (.fork (.fork (leaf 4571535) (leaf 88520417992721)) (.fork (leaf 990414902064898750246514917392) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)) (.fork (leaf 990405230067978467210733617168) (.fork (leaf 990414902064898750246649168008) (leaf 123709085196433)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 79, 87, 103, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4424081) (leaf 4506001)) (.fork (leaf 4538769) (leaf 4571537))) (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 117110136283269))))) (.fork (.fork (.fork (leaf 1000319631452539333066965942292) (leaf 1000319630567095617528907464724)) (.fork (leaf 1000309959160538700495509815316) (.fork (leaf 4440469) (leaf 4473237)))) (.fork (.fork (leaf 4538773) (leaf 4571541)) (.fork (leaf 100615985488007) (.fork (leaf 118209782145159) (leaf 120409073868827)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 66, 90, 106, 10] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 90, 10] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)) (.fork (leaf 4440475) (leaf 4489627))) (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4571547) (.fork (leaf 88521223397525) (leaf 88521223397517))))) (.fork (.fork (.fork (leaf 121506840682651) (leaf 1020129090227928585098253926428)) (.fork (leaf 4440477) (.fork (leaf 4538781) (leaf 122606352326811)))) (.fork (.fork (leaf 105014032031887) (leaf 122606218076303)) (.fork (leaf 122608365592731) (.fork (leaf 123705863954577) (leaf 123708011454623)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123705863938193) (leaf 123708011454621)) (.fork (leaf 123708011454609) (leaf 1030024147065341137164166103072))) (.fork (.fork (leaf 141302345244833) (leaf 4538785)) (.fork (leaf 4571553) (.fork (leaf 124805644050563) (leaf 124806046703747))))) (.fork (.fork (.fork (leaf 124806583574659) (leaf 99517413531813)) (.fork (leaf 99517413499013) (.fork (leaf 128105521160329) (leaf 95119232573485)))) (.fork (.fork (leaf 97318390243373) (leaf 103915728511021)) (.fork (leaf 97318390046765) (.fork (leaf 130304007577645) (leaf 103915460010029)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [92, 68, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95118829920301) (leaf 130303739076653)) (.fork (leaf 103915459813421) (leaf 130304812884013))) (.fork (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172)) (.fork (leaf 4440493) (.fork (leaf 131404458746027) (leaf 131404458745999))))) (.fork (.fork (.fork (leaf 131404458745903) (leaf 131403384741935)) (.fork (leaf 1064700371882249584611597336622) (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)))) (.fork (.fork (leaf 4407727) (leaf 4506031)) (.fork (leaf 106114751783085) (.fork (leaf 97318524526737) (leaf 132503030849709)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106114751766697) (leaf 132503030833321)) (.fork (leaf 106114751766673) (leaf 132504104607917))) (.fork (.fork (leaf 132503030833297) (leaf 102816619602099)) (.fork (leaf 133602945179827) (.fork (leaf 133602945163315) (leaf 101717107974323))))) (.fork (.fork (.fork (leaf 134702591025301) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465668639113206580805684) (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)))) (.fork (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)) (.fork (leaf 136905640845493) (.fork (leaf 4473269) (leaf 4571573)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [91, 121, 25] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 122] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1084509830362486425114991837238) (leaf 1084509830362490931463398277174)) (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542))) (.fork (.fork (leaf 1084492905179650891422031331382) (leaf 106115691389111)) (.fork (leaf 106115288719541) (.fork (leaf 136901614297269) (leaf 136902151184567))))) (.fork (.fork (.fork (leaf 136902151184565) (leaf 1089462194798065810292098662456)) (.fork (leaf 1089445269836591205483652775992) (.fork (leaf 4424121) (leaf 4456889)))) (.fork (.fork (leaf 4473273) (leaf 4522425)) (.fork (leaf 4555193) (.fork (leaf 138001528610971) (leaf 138001260109979)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84, 76, 124, 28] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96, 84, 76, 28] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 27 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 27 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138001260044443) (leaf 106115557187757)) (.fork (leaf 106115557138605) (leaf 139101174472877))) (.fork (.fork (leaf 139100905971885) (leaf 106115691405495)) (.fork (leaf 106115691405487) (.fork (leaf 106115691372719) (leaf 106115691372703))))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 1104319288879598739917588643902)) (.fork (leaf 4407743) (.fork (leaf 4456895) (leaf 4571583)))) (.fork (.fork (leaf 106115691389089) (leaf 106115557171361)) (.fork (leaf 106115288670369) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 80] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 88, 80] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688)) (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264))) (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4571585))))) (.fork (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451)))) (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 112713432342661) (.fork (leaf 117111478853765) (leaf 125908377247941)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1119166712108040132263515553860) (leaf 1119166712108022117865006071876)) (.fork (leaf 121510330736837) (leaf 4424133))) (.fork (.fork (leaf 4538821) (leaf 118211393167559)) (.fork (leaf 113812943986823) (.fork (leaf 118210990497927) (leaf 114912858284231))))) (.fork (.fork (.fork (leaf 119310502125765) (leaf 128106595147973)) (.fork (leaf 128107668906183) (.fork (leaf 128107668906181) (leaf 119310502109321)))) (.fork (.fork (leaf 128106595131529) (leaf 128107668906121)) (.fork (leaf 1129071441495734758279226654792) (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 116, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 68] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040)) (.fork (leaf 123709622460617) (leaf 132506789224649))) (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4587977) (.fork (leaf 120410416455883) (leaf 129206509478091))))) (.fork (.fork (.fork (leaf 1134023806189564056888371396682) (leaf 114912858317003)) (.fork (leaf 4407755) (.fork (leaf 4440523) (leaf 4489675)))) (.fork (.fork (leaf 4506059) (leaf 4538827)) (.fork (leaf 4587979) (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 108, 112] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076)) (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948))) (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4489677) (.fork (leaf 4506061) (leaf 4587981))))) (.fork (.fork (.fork (leaf 122609439695047) (leaf 113813078204559)) (.fork (leaf 131406606491851) (.fork (leaf 122609439694991) (leaf 131405532717199)))) (.fork (.fork (leaf 131406606491847) (leaf 131406606491791)) (.fork (leaf 1143928535577245169356555534414) (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 119] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 119, 71] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [111, 119, 71] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1143923699357457876775989264462) (leaf 1143928535577249675705230868558)) (.fork (leaf 132507191877839) (leaf 4407759))) (.fork (.fork (leaf 4506063) (leaf 114912858317001)) (.fork (leaf 123709085573325) (.fork (leaf 132505178595533) (leaf 114912858316945))))) (.fork (.fork (.fork (leaf 123709085573321) (leaf 132505178595529)) (.fork (leaf 114912858284177) (.fork (leaf 132506252353743) (leaf 123709085573265)))) (.fork (.fork (leaf 132505178595473) (leaf 123709085556937)) (.fork (leaf 132505178579145) (.fork (leaf 114912724066449) (leaf 132506252353741)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123709085556881) (leaf 132505178579089)) (.fork (leaf 132506252353737) (leaf 123709085524113))) (.fork (.fork (leaf 132505178546321) (leaf 132506252353681)) (.fork (leaf 120410953392339) (.fork (leaf 133605092925651) (leaf 1153833264669805403740172337234))))) (.fork (.fork (.fork (leaf 1153833264669796396540917596242) (leaf 4407763)) (.fork (leaf 4473299) (.fork (leaf 134704738771141) (leaf 1158785629216065251710269030484)))) (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 1158778375661147563935220793428)) (.fork (leaf 1158785629363652716749034913876) (.fork (leaf 4473301) (leaf 135804116164807)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 121] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 122] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 123] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 135804653068487) (leaf 1163737994057491022556762914902)) (.fork (leaf 1163737993836125587323841855574) (leaf 1163737994057491022557568614486))) (.fork (.fork (leaf 123710025179351) (leaf 4473303)) (.fork (leaf 119311441764553) (.fork (leaf 123709622509769) (leaf 136904298930391))))) (.fork (.fork (.fork (leaf 123709622493385) (leaf 136904298930389)) (.fork (leaf 136903762026697) (.fork (leaf 136904298930377) (leaf 121510733439131)))) (.fork (.fork (leaf 121510733373595) (leaf 138003542139035)) (.fork (leaf 122610245001371) (.fork (leaf 138003676356763) (leaf 120410684874907)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 123] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 105, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 101, 77] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138003407790235) (leaf 123709890978005)) (.fork (leaf 123709890977997) (leaf 139103322218715))) (.fork (.fork (leaf 139103053766861) (leaf 123709890928845)) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218701))))) (.fork (.fork (.fork (leaf 123709890863261) (leaf 139103322218653)) (.fork (leaf 139103053717709) (.fork (leaf 139103053652125) (leaf 123710025195735)))) (.fork (.fork (leaf 123710025195727) (leaf 123710025162959)) (.fork (leaf 123710025097375) (.fork (leaf 1183547452574598831010953281630) (leaf 4407775)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 126] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4456927) (leaf 4538847)) (.fork (leaf 4587999) (leaf 123710025179297))) (.fork (.fork (leaf 141302345474209) (leaf 141302345441441)) (.fork (leaf 1188499817268446144018875940960) (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504))))) (.fork (.fork (.fork (leaf 1188499817268455153417690808416) (leaf 1188490447982663666200514658400)) (.fork (leaf 1188499817268455153417691201632) (.fork (leaf 4424161) (leaf 4456929)))) (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (.fork (leaf 4563499) (leaf 4588001)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 80] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 128, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [108, 128, 80] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4440547) (leaf 4473315))) (.fork (.fork (leaf 4506083) (leaf 4555235)) (.fork (leaf 4588003) (.fork (leaf 134705812644067) (leaf 128108474425541))))) (.fork (.fork (.fork (leaf 134705544192197) (leaf 131407277777123)) (.fork (leaf 135805324288227) (.fork (leaf 135805726941411) (leaf 131407143526599)))) (.fork (.fork (leaf 131407143526567) (leaf 1203352075904991068102371623014)) (.fork (leaf 4506087) (.fork (leaf 136905372803303) (leaf 132506789404873)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 50 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132506789404841) (leaf 136904835915977)) (.fork (leaf 136905372803301) (leaf 132506789388489))) (.fork (.fork (leaf 132506789388457) (leaf 136904835899593)) (.fork (leaf 136905372803273) (.fork (leaf 132506789159081) (leaf 1208304440340565946931072008296))))) (.fork (.fork (.fork (leaf 1208304440598833875863278518376) (leaf 141303956250857)) (.fork (leaf 4424169) (.fork (leaf 4473321) (leaf 4588009)))) (.fork (.fork (leaf 138004750229731) (leaf 131407411962059)) (.fork (leaf 138004481728715) (.fork (leaf 132507057873069) (leaf 130307900154029)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132507057823917) (leaf 139104396091565)) (.fork (leaf 132507057627309) (leaf 130307497500845))) (.fork (.fork (leaf 139104127393965) (leaf 132507192090831)) (.fork (leaf 132507192090799) (.fork (leaf 132507192058063) (leaf 132507192058031))))) (.fork (.fork (.fork (leaf 132507191861423) (leaf 131407411798191)) (.fork (leaf 131407143362735) (.fork (leaf 1223161534422098876556561989742) (leaf 4456943)))) (.fork (.fork (leaf 4489711) (leaf 4588015)) (.fork (leaf 132507192074449) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 103, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496))) (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4530727))))) (.fork (.fork (.fork (leaf 4555249) (leaf 4588017)) (.fork (leaf 135806129692899) (.fork (leaf 138005152948451) (leaf 138005287166179)))) (.fork (.fork (leaf 135805995344083) (leaf 138005018599635)) (.fork (leaf 138005018599603) (.fork (leaf 139104933028083) (leaf 139104664576213)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 106] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139104664576181) (leaf 139104933028069)) (.fork (leaf 139104933028053) (leaf 139104933028021))) (.fork (.fork (leaf 139104664461525) (leaf 139104664461493)) (.fork (leaf 139104664330421) (.fork (leaf 1238015001726190974494014079092) (leaf 141304224751861))))) (.fork (.fork (.fork (leaf 4424181) (leaf 4522485)) (.fork (leaf 136905775440087) (.fork (leaf 136905775308983) (leaf 141303956300021)))) (.fork (.fork (leaf 136905775554745) (leaf 141303956299961)) (.fork (leaf 136905641238713) (.fork (leaf 136904835801273) (leaf 1247920940039696207939779362936)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 114, 106, 90, 58] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [122, 124, 126, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 92] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 92] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [116, 108, 92] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)) (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177874552))) (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4497955) (leaf 4522489))))) (.fork (.fork (.fork (leaf 139105067229371) (leaf 139105067229307)) (.fork (leaf 139105067163867) (.fork (leaf 139105067163835) (leaf 139105067163771)))) (.fork (.fork (leaf 139105067032699) (leaf 139105066770555)) (.fork (leaf 138005018271867) (.fork (leaf 1252872095844639916863203786938) (leaf 4588027)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 109] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139105067245789) (leaf 1257824460501553204927940493436)) (.fork (leaf 4424189) (leaf 4440573))) (.fork (.fork (leaf 4465183) (leaf 4489725)) (.fork (leaf 4522493) (.fork (leaf 4555261) (leaf 4588029))))) (.fork (.fork (.fork (leaf 4432411) (leaf 141304224751857)) (.fork (leaf 141304224751841) (.fork (leaf 141304224751809) (leaf 141304224686305)))) (.fork (.fork (leaf 141304224686273) (leaf 141304224555201)) (.fork (leaf 141303956250849) (.fork (leaf 141303956250817) (leaf 141303956119745)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 141303419248833) (leaf 1089541)) (.fork (leaf 1105927) (leaf 1122313))) (.fork (.fork (leaf 1155085) (leaf 1171471)) (.fork (leaf 1220629) (.fork (leaf 1237015) (leaf 1286173))))) (.fork (.fork (.fork (leaf 1318945) (leaf 1351717)) (.fork (leaf 1368103) (.fork (leaf 1384489) (leaf 1450033)))) (.fork (.fork (leaf 1515577) (leaf 1548349)) (.fork (leaf 1564735) (.fork (leaf 1581121) (leaf 1613893)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 9 (by decide)),⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 13 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 15 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 18 (by decide)),⟨(Wedge.Fifth.gone h fit 19 (by decide)),(Wedge.Fifth.gone h fit 23 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 30 (by decide)),⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1630279) (leaf 1663051)) (.fork (leaf 1695823) (leaf 1712209))) (.fork (.fork (leaf 1728595) (leaf 1777753)) (.fork (leaf 1794139) (.fork (leaf 1826911) (leaf 1843297))))) (.fork (.fork (.fork (leaf 1892455) (leaf 1908841)) (.fork (leaf 1941613) (.fork (leaf 1957999) (leaf 1990771)))) (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2039929) (.fork (leaf 2105473) (leaf 137998441078801)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 38 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 40 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 44 (by decide)),⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 47 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 50 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 53 (by decide)),⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 56 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 59 (by decide)),⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 7 60 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138000454344751) (leaf 138003138699351)) (.fork (leaf 9664815120) (leaf 1204235))) (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 11677319179) (.fork (leaf 12885426187) (leaf 12886040640))))) (.fork (.fork (.fork (leaf 13422362635) (leaf 13422911560)) (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 16107044875)))) (.fork (.fork (leaf 16107266160) (leaf 16643981323)) (.fork (leaf 16644137080) (.fork (leaf 16912449547) (leaf 16912572540)))))) :=
  ⟨⟨⟨⟨(uniqueC h sub rfl (by decide) 22 60 (by decide)),(uniqueC h sub rfl (by decide) 42 60 (by decide))⟩,⟨(jointC h 4 1 7 0 (by decide)),(jointC h 4 0 8 1 (by decide))⟩⟩,⟨⟨(jointC h 4 0 11 0 (by decide)),(jointC h 4 1 11 0 (by decide))⟩,⟨(jointC h 4 0 22 0 (by decide)),⟨(jointC h 4 0 31 0 (by decide)),(jointC h 4 1 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 0 35 0 (by decide)),(jointC h 4 1 35 0 (by decide))⟩,⟨(jointC h 4 0 37 0 (by decide)),⟨(jointC h 4 1 37 0 (by decide)),(jointC h 4 0 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 55 0 (by decide)),(jointC h 4 0 59 0 (by decide))⟩,⟨(jointC h 4 1 59 0 (by decide)),⟨(jointC h 4 0 61 0 (by decide)),(jointC h 4 1 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 9866182672) (leaf 83572547584016)) (.fork (leaf 10939924496) (leaf 95667175669776))) (.fork (.fork (leaf 98965710602256) (leaf 105562780467216)) (.fork (leaf 13087408144) (.fork (leaf 109960827043856) (leaf 112159850332176))))) (.fork (.fork (.fork (leaf 113259361976336) (leaf 116557896908816)) (.fork (leaf 117657408552976) (.fork (leaf 131951059927056) (leaf 136349106503696)))) (.fork (.fork (leaf 138548129792016) (leaf 10201751576)) (.fork (leaf 1204259) (.fork (leaf 11678146606) (leaf 12080799796)))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 8 1 (by decide)),(jointC h 7 0 11 0 (by decide))⟩,⟨(jointC h 7 0 16 1 (by decide)),(jointC h 7 0 22 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 25 0 (by decide)),(jointC h 7 0 31 0 (by decide))⟩,⟨(jointC h 7 0 32 1 (by decide)),⟨(jointC h 7 0 35 0 (by decide)),(jointC h 7 0 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 7 0 38 0 (by decide)),(jointC h 7 0 41 0 (by decide))⟩,⟨(jointC h 7 0 42 0 (by decide)),⟨(jointC h 7 0 55 0 (by decide)),(jointC h 7 0 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 61 0 (by decide)),(jointC h 8 1 11 0 (by decide))⟩,⟨(jointC h 8 1 16 0 (by decide)),⟨(jointC h 8 1 22 0 (by decide)),(jointC h 8 1 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12215017526) (leaf 12886106176)) (.fork (leaf 1204291) (leaf 13422977096))) (.fork (.fork (leaf 13691412556) (leaf 14228283476)) (.fork (leaf 14362501206) (.fork (leaf 16107331696) (leaf 16644202616))))) (.fork (.fork (.fork (leaf 16912638076) (leaf 10200834072)) (.fork (leaf 10939990040) (.fork (leaf 95667712540696) (leaf 98966247473176)))) (.fork (.fork (leaf 100065759117336) (leaf 105563317338136)) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776)))))) :=
  ⟨⟨⟨⟨(jointC h 8 1 26 0 (by decide)),(jointC h 8 1 31 0 (by decide))⟩,⟨(jointC h 8 1 32 0 (by decide)),(jointC h 8 1 35 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 37 0 (by decide)),(jointC h 8 1 41 0 (by decide))⟩,⟨(jointC h 8 1 42 0 (by decide)),⟨(jointC h 8 1 55 0 (by decide)),(jointC h 8 1 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 8 1 61 0 (by decide)),(jointC h 11 0 16 0 (by decide))⟩,⟨(jointC h 11 0 16 1 (by decide)),⟨(jointC h 11 0 22 0 (by decide)),(jointC h 11 0 25 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 11 0 26 0 (by decide)),(jointC h 11 0 31 0 (by decide))⟩,⟨(jointC h 11 0 32 0 (by decide)),⟨(jointC h 11 0 32 1 (by decide)),(jointC h 11 0 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 112160387203096) (leaf 113259898847256)) (.fork (leaf 116558433779736) (leaf 117657945423896))) (.fork (.fork (leaf 131951596797976) (leaf 136349643374616)) (.fork (leaf 138548666662936) (.fork (leaf 11677319203) (leaf 11678277678))))) (.fork (.fork (.fork (leaf 12885426211) (leaf 12886237248)) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883)))) (.fork (.fork (leaf 13691543628) (leaf 14228414548)) (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 16643981347)))))) :=
  ⟨⟨⟨⟨(jointC h 11 0 37 0 (by decide)),(jointC h 11 0 38 0 (by decide))⟩,⟨(jointC h 11 0 41 0 (by decide)),(jointC h 11 0 42 0 (by decide))⟩⟩,⟨⟨(jointC h 11 0 55 0 (by decide)),(jointC h 11 0 59 0 (by decide))⟩,⟨(jointC h 11 0 61 0 (by decide)),⟨(jointC h 16 0 22 0 (by decide)),(jointC h 16 1 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 16 0 31 0 (by decide)),(jointC h 16 1 31 0 (by decide))⟩,⟨(jointC h 16 0 35 0 (by decide)),⟨(jointC h 16 1 35 0 (by decide)),(jointC h 16 0 37 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 1 37 0 (by decide)),(jointC h 16 1 41 0 (by decide))⟩,⟨(jointC h 16 0 55 0 (by decide)),⟨(jointC h 16 1 55 0 (by decide)),(jointC h 16 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 16644333688) (leaf 16912449571)) (.fork (leaf 16912769148) (leaf 98967723868206))) (.fork (.fork (leaf 100067235512366) (leaf 105564793733166)) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806))))) (.fork (.fork (.fork (leaf 112161863598126) (leaf 113261375242286)) (.fork (leaf 116559910174766) (.fork (leaf 131953073193006) (leaf 136351119769646)))) (.fork (.fork (leaf 138550143057966) (leaf 100067638165556)) (.fork (leaf 105565196386356) (.fork (leaf 109963242962996) (leaf 112162266251316)))))) :=
  ⟨⟨⟨⟨(jointC h 16 1 59 0 (by decide)),(jointC h 16 0 61 0 (by decide))⟩,⟨(jointC h 16 1 61 0 (by decide)),(jointC h 22 0 25 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 26 0 (by decide)),(jointC h 22 0 31 0 (by decide))⟩,⟨(jointC h 22 0 32 0 (by decide)),⟨(jointC h 22 0 32 1 (by decide)),(jointC h 22 0 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 22 0 37 0 (by decide)),(jointC h 22 0 38 0 (by decide))⟩,⟨(jointC h 22 0 41 0 (by decide)),⟨(jointC h 22 0 55 0 (by decide)),(jointC h 22 0 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 61 0 (by decide)),(jointC h 25 0 26 0 (by decide))⟩,⟨(jointC h 25 0 31 0 (by decide)),⟨(jointC h 25 0 35 0 (by decide)),(jointC h 25 0 37 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 113261777895476) (leaf 116560312827956)) (.fork (leaf 131953475846196) (leaf 136351522422836))) (.fork (.fork (leaf 138550545711156) (leaf 105565330604086)) (.fork (leaf 109963377180726) (.fork (leaf 112162400469046) (leaf 113261912113206))))) (.fork (.fork (.fork (leaf 116560447045686) (leaf 131953610063926)) (.fork (leaf 136351656640566) (.fork (leaf 138550679928886) (leaf 12885450816)))) (.fork (.fork (leaf 13087801408) (leaf 109964048269376)) (.fork (leaf 112163071557696) (.fork (leaf 113262583201856) (leaf 116561118134336)))))) :=
  ⟨⟨⟨⟨(jointC h 25 0 38 0 (by decide)),(jointC h 25 0 41 0 (by decide))⟩,⟨(jointC h 25 0 55 0 (by decide)),(jointC h 25 0 59 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 61 0 (by decide)),(jointC h 26 0 31 0 (by decide))⟩,⟨(jointC h 26 0 35 0 (by decide)),⟨(jointC h 26 0 37 0 (by decide)),(jointC h 26 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 26 0 41 0 (by decide)),(jointC h 26 0 55 0 (by decide))⟩,⟨(jointC h 26 0 59 0 (by decide)),⟨(jointC h 26 0 61 0 (by decide)),(jointC h 31 0 32 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 31 0 32 1 (by decide)),(jointC h 31 0 35 0 (by decide))⟩,⟨(jointC h 31 0 37 0 (by decide)),⟨(jointC h 31 0 38 0 (by decide)),(jointC h 31 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 117660629778496) (leaf 131954281152576)) (.fork (leaf 136352327729216) (leaf 138551351017536))) (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 13825065027))))) (.fork (.fork (.fork (leaf 14228676692) (leaf 16107044931)) (.fork (leaf 16107724912) (.fork (leaf 16643981379) (leaf 16644595832)))) (.fork (.fork (leaf 16912449603) (leaf 16913031292)) (.fork (leaf 112163608428616) (.fork (leaf 113263120072776) (leaf 116561655005256)))))) :=
  ⟨⟨⟨⟨(jointC h 31 0 42 0 (by decide)),(jointC h 31 0 55 0 (by decide))⟩,⟨(jointC h 31 0 59 0 (by decide)),(jointC h 31 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 32 0 35 0 (by decide)),(jointC h 32 1 35 0 (by decide))⟩,⟨(jointC h 32 0 37 0 (by decide)),⟨(jointC h 32 1 37 0 (by decide)),(jointC h 32 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 32 1 41 0 (by decide)),(jointC h 32 0 55 0 (by decide))⟩,⟨(jointC h 32 1 55 0 (by decide)),⟨(jointC h 32 0 59 0 (by decide)),(jointC h 32 1 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 0 61 0 (by decide)),(jointC h 32 1 61 0 (by decide))⟩,⟨(jointC h 35 0 37 0 (by decide)),⟨(jointC h 35 0 38 0 (by decide)),(jointC h 35 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 117661166649416) (leaf 131954818023496)) (.fork (leaf 136352864600136) (leaf 138551887888456))) (.fork (.fork (leaf 113263388508236) (leaf 116561923440716)) (.fork (leaf 117661435084876) (.fork (leaf 131955086458956) (leaf 136353133035596))))) (.fork (.fork (.fork (leaf 138552156323916) (leaf 116562057658446)) (.fork (leaf 131955220676686) (.fork (leaf 136353267253326) (leaf 138552290541646)))) (.fork (.fork (leaf 117661971955796) (leaf 131955623329876)) (.fork (leaf 136353669906516) (.fork (leaf 138552693194836) (leaf 131955757547606)))))) :=
  ⟨⟨⟨⟨(jointC h 35 0 42 0 (by decide)),(jointC h 35 0 55 0 (by decide))⟩,⟨(jointC h 35 0 59 0 (by decide)),(jointC h 35 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 37 0 38 0 (by decide)),(jointC h 37 0 41 0 (by decide))⟩,⟨(jointC h 37 0 42 0 (by decide)),⟨(jointC h 37 0 55 0 (by decide)),(jointC h 37 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 37 0 61 0 (by decide)),(jointC h 38 0 41 0 (by decide))⟩,⟨(jointC h 38 0 55 0 (by decide)),⟨(jointC h 38 0 59 0 (by decide)),(jointC h 38 0 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 41 0 42 0 (by decide)),(jointC h 41 0 55 0 (by decide))⟩,⟨(jointC h 41 0 59 0 (by decide)),⟨(jointC h 41 0 61 0 (by decide)),(jointC h 42 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136353804124246) (leaf 138552827412566)) (.fork (leaf 136355548954736) (leaf 138554572243056))) (.fork (.fork (leaf 138555109113976) (leaf 2236427)) (.fork (leaf 2301963) (.fork (leaf 2433035) (leaf 2433163))))) (.fork (.fork (.fork (leaf 2482187) (leaf 2629643)) (.fork (leaf 3088395) (.fork (leaf 3285131) (leaf 3678219)))) (.fork (.fork (leaf 3743883) (leaf 3776523)) (.fork (leaf 3776651) (.fork (leaf 3940491) (leaf 4071563)))))) :=
  ⟨⟨⟨⟨(jointC h 42 0 59 0 (by decide)),(jointC h 42 0 61 0 (by decide))⟩,⟨(jointC h 55 0 59 0 (by decide)),(jointC h 55 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 59 0 61 0 (by decide)),(endpointC h 4 0 7 0 (by decide))⟩,⟨(endpointC h 4 0 11 0 (by decide)),⟨(endpointC h 4 0 19 0 (by decide)),(endpointC h 4 1 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 0 22 0 (by decide)),(endpointC h 4 0 31 0 (by decide))⟩,⟨(endpointC h 4 0 59 0 (by decide)),⟨(endpointC h 4 1 7 1 (by decide)),(endpointC h 4 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 35 1 (by decide)),(endpointC h 4 0 37 1 (by decide))⟩,⟨(endpointC h 4 1 37 1 (by decide)),⟨(endpointC h 4 1 47 1 (by decide)),(endpointC h 4 1 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4137099) (leaf 19932512272)) (.fork (leaf 21543125008) (leaf 25301221392))) (.fork (.fork (leaf 25703874576) (leaf 30133059600)) (.fork (leaf 30669930512) (.fork (leaf 30938365968) (leaf 31475236880))))) (.fork (.fork (.fork (leaf 32280543248) (leaf 33354285072)) (.fork (leaf 33891155984) (.fork (leaf 34159591440) (leaf 2236563)))) (.fork (.fork (leaf 2433171) (leaf 2482323)) (.fork (leaf 2531475) (.fork (leaf 2629779) (leaf 3088531)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 59 1 (by decide)),(endpointC h 7 0 19 0 (by decide))⟩,⟨(endpointC h 7 0 31 0 (by decide)),(endpointC h 7 0 59 0 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 62 0 (by decide)),(endpointC h 7 0 31 1 (by decide))⟩,⟨(endpointC h 7 0 35 1 (by decide)),⟨(endpointC h 7 0 37 1 (by decide)),(endpointC h 7 0 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 47 1 (by decide)),(endpointC h 7 0 55 1 (by decide))⟩,⟨(endpointC h 7 0 59 1 (by decide)),⟨(endpointC h 7 0 61 1 (by decide)),(endpointC h 8 1 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 19 0 (by decide)),(endpointC h 8 1 22 0 (by decide))⟩,⟨(endpointC h 8 1 25 0 (by decide)),⟨(endpointC h 8 1 31 0 (by decide)),(endpointC h 8 1 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3137683) (leaf 3285139)) (.fork (leaf 3580051) (leaf 3596435))) (.fork (.fork (leaf 3678355) (leaf 3842195)) (.fork (leaf 3940499) (.fork (leaf 4071571) (leaf 4169875))))) (.fork (.fork (.fork (leaf 18321965080) (leaf 19932577816)) (.fork (leaf 20335231000) (.fork (leaf 21543190552) (leaf 22482714648)))) (.fork (.fork (leaf 25301286936) (leaf 25703940120)) (.fork (leaf 26911899672) (.fork (leaf 30133125144) (leaf 30669996056)))))) :=
  ⟨⟨⟨⟨(endpointC h 8 1 62 0 (by decide)),(endpointC h 8 1 7 1 (by decide))⟩,⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 8 1 26 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 31 1 (by decide)),(endpointC h 8 1 41 1 (by decide))⟩,⟨(endpointC h 8 1 47 1 (by decide)),⟨(endpointC h 8 1 55 1 (by decide)),(endpointC h 8 1 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 11 0 7 0 (by decide)),(endpointC h 11 0 19 0 (by decide))⟩,⟨(endpointC h 11 0 22 0 (by decide)),⟨(endpointC h 11 0 31 0 (by decide)),(endpointC h 11 0 38 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 11 0 59 0 (by decide)),(endpointC h 11 0 62 0 (by decide))⟩,⟨(endpointC h 11 0 7 1 (by decide)),⟨(endpointC h 11 0 31 1 (by decide)),(endpointC h 11 0 35 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30938431512) (leaf 31609520152)) (.fork (leaf 32280608792) (leaf 33354350616))) (.fork (.fork (leaf 33891221528) (leaf 34159656984)) (.fork (leaf 2236451) (.fork (leaf 2301987) (leaf 2302115))))) (.fork (.fork (.fork (leaf 2433059) (leaf 2433187)) (.fork (leaf 2629667) (.fork (leaf 2629795) (leaf 3088419)))) (.fork (.fork (leaf 3285155) (leaf 3514531)) (.fork (leaf 3580067) (.fork (leaf 3678243) (leaf 3678371)))))) :=
  ⟨⟨⟨⟨(endpointC h 11 0 37 1 (by decide)),(endpointC h 11 0 42 1 (by decide))⟩,⟨(endpointC h 11 0 47 1 (by decide)),(endpointC h 11 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 11 0 59 1 (by decide)),(endpointC h 11 0 61 1 (by decide))⟩,⟨(endpointC h 16 0 7 0 (by decide)),⟨(endpointC h 16 0 11 0 (by decide)),(endpointC h 16 1 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 19 0 (by decide)),(endpointC h 16 1 19 0 (by decide))⟩,⟨(endpointC h 16 0 31 0 (by decide)),⟨(endpointC h 16 1 31 0 (by decide)),(endpointC h 16 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 7 1 (by decide)),(endpointC h 16 1 21 1 (by decide))⟩,⟨(endpointC h 16 1 25 1 (by decide)),⟨(endpointC h 16 0 31 1 (by decide)),(endpointC h 16 1 31 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3743907) (leaf 3776547)) (.fork (leaf 3776675) (leaf 3940515))) (.fork (.fork (leaf 4071459) (leaf 4071587)) (.fork (leaf 4169891) (.fork (leaf 18322145326) (leaf 19932758062))))) (.fork (.fork (.fork (leaf 21543370798) (leaf 25301467182)) (.fork (leaf 30133305390) (.fork (leaf 30938611758) (leaf 32280789038)))) (.fork (.fork (leaf 33354530862) (leaf 34159837230)) (.fork (leaf 18322194484) (.fork (leaf 19932807220) (leaf 21543419956)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 35 1 (by decide)),(endpointC h 16 0 37 1 (by decide))⟩,⟨(endpointC h 16 1 37 1 (by decide)),(endpointC h 16 1 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 55 1 (by decide)),(endpointC h 16 1 55 1 (by decide))⟩,⟨(endpointC h 16 1 61 1 (by decide)),⟨(endpointC h 22 0 7 0 (by decide)),(endpointC h 22 0 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 31 0 (by decide)),(endpointC h 22 0 59 0 (by decide))⟩,⟨(endpointC h 22 0 31 1 (by decide)),⟨(endpointC h 22 0 37 1 (by decide)),(endpointC h 22 0 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 55 1 (by decide)),(endpointC h 22 0 61 1 (by decide))⟩,⟨(endpointC h 25 0 7 0 (by decide)),⟨(endpointC h 25 0 19 0 (by decide)),(endpointC h 25 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25301516340) (leaf 30133354548)) (.fork (leaf 30938660916) (leaf 32280838196))) (.fork (.fork (leaf 33354580020) (leaf 34159886388)) (.fork (leaf 18322210870) (.fork (leaf 19932823606) (leaf 25301532726))))) (.fork (.fork (.fork (leaf 30938677302) (leaf 33354596406)) (.fork (leaf 34159902774) (.fork (leaf 18322292800) (leaf 18859163712)))) (.fork (.fork (leaf 19932905536) (leaf 20335558720)) (.fork (leaf 20738211904) (.fork (leaf 25301614656) (leaf 26241138752)))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 59 0 (by decide)),(endpointC h 25 0 31 1 (by decide))⟩,⟨(endpointC h 25 0 37 1 (by decide)),(endpointC h 25 0 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 55 1 (by decide)),(endpointC h 25 0 61 1 (by decide))⟩,⟨(endpointC h 26 0 7 0 (by decide)),⟨(endpointC h 26 0 19 0 (by decide)),(endpointC h 26 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 26 0 37 1 (by decide)),(endpointC h 26 0 55 1 (by decide))⟩,⟨(endpointC h 26 0 61 1 (by decide)),⟨(endpointC h 31 0 7 0 (by decide)),(endpointC h 31 0 11 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 19 0 (by decide)),(endpointC h 31 0 22 0 (by decide))⟩,⟨(endpointC h 31 0 25 0 (by decide)),⟨(endpointC h 31 0 59 0 (by decide)),(endpointC h 31 0 2 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 29462364224) (leaf 30670323776)) (.fork (leaf 30938759232) (leaf 32280936512))) (.fork (.fork (leaf 33354678336) (leaf 33891549248)) (.fork (leaf 34159984704) (.fork (leaf 2236483) (leaf 2302019))))) (.fork (.fork (.fork (leaf 2433091) (leaf 2433219)) (.fork (leaf 2482243) (.fork (leaf 2629699) (leaf 3088451)))) (.fork (.fork (leaf 3678275) (leaf 3678403)) (.fork (leaf 3743939) (.fork (leaf 3776579) (leaf 3776707)))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 26 1 (by decide)),(endpointC h 31 0 35 1 (by decide))⟩,⟨(endpointC h 31 0 37 1 (by decide)),(endpointC h 31 0 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 55 1 (by decide)),(endpointC h 31 0 59 1 (by decide))⟩,⟨(endpointC h 31 0 61 1 (by decide)),⟨(endpointC h 32 0 7 0 (by decide)),(endpointC h 32 0 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 19 0 (by decide)),(endpointC h 32 1 19 0 (by decide))⟩,⟨(endpointC h 32 0 22 0 (by decide)),⟨(endpointC h 32 0 31 0 (by decide)),(endpointC h 32 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 31 1 (by decide)),(endpointC h 32 1 31 1 (by decide))⟩,⟨(endpointC h 32 1 35 1 (by decide)),⟨(endpointC h 32 0 37 1 (by decide)),(endpointC h 32 1 37 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3940547) (leaf 4071491)) (.fork (leaf 4071619) (leaf 4169923))) (.fork (.fork (leaf 18322358344) (leaf 18859229256)) (.fork (leaf 19932971080) (.fork (leaf 20335624264) (leaf 20738277448))))) (.fork (.fork (.fork (leaf 21543583816) (leaf 25301680200)) (.fork (leaf 26912292936) (.fork (leaf 29328212040) (leaf 30133518408)))) (.fork (.fork (leaf 30938824776) (leaf 32281002056)) (.fork (leaf 33354743880) (.fork (leaf 34160050248) (leaf 18322391116)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 47 1 (by decide)),(endpointC h 32 0 55 1 (by decide))⟩,⟨(endpointC h 32 1 55 1 (by decide)),(endpointC h 32 1 61 1 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 7 0 (by decide)),(endpointC h 35 0 11 0 (by decide))⟩,⟨(endpointC h 35 0 19 0 (by decide)),⟨(endpointC h 35 0 22 0 (by decide)),(endpointC h 35 0 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 35 0 31 0 (by decide)),(endpointC h 35 0 59 0 (by decide))⟩,⟨(endpointC h 35 0 7 1 (by decide)),⟨(endpointC h 35 0 25 1 (by decide)),(endpointC h 35 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 37 1 (by decide)),(endpointC h 35 0 47 1 (by decide))⟩,⟨(endpointC h 35 0 55 1 (by decide)),⟨(endpointC h 35 0 61 1 (by decide)),(endpointC h 37 0 7 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18859262028) (leaf 19933003852)) (.fork (leaf 20335657036) (leaf 20872527948))) (.fork (.fork (leaf 21543616588) (leaf 25301712972)) (.fork (leaf 26912325708) (.fork (leaf 29328244812) (leaf 30133551180))))) (.fork (.fork (.fork (leaf 31609946188) (leaf 32281034828)) (.fork (leaf 33354776652) (.fork (leaf 33891647564) (leaf 34160083020)))) (.fork (.fork (leaf 19933020238) (leaf 21543632974)) (.fork (leaf 30938873934) (.fork (leaf 33354793038) (leaf 34160099406)))))) :=
  ⟨⟨⟨⟨(endpointC h 37 0 11 0 (by decide)),(endpointC h 37 0 19 0 (by decide))⟩,⟨(endpointC h 37 0 22 0 (by decide)),(endpointC h 37 0 26 0 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 31 0 (by decide)),(endpointC h 37 0 59 0 (by decide))⟩,⟨(endpointC h 37 0 7 1 (by decide)),⟨(endpointC h 37 0 25 1 (by decide)),(endpointC h 37 0 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 37 0 42 1 (by decide)),(endpointC h 37 0 47 1 (by decide))⟩,⟨(endpointC h 37 0 55 1 (by decide)),⟨(endpointC h 37 0 59 1 (by decide)),(endpointC h 37 0 61 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 19 0 (by decide)),(endpointC h 38 0 31 0 (by decide))⟩,⟨(endpointC h 38 0 37 1 (by decide)),⟨(endpointC h 38 0 55 1 (by decide)),(endpointC h 38 0 61 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 19933069396) (leaf 21543682132)) (.fork (leaf 30133616724) (leaf 30938923092))) (.fork (.fork (leaf 32281100372) (leaf 33354842196)) (.fork (leaf 34160148564) (.fork (leaf 18322473046) (leaf 19933085782))))) (.fork (.fork (.fork (leaf 21543698518) (leaf 30133633110)) (.fork (leaf 30938939478) (.fork (leaf 33354858582) (leaf 17517379696)))) (.fork (.fork (leaf 18322686064) (leaf 18859556976)) (.fork (leaf 19933298800) (.fork (leaf 20335951984) (leaf 20872822896)))))) :=
  ⟨⟨⟨⟨(endpointC h 41 0 19 0 (by decide)),(endpointC h 41 0 31 0 (by decide))⟩,⟨(endpointC h 41 0 31 1 (by decide)),(endpointC h 41 0 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 47 1 (by decide)),(endpointC h 41 0 55 1 (by decide))⟩,⟨(endpointC h 41 0 61 1 (by decide)),⟨(endpointC h 42 0 7 0 (by decide)),(endpointC h 42 0 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 42 0 31 0 (by decide)),(endpointC h 42 0 31 1 (by decide))⟩,⟨(endpointC h 42 0 37 1 (by decide)),⟨(endpointC h 42 0 55 1 (by decide)),(endpointC h 55 0 1 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 7 0 (by decide)),(endpointC h 55 0 11 0 (by decide))⟩,⟨(endpointC h 55 0 19 0 (by decide)),⟨(endpointC h 55 0 22 0 (by decide)),(endpointC h 55 0 26 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21543911536) (leaf 22483435632)) (.fork (leaf 23020306544) (leaf 25302007920))) (.fork (.fork (leaf 25704661104) (leaf 26241532016)) (.fork (leaf 26912620656) (.fork (leaf 29328539760) (leaf 30133846128))))) (.fork (.fork (.fork (leaf 30670717040) (leaf 30939152496)) (.fork (leaf 32281329776) (.fork (leaf 33891942512) (leaf 34160377968)))) (.fork (.fork (leaf 18322751608) (leaf 18859622520)) (.fork (leaf 19933364344) (.fork (leaf 21543977080) (leaf 30133911672)))))) :=
  ⟨⟨⟨⟨(endpointC h 55 0 31 0 (by decide)),(endpointC h 55 0 38 0 (by decide))⟩,⟨(endpointC h 55 0 42 0 (by decide)),(endpointC h 55 0 59 0 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 62 0 (by decide)),(endpointC h 55 0 2 1 (by decide))⟩,⟨(endpointC h 55 0 7 1 (by decide)),⟨(endpointC h 55 0 25 1 (by decide)),(endpointC h 55 0 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 35 1 (by decide)),(endpointC h 55 0 37 1 (by decide))⟩,⟨(endpointC h 55 0 47 1 (by decide)),⟨(endpointC h 55 0 59 1 (by decide)),(endpointC h 55 0 61 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 7 0 (by decide)),(endpointC h 59 0 11 0 (by decide))⟩,⟨(endpointC h 59 0 19 0 (by decide)),⟨(endpointC h 59 0 31 0 (by decide)),(endpointC h 59 0 31 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30939218040) (leaf 32281395320)) (.fork (leaf 33355137144) (leaf 34160443512))) (.fork (.fork (leaf 18322784380) (leaf 18859655292)) (.fork (leaf 19933397116) (.fork (leaf 20336050300) (leaf 20738703484))))) (.fork (.fork (.fork (leaf 21544009852) (leaf 25302106236)) (.fork (leaf 26912718972) (.fork (leaf 28791767164) (leaf 29328638076)))) (.fork (.fork (leaf 30133944444) (leaf 30670815356)) (.fork (leaf 30939250812) (.fork (leaf 32281428092) (leaf 33355169916)))))) :=
  ⟨⟨⟨⟨(endpointC h 59 0 37 1 (by decide)),(endpointC h 59 0 47 1 (by decide))⟩,⟨(endpointC h 59 0 55 1 (by decide)),(endpointC h 59 0 61 1 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 7 0 (by decide)),(endpointC h 61 0 11 0 (by decide))⟩,⟨(endpointC h 61 0 19 0 (by decide)),⟨(endpointC h 61 0 22 0 (by decide)),(endpointC h 61 0 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 31 0 (by decide)),(endpointC h 61 0 59 0 (by decide))⟩,⟨(endpointC h 61 0 7 1 (by decide)),⟨(endpointC h 61 0 21 1 (by decide)),(endpointC h 61 0 25 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 31 1 (by decide)),(endpointC h 61 0 35 1 (by decide))⟩,⟨(endpointC h 61 0 37 1 (by decide)),⟨(endpointC h 61 0 47 1 (by decide)),(endpointC h 61 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (leaf 4268551))) (.fork (.fork (leaf 4276483) (leaf 4309251)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))))) (.fork (.fork (.fork (leaf 4374787) (leaf 4399639)) (.fork (leaf 7147429601283) (.fork (leaf 643768717489364360317315907589) (leaf 4243717)))) (.fork (.fork (leaf 4342021) (leaf 12644987756547)) (.fork (leaf 21441080778755) (.fork (leaf 21441483431939) (leaf 21442020302851)))))) (.fork (.fork (.fork (.fork (leaf 13745036271623) (leaf 22541129293831)) (.fork (leaf 22541666164743) (leaf 13745036271621))) (.fork (.fork (leaf 22541129293829) (leaf 22541666164741)) (.fork (leaf 22541666230281) (.fork (leaf 653673446876986924340606976004) (leaf 18143619719177))))) (.fork (.fork (.fork (leaf 4227337) (leaf 14844413698051)) (.fork (leaf 24740152582149) (.fork (leaf 25839664226311) (leaf 43431850270727)))) (.fork (.fork (leaf 25840603766799) (leaf 43433863553039)) (.fork (leaf 668530540958600925356459376646) (.fork (leaf 668530540958528860065840054278) (leaf 44535522664463))))))) (.fork (.fork (.fork (.fork (.fork (leaf 61028197326863) (leaf 4260111)) (.fork (leaf 4292879) (leaf 4342031))) (.fork (.fork (leaf 4374799) (leaf 18143082831881)) (.fork (leaf 79716807745551) (.fork (leaf 79716807745545) (leaf 673482905652448238364382035976))))) (.fork (.fork (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448230117843501064)) (.fork (leaf 673482905652376172523805573128) (.fork (leaf 673482904471784551806394269704) (leaf 4227345)))) (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4342033) (.fork (leaf 4374801) (leaf 46731190542357)))))) (.fork (.fork (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (leaf 46732801122309))) (.fork (.fork (leaf 683387635040142859982180859908) (leaf 48933971894293)) (.fork (leaf 4325653) (.fork (leaf 30238650343447) (leaf 47830836387863))))) (.fork (.fork (.fork (leaf 30238247673863) (leaf 47830433718279)) (.fork (leaf 47832447000599) (.fork (leaf 688339999733990172990103502854) (leaf 48934106112023)))) (.fork (.fork (leaf 4342039) (leaf 18143619768329)) (.fork (leaf 18143619751945) (.fork (leaf 48929945329673) (leaf 48930482233353)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568)) (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580))) (.fork (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048)) (.fork (leaf 35737953378329) (.fork (leaf 4227353) (leaf 4260121))))) (.fork (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4342041) (.fork (leaf 85214231765019) (leaf 698225385127853240133640929290)))) (.fork (.fork (leaf 4210971) (leaf 4292891)) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 34636696870927)))))) (.fork (.fork (.fork (.fork (leaf 18144022437905) (leaf 35736342749209)) (.fork (leaf 35736342749201) (leaf 18143888220177))) (.fork (.fork (leaf 35736342732825) (leaf 35736342732817)) (.fork (leaf 35736342700049) (.fork (leaf 53330676293657) (leaf 54428308889603))))) (.fork (.fork (.fork (leaf 54428443107331) (leaf 54429248413699)) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477)))) (.fork (.fork (leaf 29140078338053) (leaf 30239724216359)) (.fork (leaf 25841275035655) (.fork (leaf 30239321546759) (leaf 56628540153895))))))) (.fork (.fork (.fork (.fork (.fork (leaf 727958917284696619459446849542) (leaf 31339772715047)) (.fork (leaf 34638307647527) (leaf 4210983))) (.fork (.fork (leaf 4260135) (leaf 4358439)) (.fork (leaf 57728185999399) (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256))))) (.fork (.fork (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)) (.fork (leaf 732911281978543932467369525284) (.fork (leaf 732911280207620468745741565960) (leaf 66527500378153)))) (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441)))))) (.fork (.fork (.fork (.fork (leaf 4374825) (leaf 32438747504683)) (.fork (leaf 58827026571307) (leaf 95111044505643))) (.fork (.fork (leaf 95110776053797) (leaf 95111849812011)) (.fork (leaf 95110776053773) (.fork (leaf 95115071037483) (leaf 95111044505637))))) (.fork (.fork (.fork (leaf 95111849844781) (leaf 95111044505613)) (.fork (leaf 95115071070253) (.fork (leaf 95111849812005) (leaf 95110776004621)))) (.fork (.fork (leaf 95115071037477) (leaf 95111849811981)) (.fork (leaf 95115071168557) (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 34637770711055)) (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766))) (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)) (.fork (leaf 747768376060085868192602603558) (.fork (leaf 747768374289135386171611070478) (leaf 747749031476021552104815771662))))) (.fork (.fork (.fork (leaf 69826437963823) (leaf 4210991)) (.fork (leaf 4309295) (.fork (leaf 4358447) (leaf 26941189365801)))) (.fork (.fork (leaf 35737416622125) (leaf 26941189365777)) (.fork (leaf 35737416605737) (.fork (leaf 26941055115281) (leaf 35737416605713)))))) (.fork (.fork (.fork (.fork (leaf 757673105447744466510940487698) (leaf 4325683)) (.fork (leaf 4358451) (leaf 762625470141591779518863147028))) (.fork (.fork (leaf 762625468075538427215415115796) (leaf 762606125262424593148619816980)) (.fork (leaf 4243765) (.fork (leaf 4358453) (leaf 65425170161703))))) (.fork (.fork (.fork (leaf 65424633159703) (leaf 767577834835439091427274178582)) (.fork (leaf 767577834835439091427274276902) (.fork (leaf 4210999) (leaf 4260151)))) (.fork (.fork (leaf 4325687) (leaf 35737953558581)) (.fork (leaf 31339772813353) (.fork (leaf 31339772813337) (leaf 35737953558569))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 31339772715033) (leaf 66524279136297))) (.fork (.fork (leaf 66524279136281) (leaf 35737953542185)) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 31339638497305))))) (.fork (.fork (.fork (leaf 66524279119913) (leaf 66524279119897)) (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577)))) (.fork (.fork (leaf 66524279021593) (leaf 34638576115739)) (.fork (leaf 35738222026797) (.fork (leaf 35738221977645) (leaf 35738221912093)))))) (.fork (.fork (.fork (.fork (leaf 35738356244527) (leaf 69823350956091)) (.fork (leaf 35738356211759) (leaf 69823350956087))) (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 34638576148527) (.fork (leaf 69823216672815) (leaf 70927023349823))))) (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)) (.fork (leaf 792339658304644129070137147424) (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)))) (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 47834057990151)) (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590))) (.fork (.fork (leaf 827006209390692394298373619726) (leaf 831958574674898568059785117712)) (.fork (leaf 831958574674898568059919368264) (.fork (leaf 4227409) (leaf 4260177))))) (.fork (.fork (.fork (leaf 4292945) (leaf 4309329)) (.fork (leaf 4342097) (.fork (leaf 4391249) (leaf 50033618231379)))) (.fork (.fork (leaf 48934106603603) (leaf 66528305946709)) (.fork (leaf 846815668756404478286534066198) (.fork (leaf 846815668756404478836625424406) (leaf 846815668756404478836625522710)))))) (.fork (.fork (.fork (.fork (leaf 66526426882133) (leaf 48934106603545)) (.fork (leaf 66526426882073) (leaf 66526426865689))) (.fork (.fork (leaf 66526963769369) (leaf 69825364451407)) (.fork (leaf 69825364418639) (.fork (leaf 4366867) (leaf 876496006111077417330701516834))))) (.fork (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (.fork (leaf 4358499) (leaf 64328477483107)))) (.fork (.fork (leaf 57731273482279) (leaf 65427854876711)) (.fork (leaf 66527500754985) (.fork (leaf 66527500738601) (leaf 69826438324271))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826438094895) (leaf 4334095)) (.fork (leaf 67627817787491) (leaf 64329148555315))) (.fork (.fork (leaf 67627683438643) (leaf 66528306159669)) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909))))) (.fork (.fork (.fork (leaf 69827109511283) (leaf 69827109511271)) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440148023)))) (.fork (.fork (leaf 69826975031351) (leaf 70927023808631)) (.fork (leaf 66528306077785) (.fork (leaf 66528306077753) (leaf 931005867666333555936184696888)))))) (.fork (.fork (.fork (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776)) (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104))) (.fork (.fork (leaf 4227449) (leaf 4276601)) (.fork (leaf 4301323) (.fork (leaf 4325753) (leaf 4358521))))) (.fork (.fork (.fork (leaf 4391289) (leaf 137997233119347)) (.fork (leaf 137997233119339) (.fork (leaf 137997233119323) (leaf 137997233119291)))) (.fork (.fork (leaf 4268551) (leaf 69827243728959)) (.fork (leaf 945862961526514563876414799934) (.fork (leaf 4235779) (leaf 70927023808609)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70927023808577) (leaf 74225961426947)) (.fork (leaf 89619258433539) (leaf 955748349207967563039883952259))) (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4473219) (leaf 4497955))))) (.fork (.fork (.fork (leaf 4505987) (leaf 4538755)) (.fork (leaf 4571523) (.fork (leaf 77524764762243) (leaf 81922811273347)))) (.fork (.fork (leaf 108311090339971) (leaf 960700713901814876047806603268)) (.fork (leaf 4571525) (.fork (leaf 78624276406403) (leaf 109410601984131)))))) (.fork (.fork (.fork (.fork (leaf 109411004637315) (leaf 965653078595662189055595044870)) (.fork (leaf 4571527) (leaf 110510650499207))) (.fork (.fork (leaf 110510650499205) (leaf 970605443289509502063450554376)) (.fork (leaf 970605443289509502063450570760) (.fork (leaf 970595771292620742025836265480) (leaf 4456841))))) (.fork (.fork (.fork (leaf 4473225) (leaf 4505993)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 111610833232003)))) (.fork (.fork (leaf 95117487743109) (leaf 95118293082253)) (.fork (leaf 112711552868493) (.fork (leaf 112711552835717) (leaf 112711552966797))))))) (.fork (.fork (.fork (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (leaf 113811198713999))) (.fork (.fork (leaf 985462537371051437788683649038) (leaf 985462536780692576485103419406)) (.fork (leaf 985452865374135659451705769998) (.fork (leaf 131405532487823) (leaf 4505999))))) (.fork (.fork (.fork (leaf 4571535) (leaf 88520417992721)) (.fork (leaf 990414902064898750246514917392) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)) (.fork (leaf 990405230067978467210733617168) (.fork (leaf 990414902064898750246649168008) (leaf 123709085196433)))))) (.fork (.fork (.fork (.fork (leaf 4424081) (leaf 4506001)) (.fork (leaf 4538769) (leaf 4571537))) (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 117110136283269))))) (.fork (.fork (.fork (leaf 1000319631452539333066965942292) (leaf 1000319630567095617528907464724)) (.fork (leaf 1000309959160538700495509815316) (.fork (leaf 4440469) (leaf 4473237)))) (.fork (.fork (leaf 4538773) (leaf 4571541)) (.fork (leaf 100615985488007) (.fork (leaf 118209782145159) (leaf 120409073868827)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)) (.fork (leaf 4440475) (leaf 4489627))) (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4571547) (.fork (leaf 88521223397525) (leaf 88521223397517))))) (.fork (.fork (.fork (leaf 121506840682651) (leaf 1020129090227928585098253926428)) (.fork (leaf 4440477) (.fork (leaf 4538781) (leaf 122606352326811)))) (.fork (.fork (leaf 105014032031887) (leaf 122606218076303)) (.fork (leaf 122608365592731) (.fork (leaf 123705863954577) (leaf 123708011454623)))))) (.fork (.fork (.fork (.fork (leaf 123705863938193) (leaf 123708011454621)) (.fork (leaf 123708011454609) (leaf 1030024147065341137164166103072))) (.fork (.fork (leaf 141302345244833) (leaf 4538785)) (.fork (leaf 4571553) (.fork (leaf 124805644050563) (leaf 124806046703747))))) (.fork (.fork (.fork (leaf 124806583574659) (leaf 99517413531813)) (.fork (leaf 99517413499013) (.fork (leaf 128105521160329) (leaf 95119232573485)))) (.fork (.fork (leaf 97318390243373) (leaf 103915728511021)) (.fork (leaf 97318390046765) (.fork (leaf 130304007577645) (leaf 103915460010029))))))) (.fork (.fork (.fork (.fork (.fork (leaf 95118829920301) (leaf 130303739076653)) (.fork (leaf 103915459813421) (leaf 130304812884013))) (.fork (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172)) (.fork (leaf 4440493) (.fork (leaf 131404458746027) (leaf 131404458745999))))) (.fork (.fork (.fork (leaf 131404458745903) (leaf 131403384741935)) (.fork (leaf 1064700371882249584611597336622) (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)))) (.fork (.fork (leaf 4407727) (leaf 4506031)) (.fork (leaf 106114751783085) (.fork (leaf 97318524526737) (leaf 132503030849709)))))) (.fork (.fork (.fork (.fork (leaf 106114751766697) (leaf 132503030833321)) (.fork (leaf 106114751766673) (leaf 132504104607917))) (.fork (.fork (leaf 132503030833297) (leaf 102816619602099)) (.fork (leaf 133602945179827) (.fork (leaf 133602945163315) (leaf 101717107974323))))) (.fork (.fork (.fork (leaf 134702591025301) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465668639113206580805684) (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)))) (.fork (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)) (.fork (leaf 136905640845493) (.fork (leaf 4473269) (leaf 4571573))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1084509830362486425114991837238) (leaf 1084509830362490931463398277174)) (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542))) (.fork (.fork (leaf 1084492905179650891422031331382) (leaf 106115691389111)) (.fork (leaf 106115288719541) (.fork (leaf 136901614297269) (leaf 136902151184567))))) (.fork (.fork (.fork (leaf 136902151184565) (leaf 1089462194798065810292098662456)) (.fork (leaf 1089445269836591205483652775992) (.fork (leaf 4424121) (leaf 4456889)))) (.fork (.fork (leaf 4473273) (leaf 4522425)) (.fork (leaf 4555193) (.fork (leaf 138001528610971) (leaf 138001260109979)))))) (.fork (.fork (.fork (.fork (leaf 138001260044443) (leaf 106115557187757)) (.fork (leaf 106115557138605) (leaf 139101174472877))) (.fork (.fork (leaf 139100905971885) (leaf 106115691405495)) (.fork (leaf 106115691405487) (.fork (leaf 106115691372719) (leaf 106115691372703))))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 1104319288879598739917588643902)) (.fork (leaf 4407743) (.fork (leaf 4456895) (leaf 4571583)))) (.fork (.fork (leaf 106115691389089) (leaf 106115557171361)) (.fork (leaf 106115288670369) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688)) (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264))) (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4571585))))) (.fork (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451)))) (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 112713432342661) (.fork (leaf 117111478853765) (leaf 125908377247941)))))) (.fork (.fork (.fork (.fork (leaf 1119166712108040132263515553860) (leaf 1119166712108022117865006071876)) (.fork (leaf 121510330736837) (leaf 4424133))) (.fork (.fork (leaf 4538821) (leaf 118211393167559)) (.fork (leaf 113812943986823) (.fork (leaf 118210990497927) (leaf 114912858284231))))) (.fork (.fork (.fork (leaf 119310502125765) (leaf 128106595147973)) (.fork (leaf 128107668906183) (.fork (leaf 128107668906181) (leaf 119310502109321)))) (.fork (.fork (leaf 128106595131529) (leaf 128107668906121)) (.fork (leaf 1129071441495734758279226654792) (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040)) (.fork (leaf 123709622460617) (leaf 132506789224649))) (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4587977) (.fork (leaf 120410416455883) (leaf 129206509478091))))) (.fork (.fork (.fork (leaf 1134023806189564056888371396682) (leaf 114912858317003)) (.fork (leaf 4407755) (.fork (leaf 4440523) (leaf 4489675)))) (.fork (.fork (leaf 4506059) (leaf 4538827)) (.fork (leaf 4587979) (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860)))))) (.fork (.fork (.fork (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076)) (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948))) (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4489677) (.fork (leaf 4506061) (leaf 4587981))))) (.fork (.fork (.fork (leaf 122609439695047) (leaf 113813078204559)) (.fork (leaf 131406606491851) (.fork (leaf 122609439694991) (leaf 131405532717199)))) (.fork (.fork (leaf 131406606491847) (leaf 131406606491791)) (.fork (leaf 1143928535577245169356555534414) (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1143923699357457876775989264462) (leaf 1143928535577249675705230868558)) (.fork (leaf 132507191877839) (leaf 4407759))) (.fork (.fork (leaf 4506063) (leaf 114912858317001)) (.fork (leaf 123709085573325) (.fork (leaf 132505178595533) (leaf 114912858316945))))) (.fork (.fork (.fork (leaf 123709085573321) (leaf 132505178595529)) (.fork (leaf 114912858284177) (.fork (leaf 132506252353743) (leaf 123709085573265)))) (.fork (.fork (leaf 132505178595473) (leaf 123709085556937)) (.fork (leaf 132505178579145) (.fork (leaf 114912724066449) (leaf 132506252353741)))))) (.fork (.fork (.fork (.fork (leaf 123709085556881) (leaf 132505178579089)) (.fork (leaf 132506252353737) (leaf 123709085524113))) (.fork (.fork (leaf 132505178546321) (leaf 132506252353681)) (.fork (leaf 120410953392339) (.fork (leaf 133605092925651) (leaf 1153833264669805403740172337234))))) (.fork (.fork (.fork (leaf 1153833264669796396540917596242) (leaf 4407763)) (.fork (leaf 4473299) (.fork (leaf 134704738771141) (leaf 1158785629216065251710269030484)))) (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 1158778375661147563935220793428)) (.fork (leaf 1158785629363652716749034913876) (.fork (leaf 4473301) (leaf 135804116164807))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135804653068487) (leaf 1163737994057491022556762914902)) (.fork (leaf 1163737993836125587323841855574) (leaf 1163737994057491022557568614486))) (.fork (.fork (leaf 123710025179351) (leaf 4473303)) (.fork (leaf 119311441764553) (.fork (leaf 123709622509769) (leaf 136904298930391))))) (.fork (.fork (.fork (leaf 123709622493385) (leaf 136904298930389)) (.fork (leaf 136903762026697) (.fork (leaf 136904298930377) (leaf 121510733439131)))) (.fork (.fork (leaf 121510733373595) (leaf 138003542139035)) (.fork (leaf 122610245001371) (.fork (leaf 138003676356763) (leaf 120410684874907)))))) (.fork (.fork (.fork (.fork (leaf 138003407790235) (leaf 123709890978005)) (.fork (leaf 123709890977997) (leaf 139103322218715))) (.fork (.fork (leaf 139103053766861) (leaf 123709890928845)) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218701))))) (.fork (.fork (.fork (leaf 123709890863261) (leaf 139103322218653)) (.fork (leaf 139103053717709) (.fork (leaf 139103053652125) (leaf 123710025195735)))) (.fork (.fork (leaf 123710025195727) (leaf 123710025162959)) (.fork (leaf 123710025097375) (.fork (leaf 1183547452574598831010953281630) (leaf 4407775))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456927) (leaf 4538847)) (.fork (leaf 4587999) (leaf 123710025179297))) (.fork (.fork (leaf 141302345474209) (leaf 141302345441441)) (.fork (leaf 1188499817268446144018875940960) (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504))))) (.fork (.fork (.fork (leaf 1188499817268455153417690808416) (leaf 1188490447982663666200514658400)) (.fork (leaf 1188499817268455153417691201632) (.fork (leaf 4424161) (leaf 4456929)))) (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (.fork (leaf 4563499) (leaf 4588001)))))) (.fork (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4440547) (leaf 4473315))) (.fork (.fork (leaf 4506083) (leaf 4555235)) (.fork (leaf 4588003) (.fork (leaf 134705812644067) (leaf 128108474425541))))) (.fork (.fork (.fork (leaf 134705544192197) (leaf 131407277777123)) (.fork (leaf 135805324288227) (.fork (leaf 135805726941411) (leaf 131407143526599)))) (.fork (.fork (leaf 131407143526567) (leaf 1203352075904991068102371623014)) (.fork (leaf 4506087) (.fork (leaf 136905372803303) (leaf 132506789404873)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132506789404841) (leaf 136904835915977)) (.fork (leaf 136905372803301) (leaf 132506789388489))) (.fork (.fork (leaf 132506789388457) (leaf 136904835899593)) (.fork (leaf 136905372803273) (.fork (leaf 132506789159081) (leaf 1208304440340565946931072008296))))) (.fork (.fork (.fork (leaf 1208304440598833875863278518376) (leaf 141303956250857)) (.fork (leaf 4424169) (.fork (leaf 4473321) (leaf 4588009)))) (.fork (.fork (leaf 138004750229731) (leaf 131407411962059)) (.fork (leaf 138004481728715) (.fork (leaf 132507057873069) (leaf 130307900154029)))))) (.fork (.fork (.fork (.fork (leaf 132507057823917) (leaf 139104396091565)) (.fork (leaf 132507057627309) (leaf 130307497500845))) (.fork (.fork (leaf 139104127393965) (leaf 132507192090831)) (.fork (leaf 132507192090799) (.fork (leaf 132507192058063) (leaf 132507192058031))))) (.fork (.fork (.fork (leaf 132507191861423) (leaf 131407411798191)) (.fork (leaf 131407143362735) (.fork (leaf 1223161534422098876556561989742) (leaf 4456943)))) (.fork (.fork (leaf 4489711) (leaf 4588015)) (.fork (leaf 132507192074449) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496))) (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4530727))))) (.fork (.fork (.fork (leaf 4555249) (leaf 4588017)) (.fork (leaf 135806129692899) (.fork (leaf 138005152948451) (leaf 138005287166179)))) (.fork (.fork (leaf 135805995344083) (leaf 138005018599635)) (.fork (leaf 138005018599603) (.fork (leaf 139104933028083) (leaf 139104664576213)))))) (.fork (.fork (.fork (.fork (leaf 139104664576181) (leaf 139104933028069)) (.fork (leaf 139104933028053) (leaf 139104933028021))) (.fork (.fork (leaf 139104664461525) (leaf 139104664461493)) (.fork (leaf 139104664330421) (.fork (leaf 1238015001726190974494014079092) (leaf 141304224751861))))) (.fork (.fork (.fork (leaf 4424181) (leaf 4522485)) (.fork (leaf 136905775440087) (.fork (leaf 136905775308983) (leaf 141303956300021)))) (.fork (.fork (leaf 136905775554745) (leaf 141303956299961)) (.fork (leaf 136905641238713) (.fork (leaf 136904835801273) (leaf 1247920940039696207939779362936))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)) (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177874552))) (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4497955) (leaf 4522489))))) (.fork (.fork (.fork (leaf 139105067229371) (leaf 139105067229307)) (.fork (leaf 139105067163867) (.fork (leaf 139105067163835) (leaf 139105067163771)))) (.fork (.fork (leaf 139105067032699) (leaf 139105066770555)) (.fork (leaf 138005018271867) (.fork (leaf 1252872095844639916863203786938) (leaf 4588027)))))) (.fork (.fork (.fork (.fork (leaf 139105067245789) (leaf 1257824460501553204927940493436)) (.fork (leaf 4424189) (leaf 4440573))) (.fork (.fork (leaf 4465183) (leaf 4489725)) (.fork (leaf 4522493) (.fork (leaf 4555261) (leaf 4588029))))) (.fork (.fork (.fork (leaf 4432411) (leaf 141304224751857)) (.fork (leaf 141304224751841) (.fork (leaf 141304224751809) (leaf 141304224686305)))) (.fork (.fork (leaf 141304224686273) (leaf 141304224555201)) (.fork (leaf 141303956250849) (.fork (leaf 141303956250817) (leaf 141303956119745))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141303419248833) (leaf 1089541)) (.fork (leaf 1105927) (leaf 1122313))) (.fork (.fork (leaf 1155085) (leaf 1171471)) (.fork (leaf 1220629) (.fork (leaf 1237015) (leaf 1286173))))) (.fork (.fork (.fork (leaf 1318945) (leaf 1351717)) (.fork (leaf 1368103) (.fork (leaf 1384489) (leaf 1450033)))) (.fork (.fork (leaf 1515577) (leaf 1548349)) (.fork (leaf 1564735) (.fork (leaf 1581121) (leaf 1613893)))))) (.fork (.fork (.fork (.fork (leaf 1630279) (leaf 1663051)) (.fork (leaf 1695823) (leaf 1712209))) (.fork (.fork (leaf 1728595) (leaf 1777753)) (.fork (leaf 1794139) (.fork (leaf 1826911) (leaf 1843297))))) (.fork (.fork (.fork (leaf 1892455) (leaf 1908841)) (.fork (leaf 1941613) (.fork (leaf 1957999) (leaf 1990771)))) (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2039929) (.fork (leaf 2105473) (leaf 137998441078801)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138000454344751) (leaf 138003138699351)) (.fork (leaf 9664815120) (leaf 1204235))) (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 11677319179) (.fork (leaf 12885426187) (leaf 12886040640))))) (.fork (.fork (.fork (leaf 13422362635) (leaf 13422911560)) (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 16107044875)))) (.fork (.fork (leaf 16107266160) (leaf 16643981323)) (.fork (leaf 16644137080) (.fork (leaf 16912449547) (leaf 16912572540)))))) (.fork (.fork (.fork (.fork (leaf 9866182672) (leaf 83572547584016)) (.fork (leaf 10939924496) (leaf 95667175669776))) (.fork (.fork (leaf 98965710602256) (leaf 105562780467216)) (.fork (leaf 13087408144) (.fork (leaf 109960827043856) (leaf 112159850332176))))) (.fork (.fork (.fork (leaf 113259361976336) (leaf 116557896908816)) (.fork (leaf 117657408552976) (.fork (leaf 131951059927056) (leaf 136349106503696)))) (.fork (.fork (leaf 138548129792016) (leaf 10201751576)) (.fork (leaf 1204259) (.fork (leaf 11678146606) (leaf 12080799796))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12215017526) (leaf 12886106176)) (.fork (leaf 1204291) (leaf 13422977096))) (.fork (.fork (leaf 13691412556) (leaf 14228283476)) (.fork (leaf 14362501206) (.fork (leaf 16107331696) (leaf 16644202616))))) (.fork (.fork (.fork (leaf 16912638076) (leaf 10200834072)) (.fork (leaf 10939990040) (.fork (leaf 95667712540696) (leaf 98966247473176)))) (.fork (.fork (leaf 100065759117336) (leaf 105563317338136)) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776)))))) (.fork (.fork (.fork (.fork (leaf 112160387203096) (leaf 113259898847256)) (.fork (leaf 116558433779736) (leaf 117657945423896))) (.fork (.fork (leaf 131951596797976) (leaf 136349643374616)) (.fork (leaf 138548666662936) (.fork (leaf 11677319203) (leaf 11678277678))))) (.fork (.fork (.fork (leaf 12885426211) (leaf 12886237248)) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883)))) (.fork (.fork (leaf 13691543628) (leaf 14228414548)) (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 16643981347)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16644333688) (leaf 16912449571)) (.fork (leaf 16912769148) (leaf 98967723868206))) (.fork (.fork (leaf 100067235512366) (leaf 105564793733166)) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806))))) (.fork (.fork (.fork (leaf 112161863598126) (leaf 113261375242286)) (.fork (leaf 116559910174766) (.fork (leaf 131953073193006) (leaf 136351119769646)))) (.fork (.fork (leaf 138550143057966) (leaf 100067638165556)) (.fork (leaf 105565196386356) (.fork (leaf 109963242962996) (leaf 112162266251316)))))) (.fork (.fork (.fork (.fork (leaf 113261777895476) (leaf 116560312827956)) (.fork (leaf 131953475846196) (leaf 136351522422836))) (.fork (.fork (leaf 138550545711156) (leaf 105565330604086)) (.fork (leaf 109963377180726) (.fork (leaf 112162400469046) (leaf 113261912113206))))) (.fork (.fork (.fork (leaf 116560447045686) (leaf 131953610063926)) (.fork (leaf 136351656640566) (.fork (leaf 138550679928886) (leaf 12885450816)))) (.fork (.fork (leaf 13087801408) (leaf 109964048269376)) (.fork (leaf 112163071557696) (.fork (leaf 113262583201856) (leaf 116561118134336))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117660629778496) (leaf 131954281152576)) (.fork (leaf 136352327729216) (leaf 138551351017536))) (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 13825065027))))) (.fork (.fork (.fork (leaf 14228676692) (leaf 16107044931)) (.fork (leaf 16107724912) (.fork (leaf 16643981379) (leaf 16644595832)))) (.fork (.fork (leaf 16912449603) (leaf 16913031292)) (.fork (leaf 112163608428616) (.fork (leaf 113263120072776) (leaf 116561655005256)))))) (.fork (.fork (.fork (.fork (leaf 117661166649416) (leaf 131954818023496)) (.fork (leaf 136352864600136) (leaf 138551887888456))) (.fork (.fork (leaf 113263388508236) (leaf 116561923440716)) (.fork (leaf 117661435084876) (.fork (leaf 131955086458956) (leaf 136353133035596))))) (.fork (.fork (.fork (leaf 138552156323916) (leaf 116562057658446)) (.fork (leaf 131955220676686) (.fork (leaf 136353267253326) (leaf 138552290541646)))) (.fork (.fork (leaf 117661971955796) (leaf 131955623329876)) (.fork (leaf 136353669906516) (.fork (leaf 138552693194836) (leaf 131955757547606)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136353804124246) (leaf 138552827412566)) (.fork (leaf 136355548954736) (leaf 138554572243056))) (.fork (.fork (leaf 138555109113976) (leaf 2236427)) (.fork (leaf 2301963) (.fork (leaf 2433035) (leaf 2433163))))) (.fork (.fork (.fork (leaf 2482187) (leaf 2629643)) (.fork (leaf 3088395) (.fork (leaf 3285131) (leaf 3678219)))) (.fork (.fork (leaf 3743883) (leaf 3776523)) (.fork (leaf 3776651) (.fork (leaf 3940491) (leaf 4071563)))))) (.fork (.fork (.fork (.fork (leaf 4137099) (leaf 19932512272)) (.fork (leaf 21543125008) (leaf 25301221392))) (.fork (.fork (leaf 25703874576) (leaf 30133059600)) (.fork (leaf 30669930512) (.fork (leaf 30938365968) (leaf 31475236880))))) (.fork (.fork (.fork (leaf 32280543248) (leaf 33354285072)) (.fork (leaf 33891155984) (.fork (leaf 34159591440) (leaf 2236563)))) (.fork (.fork (leaf 2433171) (leaf 2482323)) (.fork (leaf 2531475) (.fork (leaf 2629779) (leaf 3088531))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3137683) (leaf 3285139)) (.fork (leaf 3580051) (leaf 3596435))) (.fork (.fork (leaf 3678355) (leaf 3842195)) (.fork (leaf 3940499) (.fork (leaf 4071571) (leaf 4169875))))) (.fork (.fork (.fork (leaf 18321965080) (leaf 19932577816)) (.fork (leaf 20335231000) (.fork (leaf 21543190552) (leaf 22482714648)))) (.fork (.fork (leaf 25301286936) (leaf 25703940120)) (.fork (leaf 26911899672) (.fork (leaf 30133125144) (leaf 30669996056)))))) (.fork (.fork (.fork (.fork (leaf 30938431512) (leaf 31609520152)) (.fork (leaf 32280608792) (leaf 33354350616))) (.fork (.fork (leaf 33891221528) (leaf 34159656984)) (.fork (leaf 2236451) (.fork (leaf 2301987) (leaf 2302115))))) (.fork (.fork (.fork (leaf 2433059) (leaf 2433187)) (.fork (leaf 2629667) (.fork (leaf 2629795) (leaf 3088419)))) (.fork (.fork (leaf 3285155) (leaf 3514531)) (.fork (leaf 3580067) (.fork (leaf 3678243) (leaf 3678371))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3743907) (leaf 3776547)) (.fork (leaf 3776675) (leaf 3940515))) (.fork (.fork (leaf 4071459) (leaf 4071587)) (.fork (leaf 4169891) (.fork (leaf 18322145326) (leaf 19932758062))))) (.fork (.fork (.fork (leaf 21543370798) (leaf 25301467182)) (.fork (leaf 30133305390) (.fork (leaf 30938611758) (leaf 32280789038)))) (.fork (.fork (leaf 33354530862) (leaf 34159837230)) (.fork (leaf 18322194484) (.fork (leaf 19932807220) (leaf 21543419956)))))) (.fork (.fork (.fork (.fork (leaf 25301516340) (leaf 30133354548)) (.fork (leaf 30938660916) (leaf 32280838196))) (.fork (.fork (leaf 33354580020) (leaf 34159886388)) (.fork (leaf 18322210870) (.fork (leaf 19932823606) (leaf 25301532726))))) (.fork (.fork (.fork (leaf 30938677302) (leaf 33354596406)) (.fork (leaf 34159902774) (.fork (leaf 18322292800) (leaf 18859163712)))) (.fork (.fork (leaf 19932905536) (leaf 20335558720)) (.fork (leaf 20738211904) (.fork (leaf 25301614656) (leaf 26241138752))))))) (.fork (.fork (.fork (.fork (.fork (leaf 29462364224) (leaf 30670323776)) (.fork (leaf 30938759232) (leaf 32280936512))) (.fork (.fork (leaf 33354678336) (leaf 33891549248)) (.fork (leaf 34159984704) (.fork (leaf 2236483) (leaf 2302019))))) (.fork (.fork (.fork (leaf 2433091) (leaf 2433219)) (.fork (leaf 2482243) (.fork (leaf 2629699) (leaf 3088451)))) (.fork (.fork (leaf 3678275) (leaf 3678403)) (.fork (leaf 3743939) (.fork (leaf 3776579) (leaf 3776707)))))) (.fork (.fork (.fork (.fork (leaf 3940547) (leaf 4071491)) (.fork (leaf 4071619) (leaf 4169923))) (.fork (.fork (leaf 18322358344) (leaf 18859229256)) (.fork (leaf 19932971080) (.fork (leaf 20335624264) (leaf 20738277448))))) (.fork (.fork (.fork (leaf 21543583816) (leaf 25301680200)) (.fork (leaf 26912292936) (.fork (leaf 29328212040) (leaf 30133518408)))) (.fork (.fork (leaf 30938824776) (leaf 32281002056)) (.fork (leaf 33354743880) (.fork (leaf 34160050248) (leaf 18322391116)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 18859262028) (leaf 19933003852)) (.fork (leaf 20335657036) (leaf 20872527948))) (.fork (.fork (leaf 21543616588) (leaf 25301712972)) (.fork (leaf 26912325708) (.fork (leaf 29328244812) (leaf 30133551180))))) (.fork (.fork (.fork (leaf 31609946188) (leaf 32281034828)) (.fork (leaf 33354776652) (.fork (leaf 33891647564) (leaf 34160083020)))) (.fork (.fork (leaf 19933020238) (leaf 21543632974)) (.fork (leaf 30938873934) (.fork (leaf 33354793038) (leaf 34160099406)))))) (.fork (.fork (.fork (.fork (leaf 19933069396) (leaf 21543682132)) (.fork (leaf 30133616724) (leaf 30938923092))) (.fork (.fork (leaf 32281100372) (leaf 33354842196)) (.fork (leaf 34160148564) (.fork (leaf 18322473046) (leaf 19933085782))))) (.fork (.fork (.fork (leaf 21543698518) (leaf 30133633110)) (.fork (leaf 30938939478) (.fork (leaf 33354858582) (leaf 17517379696)))) (.fork (.fork (leaf 18322686064) (leaf 18859556976)) (.fork (leaf 19933298800) (.fork (leaf 20335951984) (leaf 20872822896))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21543911536) (leaf 22483435632)) (.fork (leaf 23020306544) (leaf 25302007920))) (.fork (.fork (leaf 25704661104) (leaf 26241532016)) (.fork (leaf 26912620656) (.fork (leaf 29328539760) (leaf 30133846128))))) (.fork (.fork (.fork (leaf 30670717040) (leaf 30939152496)) (.fork (leaf 32281329776) (.fork (leaf 33891942512) (leaf 34160377968)))) (.fork (.fork (leaf 18322751608) (leaf 18859622520)) (.fork (leaf 19933364344) (.fork (leaf 21543977080) (leaf 30133911672)))))) (.fork (.fork (.fork (.fork (leaf 30939218040) (leaf 32281395320)) (.fork (leaf 33355137144) (leaf 34160443512))) (.fork (.fork (leaf 18322784380) (leaf 18859655292)) (.fork (leaf 19933397116) (.fork (leaf 20336050300) (leaf 20738703484))))) (.fork (.fork (.fork (leaf 21544009852) (leaf 25302106236)) (.fork (leaf 26912718972) (.fork (leaf 28791767164) (leaf 29328638076)))) (.fork (.fork (leaf 30133944444) (leaf 30670815356)) (.fork (leaf 30939250812) (.fork (leaf 32281428092) (leaf 33355169916))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348545,1862084285640941804983915515910,2416720113589386319141960028169,36348583872420101510567642270797842,15659842670925289361162544214577172,337644682622688423273183280481670402069,337644439144631823594504201035474407447,20771693305280312827445610525757467,200727545178449032575217684647669960734,2535586541190792238241093783583,22068717640356341833933166460801056,186104251986542214890497141950568992801,186104251976636276724538841696007622691,305741587804228498985678562294759821348,186104251986539797038821883895200616485,43974660955555465882030788471492646,2228539930171862519384753442862,1677031148742581712167152302959373020729391,38944762041267400733681391961641014,42512821916204311943080085215842359,180786690887057399296261342489443831865,206045106109574001498458168018311352378,4536095224758256227553485590587,32886730854116157514563312765433374896712696565823,36348583891762914624401709066096706,329669314529127012267222960764056244291,40161567950068951842328705229721670,334986226631124635566015799560618381383,2177945403340812686520137377560824216293448,18256307991079586290124671391764559,36754123136655471211105567013670994,38944762046103104174287087970193493,22717804196366732980586534314741849,43567269502090665129625028923592795,20771653696034759424101890259423325,186104251986542214742670987781759832159,20203191553824763773782839824879719,20771485298711682736296312020930666,196739373710084838569004015051107209323,4753999269073820604872522731628,22717804196366732980586532435136622,3169205089899514502266808701039,139864739952,334986226631124635566015735788138664049,140940972146,145237708915,143085244532,15578673284223310095370411769335926,110339657848,2439314167801031911181859215795346656301179,297766625527204496884829708158133866620,337644439194149424428049649083057311871,41216362200273177183272971102195842,337644682622678749505226878858565652612,147387617413,35569088025425112076423,42269670743487100654289191162679433,129667010699,146314006674,139865002131,136650199189,20122051957483014270628282619662487,212692057483959033993285391561339703448,170159033773666788687159109982517727386,310727143239329597863497884,310729357443093595971653790,272040336582231908244263071,129667797153,334985983202574757716887362800646361250,232140323415797669238149285,37929982867170267762858,35537218112854736354894710077853882,187405197771446109934424258,35537218121318102752085457021636803,212692057929625910616795628322530791621,329668097554835392535778668967513034950,6154882267793533346930356730734165266135311712500276596937,35537218114064400260445069748408523,162180745131974368052331511499049046224,311059879040742439877716464795069845714,39674790119581311752153971198857428,33208120983179205939413,212692057483959033993285395959386706134,20528096407647412101169656234512600,42838212047354374015095657042874585,1355806588211595827347554844334657365250271,289791906223162394432705172794662064352,20202993461656632660168403024515303,170160738040838446568459869802175402216,25962752021863400093072131648688363,160191122384636960750403366699757211888,25962752021863400093065534578921713,19797345269583599251689457998795002,2416750340277336151345822830893,36348613611995264012430942070116656,19229546761166655046053559698624820,200727545010068634460472869235045372220,49819812236136158502283003638228225771919817652014678939013473,84777131433106415947295943137702897365409739477384,1644360053834124851057981014944967000494481,36600988642528737661330,673539248662807106186385089193852339430129575602196901,742363917589714256436199464882610402486648451896578474,35569592367029250036139,20528096378630978767029331365859759,35537218124943994551041024373494194,162181475219470175152569332468890636729,196739374185455023761037313553412002235,24016036828635119678110564402598333,265862232723678548598829126245079847359,15253996386682796349179509136462273,20528264717921630841987060077302215,14929606600550300934881348075033033,11106734903522168657075622219490917734616961504,7895405804898980584116385776398376892938621413,3231280493633940989186973690265974030660053926938794861116523648273989438434054655]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 151970443466138347584226517944943998451040673273291168585903933523582481929519858550210522794556233258413851255256622993650025386076428231841914223915716043086685142715459506335093464546719809648689671627402381379359472437367992356150945891516402686280754918238054741714114592341961812536948735884800238932661343337772105664328414353245414369994540514175258137366929911809172714123156768278167623355148503748702701777969412031652632839837258162643129796002923707054042258174274898353500476348737791866724619246076418928297895062161563400549775022175955317042513655400450540347428989969721922701447857107133322814892919945218313541354048513558392533930913942777887638817724640344476206000768079565134655526036619661919347722203663910190844396801457836668227805319956494268016331795760364149435541187318055184828815394720811535602444693197885522921624075896495169368244330236500983481790474752188485566006777901854457530834681258691582898783195103177965498443285097834334057101278736102066920140983227725271434239667779096543252047996228783015676844787740400321501314414203361886626644038250612389299339086833158384615635286206539596192608137756395045403979225980810671085386850778805942767902225672094366876239437717301933270933985637732855165590288627785417638528004354701906783227662409972273325545618664834855943618130436368838393578781054426664019774756291097260260452073251828908394467373894460683925695437698741025400579477857349923531643922938055347531113028266479364237626355360700556898433365593823643898194411227354848096953721007135336619567600382392016433281425072136879315559938293271663147863262749958135759681691883364835677805494375687776261108633626509060803119994471426805723513204334905993930599433773725517699711833401422683742867981893792461600621955429064827273739221487736354503064708671590246122869271428862842115387762056665176273751117901142019521810626832811827461506093983511929123819523588315053274417762014238958906611636478379002303640161110641916139797490645540547723306726460144894618491881475245743324168750167239927879803222644255796383968246007678438280987102177535226906600657668188410974503819739322426553038600620908772002970670167862943586772940842841190099656369188229353814853866513338628289097659689309320937114016591201903057007343533170208001976951067180424615128084954463094031705833132494253461003543951927705822999211382679424644803555030255868436636933916865996127626260605833219997274796715231026012809496752511709335623051916157186143412980982778744078161829903011331080635391174631991897031382300965544431950347766084155439264385795883016390832531924705866101972647378677434253318388192890545445340714865518332814234032544181013735747513582078635077786778467330853406934317376050264657794511149852601823674213711237539384815819194075587600186559583208459373552716103392212096464275521091458435955975256470562533902620068154885819927262088415067832059505205834249841698942260089003335012856739334800591541459763066004486063768962775487960472443220397953248094871233576880600687983605245778350198034317539064176382696612949669710422749817318764978451383122266327397104756268980022073802639256356639343655567153027826745332554813543780565750309865355307364346516488326042801319137061350478804708379629789182191469607387334)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [7895405804898980584116385481196428518057349678,1355807252825593719805491296238187505422896,165508114913033589042080036710906237501,694494260387797326660819642202562079400359524678767208,6277796210645495492962253993340652763900952035152687829658,265862476172014914599720371987679810221,370273279233522414826704249178064576475226670114720085737587610327,43162096766047774152942870219264728,2436499344496882689379034403631,2387001082933180785044805161888,751328401830199965595201289394025873053751355124290465,2177966007916359039027399922791764577489826,28272775140107238540570177225662625922587556243511956054452992452554396586,3451243456116404465600720113012274696451735148497201948429458391471023,43242750948432238402841872903017401,370273279233522414826704249178064576475226668343832654659591443455]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 17974729702301506521894177197365201749223595946012935108094155827132757528825104481851022400481645552316183137304374292910537347640022917641146067776655052693220123461488566922136000461915158749241712111232886698742677113898609209105092947904112435096468229440321210720046862799042928478975714720270865975054984910990613777890247073985587044974642478932017570283969323465182723708923628717161703821472351380768561840385742269826225849632771376512676961714057867152022331425121889380133879858446905396379794980116653335678615959792675360498135840440318474138275593988350592586446277873715019359230685110121937550517251915914823496312721918368783824723120822765319825577325408654568831998919260148507482865532064491872098083840070421422841700075065322406458221996922209588040446986978174258642024653671340565634462604970412958185702079104942277723299701724845961067187980319100489668394531455002164632504559415762973087295059473582650763370364680483815928609923097689034137467095528280837290869719608728360190643381016608959010001482788402677573023013386479877999121637669486264540811309742906549184541489349273741773351237389497998412519210120337892198201913496802451595379510767570717354610517606781342934098874048535386013858124745394544924373174419151577765866701531548239023870863486201934022426459734632926176726736787319493759847097435443353195678124033988622630266093158864865290547655336768468484720517071853739608416210472203423144465524700946929516387065061401272327536127031783721726843325491468074695234257692606105178271566501505808003512642268098994893093289289485656003338571107342098342084570268164504071272113267844236136234799173153365782941528760776964541950413571395830990001838709987676929214460543767739028040943484838696848241351403175701872053211010120610645805463725827455436276868064531829353991153413827215817958141373776334331664989460757497817350434335360966682295090602421036627054395864491351940727243340717949396587748802371177789637661295174967097373023561312978834500366996539892015596344003269284406776954282751576195288167022503507773128877385808218669881652550327126878965850899146648370235807878354682167865927526578656858742073547048086604047765987570377738891774025999025991745765087658314096453076622083760727135874373674382855797023285508582757874347505891484686917746456415104910576133062797100754081802157348138363302200424302369531633243103582817059514040997255286780121984016361353068417127030972376746657485001681459312516149141799728818943052421116186358086829054644235781129801350593456316252541990920471966979976856916489834108367252422193844901032877218005969302255954977211385213664081319420645494701389107597458111188549358140928817830861673372441368335300871247038820023846753206831681111774740460517422342249983261058390554723463066790391427950956300686594706315019312390569178897359362213452707537090280403966377680290138030792)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [337644439144637868223602263186231662057,24528077284116666345189103974068311071489135941342364356454684605745821405319574689258,24892327701409653194515635579873098265025121235340105887203318453951126421312848893419,24528077284116666250801317061566611287437948660670182040139972617138046863780012463596,24528077284113132556671760292907444692436462823638527072346221379221803651377427224045,23435326032237705945471117083951495005038098496823365269663885117644195610332454032878,231768049894884059934500574599645028644642907977670951078714576257071465098349537860359663,231768049894884059934473614652977878004848240962583931448040939112648924525868434250110448,3723878398533908730527130326515,186104251986515615127724256599308768756,337644439194159098196006006725696951798,329669314529127012267078777397937968631,319035490681676628510171989515533555192,297767842154862020708585894520412968442,4660931269904193172526893762987067594965148144111896207011410829861892306097924192927817317905381297999681020,138792769021,265862395022569459364472591800288679422,265865153459982487943161015517539997183]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 18574443540299841545441810427884312619504737139708362577081645949240706011580685682239865109384652944758452771403225438247177703111742863861141368613659191479841288007121559117045367711871068789056914822869956400272988038956536640699101961935415643858887978700031548217246369692938801903697520904880967349823286915396742393194211170031378288463014587399218165028690259305617540087171878317942605763294183338996910903554376271867562790552208051438298574941366849276673050111183669354678171062440831618021300907606775345668335345811813607728974953551122742871301463075597503344568427564086204731973497942297694626564497311774326999649335992939941869147867861658975280506993303054027473167228054874074892328656192046100944608941583002211924363264007950802973259223811297497394998841225319755211553919233843352848943702363432346882033524726346587883430339771277949126906151013223033691933360371096683688524470927727877420936095422081138525475831250344844805191464655483674750799623160615032519408570876492873289430343617384687475438467426995670596005849198288084997273062378263621562444238401240403591838280974260611272965372429430101887172714745358502037168277108923053123319031030531689913211450607864658133193305366630178372804171280356759323568580225366908617070579980606324068742907436681088873848688849368304075262497196802400135681885745885015891000923072489144055116389705891448212315300456417954051833741406103150936127795507546750827420894294117632298261685829613749446118520562340636957913392211586181562319622846392215359522792969736481580861357969635612620628575707025703520065824723380404045500610679490480446838825699508098247506774431908689850401564242120276376327215285593583248537337300543910123235886391946181500314845663207614906031771003151247010275173866875249765284100715122964505043154476782285525903101674979783029269610356784590662919834015950716513370557172261320089585940867654814128677201771520778046193424339021525313294325657677818688653696119103375535233776976157174777670659969928613035270502166841404643512508184638363668673828649076365824941881321435397708125114120315679279083963931365782353122944341003380343989755893219834756192825318557365597314428173683467526290686136071495121750803958495289811907928538077206003018475013445026850771511578970524230564316736969299377115323564223158479253060980362441541002702499169506621309615730180539366154276734284777043011756421370359549597282879660629503309554336615268444366061391705134913816395084375145644685244916504091694723144220976327492342369509741790889620241242311874394724308771479698971669010854656999566998585978929933620166876007662073770319404000530741085902196013856019492618505859399413657948662624825255205091029370263850655334965175404293097980692465005430719937297550658343896604585234762663055129948169414680987585523422287642371115477395052708397523713829221354783392157)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [32454242362093741088905258800256513,2911758290802637286683556648450,4575694797429831507103958144517,22717804197572706780649241734026758,69453288166287439652188029331105827482141207420920359886590412747244779093855330436170807109795026441,40242836246231324739646833957541386,148459853323,37321971159045143031472553543996941,4437082994599965164110731023886,36348465030176330186136438178846224,8478115323428706754282218087364397399080524894583928414523282149148690571962192218811775724918290,38944762046103104066176506045404693,149533595158,337644439194159096572332202881644893719,34887794776707811614253449079100953,25962752089563983807211123655054875,7405832655303098032860190200639126858159774909499028280861,4952060006904763897976056321566,3961659608259324773984574608933,42594189297145527381072347183257127,2994150059096272747215466793709510628843888664714644086481284741912331713979192877,2994150059096272735693520149117017979423577717366965581071774001115484235763914290,329669314529129430118844100839923422772,329669314529127012267078770800868202037,44542568424457712653901311507502647,200727545010123037155373195676716570168,1644360053834124851059899494347431228151360,41945152189828673927506035142104641,17841908446492996245775707139115049466559206980,312791456391268754681830207451501694117983440200810569832189809212482063470319213502381951423617460536633514824668741,914780033428878521755695561808149865862729,149534250570,33330795702012513400467126171833794435747858333245200956040304579751739313096484820557,305741587804222453912633502745214981713,2373977959347879584934389398718513078212180,4476666848432088471460024292949,168166895938178823839981545878603961944,2674044785497858175912212895321,24502874109260193320881697697502811,24502874146735860711267074377717340,2461084926501417490259390084888629520799327,41216362196644038415060470910031456,24015571422417713554258430401975907,1481004570367263352856031381048371540399717,24503517952928574582014416839186022,25962752089563983933327306921514600,33087962090486947712457115499284818652422775087591319492484402057537128874522322245228,25962752096817538833002882751960689,42837340469862738669863241236420215,33270087299133109812855815053049523549920500728752457572601759470950151151260310541949,33512920910661325946720747791402463413250801583633975012758236022167514186910961604222,45110475893359959425771834543511170,45434994447018386152554990564087427,138791065220,138791327365,138790803078,41944676733798531495709248820713095,41944914447302065171209562179835528,42269195287456958222492404841289354,145238234763,145238627980,145238759053,145238890126,145239283343,32845128478956081132737260695127914709087256623482166075727351477317013241795182696080,32845128478958731578592182760931878789092474232709802052327925506319765838871671182993,146310600338,146312369813,146312435350,33087962090484297266602193433480854572417557478363683515883828028534376277445833758359,44218049870799285927118155486926488,140937827993,140938352282,42593713841115384949275560861865627,142011307676,142012094109,142012290718,142013404831,42918232394773811676058716882441888,143085311649,143087146658,143085049507,143084983973,43242988661935772078342186262140582,144158791335,144158725800,144159577769,147385390762,147386504875,147386439340,147386046125,147383948974,147384342191,147385521840,147386373809,147387094706,148457952947,148461098676,148459787957,148458935990,148459984567,148459919032,148457690809,148457887418,33573629313540729534332058910186734299078159188126718396196781130969102348747135882940,44867086978116139380684467528079037,149531694782,149534316223,149532219072,149531825857,149533398723,33816462925071596114051913714343638242413677652235871812953831711189217981474275432132,150607009477,150606616262,150605436615,150605960904,150605371083,150605567692,150606943949,34059296536597161802061924386892614025738760897889753276509734233403828420048438007502,34059296536599812247916846452696578105743978507117389253110308262406581017124926494415,42269848960903835281478738002482896,43243404621879115461828206064211665,159518069715737120298897820064782915282,42269611266746657269405941041075923,45515668438861625791706024665814740,45515688248320401180953658309940949,159523424806761728873311335728447428310,131609150117448007902241212715644425943,44217831937731452542039522345359064,19148456740462739700920832449976026,44217990394058842542234905365321435,167501875925639862725580610421598852828,44867126597033394993196376687580893,25963197756440607443559670334101214,2994150059095841376546845738880303307182185403276187386761013351955786577999927007,37159692081219635016118158491752160,231768049894885869958944420047995268078822055821927900361671931575908503941632879912654562,2931508511770125558515583162083,2931520601028285667213412931300,37322020676646271670718814619047653,3169281252668872081673844430566,4437086614293784211702045218536,4437086614293820249297304688362,3723878398533908730527935633131,3723878398533872701730916669164,3723878398533908756916214699757,3723869935610413541557664487150,4417277155518394959670354581231,2674044787859293618926168250096,4753961791930654664802058639089,4753999269073784576075503769330,3327718239459457803828834080499,3941850149484205751154734601973,3941850147122770305940413683446,3307889435804919377075756275448,2753282622960706511864854681337,2733473164185317259833700914938,4991683760158784831759117457147,4991683760158820860556136421116,4357848779192263241168394655485,4357781079346364821934611109630,2931567749578026538715247286016,2931509719957967308410813945601,3327718239459457799429711992578,3882421773158038008253802223363,3882421773158038008253802288900,3882383085170482968103345067781,4991683760158820886944415487751,4991683760158820886948711503624,4575714142308998702820923479817,4753999269073820613670764812042,4753999269073820613670763239179,4575714142308998702819847902989,4753999269073820613668615755535,4892646137688395506226247964432,4120096588261364548656664418065,4734189810298395324043813132050,4833217762395335503453114078995,4833217761362263787724288038676,4437086614293820240499064182549,4437086614293820249297305212694,4437086614293820249295157204759,3169281252668908119269104424728,3307908780684086572791647115033,2931567749577900431328611145498,2931567749578026538715785074459,2931567749578026538715784156956,2931567748397308810611199842077,4476666848432160529054062221086,24014927634359034497631122274653983,36348613611995264012428742509991712,36348613544294680262278551577204513,265862394982951749853871815225852303138,37321971173552990736608852999280419,24015403004544226530929624579446564,4753981135186490356633856153381,40891843652658051479112226904381222,40891873368057206489992155247580968,25962752096817538851015082238056233,1436860731144710599403240515491430352811605123880458026,8478151993559000579810463239853719256618180493921379571479981480199999356909628355854644893816620,30506011848043777960030392737830701,30506011848043777960030395153749806,4549711394572603867728902718383357571207632688,380174945595684516549026326257481155495175885068277555,35374939035030261663501614721931061,3211666669366701461346791100682493295813826359,354244615838900883189965544579389298491,30506011848043778176203183173146429,1225160758461483943025321675605075791976260,38944454997077481061004461380474693,303082807254490927556011996220332709702,310727142518753657482909511,1481023850745019859579198114395175669471054,108163253709872121097190598311940256327146248869712,5796875657428084449431003784232917345688172809172927061581793805473623,36347989610424589072672802137446232,7239232804119049745371730425634590856876680098575943128531986326591329,272548555154498436360153095252121439205259708132698604975461264832931285822282558657894243,265862395022569459069324686621476656997,305740289611161948329642283204863235943,303081428020921273522829946884962129768,305740289611161949215212099532488087402,789934597633484797217825727015686499771841836015422750569937672047,372203474579307724337596985681841821553,3479275619725248328983523385117586881175983988,38944762012251852933385782236813173,212690516020836410021178806148493481847,212690516020761455292052988652118087544,38944762012252443301271329315493753,1341079759840499971006083916684386130050996685400184698,11285462126227798032764955336621159572738676606,5516526806482755459275999811455,3961659608259324773984574412673,273045878390892844475641927076533277979805228197058657626597989872291893238917151741548418,36348613544293942338457013966608260,13470597561009150779875443102776468853170018181,110356576607101797108096338201424233487612941473671,279013757227810284181506514054295128061010702006626830235883557595009807203067552247945097,110356576607101798487359663146507944383646524544906,312791456391268755775522323512947208844921318387375455959697940603310454742228601120284995886249616071589188658632587,312388539039925561306543380753816426380,38944762046103104012139907586725773,41979616405791543343805592301683683969332563172380149304292416768179000379093251859190613763451468829707216871368801113970577,2880193821469335973430541766318724724397970,757354543006172131200290971269092243347152435311024023,37240900967143111301280301044537240,40891873363221060489695665292318617,38944762046106646003185838929745818,40891873368057206742228927343400859,40891873368057206489985562741315484,119642852593410636267825210153010730913,337644439194149425165919412031439378338,36997412994932236559161740448995235,1644360048722650621809050329489009789147046,36997412994932088985341109347817385,337644682622694467902191211262225815467,305742967057593103798700479629672978350,37159860451945310204367207345002416,33512920910661657486686281648698386852331323891561819866655237404117250091427974715314,38944732330706457938591391767599027,303084186616800300898129499820508059572,25962752021863400093087530986477493,32453905642403350847595833979312054,372203474559489802933572223882201470904,576324391996901774829256365507407458326299915962703490286600718480567451256749631755201406870657708534784668156925885,24014927625896553688260121381279678,200727545010068634460472869235314694079,4991680133381362016668612302785,265862476172013705378482625205320030146,305742966938750860027394045231904462788,180786690887019922300633359198328100806,24014927634359181999515117696554952,41216362206313673940457628393936842,2613538739664294927456111094016683511912395,2613538739664294927450060417774937074046924,40891873368057206490011954241607629,4575714142308980684023291910095,353595011675925481313622101479824365520,305741587804222453913786439643521488849,341258444614200906683808091031364788934652587824748499,2931567749430452586125570873301,168821191800840131848027118312841203506587338119128,196739779833653141571135832632496232410,2994150059096272735694524485394679848345791443674678807698350377986598481285978075,2482843722555726864727908406820889285629917,36348613616830967308897256181635039,36348613616830967416983647238526945,38944762046103104048166506657519587,4437086614293784211702042040292,36348613544294680244259755021211621,337644682622688423272967090107370575846,37322139518890043049210806425491432,337644682622688421649509459045432301546,212690516020836418285482280756957943787,36348613544294532688325962169227245,329669314529129426429441249515931178991,2700651025271695116664775025046064295483377,36348613611995264138558121526695922,2931567749430542671314674817011,286540952280900012872570869,3308045405389407639757883119607,40242836246231619401088478442166265,2931567750906282192812317612026,36348613611995263976402144514283516,319035490681686301244840427874331662333,200727545010072261828227523482348886015]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 106600020631445416471164147426842902252129488617092739515717234067005838616536829426574887744430542908700470051774975960859612505123259145080624169919933270842765633508429731062287506454846024623091424586844428702904323107180982500160264759390494997665097461639138859294879911126166320705216917475841872005119248876280358966018261572329277089973400775328287746340729398849432623626101966577940319679874404626507211588342909637385627182305642213998131120798624302150033886428480937752783416546292642626471381823036063860543651130732247446363999393645840176247686205596029717090449510673181336472957028474871466680540945699606508307956082983493970661082219920580284694006848713815059350714567182618254402575766100166640773485386691764958017085222707371311036420234658330198736146202715878945972140305910498496573623442903170471596311756833825033838929049236029993339754735826709730368525228923374794408783292563615093962678233858409722156310290306581785510146814620846140983862518884403105966510641585279658237361526818774023985741025971546385449660816575006830594401958548807888450406405265665594321283261417962364802369743200175346342157428825367375326410198979719320624525833016665119530193146344793248609126761765709692982285129871550307797324512824357668756180520092227597856574686893933554369679064775629959916001753434433758040535709358275034983793572553157395343606118737729073920782321410947704844628378904784653750203875077685030976301330069056537612597804281745819782784484521776621753902067977519138731427131802112818515379110486086341490346332655797039755440524556109939556975733684721570686876705533285699815308095484726040579011901114443093598782014681410167048825254123990408960369111930071793253765894876034263535027210289802009118722498525311182731862966478018978638899265318274792697001568432814815515764452272598295526134787958942664891374236412275882533992456935526995144705316918049588756416113621277705189369064439983048362517357637881166275748875249162653125643612192331167720150320238454980871145245866533597258609245134927591511784495171198049441207580200445507599969452683273729027450596694028986381728368487779603539806778990622947875612718132079529964613914461756023956367608564944386340077950848558662283585019190401097297043912613017023525295705980063480566367397970848230982898855577975162373448968129654080204944764965023911647948860851709600997781157889049420043784485713936155265091961093114727959540914018012420764660337287954279145381849652676526362354375429510908234530742164426145473985227606639484963729298398534958505780891114551766680431703299763006219660349299477580783023370107479276392673548449777305554237861243699731261915966525349787984329001015609029765699455261453981952982839996486385032329591530939690560044249786745745743489253544329813463045675730355416650054545561273504712031857629294001761639274388118534175931870771412107766876748174917931928193136642652242678511410923727973607797802527046245437035688348399498449686417942372345917753063533497430915553333211852050879016295150490938914074418147432692040351182709152197463045647450350340733138677480051647156124684923859601235574435460058443176289135130638626386516213860332639333810236976709792926180333062355876232884976400483420042643842461448428716276245004122677164448842581311476492213693845525020601524342315796988415530581983057808752893204912547221096536362173785946653068663635040728783659496188646468498898429992336040274483561047259329082639662874572909813041724743451237385715675084902994286933788568596208847809339221740645289259122903424307453486190480766648782072268660602397012878581764934197137870074168997862939769462183454558996810684969415206285940236076223874543061283458592974155263080135922777393054989118887219747046714735611301158064273052423470467020930582914313758050249397772809692473323722096690710687250290301737768517643429602347197162312055523363564503816093803937794706440284883647515996884009557767807818576880741931344526607326857156677565273515481214188539778680649385660774769464012819334797155037147806055999955723337678858435494394947204796488894912655885547006767978821831981489252923299765727634026543339057087029433869183300365625525599884444520748126430157845543793132585226391414050728956634241467861338772474104)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [329669314529122175530854708355058374657,38944762012251852897356984680978434,25962128096456822748526503732975619,14604840403260145936370633886406669,329669314647975300667699457731209992225,329669071219445975590522201567422584866,329669071219445975590828439737497819172,51025849602550537364825336818119520947408411674889172548327642,11330096293040006539402480719477573655202961834,11330145297688932790088040097540943955692165548,3114393154319847559569623827010099400595163079416817490412,38483182627595457410080380293294118576299033116960846943266981232302063075795997851531345865206334178362591910399]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1585436054038961251802058325244224060220047291119826075902443028736597078548520934303643881307401195882523162081784158704409572453886550391432460046577588735606471395835497647463983880906674380284383303908048583117490722113438024083754071411732584287104799646151158633681645973783619506886390805431959775540749492897039599539446262540231500287956315250952021737136038294870857869519012401016449519158889981216096759959770482534882509420298987427624428773989718831804517812514408983459794794689282457190554534165230713428588369390958429952205086772031814829392103485676432020373785076407432776381557944458043444997166925402702230380794138550813726555198184920524114286386025714220833419502032312594654177458054134406571218572607703894967772384299519722176584548424179237781746487353278276042554890390004672131998950236005465887148162141673804269209296722196264104088449740487283109520342395165818444697383894593775285637154449700503895125022819320129717825733472176999449777160044030746692183428303071786306028278166481418443675370822392487720322793613726362774683569537493176887437692925783777696553561990248713967668964833825931394506153820337292007254273331496602782386283347219717429531880312600191400849298809747849988890325329323966496191639244296524357875489998923084327372616121503282388664545451250578678380458919292419375419537049381862113578620873293843788044888907940042425193841685034899505355615653487560475722907697943214009504570568909381084397765405337693582061978130155176605783436608650983609910845474020296140559157253517114985502064413910190671639377565526609714989126165929085344504648093660320205911910427670063275883082063341514507950581134765620253045888756796509693528073957238508458376704058677550855309652313116360359525432210937905554698349245149097653497117891352619250334162045977370127192542582744405060754813377562852429002592522231369371115340500254571239285808553495668854939887078989011878072136365424274069818255496683474872456069476906208372936340889830620352950587528740403357852386104358188707643067627585582158209024633430717715029573492012189006631963572650254350345806363780993937443488061868684390469781666797615715838700746862424210582977596246593011711590399203641820864163636051572645980814349753702077462566647745988360667413246571997925333441238202791959972789815479133340189875996793237731749487304853237545948062250335871141443563075927965633105074027418422888461489188887704973211823198357369723841498725231443194147628926143835392405943023580491891372218775013498516280120784373312037173022976549402186104872502794246647868457229084929469982658558192985931755918892725058606742756957066047383708753463705811354981139842328730299071771464580133766070277164308535384641995844389322441612081931494754199732910200939207373741551783846)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [1595459959802725429652189596414422045134519129371417107,38944762012252443247225932884712075,88431287059663199562113333663126607758584455469744,319035490404372015524014714357975718577,15421794621538114623728369930789255657217882253019677749506559626683933251256635726586,19148842992262549350840910433327868,2814859607507293618933214021940750292458237,1030085803425866628615685380864,273045878390886510660198526152578599988216138081119956562172543795367243882161358931860225,8478151994554072100381250307600559006677881641121418421614043962038447270219340983798057538788098,19148843016445345784024781799430917,2285680699210347819857992547043102140544672509833755194568461973477637307541557107635083385606,86177520391,568956688216293095269128289570290897423048847275675183929981990721299094075652202534765438311835879185160,289791500535351403996074101564446776074,180791640716103037802978328794078911244,2765985240045132897769147393483157471632145,25962128096455789640779783964760851,24015403000916416018380015402785557,329669314647975300667573350337057659670,186104251986539796595883853344057596696,289786957275600186021736869247859727130,25962752096817538851017280993008412,212686865177196978851373818865549482781,200727545634048443732645679314963471135,200727463880430218673145489740817439521,303083537579696611560004540344373091106,157129178440825475785569305188822543174088672090916,329668097554835392536229035534836046630,30506011840789780536655439535545127,206045106109543777319787973784808135465,627197981398296122328489646276649651247800071016138275712855809045391516584158701776795241909642592361260,3169205089899388377286107470638,31804799165710647363615147497200432,5877887139399834095167569058277640282284994991622369881217373697219380,24014917728420868575359661779753781,627197981398296122328489646276649651247800071016358993986144995686149401072784007946453375854884702755639,354244615769565360657607717522465987385,1644360053833817841928238240636792017689402,904041075565377901303083763644125965554756691874290492,627197981398296122328489646276649651247800071016138275713221184454724242313709622984974348693353594460989,3723877189608053087101741964095,24016086405474498940258565040118593,372203474579310141894088338353777875779,24015403015424706445376282910923588,627197981398296122328489646276649651247800071016138275713221184454730223839690649061035411960233581452101,4437078158896686718790319643466,2700651024622568841397317967286723029670731,24016086481643909323871688017058636,5138005863614841834114987182298313943021978181766012878734500535411754561034359024626244616858008779241921358,25962752021862366931282223063636817,212690516020836410021160769758677703506,76562253588659194620176958774005084380834969606462191859524070368009060527305987434172391116217883478,24015571422416532836517127920327513,24014917718748576448615305640975195,196739779833647096794409754901029821277,30506011848043778176200975827376990,1644360048722452538103547617197176958425952,24014927625896258540359344638303074,206045106139284562441307294615890336613,25962742186043669632272908510731110,24015016763624011405781651561880424,25962752089563983933305310782462825,186104252313394660267135303733100157803,206045106198746787804854419809362549613,25963197680277837977869680838187887,305741506674584039602324779197553580913,28291998278184310297722707525390047372903082986075183149618148455804068651866829986674,200732819070525075807874669437497318259,350936555684355638941192705867319155573,40891873368057206742228926537702262,24015403004542750683297541253536632,337644682622688419878622027969315347321,42090544034732784305069974997387787821236045265012365350033096398950661623660055012142472135471578047713336466302,24014927634358739277657348667317119,24014927634359919941346655232826240,180789044280397931634582743388680100738,24502874167286566609022247913331588,24014897915335315691232747059420038,329669314529122172874523561740882942855,24014917721167018437698118224190344,212690516020836410021178788556307438473,206045106109574001941288112178397485962,2504641069548526305335372002714241869421454,12163249584699632668394308979048180651003108103712476142481,272548555154498436360153108416157897774908045372452065434265304694818210890921465446767507,11280538133259982205459231384879482356524236259778277809044,212690516010925636152086164764332399509,305741993452420571576293064305409399705,351586159847331051444157930458828610459,4660955911744665424254986754827204897413670872089600694072008868617057465782985921157486373880588223826205596,212686864563100137711684613937781185437,359053624936848659371367328,41468604950067456088997,455767690506018993347861416,2703702151933648721566110948265,40242836246227044608562604036070314,24015403004542750683273349849848747,149835152877049179103550501567596755084964193743843763751589591542845461516295859678333937565810400178,25962752021862366931282220647488436,24014917728420573355390289171454903,24015403000915973224453653729418168,168167544975295815051849310818504285118,196739779833645886687998519554443844544,627197981398296122328489646276649651247800071016138275712856210480593796253696832516303474895556224064449,38944762046103104012124503417592770,2931567749135250637747737107395,1229744545225070988690698884538954284087645346596775147712016444551588052592706880631534952838687774317508,206045106109574001498440136028421135301,717515520338587668906927355420782432123262434069992700755181083593,30506011848043777960030392468413386,1377612575997842530723412526465151056223186,20528027078168917554628731442338789,416363076200998375819626178951267530873818850390223480678706355189,757350522940038172876951379374183548545652984565734392,291384330431916217926425593,189068197738449289108795111585093278905949518331597403187865343003634816501003825664099157031110696691124297541958628621416111389692001360895]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 15308099609227000572929833668772136832843239796036749123971876659153887976959702939030627880785413914946235876339837457211162459108853801757932150387887169679637526984552220651972082040041030226686405983264871835792212900749876976158629629219165440890198812925128264155219667674032360295550686139322272381584754656306601036653677431684197966400276581858802589851469031165248143438921755519572205227845105771003442021516712905656795457436580463030142831789680341231170958959656526372943571283560011041376387580766863678853995402015378288563107881010358947600237576522776611025156480349114362975260457675351832413469471559224130327013302095215905823768538567569839916250992856915803518317760174665118376290023315490584188060450211677647637461357189882417310598648794456939434200949249881588813943033542384201676899086534787147214800103377810661361804882629443919076130425943138218675902613665759718254101371490693771053795084700177207215590905496851406174094624796078164717208592286538660158915219843738057365647052684083011094450837621136949054707929607447223528726931876659676978569646348160400073420848101773702870253513144024666234674923801566846069291483582565892907351071121094836845724690309826528219462454648548639661741835846918439203570029030684630648803233659746227574753027165528674933320898272057040745683600112462124455180561817070794713953751203906367279656275970493441305443344983254975982124545709292538681770566286878032672440117886211430753148998996574912705374626320611849416690978531393553553832523034196791534186340411708076216137632807729544597683342219704013713236097040112265523580064762313572985354802238257860256592918004825187856594726711807819331203705693457157581728003410310865892383441658319253347330608104813471040647614348129659162375777899353821570808827118994979924290420151418365328243956971207499471999722653806085652228716393007039089864919455340896566687910006184628750764697463457277292881324990703818363252699667975175684674652564062000133055125032204072316184074242135373876513105344909972196163694123935354619810159550507547637207399241410644953572883869895987730268978863948092971186663458653607669381598103323713222865442225646430025027502744898639461878317642403992181099779978195538534753413934973208514783656946199723576619085535576802403424298855433536233745071761321693094918429195935721064752876215107420922993814360385803614805744162275541497560498108740924700043861624089040972684160804307495283455646211388041184227671965815626355120711143851312481865038795080314559774902343747862594930919677552211157471400583219379206469946344477562645044202098845135227087671037864364159328164866864585449590792344656865983070390182744824080010110110290104536093182503564638131666755604334023292787370835928136002813387515043060671561830992986975714439685843607721546390053001594991636197472576307329384930385452191741383479975063503839999200896281090108543720141349864273185220469540707895953772459191633637029469132956477056000270710790338462823141192479292397022743440776480665702558987205753233326073623139587152117182064764613871541258580649137224392231608273714497403188566024742316654369480160382792909664565991570236083559579961445993147594903655071939932788727878310711998582756684980466221157)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [816250613611354318488446597952844399556456466489254114783501229099,329669314608361220001169399044191558781,22068687851210498055109441380162686,1481023850745009971775362352316112852753535,2177954044864248418350395662832740449393793,30506001937269170889537466087021698,364510647860683665497886190901325815484808824297070405565015315010812453363332832543903311896681949947639903425764484,30506011840789485172573072236780677,196739779348363719586352536799605431430,38944762012252443193167342312889479,1034926185484823494944381968237164688497081154157124623367087147813129570895850754636307864713,44495928693931111510972435412759498960547952184700975835556195445012061177087679326932684756821189010553695214732,40242836246231619959596413208763539,36348613544294975410161736666750102,27341341819169328790467227894783171,5308422302316066243667432840459,147224191945061056274343712878947441923602735651629886804479729679193649176451910375415055,3724019843740301400874963180845,112497825749077833014131803464053098886557636612058702289575295,976639172229239498349628716282368405621431074569219940371110612170990705816540028628650936124092507594112,38944762031595994230822947792100737,24014927624687332720740317417151878,24015571418791378817263514471898503,110356576607101798486824804139141376371162039459210,200732819238886146457214738907034754443,904041075565377933208449875214025093337189220350172559,40891804034950016888066559675473296,126335341539640238421361268028238213964940224339078993102915401596797734753929557344099729,116933333969600480352173641170382078465030152789394,303082807343626238195071916825347628436,329668097535028352350492895297073061269,27748455833809861944499745350950295,329669314529127012267511116365095771545,30506011848043777960023795668065690,14274088619335996136739944808491782799710494109,329669071140206931710737561194981760417,957917871879097844683379512124900141218292399870320034,1377623211525640155480593185997393529937317,40242806545342525758679089252146600,40242766921589419978316412020596138,265862475835275876673440246468148993452,573444107652876194872307266586715912081146666636923609511644819338502070318024548229585311057326643453363,212690516010925636151978058582066208180,354244615838900884223001227105633672629,279013757435331422093238812607989118496263299271894973108873626335672221063356883576921526,1256606171376102631174418053176973963861442422398346009655452185451603649442288957282749122422462119779771,4753995645838190659735691206076,1034940113996222162276149345968657840552394055751667736263182761999789748339647961998525832679,25962762000337853134059480454012392,4314078561606178119439215244047515998841604585587559101282682272849399,568964344695332614979387694303638382871873925626651340969561351773954602276843461900091415527254248234495]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1539629284866580176019086379771215603026261835543425294628815753965622507204407889246024116920515420722579065531605858420623982673416859419494098009648828023545396728902990486124084619750203721991993563149433913354245835877719678191781523927263209612797691606332414242551592763767814341985485122346356213515262701168325103613972588550020201467760110625033845385855530664273563823486559680769260656521714486753417071398990007488000490530700578642919693313975946760169781884177100243929481766345103447708008086905188112846692053364177983783619151431724581193062202094852101747969899750819510505023829659384063810625105705975261201081502773802738628321282767966346489723768406670420015162997085798822420601482909252738826445066825337234987385912885651191339974999789276867193104599118217997877927788273109370555328127911978380296086601136205955584702022020491033122115185644161831809300920046080826630834186839535904677060558468786526478203129301648126369684186540611189861312479814851531216554450248795618162472913095105951851282097338611158327553821937853331624555462246348725969744724349071132071563197703318307819129422846915675094157940327641917511624341762320454063395512279281932481195301801426453674019696779847198432837110323828647566095907206347492583099591606105930060142952628224221972702179124821099515673733343401917134978986446410490799942314240309658188423941508267112654212240581677018190756044201124113506391381964150984500649041401551234900833745950076069328738431224049376561924064890535166454931641346086851633679011655781946436156873477882458002893765264880786617442966211451356623055183834147245389166449416328282635816806773948589604308689762855305100203051221504015721235747055581832580017014523696232472680618526181174971392874187967427932580405464824123085037269367656419096101158221384315350135356699475121872262774130028997225337158739558783027680376990993040192137495080010851981858735578590450784017679902195482402993207795669009340401718530580710021412018250995173310990351562149818612837684973280426060536523496646241502429064377453874061836528695528230702641587341357910960740874578443705984786394695630808954538523857532100623989323266568366881912065905036239737287228312185716634493327988551625064004065417391603037606354640843521110447682973029858217195611840224147060839145287726157270736221875004743177127428066677881934219754158198875158739432642613465996467319118909533179293160429453175686391735102987146698266451973621334415812468608141672815776999745323506625940873247972222007568804893944506036965905062433908380818471361310528845084711102732927679248789614428620911183070720031947889328576143967489902932049342528429221899233184242394033189246675839373913888086982917894424285562424361801547844575314333354154444552229623033125945640236793041447049235585267363351072216360236344992556028936497292630292547584500711136221337888096696143996244124610606132741991303443244425410083082622937192484906111350111448905289292)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [110356576607101794592691302802657426512433333411389,212690516010925636151978054180261371455,15421794621538115041637162956772651255885281435897793329594765342456779181717769526848,30506011848043777960030401059364417,25962128094038233131441306458693188,38944762046103104066176495039061574,108524213413721979672592350405842613943800015461967,5449921675389491559694058824059397766970311020291090987471023313766899579899575789577770687006924140189949530,197410885599160213933145639611781652063,30506011848043777960023795399171683,343615741572949244039632369337932783205,36348613616838051020773140957503081,18423923124931845808815607785669458859816781263015114454256057330225742857592917063708491345141365,8239510218570158339555007895690993731980335902925900652218,10128755161854237961451831468760845394805343409671126195389627187944410220892616462134829574840629271233404630,1236420307843534907402452421375227542722750220149647426969973911997149559935767863212844955653818548330239,108524258173145935311373692187889221404084943298322,305741587804222453913786512211288923939,38944762031595994212790955485962116,36348613616830967290882857672155073,1436889230426796463632891239348912034877925350083239877,81210161386983174744282501446301199601905676120883705179928265136447044319021362600579367891420422089,359057019408000589192339404,200727545178482882498184913062997467085,274537848100137582928774624244708722565661532735887995845223120740503923810332692160028635,2236813222438133245902830787703697426113467174688239225522854844961687344535796674850340315103,2253109510248757241642829241696308985946335868790338948397716528158740055808914101038959665121,665273642082166178447062914111503170189880521292710459046877635759273594272976751359827411079018068418530,303084186616814807565170953410467602404,3039212237199941717206434550429788044757742996125696736607963991001424918098512991974083596770579423493262643943024868834387511320575]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1878954580314913117408961042799901115792059488195091167231222426421966555948258123020711869150388325397547827729345671734860591764188449507239560306643413056853014420549148826685511354935240589651884264951732606150570255950263101168305223520997626513143879391588448099954509882228980068966817103733074571610663773886521072205764100988596783215625131647456215040291522020759604535148938696175145987177110022638584995021248665162259681941719051858015704262386267432150358138773459936694088814993996959345249777454354229161627785852861940318269561884914799608029790205797972222010207951445168087230535200859731722568912490228110159390443473362319658667114966614100383189015019366273223649984007869748005147500596354685767909193763976859318831227347323610214510145066487943417467163035504432831960377286777580336833803984429326082851982328459116810649091386219909110965253800926735089533080905561728610375965798031040148865294796147548978382583736557612649779887401591856899210254799580625023576926844150122935206355557140150179460606409035023985502989071517109431027584995458210553181562655397119727007392540197722145114620185538040851991747545552205350462342516164111425603981294388519316195393691472435046891084382793995929157611244315087395209386825397532846179015304627388854738877844066926507923701033193806981092525532945278112284583814765224583966540348682695830911632987934744486626333243085211201783883119934216341742299002226180912386090916615955963075617332118880699015155378314125020140845702553925860056587138226158503289071023672557352963808767746268607970561817028432045581792409380465060129477236914957536847779052360185045796636222969570517308644525536295793640226339327013715083724249128199287997996116710258249517003546179264962305314395539112241915531735452652735149176334831579952026816405101601654404237513500137696994642828480052259540657387669135042231430423479569164319185630133817143903382103021675943961651107574819467065745284606518547430289777198394579186899265347751032958994683952594810234340894187363986847043517063892162993217645364436952323049473220377767033772361344636483105966650413503995696080212037636653060700009903832146847285802175633220570080509321981684119880766928298462341798369413857532714785474678179914409801247510695777716970640117172441705623140616321161509108007387068475716636040428093586410267265684639773248755305473294823901965030005776800425633442713652220850593401182657302920532435309215731230089259195398223900729777819574020612949821497473427947749945731782962089105281713816367456556519039109407616291777304317096862696602159148725477655660625116797871094624272049100056430760812122865639231154587825922462958096941705936623568548068900522300856545862293393624296972457204250609695172156884508309416778482690711056027647081790190072874144088267592244540725452366450481698273777317140940156070889)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [4753995645838190642141626114058,133427142782,1030352034990337547874206980109967703654288218805535251386029246917860065549227425758910121473888605020288,44542677381315352155422732135866497,2482854357028740152473468802026570443399298,2700649031429701432040067082838309844033703,9913349778684469736313746971330984269596255711796396975477356282428127511174917426914022941368538,4536115777825355249546074104027,37159692092101738334143883918811356,21905774902143333542426947486851293,21905774882800077508576728058011870,32291636424574613711620169785254111,23853123972658047252902510973788384,203386325559850936588295129537867522273,36672854840491326993900825301065954,40242687689799242252896064964665571,4437086614293694133112160035044,25963197755239945819331059543711973,24016086405474351366305971874013414,3169281252668745956693143199975,2931508511770089520916028694760,25963197755239945819309065552830697,4437082994599965161911707771114,627197981398296122328489646276649651247800071016138275713221184454724242313709622984974348697754325328107,627197981398296122328489646276649651247800071016138275713221184454724242313709622984974312664556575498476,627197981398296122328489646276649651247800071016138275713221184454724242313709616939607344828462319902957,627197981398296122328489646276649651247800071016138275708836501049650348303768681130532169978289512882414,25962752096817538851015081432752367,3723877189607836879129082044656,5556111869978225804651614347505,5556114288125048972284382126322,5476944164676928099755417084147,5397684562711358952885683888372,22068687852418981315028874801881333,4991680133381109799695511462134,1034930663397713879441070594189521363119858597308113551410809489904134163029542022977127817463,24502874146737336648951355551457529,40242766921589124632237455900680442,13247584645229733836846057142770467518093041916,275037782012787749223978178918006468011027327108753026786674336984170589036965989764407549,19472222495993072064118043697127678,16065570082696290027129054286586111,19473074317231656356605387662172416,5138005863614841834114987182298313943021978181766013001373061402058385245896412253061488134171681210989912321,1742442458415038590910637794005344580051202,41657524977319446616675792362226858838780171886851,1377018815095212671564847581162046185396555404418621700,5431631920645887635616752369721618525457513694421505839301293389283698874156210855338462494729133653024153861,14274088619335996136739946431877354068587585798,13471261792859105785240637401434445707944927495,163706025371154781616953599482190788302644208738568,110356576607101798487359603907814437536325272084745,153389435190727166670930385397465965177030984504346476841368444370410014327554364531721899778116788490,904032306555553959089378686600246694100966922827079948,13731926382360396385415947527518626607452636124319827108109,87587343791331502552115155691013480483796683720325065899286800,43829788191502278697233,55635704398676391731474,330041766593454182076883219,3169280052007283877461758484756,3169281252668782003083959247125,11770942771933746280095456149244055910325951070280915263766,107872386159347065404812297706829627713147262336835170689196311,4753999269073820613670762750253,25962762000337853007934499752780111,81210161386983176079882215188260134433496355527922189936479812579730985521296393179053764906368213364,2901984522646476960621228546986305709515151,81210161386983176079882215188259999604143334626244435272739043407737478623107114082326979021268689343,81210161378823094959735327263826922226117279423119634941269411252105937071884844617655100527813435852,81210161386983176079882215190910431990610599172936930854609277373102885003754244156808655311917392337,136649941458,1617137464480142768478978712516671096791525,37159692092102476203906832300876262,645252497261024851176558631123716517773440182367553657333229690591653382749823808332475902472630913384762004321640959]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 8939374042761198527890997883591521987486318795331375186378180423184888895522943749798849396436520722922860343263176985518218499032408622482374303396009615279499329091230284838770027165274652173370692524671565854755281324174108499965659418391376804855799842723279950138425747548337022136183766326828689981816649936175288802494066754196413415893242604956115582968739584409084199246746222606888661018110423081236971318660615379970516661963134157891089630415081211380813172953776083880045702540217688747687060239257080122992098861114527125581893470391754593502165635753374062419920959754360496583239455794885238563774538695667445295294746418112857569915773785022322319168110817292853443057855520451978893731145571960351239813740599937588204502983741480436018375272464853986103272094217502435402032291002693696310813340945163587341437078988274983472859934917308458760991705116119355437578868469844785154852368291602349323696896690429303730722846933245694576747606383652385295563874937118992161133358443839793068246281163509686696666412060004338103614683811725254626074892315740729765742026692212781605810365114218444674172336043926329395558571864886453449282501685576590030808549604342404585068376847352572808526925920886428425346486548140977370047848818404858213061523698965460817406699006547656517122056813500627098145850547850905089606745729863472515024399726532523954860606429768604299402384569548203178027186104251641498427415161606621229255250299877149073728851165753570392979370142361012810202815172909676753078750097404916962455392038614659920638544196470529757796546461867691053804954660305325930838526045633926857078612226045317899619524131798100404430561824952421387624197033532916879824648958412070233735334547460492354345151653275384003783897789376299613230878174984181798468805298291305857322711210370633709673421353152042689610131227812369444105497789796593714324116415227333598579410743389412011223639118322081563353183560394529347127763489344658391275648458179853118240582255942092461419215916343965084134868501129454675016761913530933818951028226829506921914483106232670821946004835653378601970852436545873505893982242656031626450366640308218390730364142749795636315986987030415921149212368773759300132287276251333017686587571559885352302099656986750492758569926812400939943259645407608104127968018405039770994126534556478763219145576884306278933508194077533390391487285547284750403987025951694563513648177975212665632846768150146075734792491215565373825744406805519514566228184802332472222482169112561774479357422525165480484914155501846659096898310334986444689693348950494719228365569612023317262761547231633565184858467980202872381546039313345854314028356119418976462568637584474133114606916569636840899188474598426931993458905251504880205515099016214266422672042365870940547578089201225801622568365172721152271795936924897059981590520515529469226622986124525194845289487974420263823437785474620042146062276905976524737188445255859180418991457761204106462506936039068524846652366562572467801782666535298769690545919076427943499843073445106127307016173332373944237623872916)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [197404475188986742893102282185850266167,5449921675389491559694058824059397766970311020291090987471024044919153447629974143947233219943132379677303369,32845128478956081132737260695127914708356461181546251256533294407774778693769121342026,3169280043742926342063968494156,1210125705405819059608611690803388083891552836312060322176890397406377392551650113478568551068,24989711405600417246976269611573919,99641144869444530943435627170890987099640912326411895349715621,36348613582981044467807019990557350,22123733193708003007256512915451443979694285480,388070205934956382462780075,9879974980252101863882075589384805555608069881378005195281161454934608695527782067597055117861557,679722789438633774609706813004266155221872933026423835075806796528880586260003200831564066581067674070287016618205878,656358961770013615299243194809218176175413078784295081136391914948691504039578088564419725737874344544521611238286011,5279133646005376947520297607870,1034940113996222162278027160203537902063850984015174118087918261221520175403760981390110335679,5138005863614841834114987182298313943021978181766012878734500900787163891765435245860970592215480227403506370,81345684164,36348465030176330114072247071154954,25962752021863399894898354881602403,122778269925268863730902738883275895556554373735284,306406607499816117332109713704023139195,4753995644657599039016400855932,126335341643391761948593364288277947525800656369945815775801459414595053664226813222691709,41948588736767976602444545603511167,306407581213962434074981464037046625154,1878273505521935811774504507519922301444208403157950460505269335160632758083453444704698475406,3179184781248341409571515671440,2204199260156946160611371608942272159358234758806196343128828711300127800320259236691271852945,1137860329527747009203148151670047067660495202797849928462688098852779925316834553234586443855461827584917,5376637732640971327891164331789198987083590626657064834363609460534425355873759398159334919892496942710364591582448034712,1034939117892732841290306529267491322641573167292321469999450730990457248488455372216505312153,82973973320145724439661476196809833401107535769827128305152196841904368439941796976509285471321737557408082928539,10385623761770341198625959405953949,42270324387911640448179327707259806,26044337276614420681155193211134879,126335341539640234997582806475838067221336827867801638315502409311235483570685448066016160,2177945404801116451703865372547618703942561,42090544034732784305069974997387787821236045265012365350033063469491003389381622317947910974530435246681898460066,1075147476746768491306204168126624471208803525552005421081596453888984563588119814154670923581359229346723,126335341539640238973689695398153371438283362426850166713719579381386443174299220519789476,1034939118742665313882877298598285972840714267650517936242927146068285029201050719234931401637,126335341539640240298986753661944522464524490074561171368374324904635905200390493150749606,126335341539640240298366648560527140609950474248052798945272590859143621896047296537273255,126335463134304463168704421505735458240060584636988164504573321504658759545695663179277224,126335341539640240298905873821943070545140489029300112476353413471368283482947182320001961,126335341539640238973231346685127005373967566048045175040463681426383280616232686993908650,126335341643400808426636592286680660325273983826307824017178046848493330633027035479516075,126335463134313509646585889824135267200765910002828054961908086072021793079609263774606252,1034939118742665313882876840249572946474649951854139131251253890170330026038492652701405520813,1034939118742665313882877217718445971388794883649472675184035125156851761579333275924100653998,126335341539640238973608815558151919518899361381589107821698667948118821456855909689041839,1034939117892732837671803417052380525042114543309520979691243822476956731795710210953745376176,125775394896276962918906609439261635394751121555399509105623267883582038912053412452202396987858985905,1030352034990337547874207069043719992096125500768531627980624723909830319292382509501684213801543096443826,1034939117892732846718723360795819878696976210138391006123808589565120312569042668223748744115,1034939118378414896590332187997896232968826971133443615066911203072171904924096002776572732340,126335341539640234997582806475034402039778101896256787400912352770398878875186412147286965,126335341539640234997609771360424960613476237838895422449026078681072548663466085452981174,1030352034990337547874207069043720654663774792662655221717187502504273754598843837858793509403868581176247,126335341613756224330489313192692994866409118667310500599263661820579072602251150649041848,1034939117892732830434356127953923714692293012045090348428110280687343211335282897449600000953,1034939118014164479297345338671365229863904055574168477242307715464695453367038403664280658874,135618023157807479893190789455945579540166470272270231848992929146186692379977450890489839525193425851,138898899253135115585332945035246177360185226693274491571097444113098617044538779868734502821299332028,7339764534965310485275301567439902760474264700131981572222529449329170531405874125471087468116287250296316861,895967350459689665600523528724445032725902064456104878105223564315519141169109819163569739265946234758078,1075147476746768491306204168121195060148340614255410494630019990643546977782368361073105141608189683409855,125775394896281438949488161274722789772095232387130682417651950907637973338920745650760284498217247680,72155669239112056245517235143291354333305384165376387054319856750323694842546511389642317904314069006330041050049,125775394896276962918906609438598973385645892404566491208291868871439374720719576450903110799738381250,125775394904437042703372252419428903259454947466537706103848764794611904268016402931767949098272007107,125775394904437042703372247895748277719047818507701680463724093571389277376633504526543942076573262788,1075147476746768491306204168120291097396284018272141572850088620775534816321114170005477426109127422223301,131243521716394573849903203635342435409603595590813070037372199245787219524360057424814291290480026566,1030352035057148253826025491826297047606628479179999399244366364955277519632052591325248908547801988834247,138898966006805054834331617389603764232470227168043884581280399595614743393806035040953907343307940808,8367251914929596796551984189213733055325502881421667777336663525513401261753193442757100066041379824240534473,138898899253135115585206961431579515107781707597700411908585054824644960880434379033649141320664589258,150928778231281600049197775839857209095581407691095827354903005878529700215807280402279831938699207627,895967350459632627597446953875727367953267032151693539387427983080295733331008412309480476829641389220812,135618089919629541694171551492835355109349993804444604072236877807477870254187666054338488693384389581,135618089919629541694127087330568266159847028077348766373266178320764078799812968125764059479169672142,1110983392621605205558653349829310983888921800922683510037028861455249311587520930025021411627057616626639,1110982845708758875285018947223109279858521084252987459047651655427508547135529519045663982038911757165520,8367251914929329798172494075475670281874282229592551801634638924096386236966794655171486133414021583977161681,4991221952191477257371894644998989425509721895547513453486283261238142030767735050050504839385794398421885906,1030352034990374215516549016482935495510751796241150275686014927948596748884040477920167369042353203553235,1110983392621605205558289099412018659688124401815154100242033410172927035427286215198195367073581640033236,135618089919629541694090032050773214216396915922748238460161244878206307216129245984183729625782920149,69149497584754435333275368451970059111576118989073598131300378309032682595477982691782707347267281531213751362518,1030352034990357918233970413909106357178550001679100978690201507943559903323767436213087071175626629161943,1075147476746768491306204168121191967990729370620794553066148984744231974059405665739695118320615334978520,1030352034990337547874207069043720544235833244013462983260516726519730380514059448504043328021796436943833,1021393056021679296454099632461522910332281173118492821188246055326219972326070966320497928967033786049498,7339764534965310485278285506858361480327196993622067823407943415795623901566135517607162057391864728436974555,72302195819537835672667113226378521040920561828827333406502800360697711475930973693343824933670114849978235069404,7339764534965777740599488929532205895958001217251292584349890718967147078376336777173778642511754676886676445,16955432037736220127156365602917543861884331981160856063350113990212027676981539857738774586958814,1075146929833914002445119229877699514564512722123017027643255615792746458848939547463803643561745557070815,1075147476746768491307054100591074526686962917782760684488558563861231960087864399104734265627217659798496,306407824127449465148897195689801196518,1878273505521935811774504507519920895373419676541459361288438536643355551155833884760967586796,7703134353083956558573459337065836588179222103533285012570885866828252321141065232968682672755745251996886043361600515503073895309648683461042632617521513079807]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 305961801188442919566933282380659676849864174061365899664633589585118153667966448964557199450376376473498243533439808323410698602128325637432047538407978862986456730827934960133709020547622718424162131750163346298626006359719986336573575714136524380485609266799878672152748845373299593969971287601470790078488383274101671628167164389432962616920363147581303907202235605018613858139539436738012887892898326110766271466490442004201147168298143730857093582761959730859469106952748835669718964687750120450267463900772355976978143036518637996241012340072696168484477320513127852259197492863252862518187693440163792972907046161624850743097651072007490039991682006775890900244289990998052878389846635844941622339877351119482095539640580884454069816628037145370480958367821279625989166232414395932429691780215400508488541958891427151098763220347866647062522225738600340884397354025692819773689164831499827835354509658526600671112215805881599085644013307422643236982695124515327170052610711466997525275302716105749158298623788397203186909408886963670248375790607347969944599314899462032619504763537301110396715502124757033399049325449102219951108922546974110009528997215606022547178346365586343565125490927779119564583747703022430574251572465755248046918646783111978540176355636139121939079860528849557404219068488131102470466198940696217090635465564852742095753782990122982243825821059946157787348574424395046677720693707616253211941713743327631234177876044267322080909319893420546775421735057002299552609818073270149258857260283265418519597880370774820065314389923943109775768366684595930276706999731433988202154896513287664076990535642747269242158279713945487929483385876790568036639310839155617340625237718143515675808937098243853262386551094125075001293502377735456594371513069691434688149977087191571930419808820597060766941106237184268900396010110942005387242025632450198503249643751753536729833462287073507735771361758514181172995762700864855913137464624403348469665275121239101330466082394311530871711544834225992340766081315687691155214679051904843129749071539961227349322658159898306303922219107198870965887833330485234937475896849699922180812981461094374219234102275610525572848536508983920594039899489231539642225120902795091248813411841232515563807625560248976511720653712107045931368786854929822371284760412150646637636077419823755541399037446464435329581384865744295921995050631005009799201137426923422676826663147148587930964394038194843911194527055988210615293087420861925085086047894094262366670045692123239475036627867371647856737033128790567544629174961744472609373637597214874962827080416252775860746816339345876417872781023573178642893334227708607020716358226774079759255503722070924839884414036741963862645185503060578476391337210795367065618079736706527802080691994338522668250936191614867529890551713151870705475255774295204212869128567899138821292127730664720580564610473904894606406212231675466079597223355054517145262851327018717798946473505207716068926900119229969226778964061381289343492555768926903764552210928464837425636133430304270224276350909876087160938130874537003667594445180841652981290695369632512224228259916665699440808248391453398796864352025892392586631436207570766465266951593249023351400)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [50910705337427205860895096047292452465436715393084695055430816586088424604,38944732321035051453756143542740141,5376892614819914786799122050140140854548936811934528818427869381307836085123464958302661241785926917864792909911089587437,306407581213962437911670063974922888442,229281433779533180148254944765615196541967503399830324065809400162211375063849910673712416,4437010450491282843585693623585,36997413005813602061590875504649506,37403932667766752273108944075269411,2510060994916229661596928086083300108313898,329669071140206931710737556789419058475,957920064176400335405481564874203827759446298450142509,212690516010925636151815924593944470830,2236791835778283116604023507600710694807779228865142442747285443503057541049045003780474643759,24015403004543193477223899436590385,2510076945733308719002009613463812477592888,80118145535006691931056444820600732968503097096935880696525518880540531924037362234512125156376610086174989591865,2418022520148311284612662404979860305464272720861663850219017060885648505858351228647132775864354102305150312343663668754990384653636,23728934877907250036687133182407866278515844423,8459141923287211320915668806653876593524382467589023543265841556827576586059729218305045575194973903243027793,5279133648366686291943709844820,886073739766463936135585282934099888884527057478985055,26106807019943645715778722441651042923598493496421440140258343926736078502263110346080,20563339771272406970668288864258657263114364263,1379907833460813408123287750759548678117379733241046378,4565910936123561205517355427179,171570691269643656616526905181009142741116290975324060479753123634745897167913492768497923004305185433798033625129235111262680878020265354669,8458991859568465382927456202968404205880675010911356015086532505934221167326484321995180681815452195892602305,889030722954411513369211270386851081686963660697740738,4650530175029049322855265368551006182778249225359113820707640523362846306524108654509140241026354100827551678590609368526,8458991859568465382937403396241901400289400760154032133089121574166255602029009853387652205069176355667682810,44645758364790714857013729886694586507020787878239429521922554976809430275939810153933625605648313880529952941563,64284780483442624325310576619080760060073473230478252230059519]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 748110409380918082456208747387893507673305036505185743152855859308024038793349228852705276748118752874711153975266312823730761317438334829890336867621936337187489869178342100723297713979913778047302548870676686178928695798967073933823845117190436370912121153445932973774704262691710917781742780792874062545601808406229590285428906605794446377139075673746362604576179454165262459289358456653147702377650552044318814007067752954939400550639792881225826799404701401882302891614732365892496411036656877596528751209757585597729104075614562357362449208225214798202679893083411790534876696307875611958149294989249255348404059475956256429472451220147152038457813237403472788776672278054084197213455876103115215993762640831811319965136385235425918729158577870166890920211572611031098888622125137556762307470907986356534131433949247844937609930285893196331247394339749998440327840160670790279760481669848268424783827630181877491915083302696967840269607740648529288864739761110409662970900185105709131808475643719731875490177260276652426296927838397579979727471433116152270561609156423764116743002742590177407893158862464771264201311193613604680370025023567007529157352305518149888099801888420696829711259597540835301786509470045377823465342883731804746934369755917512238939382378717854852976152690059757292529419134419026381148591121917053542195391882527869754111742915112655070131010595379638069755854721436986931890540638377391271032617361351844344588240055364362700623615121812440417303230690563370168327078109221112828064739316035276182182548305156512352494842540021249866171056229141145992682924584473497040596894655613577654828930430350390351564787807096675861323786772329753477131264708127407807580180129680173292483043296548643114627258469804786837902517637135854822857918516839845016186624768172217614802272761869092255576578605449917970352389715391354806673813934787159717878375618393775822946320348044452647057570745243746039140902487597805737323595110091584853324553003872967317105251115184300338859976975658359036269478755936360983296438681240118037232303959461535186189192754241710787825390487709003355939710097910424771847137984138526239708716282100734353985236891493676703542442084656751775200520548500179051665119801348436102252214991375531604879104277665028189200577148662531786936485568393651763713428081316628452298899412501635305497462147905435479867079368498922700831385703735998926530407716605277672405873893825451519673328112182921001617805583306409745547743389733381225512344459177954915631386471205450455280226122366892721404941386395551126995449971228841425771514925206386310749751293589553519354728475082992707708039392821875054178093075226051171465370520357857717274864990470294356698095286626006361420292189453161472278407411215638346513251917924597354395960755863436501202086249468589864875449770920350805935993176361037489947810244359836956269100357802772)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [7847263242607742227210763747446380634049648053007063197184,1595520254550901872460393870129360730479366339158976066,1571595480106795892603426253191555091604567664474465865,5120677323338031513768032314965,904032306555553959090758058831274533177857505946248791,329668097535028352202810854116779632254,1110983392621605205558289099412015236381466854009984385104668075812115221862713802232680321852139068565125,1110983392621605205558289099412017997080005570235499359007012986622296202306302670387302386861828588283526,11304204977922633099535396765268618297499187151652769605287,168443773352013172651168028938717956628601035138835,15386816557235698170056741588211305870366697728103146978390398454823338471861388542358215456827156,30506011848043777960028193713596181,329669071140206931710863664183571392281,20563339771269161309761520585585154725876180773,92604071785872735092789492176923961995783433100130318903519091,1032591779732478684439568957663387225276077132820664260114623145763058926826283338761096852441735813507036,610800392105405614663940244707847836780213332963798860869965764462578622813414566381467660859163033196134069170186239]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 67697260627867140640502032804157325063968134771692488624710894951246141977842037469692552595359393100947428490974873692109677381354349934926456459647142029408413807583054709537756634371681726397033561593741345173671535403126611491976904539286584921724407742799363889081165828099974373967483363983219309309039581793538993849525685822968041686193071285180155272115822235855327982871017165236069020459277844447420314845569819127331579221971161720771624841675721014180820533437705887310140773175877181464588048049358317151161531181039902537486439038090036821398976271350457597033977897754877981420043949436582269862811916710136059947531639761977828352728651240659378040107721243419720393021851884159473237647462296696391676351102882397386726788779789208750135188270477525975994736641237477609111113436059179899847149932901836233677973509666731115264699301102858100515881399288759951904107575709200359850991018775849384723217810352826698120108496120979405823672509671783363604745656900881526811367905321605223022654723520585404273227612774267775713504561280273356138802869059535184832576164984168614600359778298180897724633289033779274403475097477831317526443796074064291806852491816617731370077670628192411938758384497829649793897387244147759346730777422481003535809822464941025337069058974850317644261704499596812208004861635863501715683458868225681944770807058606349625344773783841197576297900701754823493168094326398327879707868744300368489094510380298411238586025973854427588581991372057046682591978735478911118813346673793113850178570060346251032242687732004446435178917194814241486310111021115964240017365189312626883025269621366420258796015941987963582584488313015437570913175148855661461190257486304426734215980569549808624039660293831878163952663102601096365537436746388268234998257500237368618657197672243609411756089911967110197886025299622220441276345896316590692485063598649053738320053862969539031091296847777803490031769407887637997194077079473763057277721830643157581048591219825953180552805697318940841335030591810642142959033480632352003432643591678758696954496816807476561406739951566801066523172097318796925531366195024450113533332590112687985557802854960954243676849136916377644342387892680711505286422685532563531479412037427242407437193012325281792617516016437972768023608490703827914036906789043055409385506720363526276596481810892547972131923079405698543732387850526837812084833347897787636089576181662054886902379769616772408701787676292421622805681845516548187425983005553391800337660657280683953184504320342648953426828673363607472112577024384456477075541403494230386893985116985052710837423587190236341446948308027724566362470141406309680707343513050583781974937916078315174989405809866585197839641655271528406170628987847147963856634231270104986259044651189505408804058625911737299534030187623467019951353229479696)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [297766625527204496146905902017716168836,30506001937269170889537469845121257,180786690877116401986188154424785021337,229281433779533180148254944765615196541967503399879326720488008978323910363030675716680126,32454083870705731396463146419366336,1530005232583052626827539876662878144670147,1110983392621605205558289099412018770116065950464174699198127206605334274645029769924380249673969220823493,7339764534965310485275301567439902760474264700133186898367340678890839815261492733745803100409789528183777735,135618023157811458661170221114787586513168882212407318980822160567145095420654186977449223711373765068,960866084763298995719095220484887620528316991672527312,229281433779533180148254944765615539832942374942838733306138045874719633202614725779761628,40891873363220765341770689898260957,15386816557236548139620803178275385027924618745270510627181153599233874794348216483425376608037347,25962742118342052648240021454498277,16955432037736220164209834158696966717424143345172984485874391299175185303072723305384354410244587,1878273505643530476002675089936019056934898026204328470858412594883355766329892516692066675183,12177148849113675749581782675576498405100333554,1878273505522039563301455302398161605231861302280242472745251906666998773110880821085433080313,92604047179142208522455159711602750705497780967230005361879551]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 1371826340735239155214933770110725933939517120949425837623900284539229837880058626555049019804046295061313809267530189058222323477383401126072174651035646822721507892390390022708413098033703865605050306020855444257277251383067948268660729388796337369402838961547182429967636054722763115991320919437212642091020189067312232495447947008101755770705458783983043072837026666662103380711044142157168414813028019725702531671434781963312977777786122615330519456031129582113892893308098387090747662356828614364399896750204768595967917470530831213679742738663386811140014983588697103034023125545420282844018297781313105908854528243220518662703320507614164361221403096449526970188473663790666859231522286693609927879196276741909143615692002962149363379186536052955314131181382822321950640331021188542341855640272469289991602504278270737395620480625787554211141144257180195443885687211864577772676825955639675479408788344531136003899511524174250147535591076708794796606406004158900433101770367380510488053143684446429604759161291069002499153321565077152890892902331243162955745073783834890736579870899248916994210638155336493249732749489142252374430560452463178194695373791402135013137520952310374624115786459475546291633013294140185937531243731820693396468635869902369251877688726587065259850531288070553920852525485278058052815196151664375660652402656495531718745998530385420076734166040655389063736558976334926384310212907796355931934270675343040230975781411567127852584718139334583638047152578081912745449603398263951590405709022538567455739835789218370752790868872079561091856916014844743324119810086375892618574899143572066036603167322481803517884046037999605656801829559339947071570147224372441494190643886253497347976248930812008703291658945676389508085350074715251189764122202964598966615274101166114601761973469189205489790008526313154392077285812178801627840700900550331953285722100725558715949696877048756548860136282531397502250151010719951657449342317535679318744178309740823925512048279753500727017563008613085046520863545914236148087469845672040521746086024016043734170324939986748323327739321184969822218034394561718258086966180719035430656208992600263235489682040013667266388893660469833875121107739298556488374048019428247001619402898932236324781146877086364775651010499428556638452958215537455287862993231250271785813653842331446985664989033360682591352329342394575793285211288902168731318355040567527999845448365243898703069082559428755363255719149918911429628715185559737784737818356891948423564964821808072113576758088412304167013593039924662302571733571881968900368418442041092538123945075254086919307097857062042762708491119739121036257427096337241384481151120688251292380489164450959013283926382478633960777505747583082950411952572535074972828122067303300201920735666430852255968611652029619308916181432730634951318464368999560881)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [886073374391272400075502241402311030469380196482165261,1595540710132442676661642884670986084174641134230055443,269067292499612742087004536025805217941408365170927059597160069324947505571040783115594312,138253991913213185178547718289151765067,11062487347334487942603347811156493484757690956,568964344695344838688612089107158866164370349559048333522760374147599691644220768935938221531373653568077,45547598716575866816523290435861691925533049977005412199714195779586415074350325946746288985705626840267713784403,8478221253777267487731379998406886943879279039794011141458015009741458089296866850389309033392724,69453588547611017783531048483335718331290077596465332034260474515804806353390883706474568949331765845,69453588547611017783619982235624160168572040592841926629737466486058549508474626480566896603823188566,69453588547611017783619982236286727817863934716435663192516060929493855969802983589862498929307920983,8478221258253298069283215459561264287990110770967323170141039065675884956630065408276819391654488,8808056078457896194248941266169186234943713311067551171676119068535498685914164006775876902472069298847328857,8478221253777267487731379335744877838650128206776113810059002867077266755460865551103120912788058,8478229413857051953374360165674751647705190177991009366954926039606814052287346415941419446413915,8478229413857051953369836485049211240576231341965369242283702816979922669388941191934397747669596,69453655358316969602042764812679670671550452060613190371378511933258889178556450045261642862715578973,69453588584278660125567421451127574794867513211489632019941505252488141166443044963722137413930297950,8403947892785104209059682491977025636024749212661137677732107124448896103910116211408834819690913953585670751,69453588567981377546964847621989242593072951162192636206521500215642580893401337883424270687355906656,69453588547611017783619982236176299876315285524197206521740076386119771185413628839681116857163688545,1075147476746760331226419695072044972893992837642581657958219787784641985855981782517494366323794801437288,196739779833645886687998519554444143212,2582562669242502894328732645120155740520421864660693954307254564606947937534195270370134863786399656475261365145537981041,2582562669242502894328732578370560867991981789816265636508750983272431613888796209525084619342033225830244176927972764280,1486468365370321746775119793369729260956281,3564773474857847847975853477250705668840045065585228847950544940949213316110199419,3683344574236859632089590165899602086481793529882844785526949506973316360861493885,8478221258253298069289548612437020857970456981973988510906881708934057653112329523279010268818058,69453588510943374409429591724289258789584323306324534521481203569289182920309260024361503595169950350,69453588510943373316633875685049526978344349459851813378511700928348933940660956698720180825531460241,24978212248225577971147242550317964785070713491,10275447243743106457877249954305104895942961952687850660006540551399725571326472299404150733261492123166943897,38182550829008197893371276788817084247430610894880053497868050109511917233579169752174262662693797352639238875842,137758661865822905190577518388127720730745712519878,22798458424696872999016818652261079,20121338874996278495766363045931736,1247607821894451255439342750675815182309359540929649672145518948558853959936854175311821933305708549352153,16955432037736220001172759727359431532360292951744651268418092759843484714897898324008271828069084,76362715863944108735582333490787895983491895601340074422236409065397875816475171652681429630364960733917077416669,329669314529127012709926804134576007902,18190299542877996268540987526796816178139020533148295945975747419734248455948472675720799543470815,1829384642090034129312146170585857854995747728910567830567040338870789197772690259457922411233,1034939118924886863358302898749795205433347769079963367617063317972421745614606568296443652835,573444107586053266704630688663793599458535930311037972034675604941346005758608258402877777234626122722023,1034939117892732841290306259668024651135175220622170599803143994619013023082730561180402821865,17971703118293585849656297117527537207591327932187401262053686968690772102476491500267,16815703876996580739945405455302284090326231789,1481023850745009956058883831352976476482286,7258713083013303724675651048650708224424578444205553363695,766335836433770512539970385280456960091512048845466355,136925088326930760595301629074065337077,149835219630706187401819378727228013415530894772438483170672980787391455967846057554286498654632127223,718432559876809270250776939528722333144594065851165434,138898899253135115585206961429370794517128724281882522030565884562076564186473320092562246947387321092,8478221253777267487731379998150767450541347961744674498131328518341905217282731411818824736025350,1034939117892732847623459081475081612252319188227087757279906339278896105603375583617219668746,38483182627597918067145763171852026899877090896151796863044059372793625597871358933523430704939523937821756861199,304680891188065929563777809,1137860329527747009201812551980731327967572581301062197219082814727286476060250145140636878587330910333729,69453588510943374834425464462597737069219381392523755099646465903365790675403855536479120165196376868,4697654129344948360844334176426752261991353225171945032788671484373967935899741117058932185006946752451947301,312791155337428344777816986830921898750723405811247521990452984337217502468077843153690138595475355139019014133623609,38483182632078227770523165222438551149349148560407095296049943397622638873109072137809373569851558496720337873735,568963797281905065374622301069068589714789601237696027106142628803105384188315008024194154631853171125108,150108559217644071654611894003102114556839223414423681306919415738401829427986141471022723384393968505,1419778842311542801686893324243534908897178479030551600394464639714477704548727321036446244140917587917477324239973169492886126963626,11630828274860828490180179957843793592177425205832735467468973520616590829786788365063385075785241169344919497523433852590725027357371326,153389502058478581778924691227680837161797177382411830696786951905578842121889275392074840743180610496,5546274849882225553863759473601,150108559103554637713133557393207247640663970847682630125581243018630380100345131196775234005347969987,315254232085235109619426053237086065771148863425090792268144406584917809721827386191468075501782701934690894834936782,11630828276216158621332116525926051295068845493983637085784478296912144328126237579654775051417558750144892364034088249127566844553702396,13462207167167999995346868596668885430129541989240384433151]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 4979670976107129365960283443966172191749986238809754954992287859536899725178875032964783806718659798556045871157078082318506134966001147897512474369766041726036459923524750948923920602125291087588964936552920532293753977215796930613930276229442744434502048830602622117808808034683688570306217278979709709897283748100840710101473905401568236354245880745494292372879741991823234821909423457369781558992898466859219595002127080816040805770707324333138305665063701875741926432159543959714801911345226413399484167109567912302629316848176603507340573969784581651092218857927852821318880813109315333417924192175230104901252115244292060251484897574423365018005997583350576004372638523831282202084149457015801204232045954470741400281617846970604931046822467864027521506815356056367058726790539865164409401239186018429799394936492336614432168988629732158045682243859219810565916289447842008866892281145369315762086604027740495701873795104066031633270704026431953911877310192461477361577890105809312817614572407743614912485938544918723161035066215514107025067195248796007283398976853272816085247565339233165246513747098803585699073445997733239752323836659614533933108427363238577138827525391152501852949271211115345349608446633267023813886946237880044275247741969635547977983846923870610942899538163557511787486497881173062942251733189788531606354892475524986247449329291582756885896590849278597857909676108219444315243059593882985545029794939517711188755214369233856442317129584748332679286201436783157321528193539024193116310130606748236896929248865903596193928859237209194078315047163670434596366470560160607930543378274032236750236256604428622447013803232676952988190442192414552745165572227127703485005152195235190398484040933151668621885625618657681368664675475551695941876554828652469936600996729201718162780183993832432703773630920431057196505447411545647556930487192775832276066003892035425417199394339333487924814439065900883089669023511646784163308322958355439668379419641511673882782171888818870261100066084052284087306874709455885379755570072096129162489623802990144584948102608916103995332913125488493932904409622625495246461062984028752217970574881215959160783054373299834913586857902198953523922241288955999071419315888614804086809243866514062353293566704437971448906136566281448761346757640333322956703337043400902145533590768657265581729474203294640657150682210751705531058667914021245747235187855411302856325986472370425680955715252000125869242786770321349129387538748235145510312949236741802868798403510854670228256110011400411328879409596909055883621814245018381362273748307474088438473953366977343111909237829450844530703565023891346968937473629064602629240267673923814131676866156334334999761135847766988453369905706140759032586504594941718748085734433251996124683062789326900774062914996835369844353289523891372636216483077077660008019226054048777087313706207846265318661497021552014433729326862665605925799429142077174484687384680236686363233861667645479650895190470037723213307888221874746818930316905206809806728489065221296021132436081571179262900222162083828774076945511616272)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [1137860329527747009202358942432580365131074358063175634625530068269846286278595998964238010305734575762564,1210125705284387412555094622491942436751304117366636256768746647247549909071518432979654388935,4660951425692861449380461077494418385242688505875596886529308328132436967209335961481609237486895318211603661,573444107586028821277964756325843069995714156618437525504784114863903590681609566434154348085679879204047,159524560245330698737975467878552218833,20445897042735962354718315838483707,69453588547611017783531048483887858039033322527820611926263084415866028030329886065588789202672266506,30506001937269170889530869017259275,24989711411647997950219589423770894,4660951427333366295535475491456673709982914540896904271280517153318025700828391013349172181365991816107765007,690804603644640147861186542909004507433795801155324370420396099032764193503881723241264890299538148303329251588943120,886073374391272427328570684649744656301828423364947218,19472895988577214853231109479116052,16227710442316818661999646230490390,4753999269073820613668613434647,8478221260242591014904267305680631652061828494508062087224029280220263544471393162644781185215770,1113222590450879636020668974503985710223539693884619506671534761835282160096312767742320356299510823103775,20121933105565474863714454917917984,26505038244037629411324948559545402427540708038050593918657091619359141156,4463144883497037534299954691296581825839370084153337064742,5051644133873924429235392873572584734451756829772009975081,247185070290285499266495774038597510619437261855957380221966107008834321660500186096577850,561516770812711803966927292483598063886538084857248070281886521426139467303470155656541238215516434517622652986830182,72155595399207396127688392840672611538353442332516975029504133683346811713512380809184473032915351588310064672106,101209124203,4242378717895723288404729677528263967084900921883658136941,627197981398296122328489646276649651247800071016138275713221675092907316105661086867809837782712459570615,627197981398296122328489646276649651247800071016138275713221585889926521820909243895723383797688425360824,2015865205591943638106827291766257961483545649517189783546444962555668339464711615,186104251976636276281600811144864607680,8807608129509527480786889868805664597438327944448747042584723837530066966574834687638879522220470412570111425,2562385146478237154387437844421252100178697893078229473271584141049718428326695860747195312914305508089828669516777893353,4660951425692861429020048871695723089552335935640832065741422008625931878069625642825482802451047293172952568,334985658515652789990601837771732266489,5138005863614841834114987182298313943021978181764204754639718076257024378909635375241278885476338072033537530,611519768203051492857076728226037754193518191066170872485703338597623447600834788494501886334786888379902,69453655358327910834749506969560521856316301204420420986165874689878988653597861466850652071930211839]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 5091405873073226364238054977859974765927428171816138445508149938720014208532750758644111209291352500249684383377346177333534328288189206977174939888462362930997442423321160870311867281145803908564752362865967877654332724332118028544560192713190055213997511917325866969960714175565128354899760514612341608520085093659172471564316731757034196600189093454562028803160910955679696947615904795163164614838178109809151436876010829427473045705714442769462311819362621649765659253608230567641206598200141976451104502835049740508858379435100061691562405685770363633688254543965571712068800298877314881268606178260099858348830771280313065920975356259628078001053987821469058054955353598865658890083753505892274310103726204861923055467695978180870536599257692382422208327438570182979746848258549899232626521045046351137741772251704098398990880122149102593722294836174051714482186923872002225791657651870051999374096348325007385448431252144323693857042976831392361185678076167813886356408056850821391193230563699328185035847593076816035883338940550868189235666820112008881896743131474205958034783364303058679552559051852607377343673391844227282236133278770740242178228418059677166650461892392559964114052802697529517739056251332984318181610883256334462254244809364445880763793306374729537123225859466842187774037764558950169462880630605497193970948528413866844372516341588749925969615389203520375475359239890232011706009699114946112240476995220727681635382349729784172142658844448303301517266186628364442228119193381823187024986936464678291822149080958475121615559167293042269735860691792443511595151725509036281206899482080971361584943281185772002724737971498252593590061656123776046809907809894066667661282120306730488484416806229149574398898980703181651223079672598325458377565043426824827192069888170611298081206324553555921627252893417571816184288786687246656361244384205357320517822512396833001132753250486768341918200902652178390949286989660163430358469996902665441007341392826165846745260238560530056981544012483991663798360967635165705456110098566483697149553508384292762458823680333698481271693950427932544837719002848433090685694345502033921349411545430540262812191293888656666554925758597156277548817612811004605583995162085710326511770920831053632304898256582199830576126727779985013259495111542624905851044003509348801948469295470188156378509124767884332473865879495880965341126975710494840573874409014560477221149514226428352492189504072479017908105762862493331301550892382642095258500394980402354630940764059170845491889019527591442967834113186717317183145644622473132797521034666375226742372053886443370913190368669184644531601995778941969711881236434859322384558021318752274815767699285369012717238758931345904410056872478380582870105026135420929228154056670241582114731216148153206667558359647958405008362167184089856077779774594225380929253749022164175458925245971862498866332881725096461404014152711566557037932343885)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [360822198839260166544339989898411652103992264200755804518033142655971095502812730308636084862045116734245326765711934159180639748,69453588510943374773717062485169400769518973550937109647445532286658834913347200917378764006662188551,1210125705284224375480663123197077369997071921031328294685976885929141445245083327000284868104,42090544036979090866383604203499337861105799768973833743160623494516064662132667337907604213086020474993683574282,8478221253777267339503934069887817282070405089369814411199092729749251143452576607303014553857547,1254327056120984670557752720833666113516666240195180071219085471397821646574513433327601604235773480119822,38944762012252443229196140943814159,36186334530542978556260243550875152,1034939117892732847623459378064114635861664307944501370556196867960414255149897719258709863954,70000501418396166982761320109366612929084060319033829081452373271953225208418709659509809998213525012,8544983082801836619268027571095190827278171739562953634396092975438553425262633101145815996542486,568963797515528647428107553834930486134023266790023086415311691519385858516418646494733645196116793339418,18824324472458768444223765541563934,1137860329527747009203148151670047840561726230005966881874010121075061892483309430838988618374312257236511,70000501414320603060383118573369520806424409000805522594994350657372319829899764744730974197213408801,627197981398296122328489646276649651247800071016358993986145084889130195357535850918539829839908736970274,70000501414320603060383118575246795812751442350987776189533701580439021470330109887735180786086817446,2562385146478237154388805977647388026979635970265324814274427209615471168744628105724660207258914707259654643779306106548,4697654129892361878027006199323911542361239795584930381324437083270837117399030252184829592778794198531944122,138898966006805054834368670858159611055192434856007383377240641422000390644293182575832755682156850933,81324305637876131012243548677309458663197772794280276266725725940625327840180852978795170388378305770286703816460,1113222590450936676511333414198304670254077127722607245195000542587658506617771171931447288757685216980762,568963797081648116695934367804762631776919888079951304069313609085172414597672032326451331600884151987997,70000501414312645585043709001514244722151161653789886854388940399411269837323526767196731317430628127,30173958752145703660223000573245576211723151777849559414812052344383785301611959660320,5138005863615275714655666912741470005172358878886432553305730039101913322241849491867572273549557678823550753,72151925796942049122553237874192747585910377840012940479643382174170576863621894682553556980024030770639788945187,3733735970368301969457898139429,3742630123926365524146458510224050295302667762031652754315151789985367883237142311,38944762012251705233330202360164139,1220730338075414238129065390134636736190006137648734546632332291186438950661208131034173976660892796956460,10275442763432802277081852233254418563800037707269733212767328518267947219217471229380612051618396479258996535,4660951425692861469770219239868158644531656237825749430798616074109911070244022431428799779302993946552151864,568964071288992017102229444253765527175821035306957149170782176991409208242661796912536046409481057316668,131243588470063516995412555004188165856388334260402125536751850941665559610814289703959943219381382973,1122181569052459919492420258727725188481770443446933967854190852949014880806989702524580276801798553055086,38483182629838483028345362006831168185021800814788463563414799111561837777170242950899352097786273624404571303839,1607519175187752042356017750890372275400455142766653349,74707140126999432227694645722105245306246457235099031201513635513335634696335250378959257724471714649093036945353,4842033775645038840714467506391291293692509183683636881818753828451936632389950789484297600901900068115507315314394247131,39665940690084158421661258286323663237321954667152794435735421082831378612704598577713764082398381731608039014432044952432617,5013508843836053614293830161972361512501199341159620425257231963966845309385044799113605609702892020555213278431196327924,2661936219202944123447436716416571711026231173036044526261838720298754286993940263275810583255607975357813423775473215439170877632511]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 1301936969439755078231367917007351328825872302896154984314199244618580389421336873060123046718551808578807447149318168699894375210026521093297537472901185019104298495860107471849736831424815355934575035757546313377165907034693182343318274615662157138766116581851268119570392093366018496092166670129693625203090867118678054831721637285918736183955120642621011639986386073074767663483645685482932994882049229956631600700782871205652447761774027024307710353630842347186628120895067642981066748422861090555035081936142362379984851363351449642894578194306737755656141455497171182804832943517128798188068344270081693701892506886515953601825439994100770762775541741118120214485443313963575840652896606693060548777369743784607427408276643989601317810806034815528170862880706873233771753278082778256779929940717661740862700890501491420932459607415762167690248451710006241032243991729772794596297476101777019900746527213535381535302074284994927866143133129740046599131637822449472926033564439147153026879957201330885531270447798978251218579342559773394412730098420429250666970058561962612656231726096828173093045462467743077912677164038527411642488340017237229805881376566621110396474822755335864220330476411819507714370690640045930936830841249600096864896815856856307035111745468929836546059383303882414506737971625302486380881635731656154064078085724091881326216094828035193480362072130636713652195142527423470884007101210768793845346278109482203420204721444309074669729330694068950787109187158268188820519348183946965071329487726305525146275909611327087457720177799726686902421127805057553986861881327447765608434054785824306542436457237879139950105849602825104775263720651179348693952868266717816783546852689459991172976128291034868485658557333131603962928182914708583211247349055697321712164203950612490587972985366683287640791243069388599544823084761706155763878093691490863958446813031966853062151850951521859551060716540216644311468033677145853215857447947637247879202250824518368632816050670378574739064614427812500231877070126291966304001649000784148186155111349696933870761871350144590487437260098236641823065540261284072162312189980023013158208620186307820995427495624221010788418436480915406160322640398823268461490996816724636053569499449415282937523315783715325183979988652832639044730748728356066058486978201158202773925364247651963456233423463729583442845684045092839956085367888385374261870589347328464635340398474782351922089302580805030429032726123571227560684281058208602212676271857246230024730858428184935183200482999661449160779434044162276342214492533851612799978290365647412443446350447216083531915145300593994265819192490013449870719386025464197251973465658825309832869579103978756543621446440446643416056662049457421823777541438143183162729935864877230832951393248358679215044562776125288823546380293736435983791413306961372835118445073415814249755683056757776835305050913795457199772432750349517)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [38483182629838483028345359021070267890240005118187949883250045411142142379164556298836452423012736616741168328709,39665940690084459236971088517907067369555154229499919670349886009610334658706171655604599684183401688300087016619592873259112,315254232085266467959961352826999188084639091960096072313661730353443011402591329824460647854002629906818068956426346,591098938123757584128743258044606042273820361166285418197920954442411423782069776075890100998557573713841299807907982,568963797382029457683597108632014072715607856902391608842869051886353529054593478518450674185246534119710,39665940690084459236971088517907063295483201560527747133458509190854012555769384323732098411902502979537487489946180506464566,684686218139761130923818764395836066955787140995268534746933754544997367402387943733561725323005963975220212078326082,38944762012252443265240331392659809,122767925149706289705332653467068492207412751657636210234950981113242593722324172824876276289196110186,1075147476746768491307054100591074416259021369133740085532464767428824720870120844378549383026830079013229,38944454997077333360948881503826286,72155595394727085790169468145927551008464853896473499170569752468452127509142792352210107660170316213915192766834,30506011848043777960028189687066995,69453588510943373620109170329331738764309402093378120261050680372599052998492299234154389377680257398,135618089919629541694127087330568495319393698857787021042894417987624804715540559720630148859856793975,69453588510943373620116597307299475786607401836328158163658615547050686526894325955846395545396556155,4697654129892361878027006199323897972975782297593279181599631377656635562322702247431231218843168271212065148,568964071288992017103504520803018863960997624113972178463047443710807138535648320082783451030175034225022,5568567367900356642909681027228060782754775626626946341786950898975417221848516404857853197220107266266476246782709969284,70000501414312645585043687290497512725364519734230197725406217911288982730805098233651106133791846790,315254232121984845450474999832418901257497431480895340511554983369296747553719334566849388940274577898287904074084745,2562385144524213004895264177378264306323212355135707019610697690731117228715311510067423653363809145266799759157765452208,1408687486448291840238732286416465238296474170505188531397018833319577307497328286570846396939416774444614655313700010449482725568987,8544983082801836619268030221635417081211124819834255147300123376519443112418076233209655815418333,70000501414312645585043685481246118392298966240933556964657657703945472330168867265487126751799783902,551666269263601984892265809811612251533392498692254042153682420847840357040997028694286601524077133332368850675675628,551666269263601984892265809815591565969972253505718392203203044131122591466669224623689166076927647823212178477003255,506870043962541292842204882191072863802974643064986937863161786872,9926830973802111150382753936026003079549558759997654026326799265927247512873381580468398181454958912610611706,11389333850455074447427911915881077690268690462393202866122993750100327457157775522775570250194963383701713744103830464700312011533047577923073192447]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 40422202802791749582634148589658551614969431435570890048529387499040674442091463066574964668386744322452735618284115481334952591306103125996991736039619214449650734562249828725519984558880970464513229805019339529249019797360667249780954185616214106425469321296219863615810657404426198406289903021689752301954299827965137545474155607699868830274976027697214604472701354142906841051770684432734068603726788565478114984003166634686084044532881307394002679199199923898573303637701464690257523300349164958435331356756742335369440980968076976555606697615745318176234595504315611109961426984449665179126125128269153939709066448901893788028114454181710209640627610087885668987523501091820807718019641068025236399717789515304468171113964488230296180245381851370201893219865526083476576624547317405150518568698770245194992613804591948813760583036913103758218819760291770739965331149937196828036652973867106352272051830825608764271625785215111203002198837840766903265235508015598940175374232332786541978903327993986569674924796628521093328734450164207431624055970272475824025501281531571150879713295543029782189625413814076060160013630365922779862181040742260445755162049160036135593309615101400866099096195315962953819955580855029086242750504498007576264551103044799841616301057959872800044201989873862512654316850190859957172834535800748372106138721163969011630819166675279019796331420798703182041620047385696180946528730636333502867575502731997474309460004366184335253802536693181391528477504144130961512649290966401871978902496613241858232476569155906323453758924467744028739968200262336207808445051494933924523737130405398733175358737284861686378735409925839219980255845797963921662876186252272972308372731506246791694546761780245585753483813706746892055650445789131251029410258199948431409719056834873714778956377657359981602907487968177911512417276175923338678966767759619313914461633315869256502856898851659069228196297296567049442977028360519352110543501867928666530873185081134657376284620203329066295766387991455101739735751769709683529899411516366054749056222461507093707332314183252940552296661904667695260143501847056481721932525471060268784466119604994205797751062437992480711979858676217332966372453834998088012942038875409493512020223850511972281143779543432440086846122899720391802444336132351890565005222058640893197654838767794369914598514854820419218992361766443338400231132612321332644661352414604910936756937434618647811211371504503711365948032078872191506982128733233772832485646595043177233441828299370974402876205567092284761691810709538149883888540097366559837292064855281925995999021718152871673290032689526176830539847813102084924424526882647631476560049061767631026779193103401432019512242909192580675836060950679435575982011539875588597736680933057919021078379212266475852221613874282993741803942087560167986045786645975000358832208536365773052671220518120)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [312791306084509859617437978104307072065820405383291195145165914906956191001173220180348594952993015151987956520170026,70000501414312645585043714429268427721347822133679809136634621021442287817055453756861156422389445164,1254327056120984670557752720833665671804900045599097675394710285668192689703539214422862073834223156965954,151202251333708501655281165698781318387988360272462904982799793891434993919108521578731590865458934425,16054320655598314671571773002077402317222484131838691131020040989976421214691171291890531315069595,568963797515528647428107264795257788053303149482836133531038875206079803643521790730714582876140941193903,16988814983813712832619594998526581367361167360369726717871871693398642344720201532525577228104400,67342073884717039171419160765909931151446492623983396717117770204471852494679293958983682435759615673422447751966,627197981398296122328489646276649651247800071016138275712856210480593796253617599516757676434352452514591,70000501414312645585043697241159325674127765906163809721930434237199854447171946598215114005267198753,8544983082801836619268029448370197154311325750413599756069002555120154344539940937262928224170787,4697654129345215379595180642970088237197149000292429948818939101075753840595014850102741146894442643098546980,463012055990262722920745814033996474047820739435104021387383877231767525423197768383752443958711144327444654639395626,70000501414310158847407807170669718328211883129867821688431500476778525668361237777255877230639297324,627197981398296122328489646276649651247800071016138275712125058226726065125056859360437136428611645059906,14605058252898962407063339382911812,573444107586114377783920871478349274122541078556731924031367582841459379693662558358750263951395374871368,886073374391272416028104241833107026784060903073788841,246084694667540952904499677078064166719682851509216449823636855892027046474673,5449921675389491559713455523052882401701930734638088342198571914188450001242012603971858294071491598884123571,67342073884717039171419164744799416324433963926713119213358956289877858535275762688224870116263095633232464557051,24544265228948736234497172619527289605897194512936413847769866612616510872243704221659780137922621354836665920388589705868287]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 5308198929011007203959455621503107805204663450891550812344476302254957277724063220538121813042936493806000771160425088421349775498192218761676057192643072598728433528697649929249981025732378462920298291264627058828111058301047131226512316882164123650589975081444294876578007507814967132835997250349780489059012013901250000089003362517535344629906191168387547110386572270672026298228480820974204437011004458367964758903824479960594399214303794706771290748314789353315856290678245599970873354176050923241435951560733910069602805730898380021581242475086361043413486000050724142524191066893880403338242102802760286219483542644995302750142249181000607335293021142865484034679742348344147900295957382966509557157445316916502973187496533753682185930459848663911860522723787633658668821150412351323449808373949911044234336547158999081659403024635440243564380197892701512144542849206866148067652935536001058393562939100242962164794066797498226649811780607995753970430946193758568289605401959803779493037055271834327441203435384317718347447522494785844290394635266555957458739673027327576501389213788861315349022215315069966443085986839915436000427217552797383917661387006468995332498881989871473578228013271926479075170408418805445275071113820492198537822061690652126977357981678812986190904483296244476780460181094619652165622472367288823935099172631611276161862466692870126000629273858308000867673765909368440023049593872642380830638530680976838449302425935560927764133157775000235375773224816371344823312858562315091784628865295391658047778056860914548141128979080821076395020803823279760044741243751776552569040714443362421236698721024171059619659986058239304966375778764967762511985999563926718586845391484806361749221306821742398990366599224702077018680152287096138780669759581575740832094575215049846293276709588254282294592893663943355129291729772374248117034916568945975360762782739204468364557557723789763388883061742155765576480697022208622494317425614045859754799403294029531457776410940720549612104586956376120655163678478511876009263788051773448611186179105060446302103982075049873502276518631572047141686687623582818641667128962766940312813293527610051762936354425626140603677716628142009565769789898605976290663929110846299185244690692815809136790368296405539271936350859802114318530305755314138313068255821082521412940931064851500715658918907954097077885925871190840321575713568740559522646050040928090658996674080342223785558523686260320217632315916658625206468256875910128892623341817125631232232909903358989168272163131066045643670000315502353234922861637344553016918427557822255602551675077556101422571890562217094555432461950236143060032661472081832196639159928491815151082417419103153384955000182000432257115515028926814552680065185104481979918588642245484606546616451969630288213124785672521237166082485145857939386143415593367105)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [16855315794068655952469906141890984360198498327722435919750181592909753611858911498149142097671207,8544983083300313352387856458460712077186845597608766399574941718759620347523683676933544430646313,6007900388690121205040972529573440876828235004202002265130,70000501414320602756826237544060592206498748241160049653749867346127176552383485130277039466191369261,573444107586085859280251892211016408194937967475879976765181144483130417654343840039364596804730663056433,126335341539640238862803405136477837655439549126282365399931331441975468334676569787315265,69453588510943373620109175757417313449331041025384680672523633921529835766314968316412755076895061065,573444107586114377783920841824718037404824614272956031648612711518213731106684484822916827494618218214492,70000501414316624170934996343669157992408455105270899432899665099443208989943940330424353126403388626,573444107586028821276811052112762936298874944940357864589645122706947603658576627764446084206773519103189,38483182632078228337959914251114292757058707242138189141006525233953519867203561003620472174577871913940846490956,20446451664059604868956127637321101,8544983082801533062409616113397229654752632286462875317779254816787967287545850541745209388152231,1959754944575441238833326694644058057303041706105187750607753327629469600957543808653659846057,250574081738822964200127396881602033098,16815752896931223293965424338224855849447306702,8220468003505497945739328378879268030728001117282059534472288419665466397390577945322317477549776147681752529,69453588510943374834425459034843621474830120771651811907862569834956957100138466446356519151797908949,69453588510943374834425459034843554070022720912633832817400785281335259473495162631987182019220190680,37930559479656249832922,69453588510943374834484761772421373531009747302294347343794809601653927749002219104299346309364692449,551666569932150301148373784645040325205820453107706090097910617366659463030343009748852418724344237932304946885146082,9879974980252101863882075589384805555608069881378005195281161454934608695527782067597055117866467,131243521708234492729785983817703329452138775441886483288493476956623164951214868221025535012311774695,69453588510943374834484761772642404661988507725954027647636431179541510151186482844208326764967081460,1034939117892732829529288719021196341814197036264237991088385499088384423288341653361040406006,37930559479656249570810,69453588510943374834425465367444532771538318421849734874324195703331639778595401862047774500735530491,254543404406804001050292932956509411993648470939549763376987722742806496461096787372288865551459910328536537548109672157278221823]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 900631207610995741816717087976523629852100723993120104113011851225924575176754728679865838605787226662019560353660259112495501329373321724539697466954314835569394652389329613761056641247565445583730962470724596017753903632365398670915616327660920746193677956171501710030088436978585385433130509367500046155625466402897275147269884812812911226943407718044493655808351955083829001228432958087185392381186538944101322777759125011278187511839597164340513293689724566968191910221497857867820699932313751487061304813853445308903538413317684525056918303028551351223495784344871453438981172248216204704384292076446508176738174617779127015285881612956729267497630100833672080687966527628280660488930613944131769980198242176842318259686040087190240368168869983099753063177072249779400418228316888525652923431999403415180302618236181501129869350233998295354094779739913539493237393104513446978815488027389147983250259893608434183735376661084395734924793278750028265388015015451253963545880649945328398970313048320294000088554895828731088918043421285339485552906685860423081700607318096274612645355544206281198679593578619148929053179951502323429450235115652598752005874638341460949516941233407001659754061914314655392728731499473223539335180638645673693256668994799360856441877505328868470654173149565163349379040478367383980645736646041240336508442189105367675136904273270386711063403925026221305758202628349752346011261551337445034130819982885407859243223244964244833588262819943641793955867866194267626360018271040155332897979348472573915569977423382352097607260863521967055947821232119572092145784343849161443438119675330741918879355639483104493741245859842579078335009004328655855340376256617710431684187894015872923610195367144305453712557248160624494918897398250767377766298224185391197940724096000090945851006051550414664139998685926747819518564378965645664542690689307086030817039280206883896370423168184727414786754264046302014725383663212579995237773541558457370766195194715856129439391882870019640299868186750022941610084399003581402655065766821128505189055753805822312452658530921331053962245917666003952964518045387254020080986270543639844775035161906421852916998988328157898524669029870547982392148065779585555296468895305257654554353733086782036692624755405641625743239186720258357731273393328780049005916404784760445797848340569326768665130790690683414724050311268774204838431023657725678395861839182225141804132780020464482059611261655525788010729445961518943229743830424776731689187054255716595415047544601559342561433558335510186551339062198076682716601048841085472430304742141445622204400139414053236395582063626818017008981101087340150585847503474060583508326858724912577343257811312501445134789035261759816394351402361103149848507296876073704301728120406998862830546806598092001371078539132415255636466483096959506854852764505426367120032477080375094940514775689558207883239197096803268720500455746496282407733)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [4753999269073784573876480521770,70000501414310158847111345043463791604001411390222987234458395331599296126075137803556921943512954412,1075147476746760342167652357360895204843488611556111201837054522424263685360444257387820143736545484060206,8478221253777267287610982706217253267127612560226821320929038131420782834311574809095749318587965,68544527644541544569727050141799304136309976815428426056863069330643400039162651601859330635295782295366721975875,312791456391284432074706224401660942286740940293776047317011845733143585142854391300238355585253299619363922999621205,719027515827586094961344779779955866650787536402758906643755763620109263053133836691980335354277349406301,69453655358327911138306365385104323254255511816261440256683682782697962091852014119243654849089353334,204715715834702797636837746145348466295,3479275619725654016804185228305548730739832440,117294695086869232311560892440361669062061644166783,147720423008348072821666791120954111339895921553688971252270480000444154940407853441201797,47371563053654512612998,696967412583814226732186496665067318261386,305886569966500165568837259,1959754944575478292301882474066913597114405718233610274885062290787095692140991454233483130510,573444107586085861766989824581309599226760562889056707284103169255384665663352384094655812879227902080656,253903155390880393044518271103933068945,573444107586085861766989824545119491371690469190548865029514819587336716824692623813547186995430275790484,487098276966239857821310607986902532709777533812202813837885421216,487104303400789519327563066070144072933273858205145186884013635234,8807603649199256634043235592205381608922816329585332968405443774996097178755685246256602210249740052236187308,159516446855573779679711836899016619697,30506011848043778176200983613028018,957920064176400335405481257865074084985138123467339445,14274088619337943634302816026735542658883172022,1350395301040488007129739369996703039534778,212690516020836410021160769756261562043,568963797782584064920872974657771579024233829173693652581169651953532262298991952182019651194420704949949,126335341539640238863099994169501447000559266539895641690460012960125014856812211277510335,203391599669690787708135267567518463681,217312732244537198905265730158305085096874674785588673756155302030559072676685793595789379028789419977486061605039824580106106584,135891496260227417334704124950690202757362149540995163105279453791301975335063683215597033906019350235,340174603066268696283151367966850207524466668227660254850737586454299049834240,253903155390880393487114028083395933953,6154885262410789754812506545413178521960051613177848870660,135618089919629541694127087330568252679873694502028869039758634810948741981240756855477818927364552453,19554471368832030211571950102787848,1075146929900704344999821152916004571247523905191532906286952012951993131205459191557007803663628156122889,69453588510943372830899932862629303703278002446323564437572902007667372658311816191821575032884279051,69453588596499881215299297751619839361461485322738903273311547030705203589252145425710513167521658637,2562385145877138693604244349444739362617652944716604893427568907853905265327296431555090081587233878994456976883372373775,4842031312869344856440752021099654901685429324726216418537448512414848229054758554831917094659240391754204526005163505430,1075146929900704338037174359663413803430081019946612793490209842217360170839967198641744778983344934336279,591068275459996464105312588417787988329217547294609834238938525076543081138714372858950440577042486302197638536214304,7339764534965310485275302599482751755392833626096119572216948603107803777854994790496430141909188765563336481,8807603649198956252713688306689457253567233681104989518202676604759176964907226066882685163731897911036983075,4660953671999422604105441464620951888867909044266758653630867834414297694487411167184039071030783606207395621,3000337306148071586930101144597158814959874026951175186743478943650513929580888230335803104888311189508530751997857102470210721527593,7847281165733071547641704979845629449909082296541029807918,1132574708316795968929658889488231364572976,34753566457001765000205591243335855942991116989399214265513784,70000501414320602756826235732821454451081112404792270610351739859861012243464453215092459769178470201,568963797782551472345251304184374687101582395266485823833416696692221601499512236995419873647890356352834,48212383706482122600073030896266827188018997224307391591462723,568963797281905065373468515295835586681193591505853007844046632714462896842079168966702936261236122302281,2582562669242631330251227221241536251529214660017873260559938038231803191335732390184057959017854839955083029967416702797,4660951427333366295539455230896535086681052295397888530952343934684667624982447672812904625188913886666012509,568963797281905065371768591086813539485300977034865942131710254047540314962193090138875142481364681602933,1075146929833881409869497766913677197671522233809741444571093586432263512489369118933938597631172515313568,315254232085246308890183202214189857413787436899849351200934674185945638882963303461852607904087036491733370847475636,4716002118272668675988046371828018849239539458103788123125562551813179551782317144883855580698863528690431963,8807603649198956252706227426100462363642031187951425952255070989092890844244053866906282205099679941472139236,1154352777203310273735715086635880154150886,69453588510943375259302760671785277143191959967113018695274731870862369287970879906306597635999512551,5890273409659585289923336435957398459603251498211400963225647215575935082931272390180702907348362829779548138,568964344695422248045005745223916899174031786497441959616312309346472860039176813143370144578642043320299,11419359170177009375136969322680845495611308013,2332272365078907670260130009235512054086708336221291656964065481308142,3228125138763973165404012833208574478965139188866362112792043444637144728873344404007404826140488878083078522498967517176,395289557208368572098519344257332474029379341163030986319500311958641519491085632965682960825277486529422429593384956,15707390349822420471138429696275027167497321502658536604377042220155865445719891909779553676477747147335099996096863284179789755314008607320442607538528288757127117677587970047]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 113025930849918937396633926277600601638013343841011187745206351429052468928509356767202032280384829159581231059207094708782316696525931289232331014426072674863523318235068486772811600319319606434383525237958101221820936661299690115822053966055588145554725839251221801992541255233954329330994980707976914616609986769011488592255793406622762150839065799265819219615259228830711017072207714656619093208003877855452072859853784892613187556919882201804357243379477832001907301741051477697917389810419372901744787224654824203088295508271288961812706123565937126723500779033679770262786523091335583438407381662295703382051434056448069089729695066586519338250908514170660853958945514633536561343196076264789474625037231330024026874116127825811735237970474777807972788881393091116744521503479228828498990477042281950746638957878863767922336675694419256729827606212683820272898077865815857123362915975518913602515713987349213038045043439589031393214648220662489541450551786670542891967637410980371754641883125819567380485196880014613575061282157631688544437854770277570827020436745898639120248228301839506890185106593337770388227668652014870125761654097789401968641754282929615925859750959920011297181853107339229362056184095844744422957766790845403554232028696237043285745861763628711345983337107904019301362244419373825329959093387808364622468833448316869635278176086549732288199760173252815495924701181917818642286544234282506211186432423087786369471492798566126384790878764201957728934087111074355990396262453285366301775161491371029065324756378441783951155502803592119728581917180400945209219090062653966722212071925125588344916768631978235758806820335391548033165891303039673169049891805776888014427694090759998591798058528163613694684274583560129152856490045918914053878476741608525660109334408392639712908481582452016902857655037898775550548808090343757612881385689302001364021499203882783060612206548600254549345302111936101667072552529463563938357719401288195058504328058417133976584412791979300882443815198089818211446801994097922950259075709253839628753008074341718711713376800067598411841647057219502612008781981009157854170358484914395441348993872259644179421725550652294167891157906688210209893082075984421870698236344234183616164909540744836185967040655944183729962806047436157979435105100635454027248104944183820160139347772237555012077705953437106384952316747631116506353871214077571626954893019854175703937566897651442146341018696888283564665341445965504691140634264564695595211980968704356161517656707269915443142506021087470445305437092731643626397063511791207710516375165470347624655141253718648838972476709130927547097195052853772769374549729071297757821701166548768131011297838642810397969639316689274020805045893946895274384428533510206523410742466606749430538952942040052161254680773145668174989866470483983367275494131547747979453775337262541069173722016769383212432726244372685138694327039613497034216063572518928147979050009151414609152728406184563576248562832749729995908897947284011249052083574841)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [87699287088873276147512573420050099049219423254551,7846993822819159280593714714898487244396792719866914715695,21806581507710352803620605848020156190758500757961449024755255460435887537138967336892848724852473015821054270166088978413399228530407532,394058244478024068042515483436004931964788161627850902446006526201838926805219740112436018146654874927752817758287988,2582562669242337762428380959449297140828867619747468728890567993126109969524938999381322042454235222881070769714659178692,2582562669242649689439426766866245800321596663548960677545249087639298475209915662381160393750480258640049883512869861580,1419778842146248531508991903560403860862418496858164327891339632455345280616789865967845511748125276333391309537794787698465214413034,22123733193708084097280847150985131659409930475,21156353386434583802085403871722582022144840798037263845736919633670733926893030295198308601495642905472628071772821578168602,1595540716688867228822702441418133844412786096317151531,312791155337428343136911651251832097868189056558626021676163685880117980280401526277634845011801789382053474540304688,4842033775645038851913738630707857475639720870698556692850702053621179433636629233785033095847268583881904835466727897415,4697654129345215379595180642881136392063237363249654616728370959577517137425984645835586178030167912416917833,719027515827586094963834246726661410000489210721051420604455819918032796474098541681889730653458387810639,1742410557511275069290526239191369465510224,335774127125831323114605459079617608637083668133233774201049979572078080757285389535689550778293054627748133798395730961740446095,8807608129509460633406829049041766675237634581200066930457335932282516204752586556626357529913063191775132102,575683852328206625487671984513886213651088233591045363145381727297539025188189245133643636047013728074191,575683852328206625487671984519314299225773255229977369705793200359967679805030499263302612242591364790738,14273849061219896353097956492674573529309297107,38633489352893529716228646585041229988862899257806367686168712423073311598157667486961282154166964047950817376729,173989768253702242506197320183826574793015293976780531312080306467067041702329684136877919877796700459733695443608094140132342266,37930559327922571196923,316485544778883636365566983335860183894606893598343057315096119315551966163241086773893210793041643314076397061913087]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 268534240444977188769636190575836867022684693072406063574479466667805677612575203730202696349810510372516336257433113439381304444374136096170031840830841694575201641204978771153455800039425364220032420782932172823865181729981602365351198572764440104785888761761739292067373472329981925351584854039937108220746982379008903574601832667277987706312332450164891732051493412826823852520318774909095734058776349328641006026295902670891602912422267114557904449606534422543906556184663249667809522575779927520346500137663020019270359614387178931428851942593900782567205194610258812000055089820166680534235575754104659080371105808163833728479130465927881903613744391021670250684945450474520529771448493012021925231539723292937538737737398237085908815582881809951767181655356226011051205433417844054894342197799249148760675782089638042576600984491004581249390172825617513253326644502036823423969716199461340121430299277587408775565752881930646943486523863037457878755055970118867992159520924035679378465320380299649679557986336152983045405131310116424435629933709976460662074761260938158527984932715004284656941907980512975397774118193795103660652778342716858994597285739312424759690004104059839623687655898797593113785087751336707890287330535392719975895658735124901378616003269701090753265629174390723913887065786101344592037070726698809988565602501430404794403255149161819184211858349582471395967089440233235260575120182943102748938804318611470904006024266970044801852014213436698116153982813912262526705420120925740173873658059414838783591980545795837038875390751060778811971951110403992795359096400972385513292141991703255921010090584093573657319174731828842874323362880673043299658659015786151510982461196910504565469818750885318058219393958852969593206800059551800529736072828812033314417332353802827980954632337167078294236790306882917784019712776178506295479400165822058892119532974130902464060999226951842345012068007325410522022513568486232753823528432160301070664376770820134657163274460504815060309859182312296063285826719847920642916384847083448680349327155901559257188203947010522939098822437954987094753757391069840635181386213680133187867786359082830594134180646607960115197461330822397365424376912966317090742717413486545133425214680181281425594131848986832862479595333564281490756104653065462812169653156461720693042912285744291132292145474235448521862844585322859288698166366481527628540093480639106480687185530571509376416854419397266935227021359693414971184760691237329923193186897364699052055606235167436477463319995740364679541898576483336656209246412506597023252319416435834171488592633481143858951553893307573473646464417851137910737494928741817618709769206884005759151315865833787811086283708114648215876329154387854117365378191735956788952822306115910434682652924208566087616859937)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [312791456391266515483867327885525458369834274191887861193976639310281943782617293032876995909602642865921517634566681,131243521708234492729697040112323498184115159332028418067918285564971917962554893707471011800951142980,38483182627593816972036789552056059945496999222903343739452709173451708662181781101414426712315318190369633581658,304683694895006758135675484,4697654129892361841357871887318896032532838425779268574711206291554068554938873329666945278790368451255974495,159524722504614782244198385374002428515,30507170559920549075961097220831847,8478221253777267487735903016154709052756954136994691420599742424748822458424283870243766889724543,1034939117892732841290306205718511632028707824831018100105930843278224358028759711201030683264,1306799945848722326483724630578071373396611,324943386133169424738101950798886163076390942397655408235604920335886041867284985938893615020009807993788593965237197871486450330,388071239078751689385294549,138898899253135115585303302260401222184937103742835026135408520275954022069102806350247716366990818006,591068576128544782001157638291706080877537738442628857096582930200299513010644995789627555285314531165569227356748515,963794653106788587245719486901226732042982,39665940690084158274877346862758723618189326198564080628917687022602435380972294032145166902749960309209765169677632786250534,204715715884220399208198896354941778758,4660951428153785574277783651029626350999155012195826495244977487596322602513499128923439480175486841546455879,627197981398296122328489646276649651247800071016138275713221585889926522064298159139543428885054635490122,379790540280420640984989105807176951691203818493891968740028861690060821739175420022325033592854152151650208837371121046781016915,4697654129892361788393939852772143108485835376944051333941949651543190852408929065984349248951536168040774487,4697654129344948360844334662234789354444563470103672361300601504167585877344824953183936002666282932796242782,1408686131862020149194857951579364665740465614918724426405667990204005232683916258248082287684124314768711353756017217505554369461091,131243588470063516995412544146802524853313484507761233419876107957095146071563801727440815752000682861,55640010321538466724719,4660953671999422604091515321190918722558204803842572194807205526866006623577685013566780869193939036120660897,310727143599617568053803959,316485544778919473921946658058473350866152768984805788373245341789247248429495834901819273081997498003758720787528651,575683852328206625488036234931178537676639396741240036938787269712834156782333018460848510619401926589404,4716002118272668675978596137562729945915410223759049151975768039930669014351945289880845829737531182824930299,8239695829282292465138859371329717669446357454467566615551]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 214697690658197180677580424384027243811654100119640865598267941472857424282609754224905236779983628679993423860829550234589510475703439968023849485174566113457419631023186820028802242183356077645686828353792586764880282139188886021792999267771625025344706989711792848848347185207788566823862898540573060962199864869144808485016686322713287928841077531474798411590839147414881514383835380636486401673863732545645356710207616269822884947652946147283305581400223914739130293018657989018738838785588657837429607106732839115826286939562942812597905154770820529888059702541612005730993443066187907190192057766215791395053332308015465644891203017004450806622164887611027578218006504579423876515974286675830008684083581678145125179004928888266052004854499361657652593077522874055616646435554751352656519832144074002850376113029409852597316646170117216589694793521828400467911718654243875556371832302666286389955867389154195772734729804261207300689142838576304679093757727366328962682721557179068273214263300394261783907275018570963910901871477771424831228692030982173162083349103143118333286787960890535521535462616961193819354612652146222227862063126636187161037479818896635491082681955291662093701711702264525165209154002457304062102176918458748943365308774259141069980455026379596475174480165643624045975749686408575541543002006739802182787529015962709866352050665614608819081518130292235073920171398730530452899946126417339966417184792182609972425583205409845320160735438106060129150699610736456338976347513984228490314944292076335547516295180065834100985913865272782210249267002633186473595018457899926415744483723040387574463882142098406404375620586821343187595247057157087601154018982685811968276203979226850521472881404876650189500392190635124002057165139837586559449919810113981709842095137164571070491672211155726950079296351318305981064473924219010197590724381311586672033268595614703442313458638429171766576994565972871136642573376982466550575948226362374075435347592969792802457804815005882095792235940791806318370727148569103988654410208301758561358286270197567219418284827678924108006639879667469307061183803085970206002073630760648314838246249570632229245202165437450697683300110252069134208045981714288583096500771874320270079944361350714613871454633800641878764792239626871667542065738501989332273259770959791782130296712799160444940246464051680773003624143354694038068907999498797852000919258838190442144225954831474984525124804704476402437670550858419128186198084092131163501675257914152529536997320617795559886000258154485779401919991459907483079813703027707820333853943750763718274515566774234270536580295948728759552840765773654616968253427787018759273085761889891053543594267858576344061460641875617520827469154977484864393138606086502141944306559859659163797885554647311353215253448006617227627732962827589174288430669373665641353586132873988220976343153056938129302855801170430532)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [6419089453585306249371621698182769831427203289379894927862317331147572048502195131587613781357918162563568344555858593872488430393570880270941404183,575683852328206625487368524033391023103144439565517210062062810276069626218719147926049162220988927163466,47375868976516587600972,700482399175885653210298252422379993181732085902195790,16020937708524718350793095716836364524428119996735519024686218125343888641478575955105497921731668,2562385147680782701196692527452211657249163930437672087457692432371598768367937229918665882772984572283685875699939392612,1419778842146177929270752284812504202586140179757002259400985044588026282222359421470749407301436056671935739601563398768710056525009,21156353386434583802085403871722582021149101551726494014078041104076907962954790461436156352448298048303294383040817470225650,131243521708234492729697030160115613168892704491011113422769518286900802035889989550075267266551856453,4842033775645075590448111671780703137275865051467537239098381970722326806705762088767319377455386384651638001986489662799,131243521708234492729697030160115613168890093118600498116229018074924925114764487740708751627591466320,379775995576414174373489361608867232143774604412447274648534378739942162721479432975410084642905667489832590306288726024734752088,11240517566731724056443596853365497761901362526,316485544815622171012014335647427315975832105787833995451028561019310227930926900839226892040956281242678395085634922,4716002118272668675978596137562729945915410223759049151984747505990430081881388729493054672610297232368975211,4716002118273102556519275746589080243957723988413099650068082027504292072283659505328559317912734619639332207,4716002118272668675992523009589942143314992715153901573063384374356776098363107298929332541255100207617654143,719027515827586094963712540887558971476424708564257607172386349041838280450462689344750178455939753033127,38182532481019269972831776477871273616257452680081245897103865211017859224565276207006943483288561821092279336421,70000501418396166982761320108593576868703831643693637967232390233880886481319172581646997857580989938,131243588470063516995412544145587655726724711916709639563219125476527776416945121550868120990361173493,167497332061711025497335213353482370551,65475205312187640222855458162155837942199240195023244959744889506589126414443291338762341802583561479911942788981229363930040405095514723891440766795263]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 375976591531581907351733440668556160076419767640729475385259713793527433990535708056651081272065416780707239883589993114360977566224440846038064690970712143807678388796545759892190750764852207954588698298067562561397481243842809202227739145689123657238016655235662914705237265588791382114296288022474298793409402146103450778319182294213594709254719880099364823315732247609702702759116938349167567361546848999727404717109958219168819046394697583379475249858157199790958996210654799539904010832478544869319261904052910243388437445284430899285588693872394059774763891885792788582326413054395733774787004051704213790412108790891743143700807887424796121054972476088003533122269515462824530384746481268388466806491345797970992891091240575423853627230687373387742168741184976174283257461517433850873971716788353588376471407746281264296059344453909340115909564926996571701982365704083907314920831872680661639886644001838057715733688540872142439998142770788105466764674080785106642411359957746770601492378622641979676467030361343170955677500098702956604053822895560917026356784323818907359638639770683623068945798065465257504777447946142970572571958403169076895276262812244659615022485263547206978445773303079876901211093935384541517592918561473142666396731320751967506697434361509706289735947728293265172410968490183324772215723490796251022351666526024338855668272680895392788939662402700429816298678922017221530647508557550516872127331291983173310858314164443138408046814263140862195915493994284422316272430734027909178155451759326032566619571569386796210714648342929894454261470702510700281005281997141513362383834710811948948843895666832419730017861212932181800222133981902762787002452161232183633319478110254661246785387357786995273275639776329068035048666065960409164754678634484131655325706284795129397643692373958019192662411272085016983747365702102846203022079266236547587213559899677811321826709697242007687408757951717071548667705949780010510077299701646034634556387146291928956687449205242980897132965667474771406631677506368266960537464648864370488640437775290449082199985176859035843169028865213244512064442804802965196666148275150720867459443111367283343704816355355713061105227903679733543822765515095908411212604710010313351967430270645577264045538861595056883659236351535037485778735357289410941432914830769877775009106269814848795013245605405502531795641483489790250978261468402168670568659583525688276331791583621369032995073444960537586339823308071182870487746181254741086714429426710903752055344071941346690274659165163673718235302892414671586102415820112081688641468594931691805460521613004388855459617520650643994128583054282489081299527086499598293210485000302727613043585293638860311310789527009137684568746224651362668747940233643295793686857484905203546430021697609639214017491338268681917041236)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [26444831401192772572825719046171864816155282794675971168977709736873255466302946357981490320735060474853216096960075314347590,131516994810661393485959106923977277512615736033644029999986636233672606952836867012808861914992066344,575683852328206625486822066873537457182560969006810073623725897438132269504677385850080026925385807675235,126335341539640238089807824169564957915652766939281384390319739695563386778358998315941760,8478221253777267458082269570810756810703936367151404799452877262395556911232180309455318510845838,8478221256761328360042996932504111329930925242690041778147915493167383921773421301930619840872367,8478221256761328360042996932504111327319552832074735237647703517290462796271611935414980880482276,568964344695357060407025383535243889001263624842522526441701094606658716028177806598502750710824815411173,69453588567984361607837154715905591995349321664276202061741320972449642747594782096732037650155945962,4660955911744365038854351881160417585023571329608585817161209711289480662707098798550032152158510596451581940,38182514092714936693059207801270150153854051692603145374439381427316550129681581766499793968041353666212732715007]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 315302094780305558084256652302943354110004244049169401395845573190990103021151747917251869318712045943363808672864419730063965406478060301483122441247228875638439701941056135722604337513222662284200185768096445257953229482518725189269277814899677298551525562695924763432307489825035179703441632291344519616422868543342474863352274620456562720099671761665738940890384825249593997896374624119838705116626405364771325235108912258637365696226094667885751283398041160694267281832500986224713864539651939267456221776726186355747403514441094365778743847487793046950540271293532205647815000156201969771238289623713298809796337452561706769100026873302101688576028678810859664643745119982143809368623989953115363600185100079533243978037123355752151628256767030522102955463075023319959217904101014630193762122544089636993456038695409061669968893590859946888183704830744330267658724909449508721520964678615537059206238595404494616314387954768943555333101153053993736173861715809320747161155976040098259971485906741633007681528846764368733146586371735803670517319130684248326479120653950394209457660047487174704647430459466833852890848028489168941036004577298893292153665671727899792861394895912287643146891464705223641906597099459270805612466948456062630510650930278003737310501384566014283540164411078405137590407043048639393995583643878309057507154157996737733261767531839407088903892440489790132768339740475159300327698216972192279839724572357969988349403938235238033194930969461024439782545449370731124197457214578324800013236920638293625940929245051878022123053013338690689640866544191323623694947180803580133120519225771866378998761089878754530879526942942786859635610919046955483915393521916007670892266607462474223408989666706528200351735243501884316954626029544203645810977504822934687603456564310798901994183092788583293922073124440347744030994708362584270432997393253491961983777310340781949388468945950434432964008479671139716980131367068656487613917411653797741226919862915847571336951354331582218203958421069805717035012914553400866567201927263633109993166910986878489247730097895615169802217442753180670373531276822466213574287331604255263290171281335752569923591730852606548409222493687200850598398566244334508989486226982672210937630713454743017179673842721873704292757788718199029658964058642190024280827617809788631639322624939125299361059844475714070015842894206863586894940592095929723417324605739726159118432352123207666774882082754647229128189791108514455954050356046815986362271774906453434999322997819317044055431039697387474690652869507170549145748326584974465218097650056697396833175873775326985308969401303951254559718380899593000155082733174419998760973799865725225892230473629171697412096184655516164501615621044975012364661057037927651898266045909948)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [69453588535388801925590827301959955862788156977895387021132425364582124079607885544400824229444042795,1034939118256998090825561148987318277260687601571622953814416933262995946810499503834836090932,69453588510943374834529233171694012877510025036984032119765951039061590065309441102440752516830445634,146525977127231042538583808618966706179886974877767,568956687882545115933132211947087159039478675701463969767904170499162685665972237631221139099287254319178,8807608129509460653778184915987100788795632238189736886368819847257432382117151019590943170871831394584215687,2562385146328095565474676170343705410335530487363788687857793015527684933282910755143112318489193206981182329876488765663,131243521708234492729697030159453005066514161810477421216044922358780060222727414934868368075113218328,1034939117892732834957926325552782194458878607296855130964340222230062844806716811303660405068,32535490875400790880889002970857864,16020937708524718350793094501886353154922094607265238041492956925683723913299168403929403609956780,16020937708524718350803048476780192838375222686204474875414398429420079907638960416233890240381438,690835115964953108457377686755582437148823875161522967069169236013218510212116518267702654400135012525277588398129663]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 38506632120926380836874150030518126689205552853778081119398883683021576041505129022265231236306427152971824658347818353228019319327822158084497177265104895529447606119221782127161622317971064733740845107791908558806452070545912129757244455398132037264358747942098271964018083064646066954613732474362437932738979085891467138929761285357822598425036770940953658688963679478345283560160443523087441622900148482434483555058830961459744489612866542412158038781337113769387525764205854596331090914883378191193258407430949249462852507733891790522612471148298688386852404870091366531966023604070038949624262719262231725023547797537996356851260545756487728214316898635922120677276339306105358230447034954311368859112795371291545692029214416910868533137241710840797269939152719816929732830456778906404750938097156113714880187380525368655527883346019436464914680329888783916216625389995564952169450746238038887865320827786065531798070857181818898224987211982663487076367651367142632268856890869892986522192122216477581018125055785156550265121977603152771258501972992206192695184646296005171987769870707316238008036120966957940800204706800240329149452512738350391217148846267587292547651640677074515063076125936568474331786526383055890518974960490246872364329482197794903880889752871189601274769785357128376230145855638238963380832648076989376936862024814627900281564220791747480156492479664477472754544614373221611421086707842279039944665277197138829058978573236801958916413625973750342010693223188274635350943469137413341441634766602338008211172323523437311385922678706299916729398293031943441828169431253529358111925065252419511810812385963918028330368147746465857872744789236018239582250219722807713567863192772102552089630644834388539638026783205483169326076449679266775823564770660910346414967892961331969901113044876270775360895657001463558999041916794881349812078269823964914249879228066648409323826138584707530077793169447537199316632552953645985240104969759121039401755762626477132256354922107142250524811269773568077798959724997616067474338067885247820341572473850965746943317091616527980480233736980801171219918584851078181121329845028012250734269809904234683195077844223469854371166288603468229648334627215545544169851081810318587872924355685959544381419118507629816825013212234067800787694329154338706448889617328627352321843878043363522206784645823212675592763995223501752095152839539306007775281143059028697604585887207458534951543611020972260445183278132396007136851402676131369723043103117109831997962948705685902135864116181849734450760489905492703664071074736038364789876084396442966821772947351548921138430541568925378951251302878953528652111916700765719808406779772147644056718475777672249733275708339674892773172044035395105303800083704186774282307943334081291163495840290017077462673688828890462429468883180051926656)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [15421794621538115001197242956046691563884758805368347319139048708645920460062354162591,135618089919629541694127087330568225690307342546201267915621222133366264277596514342079450051602662305,126335341539640237206384281906742332499695193762118247314195147268424318548247550034559910,15421802053943064100832994010358167257231618046185534564075595514186228942004847494068,30506001937267399659755852475974588,16020937708525568283276546335679547952486442173491221800054791454110781325991671502776791162012609,69453588510943372405807717485253373739331790436420911020131955968384057485918789774359591232651510723,8478221253777267139380824888336593474039525199758411989762201656296852301926982005785616002958277,69453588510943372405807717485253373739331790436405936839552779795271000209134182004396662717944021958,69453588510943372405807717485253373739331790436420911020131955968384625413199569091007916999633388487,8478221253777267139380824888336593474039525199758411989762201657027098280657102405701596321268680,8478221253777267139380824888336593474039525199758411989762201656215801898929477776004696351294409,69453588510943372405807717485253373739331790436405936839552774344106502648033011428512763132304802762,69453588510943372405807717485253373739331790436420911020131955974366232504058228351190343875786032075,8478221253777267139380824888336593474039525199758411989762201656053463386681538611190967943939020,69453588510943372405807717485253373739331790436405936839552779789953925927097562084986198851791733709,69453588510943372405807717485253373739331790436420911020131955968384057485918788446157989127739524046,69453588510943372405807717485253373739331790436417917864778702279207576339381386826735335882803495888,69453588510943372405807717485253373739331790657124214879422655818687702307379298071791648573225026513,69453588510943372405807717485253373739331790436420911020131955968383976356280375167677895443646366674,126335341539640237206599991099764686096833858548148474210172948205964619900363086734934995,11062503686205093290140650945922930095686763476,5541661620029094420158990075881393986931888808775240174520955006653428845906295323845780585336838945146782677,126335341643400808426636592286680660325273983826307824017178046848493330633027035479524312,2562385144524212913060808333747573621312411079439440757194198099622167151156303132490756612050377037244788417094131762139,126335341539640234997582806475636954754544197957237412099834855638361538649167641012454364,329668746621658108987397322946716910557,127827493551936705148826595230020400038202447453375653206823832532560474362756725425161182,138898899244983489931546925523578309548675022625134621812726301075966751429364442931959432701974528991,16020937708525568283276546446107489501135462772447315596487198693328524880717856385377178742801376,1034939119228465931237128845503816668185886610371261960496269081325643525819758008439580771298,1034939117892732823194700037380035799209913642605813149527470475026951029579049659313445520355,895967350459632627597507647445461313366931204922281798752008372965011773183419969150586678172001035731940,7339764534965310485278782830094771266969352367641486531497202431609906052641204848395660256427475667182011366,7339764534965310485285249974859234560534967473541284020032518963832361816077980598893850402805536816227271655,3723877189607818858133502346216,329669314529125802308349581039601468393,84326733843337401075577005965393463476367143396481958747176761463037779916146237205551843624045957204647413400554,8478115323428706754284028553520007393107546080286430805473827152335528649302668603710044761080811,14274121330313343125339654678985121838117864428,7339764534965777740599490811492695239633038655669067610342633546057937738003182191422396878705337072303064046,204715715824816203021845010916611605489,24989711411647998040291584386450419,126335341539640237206384291780372793124004016567822126476577791257753907717555897669633013,127827493551949370129874168932867304549314632527554233180610318389465308960906023849280502,16554934467505795840930580673836858840597972780934305110745941978511651206884504284219183999337463,69453655358316969601894529224678475414133539447880249553811628637158310533861020726457982206852842488,573444107586028821276325459007499455805985878679345446883298138333322349162274892159516460580278341059577,69453655358323932248858222343049439297485620378035912614096696065515967734218578203568060245976663034,573444107652876194872307118360173836398482050082897083444707172066855884584483137298792712232224373720059,573444107652876194872307118353841456518316320645670545202044552106130182298080918952884875606791624442876,69453655358323932248858222342939011355936971357436956520300263658276749990663852018685459858395874301,19489279868428106719543631594855991080066362584008988888688774797647812802033846699006,568964344695422245558267909217069056039015948848270200526132577837754904791756131530196483771491732800511]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 18092993538485166371476936140021262781241347372490353473636846513942048402639790783537262995888484202579880346846447640837845120167813136083571929837111386318654042315904183975722498711020304201573888534513854353188676209517933893822496111903397730681813712612747551346598253985699719532898558368352831014465783056891056455908471539397226399062373322296917186736311451818697401684889448708847134761544820716931117313148791374573719643114577463190559941693911590331482572243298984068472567452322563297667526777255037903124826239072253221214962600845920813911137500236609825470437054678887530875864100132692816254067806846811906778082532937497660291908557815861250558448597221177262866029019895255820567100229378377147834649827673358613447706692430026502469810726286665720942552136906129070399007575985185676818371540248432857301043386665736531895146857011105800637923428177503363528608098755263103727108840449219324053917219787197708205303910824756346939132122075136152108501242179220298321578318631978194493229436693423419686994106624916564934667263480088751115145175186565689288119477281648258693154148629432982948874974543270337163290492949063136522876464245736332900933609296180833092174719400262103690431408591458578797690628868585236639784949674564203278006316207892386119281144713733006391181580445610861012609540788235564834102327051621653521391839547161784556523534911435514573400967144494876995543421213226897432560661405856610287308452689771326152757693067500691593434620783165560355897231117719870037380783050084200831018657007617233892162337409459661651460565202219463329929612914707286663550351086572266793305499954527730229402447916919319344543131284287775843507005775570548065271970300117291343738345964969915617521898884292164527693898819122872196087256717971796754101377142549344000995561235877928129361310275118350826721877147419956951395342430702195380316336970057660880294913448706971179385435337794419234567020625978246726854547122758482492184849904831558321560577785098805615854438303768508606757664330855596627596389581432788737169885374891176528335670220288874665046297493216204085961017864032211970247151074606781920463085166575878728837393505266973098037170535762153787493984663997301200779556451463507012249332311185800610508814710388875427997561048719509600879289521104569310848722980461864675431243316007179281583070983687821055815352761440006558011200202891997438543726643974068018462727759820234863187573634709021776912760409904373818648679385904329824602517449397304174094753157000933154197673835641723524738320347379590924968911612113059076663806868917580705747293467336554148261602570112459101979308814661476823530673744534001638545330187301902630279993209041560888551998749350501777193637538209946597025122640379534113573349958006395903601163464406165722329101360609014406908227954013857876995499957986339583521481899833375651737246896673350970884924868005368705094664523782677171128293102422891701311993437662435416624034421566187024619584570100169890907924090816645184824536175382536748164794453552841885145496578273559433668306940915346361379694773141145140007758463004)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [1882543288761976882779342032567047809718979767214316131531562454429191069098952184]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 505 s26 17408 (Replay.Compact.unpack 505 17408 266061896271209976577516157558541484745328082737367522456305020693455887350194998720728575288822236155521141496469763486026176253950403813011171452315772401135620098967492144607305915933653385960206827839176405260611493900961098962733539908876086338940958968980178339521254618617184550347511775492998850276188864979411339773876932101987770455287674111010000545999731967353656219454901316378345978093429796068190564168973386885091659596248716229935608369258929066653148034304053020885709121170042508266714379477654472067651565312014410308160982587752714306930437980794623200163969829980537211753875650436009702164408872286528925365388471786590604029637175022359293028435114818079522291925937066669040667843270726633787415551777412162156596628340547379275663753447975275789119929291611921310763508518219529479551599808765955909003979134844502868162624409709271382742347518698563126351927365287238599281412038554449056591951533110857154744321824989320942368966852249517266273036580861139581974250376399904804807135448481910464959846806175681775364478951323893537410241852226199781595439393837643356570776629790528785677403296932852323310850930977299100672559853917300055509122880036219120035332927264439161926450026250355043274078428790331430841158211173437255482890307267640630894477660072892928628476090661286778823296474580163853011372876201172340235278564360399372557172568753212660575025585025061466200916512457843814284886343383278488590784047115311628749611779773884599068479372248994879416123022763996199816245123738889783143065951148957281308332229507980473135596145098010799842849899258752739228614289679535193169938776247902733416942610471651537582804318905839597623274662974483259295217489157657688199776900285625665048656354370834641192792915957355914470784573935556290046461393011189143444228673871270132179539595290843597816393109807902429863587954671762349975466041696737809874031209480156532835916739794965458754154270155591995469890534958534872255980341717924405039768109592575478599802847150869930257607088821639545263721044917162119895083205596410881400869746844308912384553210506326695825531250060498927406943414862388375342642916542097274324793134009543012405380890954362301223216860892935690867261106866907615507143008463304559964007292018231068148273165727880459491276576225958496032249057998205535021866677378924537530381170443103955695367421233695718004043025910603052940210514042184790045366728022855672589990184405726015469803495438571797466590786199616829403051226191999246164201923293597429580383290527247769997050520838499441792916594361995540491352668541153004523007537702705007248299869390909496185792055328556371680811462694553579852619810875633126929939964506118846776073187792673207553338628456824974806606224902186985531871717967858272955109424854809416807414271500764939759397686400715152161817098064109772302192089544379560530681352317771738331552855518973715009860981181229348939001189964959396016500229566965943658886994893951852250468073934614)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566525367594646634385749453036418888546917187544599603804198169599778488328 := by
  have h := step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))))))))))))) 17912
  rw [show get s27 17912 = 32566525367594646634385749453036418888546917187544599603804198169599778488328 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566525367594646634385749453036418888546917187544599603804198169599778488328)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = true)
    (b22 : f 22 = true)
    (b36 : f 36 = false)
    (b38 : f 38 = false)
    (b49 : f 49 = true)
    (b56 : f 56 = false)
    (b61 : f 61 = true)
    (b62 : f 62 = false)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566525367594646634385749453036418888546917187544599603804198169599778488328 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566525367594646634385749453036418888546917187544599603804198169599778488328 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=41 ∨ z.val=45 ∨ z.val=72 ∨ z.val=76 ∨ z.val=99 ∨ z.val=112 ∨ z.val=123 ∨ z.val=124 ∨ z.val=127 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=173 ∨ z.val=225 ∨ z.val=227 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b36,b38,b49,b56,b61,b62,b63,b65,b76,b77,b86,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have b20 : total t p u 20 = true := by
    have eq : total t p u 20 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact eq.mpr (j4.mpr trivial)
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
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b56 : total t p u 56 = false := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j7.mp (eq.mp z))
  have b61 : total t p u 61 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 0) (portPin (p:=p) (d:=u) (t:=t) hp 60 0 (incl (by decide)) (by decide))
  have b62 : total t p u 62 = false := by
    have eq : total t p u 62 = true ↔ (∃ i, q i = (fun h : Fin 6 => (61 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 61 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 61 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j9.mp (eq.mp z))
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
  have b112 : total t p u 112 = true := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j5.mpr trivial)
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
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b36 b38 b49 b56 b61 b62 b63 b65 b76 b77 b86 b112 b113 b125 b127
