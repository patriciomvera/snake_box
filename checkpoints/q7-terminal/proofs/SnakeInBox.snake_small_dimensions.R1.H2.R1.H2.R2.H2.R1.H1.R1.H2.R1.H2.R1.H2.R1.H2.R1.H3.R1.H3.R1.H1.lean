import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1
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

theorem bLLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))) (.fork (.fork (leaf 4301323) (leaf 4309251)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4374787) (leaf 4399639)) (.fork (leaf 11545476112387) (.fork (leaf 643768717489364360317315907589) (leaf 4227333)))) (.fork (.fork (leaf 4243717) (.fork (leaf 4342021) (leaf 21441080778755))) (.fork (leaf 39033266823171) (.fork (leaf 21441483431939) (leaf 22541129293831))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 40133315338247) (leaf 22541666164743)) (.fork (leaf 40134925950983) (.fork (leaf 22541129293829) (leaf 40133315338245)))) (.fork (.fork (leaf 22541666164741) (.fork (leaf 40134925950981) (leaf 22541666230281))) (.fork (leaf 40134926016521) (.fork (leaf 40134926082057) (leaf 653673446876986924340606976004))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 8, 12, 36, 68] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 57729259741193) (leaf 4227337)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))) (.fork (.fork (leaf 41233498071043) (.fork (leaf 24740152582149) (leaf 24740957921293))) (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 43432789811215) (leaf 43433863553039)) (.fork (leaf 668530540958600925356459376646) (.fork (leaf 668530540958528860065840054278) (leaf 44535522664463)))) (.fork (.fork (leaf 61028197326863) (leaf 4260111)) (.fork (leaf 4342031) (.fork (leaf 44531361898509) (leaf 18143082831881))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 44531361898505) (leaf 44532435656719)) (.fork (leaf 79716807745551) (.fork (leaf 79720028971023) (leaf 18143082815497)))) (.fork (.fork (leaf 44532435656717) (.fork (leaf 44532435656713) (leaf 79716807745545))) (.fork (leaf 79720028971017) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 40] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 40, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [6, 16, 40] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)) (.fork (leaf 673482905652376172523805573128) (.fork (leaf 673482904471784551806394269704) (leaf 673463561658670717739598970888)))) (.fork (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881))) (.fork (leaf 4342033) (.fork (leaf 46732801155093) (leaf 46731190509573))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 42] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 46732801122309) (leaf 683387635040034771392100712452)) (.fork (leaf 64327134912533) (.fork (leaf 4276501) (leaf 4325653)))) (.fork (.fork (leaf 4342037) (.fork (leaf 688339998553290462583100424198) (leaf 4276503))) (.fork (leaf 4342039) (.fork (leaf 84114854322199) (leaf 84114854322197))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 76] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 84118612418581) (leaf 48930482233353)) (.fork (leaf 84118612484121) (.fork (leaf 35737953378329) (leaf 85214231765019)))) (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4210971)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 44, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 44] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 44, 76] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18143888236565) (leaf 51129505521691)) (.fork (leaf 15944730714125) (.fork (leaf 51129237069845) (leaf 703197093815532109814848192524)))) (.fork (.fork (leaf 18144022454287) (.fork (leaf 34636831121435) (leaf 52228882915351))) (.fork (leaf 34636696870927) (.fork (leaf 35736342749209) (leaf 35736342749201))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 6] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18143888220177) (leaf 35736342732825)) (.fork (leaf 35736342732817) (.fork (leaf 35736342700049) (leaf 713101823203226734181224775704)))) (.fork (.fork (leaf 713101823203087120943374598160) (.fork (leaf 4227361) (leaf 4260129))) (.fork (leaf 4292897) (.fork (leaf 4342049) (leaf 54428308889603))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 54429248413699) (.fork (leaf 29140078370853) (leaf 24741763391493)))) (.fork (.fork (leaf 55528357437477) (.fork (leaf 29140078338053) (leaf 30239724216359))) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 56628540153895) (leaf 56627600613383)) (.fork (leaf 727958917284696619459446849542) (.fork (leaf 31339772715047) (leaf 4260135)))) (.fork (.fork (leaf 4358439) (leaf 31338833174537)) (.fork (leaf 57728185999399) (.fork (leaf 57727112241161) (leaf 57728185999369))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 28, 4] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 28, 52] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 4, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [28, 4, 52] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256)) (.fork (leaf 732911281978543928618877485064) (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)))) (.fork (.fork (leaf 732911280207620468745741565960) (.fork (leaf 66527500378153) (leaf 4227369))) (.fork (leaf 4276521) (.fork (leaf 4358441) (leaf 4374825))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [20, 28, 52, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 58827026571307) (leaf 737863646672391243276268879882)) (.fork (leaf 4358443) (.fork (leaf 95111044505643) (leaf 95110776053797)))) (.fork (.fork (leaf 95111849812011) (.fork (leaf 95110776053773) (leaf 95115071037483))) (.fork (leaf 95111044505637) (.fork (leaf 95111849844781) (leaf 95111044505613))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95115071070253) (leaf 95111849812005)) (.fork (leaf 95110776004621) (.fork (leaf 95115071037477) (leaf 95111849811981)))) (.fork (.fork (leaf 95115071168557) (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052))) (.fork (leaf 4358445) (.fork (leaf 25841409253391) (leaf 61027123585067))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 34637770711055) (leaf 61027123585063)) (.fork (leaf 61026049777679) (.fork (leaf 96214716899367) (leaf 747768376060085867642511212558)))) (.fork (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)) (.fork (leaf 747768376060022817247728025614) (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 55] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 747749031476021552104815771662) (leaf 69826437963823)) (.fork (leaf 4210991) (.fork (leaf 4358447) (leaf 26941189365801)))) (.fork (.fork (leaf 35737416622125) (.fork (leaf 26941189365777) (leaf 62125695688749))) (.fork (leaf 35737416605737) (.fork (leaf 26941055115281) (leaf 62125695672361))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [23, 31, 55, 63] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35737416605713) (leaf 62126769446957)) (.fork (leaf 62125695672337) (.fork (leaf 32439284441139) (leaf 63225610018867)))) (.fork (.fork (leaf 757673105447744466510940487698) (.fork (leaf 757673105447744465411428859922) (leaf 4276531))) (.fork (leaf 4374835) (.fork (leaf 99509627953173) (leaf 99513654517813))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [26, 29, 17, 9, 57, 89] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141573763470884896788)) (.fork (leaf 762625470141591779518863261716) (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)))) (.fork (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4358453))) (.fork (leaf 65425170161715) (.fork (leaf 767577834835439090877182820374) (leaf 767577834835439091427274178582))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 59] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 767577834835439091427274276902) (leaf 35738356228151)) (.fork (leaf 35737953558581) (.fork (leaf 31339772813353) (leaf 66524279136309)))) (.fork (.fork (leaf 35737953558569) (leaf 66524816023607)) (.fork (leaf 31339772715033) (.fork (leaf 66524279136297) (leaf 66524279136281))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 66524816023605) (.fork (leaf 31339638497305) (leaf 66524279119913)))) (.fork (.fork (leaf 66524279119897) (.fork (leaf 35737953443865) (leaf 66524816023593))) (.fork (leaf 66524816023577) (.fork (leaf 66524279021593) (leaf 772530199529286403885239795736))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 60] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [20, 12, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32, 12, 60, 92] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4325689) (leaf 34638576115739)) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 35738222026797)))) (.fork (.fork (leaf 33539064504365) (.fork (leaf 35738221977645) (leaf 35738221912093))) (.fork (leaf 68723839311917) (.fork (leaf 33538661785629) (leaf 68723570810925))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 25, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68723570745373) (leaf 69823350956091)) (.fork (leaf 35738356211759) (.fork (leaf 69823350956087) (leaf 69823350956079)))) (.fork (.fork (leaf 69823350956063) (.fork (leaf 69823216705583) (leaf 69823216672815))) (.fork (leaf 69823216607263) (.fork (leaf 70927023349823) (leaf 35738356228129))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 23, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35738222010401) (leaf 70922862567481)) (.fork (leaf 70922862534689) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)))) (.fork (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)) (.fork (leaf 792339658304644129070137147440) (.fork (leaf 792339655980340863884071403552) (leaf 4227393))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [28, 16, 64] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4358465) (.fork (leaf 4374849) (leaf 4399639)))) (.fork (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))) (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 802244386511814693860875452420))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 38, 42, 50, 2, 98] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 802244385921482852506127581188) (leaf 48933972287557)) (.fork (leaf 4243781) (.fork (leaf 4391237) (leaf 47834058006599)))) (.fork (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 807196751205662006868798095366))) (.fork (leaf 807196751205662003570263212038) (.fork (leaf 807196751205625974773244248070) (leaf 44535523123271))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 48934106505287) (leaf 4260167)) (.fork (leaf 4342087) (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)))) (.fork (.fork (leaf 812149115899509316028228730888) (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208))) (.fork (leaf 62129454063689) (.fork (leaf 66527500640329) (leaf 4276553))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 4 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4309321) (leaf 817101480593356629586108497930)) (.fork (leaf 4309323) (.fork (leaf 4342091) (leaf 4391243)))) (.fork (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590)) (.fork (leaf 827006209981051255601953849358) (.fork (leaf 827006209981051255601953849414) (leaf 62129856716879))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 62127843434569) (leaf 44535523123217)) (.fork (leaf 62127843434513) (.fork (leaf 62127843385361) (leaf 831958574084535202057401466896)))) (.fork (.fork (leaf 4227409) (.fork (leaf 4292945) (leaf 63227757764691))) (.fork (leaf 48934106603603) (.fork (leaf 64327672045651) (leaf 64327135158341))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 8, 104] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 57] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 34, 58] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 64327135158293) (leaf 51133264076869)) (.fork (leaf 51133264076821) (.fork (leaf 48933972254741) (leaf 841863304062557166928214392852)))) (.fork (.fork (leaf 841863304062557166928214507540) (.fork (leaf 841863303177095435342177665044) (leaf 841863304062557166928214507588))) (.fork (leaf 66528305946709) (.fork (leaf 52232641470535) (leaf 65426781003847))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 58, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 10] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [44, 34, 10] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 35, 59] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 47834326425623) (leaf 846815668756404478286534066198)) (.fork (leaf 846815668756404478836625424406) (.fork (leaf 846815668756377456688769843222) (leaf 846815668756404478836625522758)))) (.fork (.fork (leaf 846786653651262990050518417430) (.fork (leaf 66528440164439) (leaf 48934106603593))) (.fork (leaf 66526426882133) (.fork (leaf 48934106603545) (leaf 66526426882121))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 35, 11] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 11] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66526426865737) (leaf 48933972287513)) (.fork (leaf 66526426865689) (.fork (leaf 66526426767385) (leaf 851768032564776548909739212824)))) (.fork (.fork (leaf 4325721) (leaf 67626206978075)) (.fork (leaf 67626341195803) (.fork (leaf 67626072629275) (leaf 68725718556701))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69825364451415) (leaf 69825364418639)) (.fork (leaf 69825364418591) (.fork (leaf 4366867) (leaf 124801482793059)))) (.fork (.fork (leaf 124801751244899) (.fork (leaf 124802288115811) (leaf 876496006111077417330701516834))) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4391267) (.fork (leaf 64328745918563) (leaf 881482221023039860632889884708)))) (.fork (.fork (leaf 4358501) (.fork (leaf 57731273482279) (leaf 61029808365607))) (.fork (leaf 65427854876711) (.fork (leaf 886434585716887172541300916262) (leaf 4358503))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 50 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 62129454243913) (leaf 62129454243881)) (.fork (leaf 66527500754985) (.fork (leaf 57731273269289) (leaf 62129454227497)))) (.fork (.fork (leaf 66527500738601) (.fork (leaf 57731139051561) (leaf 66528037642313))) (.fork (leaf 66528037642281) (.fork (leaf 62129453998121) (leaf 66527500509225))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 67627146567755) (leaf 62129722712109)) (.fork (leaf 62129722662957) (.fork (leaf 68727060930605) (leaf 68726792429613)))) (.fork (.fork (leaf 901291679798411096616602468428) (leaf 4358509)) (.fork (leaf 69826572574827) (.fork (leaf 62129856929871) (leaf 62129856929839))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 53 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69826572574823) (leaf 69826572574799)) (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 69826438324271)))) (.fork (.fork (leaf 69826438291503) (.fork (leaf 69826438094895) (leaf 70927023743087))) (.fork (leaf 70926084202601) (.fork (leaf 70926084186217) (leaf 70926084153425))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 23] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 40] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112)) (.fork (leaf 911196409186092210184163819568) (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176)))) (.fork (.fork (leaf 911196409186092210184164016208) (.fork (leaf 4227441) (leaf 4260209))) (.fork (leaf 4292977) (.fork (leaf 4334095) (leaf 4358513))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4391281) (leaf 65428794531939)) (.fork (leaf 67627683438643) (.fork (leaf 68727597867123) (leaf 66528306159701)))) (.fork (.fork (leaf 66528306159669) (.fork (leaf 64329148440629) (leaf 68727597867109))) (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66528306044981) (leaf 66528305913909)) (.fork (leaf 68727329169461) (.fork (leaf 921101138278652443468940214324) (leaf 4325749)))) (.fork (.fork (leaf 69827109511283) (leaf 66528440377431)) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 26, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 3 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66528440279127) (leaf 69826975260727)) (.fork (leaf 70927023808631) (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)))) (.fork (.fork (leaf 931005867408065628105368862776) (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104))) (.fork (leaf 931005867666333557036501762136) (.fork (leaf 4227449) (leaf 4260217))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 27] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [59, 60, 63, 64] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4276601) (leaf 4301323)) (.fork (leaf 4391289) (.fork (leaf 69827377979507) (leaf 69827377979499)))) (.fork (.fork (leaf 69827377979483) (.fork (leaf 69827377979451) (leaf 137997233135739))) (.fork (leaf 137997098901619) (.fork (leaf 137997098901611) (leaf 137997098901595))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 137997098901563) (leaf 69827243696219)) (.fork (leaf 69827243696187) (.fork (leaf 137997233119347) (leaf 69827243630683)))) (.fork (.fork (leaf 69827243630651) (.fork (leaf 137997233119339) (leaf 137997233119323))) (.fork (leaf 137997233119291) (.fork (leaf 70927023841403) (leaf 940910596906454227163330347068))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 45] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 63, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4243837) (leaf 4268551)) (.fork (leaf 4292989) (.fork (leaf 4358525) (leaf 70927023824991)))) (.fork (.fork (leaf 70927023595583) (leaf 69827243728959)) (.fork (leaf 69827243663423) (.fork (leaf 69826975227967) (leaf 69826975096895))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 47, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 55, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 47, 31] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 945862961526514563876414799934) (leaf 4235779)) (.fork (leaf 70927023841401) (.fork (leaf 70927023841393) (leaf 70927023841345)))) (.fork (.fork (leaf 70927023808625) (.fork (leaf 70927023808577) (leaf 70927023743041))) (.fork (leaf 70926889590897) (.fork (leaf 70926889590849) (leaf 70926889525313))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 70926621089857) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (leaf 4473219) (.fork (leaf 4505987) (leaf 4538755))) (.fork (leaf 4571523) (.fork (leaf 4596271) (leaf 108311090339971))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 960700713901814876047806603268) (leaf 4424069)) (.fork (leaf 4473221) (.fork (leaf 78624276406403) (leaf 83022322917507)))) (.fork (.fork (leaf 109410601984131) (.fork (leaf 109411004637315) (leaf 109412615250051))) (.fork (leaf 965653078595662189055595044870) (.fork (leaf 4407687) (leaf 4505991))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4538759) (leaf 4571527)) (.fork (leaf 84122371432583) (.fork (leaf 110510650499207) (leaf 110511187370119)))) (.fork (.fork (leaf 84122371432581) (leaf 110510650499205)) (.fork (leaf 110511187370117) (.fork (leaf 110511187435657) (leaf 88520954880137))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 119310501748873) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003)))) (.fork (.fork (leaf 95117487743109) (.fork (leaf 95118293082253) (leaf 112711552868493))) (.fork (leaf 112711552835717) (.fork (leaf 112711552966797) (leaf 96216999387271))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 113809185431687) (leaf 96217938927759)) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 113810124955783)))) (.fork (.fork (leaf 113811198697607) (.fork (leaf 985462537371051437238592258062) (leaf 985462536780692576485103419406))) (.fork (leaf 985452865374135659451705769998) (.fork (leaf 131405532487823) (leaf 4456847))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 103] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4489615) (leaf 88520417992841)) (.fork (leaf 88520417943569) (.fork (leaf 97317584773137) (leaf 990414902064898750246514917392)))) (.fork (.fork (leaf 990414902064898750246649135120) (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288))) (.fork (leaf 990414901474535384244131266576) (.fork (leaf 990414902064898750246649168008) (leaf 4538769))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [80, 88, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4571537) (leaf 86321931657349)) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661)))) (.fork (.fork (leaf 117110136316053) (leaf 1000319631452557347465475424276)) (.fork (leaf 101716973527189) (.fork (leaf 4522389) (leaf 100615985504407))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 78, 66, 90, 106, 10] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 90, 92] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (.fork (leaf 101717107744919) (leaf 88520954929301)))) (.fork (.fork (leaf 88520954929289) (.fork (leaf 119307817394327) (leaf 88520954912905))) (.fork (leaf 119307817394325) (.fork (leaf 88520954912793) (leaf 119307280490633))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 91, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 108] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 68, 108] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 84122639867929) (leaf 119307280490521)) (.fork (leaf 119307817394313) (.fork (leaf 119309428072601) (leaf 1010224360840251973481186525208)))) (.fork (.fork (leaf 1010224360840251973481320742936) (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240))) (.fork (leaf 1010224359954776731096469012504) (.fork (leaf 1010214688548219814063071363096) (leaf 106115288539289))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 68, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 108, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [80, 68, 108] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [80, 92, 108] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 92, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4473241) (leaf 86322065793051)) (.fork (leaf 120407194820635) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)))) (.fork (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))) (.fork (leaf 4538779) (.fork (leaf 4571547) (leaf 88521223397525))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 121506840682651) (leaf 1020129090227928585098253926428)) (.fork (leaf 4489629) (.fork (leaf 88521357615247) (leaf 105014166282395)))) (.fork (.fork (leaf 105014032031887) (leaf 122608365592731)) (.fork (leaf 1025081454921766890906921844766) (.fork (leaf 88521357598865) (leaf 106113677910169))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 88521223381137) (leaf 106113677893785)) (.fork (leaf 106113677861009) (.fork (leaf 1030033819615609698666218127392) (leaf 4424097)))) (.fork (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))) (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 100617059360903))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 127005875364007) (leaf 1044890912811712427400822308902)) (.fork (leaf 105015642808487) (.fork (leaf 4456871) (leaf 102816082665643)))) (.fork (.fork (leaf 129204361732267) (.fork (leaf 1054795642494563965795006758954) (leaf 4489643))) (.fork (leaf 4555179) (.fork (leaf 97318390292525) (leaf 95119232770093))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 67, 115, 19] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 103915460059181) (leaf 95119232573485)) (.fork (leaf 130303739125805) (.fork (leaf 97318390243373) (leaf 103915728511021)))) (.fork (.fork (leaf 97318390046765) (.fork (leaf 130304007577645) (leaf 103915460010029))) (.fork (leaf 95118829920301) (.fork (leaf 130303739076653) (leaf 103915459813421))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 130304812884013) (leaf 130303738880045)) (.fork (leaf 1059748007188411278803332268172) (.fork (leaf 4555181) (leaf 131404458746027)))) (.fork (.fork (leaf 131403384971407) (.fork (leaf 105015105871919) (leaf 131404458745999))) (.fork (leaf 131404458745903) (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 119] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)) (.fork (leaf 1064700371882249584611865968686) (.fork (leaf 1064685864255900868649226977326) (leaf 4489647)))) (.fork (.fork (leaf 106114751783085) (.fork (leaf 97318524526737) (leaf 132503030849709))) (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 132503030833297))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 102816619602099) (leaf 133602945179827)) (.fork (leaf 101717107974323) (.fork (leaf 134702322327605) (leaf 1079557465668652625654730358836)))) (.fork (.fork (leaf 1079557465668639113206580805684) (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932))) (.fork (leaf 1079557465668652625655670014004) (.fork (leaf 4473269) (leaf 105015642841239))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 75] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 135802505322675) (leaf 135802505322647)) (.fork (leaf 1084509830362486425114991837238) (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830141125496230477217846)))) (.fork (.fork (leaf 1084509830362490931464203583542) (.fork (leaf 1084509830362490931464203714614) (leaf 1084492905179650891422031331382))) (.fork (leaf 106115691389111) (.fork (leaf 136905775063223) (leaf 106115288719541))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 75, 123] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 123, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 101717107974297) (leaf 136901614297269)) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 136901614297241)))) (.fork (.fork (leaf 106115288703129) (leaf 136902151184565)) (.fork (leaf 136901614280857) (.fork (leaf 136902151184537) (leaf 138001528610971))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106115557187757) (leaf 106115557138605)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 103915996946589)))) (.fork (.fork (leaf 139100905971885) (.fork (leaf 106115691405495) (leaf 106115691405487))) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 106115691307167))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 105015911309487) (leaf 105015642808479)) (.fork (leaf 106115691323553) (.fork (leaf 141300197744801) (leaf 141300197728417)))) (.fork (.fork (leaf 141300197695649) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224))) (.fork (leaf 1109271653573455062323789299776) (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 88, 80] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 80, 128] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 4489665)) (.fork (leaf 4571585) (.fork (leaf 4596271) (leaf 124807791796355)))) (.fork (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451))) (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 117111747289221) (leaf 1119166712108022117865006071876)) (.fork (leaf 114912724066501) (.fork (leaf 121510330736837) (leaf 4424133)))) (.fork (.fork (leaf 4473285) (leaf 4538821)) (.fork (leaf 4587973) (.fork (leaf 118211393167559) (leaf 127007486189767))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 113812943986823) (leaf 1124119076801887445271303995462)) (.fork (leaf 114912858284231) (.fork (leaf 4587975) (leaf 128106595131529)))) (.fork (.fork (leaf 128107132035209) (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520))) (.fork (leaf 1129071441495703231432567619656) (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [104, 116, 68] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1129071441495734758279361364040) (leaf 132506789224649)) (.fork (leaf 136904835801289) (.fork (leaf 4473289) (leaf 4506057)))) (.fork (.fork (leaf 120410416455883) (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682))) (.fork (leaf 114912858317003) (.fork (leaf 4440523) (leaf 4489675))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4538827) (leaf 4587979)) (.fork (leaf 1138976170883411369896294056012) (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)))) (.fork (.fork (leaf 1138976170440675999679115264076) (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948))) (.fork (leaf 131405532717255) (.fork (leaf 131406606491851) (leaf 131405532717199))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 119] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 119, 71] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 131406606491847) (leaf 1143928535577249675704961974350)) (.fork (leaf 1143928535577249675705230409806) (.fork (leaf 1143928535060736335292688089166) (leaf 1143923699357457876775989264462)))) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 132507191877839)) (.fork (leaf 114912858317001) (.fork (leaf 132505178595533) (leaf 114912858316945))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 119] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132505178595529) (leaf 114912858284177)) (.fork (leaf 132505178595473) (.fork (leaf 132505178579145) (leaf 114912724066449)))) (.fork (.fork (leaf 132505178579089) (.fork (leaf 132505178546321) (leaf 120410953392339))) (.fork (leaf 1153833264669805403740172337234) (.fork (leaf 1153833264669796396540917596242) (leaf 4522451))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4587987) (leaf 121510330671189)) (.fork (leaf 134704470204565) (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629216065251710269030484)))) (.fork (.fork (leaf 1158785629363652716749034520660) (.fork (leaf 4473301) (leaf 118211661586583))) (.fork (leaf 135804116164695) (.fork (leaf 135804653068375) (leaf 1163730740281207899548793618518))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [98, 122, 74] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 75] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [105, 123, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136905775325399) (leaf 136903762043093)) (.fork (leaf 119311441764505) (.fork (leaf 136903762043081) (leaf 119311441666201)))) (.fork (.fork (leaf 136903762043033) (.fork (leaf 136903762026697) (leaf 119311307448473))) (.fork (leaf 136903762026649) (.fork (leaf 136903761928345) (leaf 121510733373595))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 138003407790235) (.fork (leaf 121510733455565) (leaf 139103053766869)))) (.fork (.fork (leaf 139103053766861) (leaf 139103053717709)) (.fork (leaf 121510330736797) (.fork (leaf 139103053717661) (leaf 139103053652125))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 126] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1178595087991454503742496538716) (leaf 4424157)) (.fork (leaf 122609976598687) (.fork (leaf 1183547452611514839356069363806) (leaf 4456927)))) (.fork (.fork (leaf 4587999) (.fork (leaf 4563499) (leaf 129207986053219))) (.fork (leaf 129208120270947) (.fork (leaf 133606435217507) (leaf 1193447346517305449837751713954))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235)))) (.fork (.fork (leaf 4588003) (.fork (leaf 134705812644067) (leaf 128108474425541))) (.fork (leaf 128108474425509) (.fork (leaf 1198399711211152762293703704676) (leaf 4588005))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 82] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 131407277777123) (leaf 135805324288227)) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411)))) (.fork (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703))) (.fork (leaf 1203352075904991068102371623014) (.fork (leaf 4456935) (leaf 136905372803303))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 50 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132506789404873) (leaf 132506789404841)) (.fork (leaf 136904835915977) (.fork (leaf 136905372803301) (leaf 132506789388489)))) (.fork (.fork (leaf 132506789388457) (leaf 136904835899593)) (.fork (leaf 136905372803273) (.fork (leaf 1208304440340565946931072008296) (leaf 1208304440598833875863278518376))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 141303956250857) (leaf 4424169)) (.fork (leaf 4506089) (.fork (leaf 4588009) (leaf 138004750229731)))) (.fork (.fork (leaf 131407411962059) (.fork (leaf 138004481728715) (leaf 132507057873069))) (.fork (leaf 130307900154029) (.fork (leaf 132507057823917) (leaf 139104396091565))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132507057627309) (leaf 130307497500845)) (.fork (leaf 139104127393965) (.fork (leaf 132507192090831) (leaf 132507192090799)))) (.fork (.fork (leaf 132507192058063) (.fork (leaf 132507192058031) (leaf 132507191861423))) (.fork (leaf 131407411798191) (.fork (leaf 131407143362735) (leaf 1223161534422098876556561989742))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 103, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1223161534459014884902751813742) (leaf 4456943)) (.fork (leaf 4489711) (.fork (leaf 4588015) (leaf 132507192074417)))) (.fork (.fork (leaf 1228113899115946189564484649072) (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616))) (.fork (leaf 1228109365533442170262822191216) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 87, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 88] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4424177) (leaf 4530727)) (.fork (leaf 4555249) (.fork (leaf 135806129692899) (leaf 138005152948451)))) (.fork (.fork (leaf 138005287166179) (leaf 138005018599635)) (.fork (leaf 138005018599603) (.fork (leaf 133605898215603) (leaf 139104933028083))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [113, 105, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136905641320661) (leaf 136905641320629)) (.fork (leaf 139104664576213) (.fork (leaf 139104664576181) (leaf 139104933028069)))) (.fork (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973))) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461525))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 114] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 106] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139104664330421) (leaf 141304224751861)) (.fork (leaf 136905775538391) (.fork (leaf 136905775538359) (leaf 136905775440055)))) (.fork (.fork (leaf 136905775308983) (.fork (leaf 135805995245751) (leaf 135805189939383))) (.fork (leaf 1242968575345848894931856703606) (.fork (leaf 4588023) (leaf 136905775456473))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [122, 124, 126, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 107, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928)) (.fork (leaf 1247918824308831417896466317432) (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)))) (.fork (.fork (leaf 1247920940039705221737177874552) (.fork (leaf 4497955) (leaf 4522489))) (.fork (leaf 4588025) (.fork (leaf 139105067229403) (leaf 139105067229371))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139105067229307) (leaf 139105067163867)) (.fork (leaf 139105067163771) (.fork (leaf 139105067032699) (leaf 139105066770555)))) (.fork (.fork (leaf 141304224768245) (leaf 139105067245789)) (.fork (leaf 1257824460501553204927940493436) (.fork (leaf 4465183) (leaf 4489725))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4522493) (leaf 4432411)) (.fork (leaf 141304224751857) (.fork (leaf 141304224751809) (leaf 141304224686273)))) (.fork (.fork (leaf 141303956250817) (.fork (leaf 1267728283084202655529647472768) (leaf 1267728283084220674326203465856))) (.fork (leaf 1267728283084220674327277469824) (.fork (leaf 4489729) (leaf 4555265))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (.fork (leaf 1155085) (leaf 1171471)))) (.fork (.fork (leaf 1220629) (.fork (leaf 1237015) (leaf 1286173))) (.fork (leaf 1302559) (.fork (leaf 1318945) (leaf 1351717))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 3 (by decide)),⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 9 (by decide)),⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 13 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 14 (by decide)),⟨(Wedge.Fifth.gone h fit 15 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1368103) (leaf 1384489)) (.fork (leaf 1400875) (.fork (leaf 1515577) (leaf 1548349)))) (.fork (.fork (leaf 1564735) (.fork (leaf 1581121) (leaf 1613893))) (.fork (leaf 1630279) (.fork (leaf 1646665) (leaf 1663051))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 19 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 20 (by decide)),⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 30 (by decide)),⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 34 (by decide)),⟨(Wedge.Fifth.gone h fit 35 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1695823) (leaf 1712209)) (.fork (leaf 1728595) (.fork (leaf 1777753) (leaf 1810525)))) (.fork (.fork (leaf 1826911) (leaf 1876069)) (.fork (leaf 1892455) (.fork (leaf 1908841) (leaf 1925227))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 38 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 40 (by decide)),⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 49 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 50 (by decide)),⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 52 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1941613) (leaf 1957999)) (.fork (leaf 1974385) (.fork (leaf 1990771) (leaf 2007157)))) (.fork (.fork (leaf 2023543) (.fork (leaf 2039929) (leaf 2072701))) (.fork (leaf 2105473) (.fork (leaf 84122370514961) (leaf 96216998600721))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 53 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 55 (by decide)),⟨(Wedge.Fifth.gone h fit 56 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 58 (by decide)),⟨(Wedge.Fifth.gone h fit 59 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 63 (by decide)),⟨(uniqueC h sub rfl (by decide) 7 11 (by decide)),(uniqueC h sub rfl (by decide) 7 22 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 137998441078801) (leaf 98416558759961)) (.fork (leaf 98418035154991) (.fork (leaf 99517546799151) (leaf 117110135758901)))) (.fork (.fork (leaf 138000991215671) (.fork (leaf 138003004481621) (leaf 138003138699351))) (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 11677319179))))) :=
  ⟨⟨⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),(uniqueC h sub rfl (by decide) 11 24 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 22 24 (by decide)),⟨(uniqueC h sub rfl (by decide) 22 25 (by decide)),(uniqueC h sub rfl (by decide) 25 41 (by decide))⟩⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 26 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 41 60 (by decide)),(uniqueC h sub rfl (by decide) 42 60 (by decide))⟩⟩,⟨(jointC h 4 0 7 0 (by decide)),⟨(jointC h 4 1 7 0 (by decide)),(jointC h 4 0 22 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 16107044875) (.fork (leaf 123154966773776) (leaf 15033589856)))) (.fork (.fork (leaf 12886237248) (.fork (leaf 15033172003) (leaf 15033720928))) (.fork (leaf 16643981347) (.fork (leaf 105564793733166) (leaf 123156980039726))))) :=
  ⟨⟨⟨(jointC h 4 0 47 0 (by decide)),(jointC h 4 1 47 0 (by decide))⟩,⟨(jointC h 4 0 55 0 (by decide)),⟨(jointC h 7 0 47 0 (by decide)),(jointC h 8 1 47 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 1 31 0 (by decide)),⟨(jointC h 16 0 47 0 (by decide)),(jointC h 16 1 47 0 (by decide))⟩⟩,⟨(jointC h 16 0 59 0 (by decide)),⟨(jointC h 22 0 31 0 (by decide)),(jointC h 22 0 47 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136351119769646) (leaf 105565196386356)) (.fork (leaf 123157382692916) (.fork (leaf 123157516910646) (leaf 13087801408)))) (.fork (.fork (leaf 123158187999296) (leaf 131954281152576)) (.fork (leaf 136352327729216) (.fork (leaf 15033172035) (leaf 15033983072))))) :=
  ⟨⟨⟨(jointC h 22 0 59 0 (by decide)),(jointC h 25 0 31 0 (by decide))⟩,⟨(jointC h 25 0 47 0 (by decide)),⟨(jointC h 26 0 47 0 (by decide)),(jointC h 31 0 32 1 (by decide))⟩⟩⟩,⟨⟨(jointC h 31 0 47 0 (by decide)),(jointC h 31 0 55 0 (by decide))⟩,⟨(jointC h 31 0 59 0 (by decide)),⟨(jointC h 32 0 47 0 (by decide)),(jointC h 32 1 47 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123158724870216) (leaf 123158993305676)) (.fork (leaf 123159127523406) (.fork (leaf 123159530176596) (leaf 123159664394326)))) (.fork (.fork (leaf 131956428636256) (.fork (leaf 136354475212896) (leaf 138553498501216))) (.fork (leaf 2236427) (.fork (leaf 2433035) (leaf 2482187))))) :=
  ⟨⟨⟨(jointC h 35 0 47 0 (by decide)),(jointC h 37 0 47 0 (by decide))⟩,⟨(jointC h 38 0 47 0 (by decide)),⟨(jointC h 41 0 47 0 (by decide)),(jointC h 42 0 47 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 47 0 55 0 (by decide)),⟨(jointC h 47 0 59 0 (by decide)),(jointC h 47 0 61 0 (by decide))⟩⟩,⟨(endpointC h 4 0 7 0 (by decide)),⟨(endpointC h 4 0 19 0 (by decide)),(endpointC h 4 0 22 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2629643) (leaf 3022859)) (.fork (leaf 3088395) (.fork (leaf 3285131) (leaf 3530891)))) (.fork (.fork (leaf 4071563) (.fork (leaf 4137099) (leaf 19932512272))) (.fork (leaf 2433059) (.fork (leaf 2482211) (leaf 2629667))))) :=
  ⟨⟨⟨(endpointC h 4 0 31 0 (by decide)),(endpointC h 4 0 55 0 (by decide))⟩,⟨(endpointC h 4 0 59 0 (by decide)),⟨(endpointC h 4 1 7 1 (by decide)),(endpointC h 4 1 22 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 55 1 (by decide)),⟨(endpointC h 4 1 59 1 (by decide)),(endpointC h 7 0 19 0 (by decide))⟩⟩,⟨(endpointC h 16 0 19 0 (by decide)),⟨(endpointC h 16 0 22 0 (by decide)),(endpointC h 16 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3022883) (leaf 3514531)) (.fork (leaf 3530915) (.fork (leaf 4071587) (leaf 4137123)))) (.fork (.fork (leaf 24764645428) (.fork (leaf 24764743744) (leaf 2236483))) (.fork (leaf 2433091) (.fork (leaf 2482243) (leaf 2629699))))) :=
  ⟨⟨⟨(endpointC h 16 0 55 0 (by decide)),(endpointC h 16 1 21 1 (by decide))⟩,⟨(endpointC h 16 1 22 1 (by decide)),⟨(endpointC h 16 1 55 1 (by decide)),(endpointC h 16 1 59 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 55 0 (by decide)),⟨(endpointC h 31 0 55 0 (by decide)),(endpointC h 32 0 7 0 (by decide))⟩⟩,⟨(endpointC h 32 0 19 0 (by decide)),⟨(endpointC h 32 0 22 0 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3022915) (leaf 3530947)) (.fork (leaf 3743939) (.fork (leaf 3776707) (leaf 4071619)))) (.fork (.fork (leaf 18322407502) (leaf 19933020238)) (.fork (leaf 17517248608) (.fork (leaf 18322554976) (leaf 19127861344))))) :=
  ⟨⟨⟨(endpointC h 32 0 55 0 (by decide)),(endpointC h 32 1 22 1 (by decide))⟩,⟨(endpointC h 32 1 35 1 (by decide)),⟨(endpointC h 32 1 37 1 (by decide)),(endpointC h 32 1 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 7 0 (by decide)),(endpointC h 38 0 19 0 (by decide))⟩,⟨(endpointC h 47 0 1 0 (by decide)),⟨(endpointC h 47 0 7 0 (by decide)),(endpointC h 47 0 13 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 19933167712) (leaf 20201603168)) (.fork (leaf 20335820896) (.fork (leaf 20738474080) (leaf 20872691808)))) (.fork (.fork (leaf 21543780448) (.fork (leaf 22080651360) (leaf 22483304544))) (.fork (leaf 22885957728) (.fork (leaf 23020175456) (leaf 23959699552))))) :=
  ⟨⟨⟨(endpointC h 47 0 19 0 (by decide)),(endpointC h 47 0 21 0 (by decide))⟩,⟨(endpointC h 47 0 22 0 (by decide)),⟨(endpointC h 47 0 25 0 (by decide)),(endpointC h 47 0 26 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 47 0 31 0 (by decide)),⟨(endpointC h 47 0 35 0 (by decide)),(endpointC h 47 0 38 0 (by decide))⟩⟩,⟨(endpointC h 47 0 41 0 (by decide)),⟨(endpointC h 47 0 42 0 (by decide)),(endpointC h 47 0 49 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 24765005920) (leaf 25301876832)) (.fork (leaf 25570312288) (.fork (leaf 25704530016) (leaf 26107183200)))) (.fork (.fork (leaf 26241400928) (.fork (leaf 26912489568) (leaf 27449360480))) (.fork (leaf 27717795936) (.fork (leaf 27852013664) (leaf 28791537760))))) :=
  ⟨⟨⟨(endpointC h 47 0 55 0 (by decide)),(endpointC h 47 0 59 0 (by decide))⟩,⟨(endpointC h 47 0 61 0 (by decide)),⟨(endpointC h 47 0 62 0 (by decide)),(endpointC h 47 0 1 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 47 0 2 1 (by decide)),⟨(endpointC h 47 0 7 1 (by decide)),(endpointC h 47 0 11 1 (by decide))⟩⟩,⟨(endpointC h 47 0 13 1 (by decide)),⟨(endpointC h 47 0 14 1 (by decide)),(endpointC h 47 0 21 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 28925755488) (leaf 29328408672)) (.fork (leaf 29462626400) (.fork (leaf 30133715040) (leaf 30670585952)))) (.fork (.fork (leaf 30939021408) (.fork (leaf 31073239136) (leaf 31475892320))) (.fork (leaf 31610110048) (.fork (leaf 32549634144) (leaf 33354940512))))) :=
  ⟨⟨⟨(endpointC h 47 0 22 1 (by decide)),(endpointC h 47 0 25 1 (by decide))⟩,⟨(endpointC h 47 0 26 1 (by decide)),⟨(endpointC h 47 0 31 1 (by decide)),(endpointC h 47 0 35 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 47 0 37 1 (by decide)),⟨(endpointC h 47 0 38 1 (by decide)),(endpointC h 47 0 41 1 (by decide))⟩⟩,⟨(endpointC h 47 0 42 1 (by decide)),⟨(endpointC h 47 0 49 1 (by decide)),(endpointC h 47 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 33891811424) (leaf 34160246880)) (.fork (leaf 20738605168) (.fork (leaf 21543911536) (leaf 25302007920)))) (.fork (.fork (leaf 25570443376) (leaf 20336017528)) (.fork (leaf 24765202552) (.fork (leaf 33355137144) (leaf 46574649350))))) :=
  ⟨⟨⟨(endpointC h 47 0 59 1 (by decide)),(endpointC h 47 0 61 1 (by decide))⟩,⟨(endpointC h 55 0 25 0 (by decide)),⟨(endpointC h 55 0 31 0 (by decide)),(endpointC h 55 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 61 0 (by decide)),(endpointC h 59 0 22 0 (by decide))⟩,⟨(endpointC h 59 0 55 0 (by decide)),⟨(endpointC h 59 0 55 1 (by decide)),(missingC h 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 7586487) (leaf 46708883464)) (.fork (leaf 7881631) (.fork (leaf 7881401) (leaf 46843117578)))) (.fork (.fork (leaf 8176315) (.fork (leaf 67116753595) (leaf 46977351692))) (.fork (leaf 8471527) (.fork (leaf 8487913) (leaf 69532967613))))) :=
  ⟨⟨⟨(Wedge.Glued.firstC (counters (t:=t) (p:=p) (d:=d)) 2 (by decide)),(missingC h 3 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 3 1 (by decide) (by decide)),⟨(Wedge.Glued.firstC (counters (t:=t) (p:=p) (d:=d)) 3 (by decide)),(missingC h 4 (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.firstC (counters (t:=t) (p:=p) (d:=d)) 4 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 4 2 (by decide)),(missingC h 5 (by decide))⟩⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 5 1 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 5 2 (by decide) (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 5 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69667201725) (leaf 47111585806)) (.fork (leaf 8766475) (.fork (leaf 8782861) (leaf 71949181631)))) (.fork (.fork (leaf 8799247) (.fork (leaf 9061423) (leaf 9077809))) (.fork (leaf 9094195) (.fork (leaf 47380054034) (leaf 76781609667))))) :=
  ⟨⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 5 3 (by decide)),(missingC h 6 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 6 1 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 6 2 (by decide) (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 6 2 (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 6 3 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 7 1 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 7 2 (by decide) (by decide))⟩⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 7 3 (by decide) (by decide)),⟨(missingC h 8 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 8 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 76915843779) (leaf 77050077891)) (.fork (leaf 9667705) (.fork (leaf 9684091) (leaf 9700477)))) (.fork (.fork (leaf 47648522262) (.fork (leaf 9979039) (leaf 81748271815))) (.fork (leaf 81882505927) (.fork (leaf 82016740039) (leaf 10273987))))) :=
  ⟨⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 8 3 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 8 4 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 9 2 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 9 3 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 9 4 (by decide) (by decide))⟩⟩⟩,⟨⟨(missingC h 10 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 10 3 (by decide) (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 10 3 (by decide))⟩⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 10 4 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 10 5 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 11 3 (by decide) (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 10290373) (leaf 10306759)) (.fork (leaf 10568935) (.fork (leaf 10585321) (leaf 10601707)))) (.fork (.fork (leaf 48051224604) (leaf 10863883)) (.fork (leaf 10896655) (.fork (leaf 89265382093) (leaf 48185458718))))) :=
  ⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 11 4 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 11 5 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 12 3 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 12 4 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 12 5 (by decide) (by decide))⟩⟩⟩,⟨⟨(missingC h 13 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 13 3 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 13 5 (by decide) (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 13 5 (by decide)),(missingC h 14 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 11158831) (leaf 11191603)) (.fork (leaf 91815830223) (.fork (leaf 48319692832) (leaf 11453779)))) (.fork (.fork (leaf 93963576017) (.fork (leaf 11486551) (leaf 11502937))) (.fork (leaf 48453926946) (.fork (leaf 96379790035) (leaf 96514024147))))) :=
  ⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 14 3 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 14 5 (by decide) (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 14 6 (by decide)),⟨(missingC h 15 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 15 3 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 15 4 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 15 5 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 15 6 (by decide) (by decide))⟩⟩,⟨(missingC h 16 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 16 4 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 16 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 96648258259) (leaf 96782492371)) (.fork (leaf 48588161060) (.fork (leaf 12060061) (leaf 12076447)))) (.fork (.fork (leaf 98930238165) (.fork (leaf 12092833) (leaf 99064472277))) (.fork (leaf 99332940501) (.fork (leaf 12355009) (leaf 12371395))))) :=
  ⟨⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 16 6 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 16 7 (by decide))⟩,⟨(missingC h 17 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 17 4 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 17 5 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 17 5 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 17 6 (by decide) (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 17 6 (by decide))⟩⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 17 8 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 18 4 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 18 5 (by decide) (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 12387781) (leaf 12420553)) (.fork (leaf 12649957) (.fork (leaf 12666343) (leaf 12682729)))) (.fork (.fork (leaf 12715501) (.fork (leaf 48990863402) (leaf 106178880219))) (.fork (leaf 12977677) (.fork (leaf 106313114331) (leaf 106715816667))))) :=
  ⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 18 6 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 18 8 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 19 4 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 19 5 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 19 6 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 19 8 (by decide) (by decide)),⟨(missingC h 20 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 20 5 (by decide))⟩⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 20 6 (by decide) (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 20 6 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 20 9 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13256239) (leaf 13272625)) (.fork (leaf 13321783) (.fork (leaf 13551187) (leaf 13567573)))) (.fork (.fork (leaf 13616731) (leaf 49393565744)) (.fork (leaf 13862521) (.fork (leaf 113561756385) (leaf 113695990497))))) :=
  ⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 21 5 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 21 6 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 21 9 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 22 5 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 22 6 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 22 9 (by decide) (by decide)),(missingC h 23 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 23 6 (by decide) (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 23 6 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 23 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13911679) (leaf 14157469)) (.fork (leaf 14173855) (.fork (leaf 14206627) (leaf 14452417)))) (.fork (.fork (leaf 14468803) (.fork (leaf 14501575) (leaf 14747365))) (.fork (leaf 14763751) (.fork (leaf 14796523) (leaf 49930502200))))) :=
  ⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 23 9 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 24 6 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 24 7 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 24 9 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 25 6 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 25 7 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 25 9 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 26 6 (by decide) (by decide))⟩⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 26 7 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 26 9 (by decide) (by decide)),(missingC h 27 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 15042313) (leaf 15058699)) (.fork (leaf 123763548905) (.fork (leaf 50064736314) (leaf 125777060587)))) (.fork (.fork (leaf 125911294699) (.fork (leaf 126313997035) (leaf 50198970428))) (.fork (leaf 15648595) (.fork (leaf 15664981) (leaf 128327508717))))) :=
  ⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 27 6 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 27 7 (by decide) (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 27 10 (by decide)),⟨(missingC h 28 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 28 7 (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 28 8 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 28 11 (by decide)),(missingC h 29 (by decide))⟩⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 29 7 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 29 8 (by decide) (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 29 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 128461742829) (leaf 15714139)) (.fork (leaf 50333204542) (.fork (leaf 15959929) (leaf 130743722735)))) (.fork (.fork (leaf 15976315) (.fork (leaf 130877956847) (leaf 16009087))) (.fork (leaf 16254877) (.fork (leaf 16271263) (leaf 16304035))))) :=
  ⟨⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 29 9 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 29 11 (by decide) (by decide))⟩,⟨(missingC h 30 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 30 8 (by decide) (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 30 8 (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 30 9 (by decide) (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 30 9 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 30 11 (by decide) (by decide))⟩⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 31 8 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 31 9 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 31 11 (by decide) (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 50601672770) (leaf 135710384883)) (.fork (leaf 135844618995) (.fork (leaf 136113087219) (leaf 50735906884)))) (.fork (.fork (leaf 16861159) (leaf 138260833013)) (.fork (leaf 138395067125) (.fork (leaf 16910317) (leaf 50870140998))))) :=
  ⟨⟨⟨(missingC h 32 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 32 9 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 32 10 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 32 12 (by decide)),(missingC h 33 (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 33 9 (by decide) (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 33 10 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 33 11 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 33 12 (by decide) (by decide)),(missingC h 34 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 17172493) (leaf 140677047031)) (.fork (leaf 17188879) (.fork (leaf 17205265) (leaf 17467441)))) (.fork (.fork (leaf 17483827) (.fork (leaf 17500213) (leaf 17762389))) (.fork (leaf 17778775) (.fork (leaf 17795161) (leaf 18057337))))) :=
  ⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 34 10 (by decide) (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 34 10 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 34 11 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 34 12 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 35 10 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 35 11 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 35 12 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 36 10 (by decide) (by decide))⟩⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 36 11 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 36 12 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 37 10 (by decide) (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18073723) (leaf 18090109)) (.fork (leaf 18352285) (.fork (leaf 18368671) (leaf 18385057)))) (.fork (.fork (leaf 51541311568) (.fork (leaf 18647233) (leaf 18663619))) (.fork (leaf 153160819457) (.fork (leaf 51675545682) (leaf 18942181))))) :=
  ⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 37 11 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 37 12 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 38 10 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 38 11 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 38 12 (by decide) (by decide))⟩⟩⟩,⟨⟨(missingC h 39 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 39 10 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 39 11 (by decide) (by decide))⟩⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 39 13 (by decide)),⟨(missingC h 40 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 40 10 (by decide) (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18958567) (leaf 155308565251)) (.fork (leaf 155442799363) (.fork (leaf 18991339) (leaf 19237129)))) (.fork (.fork (leaf 19253515) (.fork (leaf 19269901) (leaf 19286287))) (.fork (leaf 19532077) (.fork (leaf 19548463) (leaf 19564849))))) :=
  ⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 40 11 (by decide) (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 40 11 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 40 12 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 40 13 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 41 10 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 41 11 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 41 12 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 41 13 (by decide) (by decide))⟩⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 42 10 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 42 11 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 42 12 (by decide) (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 19581235) (leaf 52078248024)) (.fork (leaf 19827025) (.fork (leaf 19843411) (leaf 162557207305)))) (.fork (.fork (leaf 19859797) (leaf 162691441417)) (.fork (leaf 162959909641) (.fork (leaf 52212482138) (leaf 164973421323))))) :=
  ⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 42 13 (by decide) (by decide)),(missingC h 43 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 43 10 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 43 11 (by decide) (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 43 11 (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 43 12 (by decide) (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 43 12 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 43 14 (by decide)),⟨(missingC h 44 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 44 11 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 165107655435) (leaf 165241889547)) (.fork (leaf 20187517) (.fork (leaf 20433307) (leaf 20449693)))) (.fork (.fork (leaf 20466079) (.fork (leaf 20482465) (leaf 52480950366))) (.fork (leaf 20744641) (.fork (leaf 169940083471) (leaf 20761027))))) :=
  ⟨⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 44 12 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 44 13 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 44 14 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 45 11 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 45 12 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 45 13 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 45 14 (by decide) (by decide)),(missingC h 46 (by decide))⟩⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 46 12 (by decide) (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 46 12 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 46 13 (by decide) (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 170074317583) (leaf 20777413)) (.fork (leaf 52615184480) (.fork (leaf 172490531601) (leaf 172624765713)))) (.fork (.fork (leaf 172758999825) (.fork (leaf 21350923) (leaf 21367309))) (.fork (leaf 21383695) (.fork (leaf 52883652708) (leaf 21645871))))) :=
  ⟨⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 46 13 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 46 14 (by decide) (by decide))⟩,⟨(missingC h 47 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 47 13 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 47 14 (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 47 15 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 48 13 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 48 14 (by decide) (by decide))⟩⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 48 15 (by decide) (by decide)),⟨(missingC h 49 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 49 13 (by decide) (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 21662257) (leaf 177725661973)) (.fork (leaf 53017886822) (.fork (leaf 179873407767) (leaf 180007641879)))) (.fork (.fork (leaf 180276110103) (.fork (leaf 22252153) (leaf 22268539))) (.fork (leaf 22301311) (.fork (leaf 53286355050) (leaf 184840069915))))) :=
  ⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 49 14 (by decide) (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 49 16 (by decide))⟩,⟨(missingC h 50 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 50 14 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 50 15 (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 50 17 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 51 14 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 51 15 (by decide) (by decide))⟩⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 51 17 (by decide) (by decide)),⟨(missingC h 52 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 52 15 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 184974304027) (leaf 22596259)) (.fork (leaf 53420589164) (.fork (leaf 22858435) (leaf 22874821)))) (.fork (.fork (leaf 187390518045) (.fork (leaf 187524752157) (leaf 187658986269))) (.fork (leaf 53554823278) (.fork (leaf 23153383) (leaf 23169769))))) :=
  ⟨⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 52 16 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 52 17 (by decide) (by decide))⟩,⟨(missingC h 53 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 53 15 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 53 16 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 53 16 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 53 17 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 53 18 (by decide))⟩⟩,⟨(missingC h 54 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 54 15 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 54 16 (by decide) (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 23186155) (leaf 189940966175)) (.fork (leaf 23202541) (.fork (leaf 23448331) (leaf 23464717)))) (.fork (.fork (leaf 23481103) (.fork (leaf 23497489) (leaf 53823291506))) (.fork (leaf 194639160099) (.fork (leaf 194773394211) (leaf 23792437))))) :=
  ⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 54 17 (by decide) (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 54 17 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 54 18 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 55 15 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 55 16 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 55 17 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 55 18 (by decide) (by decide)),(missingC h 56 (by decide))⟩⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 56 16 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 56 17 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 56 18 (by decide) (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 194907628323) (leaf 53957525620)) (.fork (leaf 24070999) (.fork (leaf 197189608229) (leaf 24087385)))) (.fork (.fork (leaf 197323842341) (.fork (leaf 54091759734) (leaf 24365947))) (.fork (leaf 24382333) (.fork (leaf 199740056359) (leaf 24660895))))) :=
  ⟨⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 56 18 (by decide)),(missingC h 57 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 57 17 (by decide) (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 57 17 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 57 18 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 57 18 (by decide)),⟨(missingC h 58 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 58 17 (by decide) (by decide))⟩⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 58 18 (by decide) (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 58 18 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 59 17 (by decide) (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 24677281) (leaf 24955843)) (.fork (leaf 24972229) (.fork (leaf 25250791) (leaf 25267177)))) (.fork (.fork (leaf 25545739) (.fork (leaf 25562125) (leaf 54762930304))) (.fork (leaf 25857073) (.fork (leaf 211821126449) (leaf 3157))))) :=
  ⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 59 18 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 60 17 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 60 18 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 61 17 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 61 18 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 62 17 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 62 18 (by decide) (by decide)),(missingC h 63 (by decide))⟩⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 63 18 (by decide) (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 63 18 (by decide)),(Wedge.Glued.capC h.sh (counters (t:=t) (p:=p) (d:=d)))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))) (.fork (.fork (leaf 4301323) (leaf 4309251)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))))) (.fork (.fork (.fork (leaf 4374787) (leaf 4399639)) (.fork (leaf 11545476112387) (.fork (leaf 643768717489364360317315907589) (leaf 4227333)))) (.fork (.fork (leaf 4243717) (.fork (leaf 4342021) (leaf 21441080778755))) (.fork (leaf 39033266823171) (.fork (leaf 21441483431939) (leaf 22541129293831)))))) (.fork (.fork (.fork (.fork (leaf 40133315338247) (leaf 22541666164743)) (.fork (leaf 40134925950983) (.fork (leaf 22541129293829) (leaf 40133315338245)))) (.fork (.fork (leaf 22541666164741) (.fork (leaf 40134925950981) (leaf 22541666230281))) (.fork (leaf 40134926016521) (.fork (leaf 40134926082057) (leaf 653673446876986924340606976004))))) (.fork (.fork (.fork (leaf 57729259741193) (leaf 4227337)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))) (.fork (.fork (leaf 41233498071043) (.fork (leaf 24740152582149) (leaf 24740957921293))) (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799))))))) (.fork (.fork (.fork (.fork (.fork (leaf 43432789811215) (leaf 43433863553039)) (.fork (leaf 668530540958600925356459376646) (.fork (leaf 668530540958528860065840054278) (leaf 44535522664463)))) (.fork (.fork (leaf 61028197326863) (leaf 4260111)) (.fork (leaf 4342031) (.fork (leaf 44531361898509) (leaf 18143082831881))))) (.fork (.fork (.fork (leaf 44531361898505) (leaf 44532435656719)) (.fork (leaf 79716807745551) (.fork (leaf 79720028971023) (leaf 18143082815497)))) (.fork (.fork (leaf 44532435656717) (.fork (leaf 44532435656713) (leaf 79716807745545))) (.fork (leaf 79720028971017) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)))))) (.fork (.fork (.fork (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)) (.fork (leaf 673482905652376172523805573128) (.fork (leaf 673482904471784551806394269704) (leaf 673463561658670717739598970888)))) (.fork (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881))) (.fork (leaf 4342033) (.fork (leaf 46732801155093) (leaf 46731190509573))))) (.fork (.fork (.fork (leaf 46732801122309) (leaf 683387635040034771392100712452)) (.fork (leaf 64327134912533) (.fork (leaf 4276501) (leaf 4325653)))) (.fork (.fork (leaf 4342037) (.fork (leaf 688339998553290462583100424198) (leaf 4276503))) (.fork (leaf 4342039) (.fork (leaf 84114854322199) (leaf 84114854322197)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 84118612418581) (leaf 48930482233353)) (.fork (leaf 84118612484121) (.fork (leaf 35737953378329) (leaf 85214231765019)))) (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4210971)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043))))) (.fork (.fork (.fork (leaf 18143888236565) (leaf 51129505521691)) (.fork (leaf 15944730714125) (.fork (leaf 51129237069845) (leaf 703197093815532109814848192524)))) (.fork (.fork (leaf 18144022454287) (.fork (leaf 34636831121435) (leaf 52228882915351))) (.fork (leaf 34636696870927) (.fork (leaf 35736342749209) (leaf 35736342749201)))))) (.fork (.fork (.fork (.fork (leaf 18143888220177) (leaf 35736342732825)) (.fork (leaf 35736342732817) (.fork (leaf 35736342700049) (leaf 713101823203226734181224775704)))) (.fork (.fork (leaf 713101823203087120943374598160) (.fork (leaf 4227361) (leaf 4260129))) (.fork (leaf 4292897) (.fork (leaf 4342049) (leaf 54428308889603))))) (.fork (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 54429248413699) (.fork (leaf 29140078370853) (leaf 24741763391493)))) (.fork (.fork (leaf 55528357437477) (.fork (leaf 29140078338053) (leaf 30239724216359))) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759))))))) (.fork (.fork (.fork (.fork (.fork (leaf 56628540153895) (leaf 56627600613383)) (.fork (leaf 727958917284696619459446849542) (.fork (leaf 31339772715047) (leaf 4260135)))) (.fork (.fork (leaf 4358439) (leaf 31338833174537)) (.fork (leaf 57728185999399) (.fork (leaf 57727112241161) (leaf 57728185999369))))) (.fork (.fork (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256)) (.fork (leaf 732911281978543928618877485064) (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)))) (.fork (.fork (leaf 732911280207620468745741565960) (.fork (leaf 66527500378153) (leaf 4227369))) (.fork (leaf 4276521) (.fork (leaf 4358441) (leaf 4374825)))))) (.fork (.fork (.fork (.fork (leaf 58827026571307) (leaf 737863646672391243276268879882)) (.fork (leaf 4358443) (.fork (leaf 95111044505643) (leaf 95110776053797)))) (.fork (.fork (leaf 95111849812011) (.fork (leaf 95110776053773) (leaf 95115071037483))) (.fork (leaf 95111044505637) (.fork (leaf 95111849844781) (leaf 95111044505613))))) (.fork (.fork (.fork (leaf 95115071070253) (leaf 95111849812005)) (.fork (leaf 95110776004621) (.fork (leaf 95115071037477) (leaf 95111849811981)))) (.fork (.fork (leaf 95115071168557) (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052))) (.fork (leaf 4358445) (.fork (leaf 25841409253391) (leaf 61027123585067))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 34637770711055) (leaf 61027123585063)) (.fork (leaf 61026049777679) (.fork (leaf 96214716899367) (leaf 747768376060085867642511212558)))) (.fork (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)) (.fork (leaf 747768376060022817247728025614) (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478))))) (.fork (.fork (.fork (leaf 747749031476021552104815771662) (leaf 69826437963823)) (.fork (leaf 4210991) (.fork (leaf 4358447) (leaf 26941189365801)))) (.fork (.fork (leaf 35737416622125) (.fork (leaf 26941189365777) (leaf 62125695688749))) (.fork (leaf 35737416605737) (.fork (leaf 26941055115281) (leaf 62125695672361)))))) (.fork (.fork (.fork (.fork (leaf 35737416605713) (leaf 62126769446957)) (.fork (leaf 62125695672337) (.fork (leaf 32439284441139) (leaf 63225610018867)))) (.fork (.fork (leaf 757673105447744466510940487698) (.fork (leaf 757673105447744465411428859922) (leaf 4276531))) (.fork (leaf 4374835) (.fork (leaf 99509627953173) (leaf 99513654517813))))) (.fork (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141573763470884896788)) (.fork (leaf 762625470141591779518863261716) (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)))) (.fork (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4358453))) (.fork (leaf 65425170161715) (.fork (leaf 767577834835439090877182820374) (leaf 767577834835439091427274178582))))))) (.fork (.fork (.fork (.fork (.fork (leaf 767577834835439091427274276902) (leaf 35738356228151)) (.fork (leaf 35737953558581) (.fork (leaf 31339772813353) (leaf 66524279136309)))) (.fork (.fork (leaf 35737953558569) (leaf 66524816023607)) (.fork (leaf 31339772715033) (.fork (leaf 66524279136297) (leaf 66524279136281))))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 66524816023605) (.fork (leaf 31339638497305) (leaf 66524279119913)))) (.fork (.fork (leaf 66524279119897) (.fork (leaf 35737953443865) (leaf 66524816023593))) (.fork (leaf 66524816023577) (.fork (leaf 66524279021593) (leaf 772530199529286403885239795736)))))) (.fork (.fork (.fork (.fork (leaf 4325689) (leaf 34638576115739)) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 35738222026797)))) (.fork (.fork (leaf 33539064504365) (.fork (leaf 35738221977645) (leaf 35738221912093))) (.fork (leaf 68723839311917) (.fork (leaf 33538661785629) (leaf 68723570810925))))) (.fork (.fork (.fork (leaf 68723570745373) (leaf 69823350956091)) (.fork (leaf 35738356211759) (.fork (leaf 69823350956087) (leaf 69823350956079)))) (.fork (.fork (leaf 69823350956063) (.fork (leaf 69823216705583) (leaf 69823216672815))) (.fork (leaf 69823216607263) (.fork (leaf 70927023349823) (leaf 35738356228129)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35738222010401) (leaf 70922862567481)) (.fork (leaf 70922862534689) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)))) (.fork (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)) (.fork (leaf 792339658304644129070137147440) (.fork (leaf 792339655980340863884071403552) (leaf 4227393))))) (.fork (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4358465) (.fork (leaf 4374849) (leaf 4399639)))) (.fork (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))) (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 802244386511814693860875452420)))))) (.fork (.fork (.fork (.fork (leaf 802244385921482852506127581188) (leaf 48933972287557)) (.fork (leaf 4243781) (.fork (leaf 4391237) (leaf 47834058006599)))) (.fork (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 807196751205662006868798095366))) (.fork (leaf 807196751205662003570263212038) (.fork (leaf 807196751205625974773244248070) (leaf 44535523123271))))) (.fork (.fork (.fork (leaf 48934106505287) (leaf 4260167)) (.fork (leaf 4342087) (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)))) (.fork (.fork (leaf 812149115899509316028228730888) (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208))) (.fork (leaf 62129454063689) (.fork (leaf 66527500640329) (leaf 4276553))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309321) (leaf 817101480593356629586108497930)) (.fork (leaf 4309323) (.fork (leaf 4342091) (leaf 4391243)))) (.fork (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590)) (.fork (leaf 827006209981051255601953849358) (.fork (leaf 827006209981051255601953849414) (leaf 62129856716879))))) (.fork (.fork (.fork (leaf 62127843434569) (leaf 44535523123217)) (.fork (leaf 62127843434513) (.fork (leaf 62127843385361) (leaf 831958574084535202057401466896)))) (.fork (.fork (leaf 4227409) (.fork (leaf 4292945) (leaf 63227757764691))) (.fork (leaf 48934106603603) (.fork (leaf 64327672045651) (leaf 64327135158341)))))) (.fork (.fork (.fork (.fork (leaf 64327135158293) (leaf 51133264076869)) (.fork (leaf 51133264076821) (.fork (leaf 48933972254741) (leaf 841863304062557166928214392852)))) (.fork (.fork (leaf 841863304062557166928214507540) (.fork (leaf 841863303177095435342177665044) (leaf 841863304062557166928214507588))) (.fork (leaf 66528305946709) (.fork (leaf 52232641470535) (leaf 65426781003847))))) (.fork (.fork (.fork (leaf 47834326425623) (leaf 846815668756404478286534066198)) (.fork (leaf 846815668756404478836625424406) (.fork (leaf 846815668756377456688769843222) (leaf 846815668756404478836625522758)))) (.fork (.fork (leaf 846786653651262990050518417430) (.fork (leaf 66528440164439) (leaf 48934106603593))) (.fork (leaf 66526426882133) (.fork (leaf 48934106603545) (leaf 66526426882121)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426865737) (leaf 48933972287513)) (.fork (leaf 66526426865689) (.fork (leaf 66526426767385) (leaf 851768032564776548909739212824)))) (.fork (.fork (leaf 4325721) (leaf 67626206978075)) (.fork (leaf 67626341195803) (.fork (leaf 67626072629275) (leaf 68725718556701))))) (.fork (.fork (.fork (leaf 69825364451415) (leaf 69825364418639)) (.fork (leaf 69825364418591) (.fork (leaf 4366867) (leaf 124801482793059)))) (.fork (.fork (leaf 124801751244899) (.fork (leaf 124802288115811) (leaf 876496006111077417330701516834))) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))))) (.fork (.fork (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4391267) (.fork (leaf 64328745918563) (leaf 881482221023039860632889884708)))) (.fork (.fork (leaf 4358501) (.fork (leaf 57731273482279) (leaf 61029808365607))) (.fork (leaf 65427854876711) (.fork (leaf 886434585716887172541300916262) (leaf 4358503))))) (.fork (.fork (.fork (leaf 62129454243913) (leaf 62129454243881)) (.fork (leaf 66527500754985) (.fork (leaf 57731273269289) (leaf 62129454227497)))) (.fork (.fork (leaf 66527500738601) (.fork (leaf 57731139051561) (leaf 66528037642313))) (.fork (leaf 66528037642281) (.fork (leaf 62129453998121) (leaf 66527500509225))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67627146567755) (leaf 62129722712109)) (.fork (leaf 62129722662957) (.fork (leaf 68727060930605) (leaf 68726792429613)))) (.fork (.fork (leaf 901291679798411096616602468428) (leaf 4358509)) (.fork (leaf 69826572574827) (.fork (leaf 62129856929871) (leaf 62129856929839))))) (.fork (.fork (.fork (leaf 69826572574823) (leaf 69826572574799)) (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 69826438324271)))) (.fork (.fork (leaf 69826438291503) (.fork (leaf 69826438094895) (leaf 70927023743087))) (.fork (leaf 70926084202601) (.fork (leaf 70926084186217) (leaf 70926084153425)))))) (.fork (.fork (.fork (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112)) (.fork (leaf 911196409186092210184163819568) (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176)))) (.fork (.fork (leaf 911196409186092210184164016208) (.fork (leaf 4227441) (leaf 4260209))) (.fork (leaf 4292977) (.fork (leaf 4334095) (leaf 4358513))))) (.fork (.fork (.fork (leaf 4391281) (leaf 65428794531939)) (.fork (leaf 67627683438643) (.fork (leaf 68727597867123) (leaf 66528306159701)))) (.fork (.fork (leaf 66528306159669) (.fork (leaf 64329148440629) (leaf 68727597867109))) (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66528306044981) (leaf 66528305913909)) (.fork (leaf 68727329169461) (.fork (leaf 921101138278652443468940214324) (leaf 4325749)))) (.fork (.fork (leaf 69827109511283) (leaf 66528440377431)) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223))))) (.fork (.fork (.fork (leaf 66528440279127) (leaf 69826975260727)) (.fork (leaf 70927023808631) (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)))) (.fork (.fork (leaf 931005867408065628105368862776) (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104))) (.fork (leaf 931005867666333557036501762136) (.fork (leaf 4227449) (leaf 4260217)))))) (.fork (.fork (.fork (.fork (leaf 4276601) (leaf 4301323)) (.fork (leaf 4391289) (.fork (leaf 69827377979507) (leaf 69827377979499)))) (.fork (.fork (leaf 69827377979483) (.fork (leaf 69827377979451) (leaf 137997233135739))) (.fork (leaf 137997098901619) (.fork (leaf 137997098901611) (leaf 137997098901595))))) (.fork (.fork (.fork (leaf 137997098901563) (leaf 69827243696219)) (.fork (leaf 69827243696187) (.fork (leaf 137997233119347) (leaf 69827243630683)))) (.fork (.fork (leaf 69827243630651) (.fork (leaf 137997233119339) (leaf 137997233119323))) (.fork (leaf 137997233119291) (.fork (leaf 70927023841403) (leaf 940910596906454227163330347068))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243837) (leaf 4268551)) (.fork (leaf 4292989) (.fork (leaf 4358525) (leaf 70927023824991)))) (.fork (.fork (leaf 70927023595583) (leaf 69827243728959)) (.fork (leaf 69827243663423) (.fork (leaf 69826975227967) (leaf 69826975096895))))) (.fork (.fork (.fork (leaf 945862961526514563876414799934) (leaf 4235779)) (.fork (leaf 70927023841401) (.fork (leaf 70927023841393) (leaf 70927023841345)))) (.fork (.fork (leaf 70927023808625) (.fork (leaf 70927023808577) (leaf 70927023743041))) (.fork (leaf 70926889590897) (.fork (leaf 70926889590849) (leaf 70926889525313)))))) (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (leaf 4473219) (.fork (leaf 4505987) (leaf 4538755))) (.fork (leaf 4571523) (.fork (leaf 4596271) (leaf 108311090339971))))) (.fork (.fork (.fork (leaf 960700713901814876047806603268) (leaf 4424069)) (.fork (leaf 4473221) (.fork (leaf 78624276406403) (leaf 83022322917507)))) (.fork (.fork (leaf 109410601984131) (.fork (leaf 109411004637315) (leaf 109412615250051))) (.fork (leaf 965653078595662189055595044870) (.fork (leaf 4407687) (leaf 4505991))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 4571527)) (.fork (leaf 84122371432583) (.fork (leaf 110510650499207) (leaf 110511187370119)))) (.fork (.fork (leaf 84122371432581) (leaf 110510650499205)) (.fork (leaf 110511187370117) (.fork (leaf 110511187435657) (leaf 88520954880137))))) (.fork (.fork (.fork (leaf 119310501748873) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003)))) (.fork (.fork (leaf 95117487743109) (.fork (leaf 95118293082253) (leaf 112711552868493))) (.fork (leaf 112711552835717) (.fork (leaf 112711552966797) (leaf 96216999387271)))))) (.fork (.fork (.fork (.fork (leaf 113809185431687) (leaf 96217938927759)) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 113810124955783)))) (.fork (.fork (leaf 113811198697607) (.fork (leaf 985462537371051437238592258062) (leaf 985462536780692576485103419406))) (.fork (leaf 985452865374135659451705769998) (.fork (leaf 131405532487823) (leaf 4456847))))) (.fork (.fork (.fork (leaf 4489615) (leaf 88520417992841)) (.fork (leaf 88520417943569) (.fork (leaf 97317584773137) (leaf 990414902064898750246514917392)))) (.fork (.fork (leaf 990414902064898750246649135120) (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288))) (.fork (leaf 990414901474535384244131266576) (.fork (leaf 990414902064898750246649168008) (leaf 4538769))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4571537) (leaf 86321931657349)) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661)))) (.fork (.fork (leaf 117110136316053) (leaf 1000319631452557347465475424276)) (.fork (leaf 101716973527189) (.fork (leaf 4522389) (leaf 100615985504407))))) (.fork (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (.fork (leaf 101717107744919) (leaf 88520954929301)))) (.fork (.fork (leaf 88520954929289) (.fork (leaf 119307817394327) (leaf 88520954912905))) (.fork (leaf 119307817394325) (.fork (leaf 88520954912793) (leaf 119307280490633)))))) (.fork (.fork (.fork (.fork (leaf 84122639867929) (leaf 119307280490521)) (.fork (leaf 119307817394313) (.fork (leaf 119309428072601) (leaf 1010224360840251973481186525208)))) (.fork (.fork (leaf 1010224360840251973481320742936) (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240))) (.fork (leaf 1010224359954776731096469012504) (.fork (leaf 1010214688548219814063071363096) (leaf 106115288539289))))) (.fork (.fork (.fork (leaf 4473241) (leaf 86322065793051)) (.fork (leaf 120407194820635) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)))) (.fork (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))) (.fork (leaf 4538779) (.fork (leaf 4571547) (leaf 88521223397525)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506840682651) (leaf 1020129090227928585098253926428)) (.fork (leaf 4489629) (.fork (leaf 88521357615247) (leaf 105014166282395)))) (.fork (.fork (leaf 105014032031887) (leaf 122608365592731)) (.fork (leaf 1025081454921766890906921844766) (.fork (leaf 88521357598865) (leaf 106113677910169))))) (.fork (.fork (.fork (leaf 88521223381137) (leaf 106113677893785)) (.fork (leaf 106113677861009) (.fork (leaf 1030033819615609698666218127392) (leaf 4424097)))) (.fork (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))) (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 100617059360903)))))) (.fork (.fork (.fork (.fork (leaf 127005875364007) (leaf 1044890912811712427400822308902)) (.fork (leaf 105015642808487) (.fork (leaf 4456871) (leaf 102816082665643)))) (.fork (.fork (leaf 129204361732267) (.fork (leaf 1054795642494563965795006758954) (leaf 4489643))) (.fork (leaf 4555179) (.fork (leaf 97318390292525) (leaf 95119232770093))))) (.fork (.fork (.fork (leaf 103915460059181) (leaf 95119232573485)) (.fork (leaf 130303739125805) (.fork (leaf 97318390243373) (leaf 103915728511021)))) (.fork (.fork (leaf 97318390046765) (.fork (leaf 130304007577645) (leaf 103915460010029))) (.fork (leaf 95118829920301) (.fork (leaf 130303739076653) (leaf 103915459813421))))))) (.fork (.fork (.fork (.fork (.fork (leaf 130304812884013) (leaf 130303738880045)) (.fork (leaf 1059748007188411278803332268172) (.fork (leaf 4555181) (leaf 131404458746027)))) (.fork (.fork (leaf 131403384971407) (.fork (leaf 105015105871919) (leaf 131404458745999))) (.fork (leaf 131404458745903) (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622))))) (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)) (.fork (leaf 1064700371882249584611865968686) (.fork (leaf 1064685864255900868649226977326) (leaf 4489647)))) (.fork (.fork (leaf 106114751783085) (.fork (leaf 97318524526737) (leaf 132503030849709))) (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 132503030833297)))))) (.fork (.fork (.fork (.fork (leaf 102816619602099) (leaf 133602945179827)) (.fork (leaf 101717107974323) (.fork (leaf 134702322327605) (leaf 1079557465668652625654730358836)))) (.fork (.fork (leaf 1079557465668639113206580805684) (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932))) (.fork (leaf 1079557465668652625655670014004) (.fork (leaf 4473269) (leaf 105015642841239))))) (.fork (.fork (.fork (leaf 135802505322675) (leaf 135802505322647)) (.fork (leaf 1084509830362486425114991837238) (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830141125496230477217846)))) (.fork (.fork (leaf 1084509830362490931464203583542) (.fork (leaf 1084509830362490931464203714614) (leaf 1084492905179650891422031331382))) (.fork (leaf 106115691389111) (.fork (leaf 136905775063223) (leaf 106115288719541))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101717107974297) (leaf 136901614297269)) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 136901614297241)))) (.fork (.fork (leaf 106115288703129) (leaf 136902151184565)) (.fork (leaf 136901614280857) (.fork (leaf 136902151184537) (leaf 138001528610971))))) (.fork (.fork (.fork (leaf 106115557187757) (leaf 106115557138605)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 103915996946589)))) (.fork (.fork (leaf 139100905971885) (.fork (leaf 106115691405495) (leaf 106115691405487))) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 106115691307167)))))) (.fork (.fork (.fork (.fork (leaf 105015911309487) (leaf 105015642808479)) (.fork (leaf 106115691323553) (.fork (leaf 141300197744801) (leaf 141300197728417)))) (.fork (.fork (leaf 141300197695649) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224))) (.fork (leaf 1109271653573455062323789299776) (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760))))) (.fork (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 4489665)) (.fork (leaf 4571585) (.fork (leaf 4596271) (leaf 124807791796355)))) (.fork (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451))) (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117111747289221) (leaf 1119166712108022117865006071876)) (.fork (leaf 114912724066501) (.fork (leaf 121510330736837) (leaf 4424133)))) (.fork (.fork (leaf 4473285) (leaf 4538821)) (.fork (leaf 4587973) (.fork (leaf 118211393167559) (leaf 127007486189767))))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 1124119076801887445271303995462)) (.fork (leaf 114912858284231) (.fork (leaf 4587975) (leaf 128106595131529)))) (.fork (.fork (leaf 128107132035209) (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520))) (.fork (leaf 1129071441495703231432567619656) (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096)))))) (.fork (.fork (.fork (.fork (leaf 1129071441495734758279361364040) (leaf 132506789224649)) (.fork (leaf 136904835801289) (.fork (leaf 4473289) (leaf 4506057)))) (.fork (.fork (leaf 120410416455883) (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682))) (.fork (leaf 114912858317003) (.fork (leaf 4440523) (leaf 4489675))))) (.fork (.fork (.fork (leaf 4538827) (leaf 4587979)) (.fork (leaf 1138976170883411369896294056012) (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)))) (.fork (.fork (leaf 1138976170440675999679115264076) (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948))) (.fork (leaf 131405532717255) (.fork (leaf 131406606491851) (leaf 131405532717199)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131406606491847) (leaf 1143928535577249675704961974350)) (.fork (leaf 1143928535577249675705230409806) (.fork (leaf 1143928535060736335292688089166) (leaf 1143923699357457876775989264462)))) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 132507191877839)) (.fork (leaf 114912858317001) (.fork (leaf 132505178595533) (leaf 114912858316945))))) (.fork (.fork (.fork (leaf 132505178595529) (leaf 114912858284177)) (.fork (leaf 132505178595473) (.fork (leaf 132505178579145) (leaf 114912724066449)))) (.fork (.fork (leaf 132505178579089) (.fork (leaf 132505178546321) (leaf 120410953392339))) (.fork (leaf 1153833264669805403740172337234) (.fork (leaf 1153833264669796396540917596242) (leaf 4522451)))))) (.fork (.fork (.fork (.fork (leaf 4587987) (leaf 121510330671189)) (.fork (leaf 134704470204565) (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629216065251710269030484)))) (.fork (.fork (leaf 1158785629363652716749034520660) (.fork (leaf 4473301) (leaf 118211661586583))) (.fork (leaf 135804116164695) (.fork (leaf 135804653068375) (leaf 1163730740281207899548793618518))))) (.fork (.fork (.fork (leaf 136905775325399) (leaf 136903762043093)) (.fork (leaf 119311441764505) (.fork (leaf 136903762043081) (leaf 119311441666201)))) (.fork (.fork (leaf 136903762043033) (.fork (leaf 136903762026697) (leaf 119311307448473))) (.fork (leaf 136903762026649) (.fork (leaf 136903761928345) (leaf 121510733373595))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 138003407790235) (.fork (leaf 121510733455565) (leaf 139103053766869)))) (.fork (.fork (leaf 139103053766861) (leaf 139103053717709)) (.fork (leaf 121510330736797) (.fork (leaf 139103053717661) (leaf 139103053652125))))) (.fork (.fork (.fork (leaf 1178595087991454503742496538716) (leaf 4424157)) (.fork (leaf 122609976598687) (.fork (leaf 1183547452611514839356069363806) (leaf 4456927)))) (.fork (.fork (leaf 4587999) (.fork (leaf 4563499) (leaf 129207986053219))) (.fork (leaf 129208120270947) (.fork (leaf 133606435217507) (leaf 1193447346517305449837751713954)))))) (.fork (.fork (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235)))) (.fork (.fork (leaf 4588003) (.fork (leaf 134705812644067) (leaf 128108474425541))) (.fork (leaf 128108474425509) (.fork (leaf 1198399711211152762293703704676) (leaf 4588005))))) (.fork (.fork (.fork (leaf 131407277777123) (leaf 135805324288227)) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411)))) (.fork (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703))) (.fork (leaf 1203352075904991068102371623014) (.fork (leaf 4456935) (leaf 136905372803303))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132506789404873) (leaf 132506789404841)) (.fork (leaf 136904835915977) (.fork (leaf 136905372803301) (leaf 132506789388489)))) (.fork (.fork (leaf 132506789388457) (leaf 136904835899593)) (.fork (leaf 136905372803273) (.fork (leaf 1208304440340565946931072008296) (leaf 1208304440598833875863278518376))))) (.fork (.fork (.fork (leaf 141303956250857) (leaf 4424169)) (.fork (leaf 4506089) (.fork (leaf 4588009) (leaf 138004750229731)))) (.fork (.fork (leaf 131407411962059) (.fork (leaf 138004481728715) (leaf 132507057873069))) (.fork (leaf 130307900154029) (.fork (leaf 132507057823917) (leaf 139104396091565)))))) (.fork (.fork (.fork (.fork (leaf 132507057627309) (leaf 130307497500845)) (.fork (leaf 139104127393965) (.fork (leaf 132507192090831) (leaf 132507192090799)))) (.fork (.fork (leaf 132507192058063) (.fork (leaf 132507192058031) (leaf 132507191861423))) (.fork (leaf 131407411798191) (.fork (leaf 131407143362735) (leaf 1223161534422098876556561989742))))) (.fork (.fork (.fork (leaf 1223161534459014884902751813742) (leaf 4456943)) (.fork (leaf 4489711) (.fork (leaf 4588015) (leaf 132507192074417)))) (.fork (.fork (leaf 1228113899115946189564484649072) (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616))) (.fork (leaf 1228109365533442170262822191216) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424177) (leaf 4530727)) (.fork (leaf 4555249) (.fork (leaf 135806129692899) (leaf 138005152948451)))) (.fork (.fork (leaf 138005287166179) (leaf 138005018599635)) (.fork (leaf 138005018599603) (.fork (leaf 133605898215603) (leaf 139104933028083))))) (.fork (.fork (.fork (leaf 136905641320661) (leaf 136905641320629)) (.fork (leaf 139104664576213) (.fork (leaf 139104664576181) (leaf 139104933028069)))) (.fork (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973))) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461525)))))) (.fork (.fork (.fork (.fork (leaf 139104664330421) (leaf 141304224751861)) (.fork (leaf 136905775538391) (.fork (leaf 136905775538359) (leaf 136905775440055)))) (.fork (.fork (leaf 136905775308983) (.fork (leaf 135805995245751) (leaf 135805189939383))) (.fork (leaf 1242968575345848894931856703606) (.fork (leaf 4588023) (leaf 136905775456473))))) (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928)) (.fork (leaf 1247918824308831417896466317432) (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)))) (.fork (.fork (leaf 1247920940039705221737177874552) (.fork (leaf 4497955) (leaf 4522489))) (.fork (leaf 4588025) (.fork (leaf 139105067229403) (leaf 139105067229371)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139105067229307) (leaf 139105067163867)) (.fork (leaf 139105067163771) (.fork (leaf 139105067032699) (leaf 139105066770555)))) (.fork (.fork (leaf 141304224768245) (leaf 139105067245789)) (.fork (leaf 1257824460501553204927940493436) (.fork (leaf 4465183) (leaf 4489725))))) (.fork (.fork (.fork (leaf 4522493) (leaf 4432411)) (.fork (leaf 141304224751857) (.fork (leaf 141304224751809) (leaf 141304224686273)))) (.fork (.fork (leaf 141303956250817) (.fork (leaf 1267728283084202655529647472768) (leaf 1267728283084220674326203465856))) (.fork (leaf 1267728283084220674327277469824) (.fork (leaf 4489729) (leaf 4555265)))))) (.fork (.fork (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (.fork (leaf 1155085) (leaf 1171471)))) (.fork (.fork (leaf 1220629) (.fork (leaf 1237015) (leaf 1286173))) (.fork (leaf 1302559) (.fork (leaf 1318945) (leaf 1351717))))) (.fork (.fork (.fork (leaf 1368103) (leaf 1384489)) (.fork (leaf 1400875) (.fork (leaf 1515577) (leaf 1548349)))) (.fork (.fork (leaf 1564735) (.fork (leaf 1581121) (leaf 1613893))) (.fork (leaf 1630279) (.fork (leaf 1646665) (leaf 1663051))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1695823) (leaf 1712209)) (.fork (leaf 1728595) (.fork (leaf 1777753) (leaf 1810525)))) (.fork (.fork (leaf 1826911) (leaf 1876069)) (.fork (leaf 1892455) (.fork (leaf 1908841) (leaf 1925227))))) (.fork (.fork (.fork (leaf 1941613) (leaf 1957999)) (.fork (leaf 1974385) (.fork (leaf 1990771) (leaf 2007157)))) (.fork (.fork (leaf 2023543) (.fork (leaf 2039929) (leaf 2072701))) (.fork (leaf 2105473) (.fork (leaf 84122370514961) (leaf 96216998600721)))))) (.fork (.fork (.fork (.fork (leaf 137998441078801) (leaf 98416558759961)) (.fork (leaf 98418035154991) (.fork (leaf 99517546799151) (leaf 117110135758901)))) (.fork (.fork (leaf 138000991215671) (.fork (leaf 138003004481621) (leaf 138003138699351))) (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 11677319179))))) (.fork (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 16107044875) (.fork (leaf 123154966773776) (leaf 15033589856)))) (.fork (.fork (leaf 12886237248) (.fork (leaf 15033172003) (leaf 15033720928))) (.fork (leaf 16643981347) (.fork (leaf 105564793733166) (leaf 123156980039726)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136351119769646) (leaf 105565196386356)) (.fork (leaf 123157382692916) (.fork (leaf 123157516910646) (leaf 13087801408)))) (.fork (.fork (leaf 123158187999296) (leaf 131954281152576)) (.fork (leaf 136352327729216) (.fork (leaf 15033172035) (leaf 15033983072))))) (.fork (.fork (.fork (leaf 123158724870216) (leaf 123158993305676)) (.fork (leaf 123159127523406) (.fork (leaf 123159530176596) (leaf 123159664394326)))) (.fork (.fork (leaf 131956428636256) (.fork (leaf 136354475212896) (leaf 138553498501216))) (.fork (leaf 2236427) (.fork (leaf 2433035) (leaf 2482187)))))) (.fork (.fork (.fork (.fork (leaf 2629643) (leaf 3022859)) (.fork (leaf 3088395) (.fork (leaf 3285131) (leaf 3530891)))) (.fork (.fork (leaf 4071563) (.fork (leaf 4137099) (leaf 19932512272))) (.fork (leaf 2433059) (.fork (leaf 2482211) (leaf 2629667))))) (.fork (.fork (.fork (leaf 3022883) (leaf 3514531)) (.fork (leaf 3530915) (.fork (leaf 4071587) (leaf 4137123)))) (.fork (.fork (leaf 24764645428) (.fork (leaf 24764743744) (leaf 2236483))) (.fork (leaf 2433091) (.fork (leaf 2482243) (leaf 2629699))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3022915) (leaf 3530947)) (.fork (leaf 3743939) (.fork (leaf 3776707) (leaf 4071619)))) (.fork (.fork (leaf 18322407502) (leaf 19933020238)) (.fork (leaf 17517248608) (.fork (leaf 18322554976) (leaf 19127861344))))) (.fork (.fork (.fork (leaf 19933167712) (leaf 20201603168)) (.fork (leaf 20335820896) (.fork (leaf 20738474080) (leaf 20872691808)))) (.fork (.fork (leaf 21543780448) (.fork (leaf 22080651360) (leaf 22483304544))) (.fork (leaf 22885957728) (.fork (leaf 23020175456) (leaf 23959699552)))))) (.fork (.fork (.fork (.fork (leaf 24765005920) (leaf 25301876832)) (.fork (leaf 25570312288) (.fork (leaf 25704530016) (leaf 26107183200)))) (.fork (.fork (leaf 26241400928) (.fork (leaf 26912489568) (leaf 27449360480))) (.fork (leaf 27717795936) (.fork (leaf 27852013664) (leaf 28791537760))))) (.fork (.fork (.fork (leaf 28925755488) (leaf 29328408672)) (.fork (leaf 29462626400) (.fork (leaf 30133715040) (leaf 30670585952)))) (.fork (.fork (leaf 30939021408) (.fork (leaf 31073239136) (leaf 31475892320))) (.fork (leaf 31610110048) (.fork (leaf 32549634144) (leaf 33354940512)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 33891811424) (leaf 34160246880)) (.fork (leaf 20738605168) (.fork (leaf 21543911536) (leaf 25302007920)))) (.fork (.fork (leaf 25570443376) (leaf 20336017528)) (.fork (leaf 24765202552) (.fork (leaf 33355137144) (leaf 46574649350))))) (.fork (.fork (.fork (leaf 7586487) (leaf 46708883464)) (.fork (leaf 7881631) (.fork (leaf 7881401) (leaf 46843117578)))) (.fork (.fork (leaf 8176315) (.fork (leaf 67116753595) (leaf 46977351692))) (.fork (leaf 8471527) (.fork (leaf 8487913) (leaf 69532967613)))))) (.fork (.fork (.fork (.fork (leaf 69667201725) (leaf 47111585806)) (.fork (leaf 8766475) (.fork (leaf 8782861) (leaf 71949181631)))) (.fork (.fork (leaf 8799247) (.fork (leaf 9061423) (leaf 9077809))) (.fork (leaf 9094195) (.fork (leaf 47380054034) (leaf 76781609667))))) (.fork (.fork (.fork (leaf 76915843779) (leaf 77050077891)) (.fork (leaf 9667705) (.fork (leaf 9684091) (leaf 9700477)))) (.fork (.fork (leaf 47648522262) (.fork (leaf 9979039) (leaf 81748271815))) (.fork (leaf 81882505927) (.fork (leaf 82016740039) (leaf 10273987))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10290373) (leaf 10306759)) (.fork (leaf 10568935) (.fork (leaf 10585321) (leaf 10601707)))) (.fork (.fork (leaf 48051224604) (leaf 10863883)) (.fork (leaf 10896655) (.fork (leaf 89265382093) (leaf 48185458718))))) (.fork (.fork (.fork (leaf 11158831) (leaf 11191603)) (.fork (leaf 91815830223) (.fork (leaf 48319692832) (leaf 11453779)))) (.fork (.fork (leaf 93963576017) (.fork (leaf 11486551) (leaf 11502937))) (.fork (leaf 48453926946) (.fork (leaf 96379790035) (leaf 96514024147)))))) (.fork (.fork (.fork (.fork (leaf 96648258259) (leaf 96782492371)) (.fork (leaf 48588161060) (.fork (leaf 12060061) (leaf 12076447)))) (.fork (.fork (leaf 98930238165) (.fork (leaf 12092833) (leaf 99064472277))) (.fork (leaf 99332940501) (.fork (leaf 12355009) (leaf 12371395))))) (.fork (.fork (.fork (leaf 12387781) (leaf 12420553)) (.fork (leaf 12649957) (.fork (leaf 12666343) (leaf 12682729)))) (.fork (.fork (leaf 12715501) (.fork (leaf 48990863402) (leaf 106178880219))) (.fork (leaf 12977677) (.fork (leaf 106313114331) (leaf 106715816667))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13256239) (leaf 13272625)) (.fork (leaf 13321783) (.fork (leaf 13551187) (leaf 13567573)))) (.fork (.fork (leaf 13616731) (leaf 49393565744)) (.fork (leaf 13862521) (.fork (leaf 113561756385) (leaf 113695990497))))) (.fork (.fork (.fork (leaf 13911679) (leaf 14157469)) (.fork (leaf 14173855) (.fork (leaf 14206627) (leaf 14452417)))) (.fork (.fork (leaf 14468803) (.fork (leaf 14501575) (leaf 14747365))) (.fork (leaf 14763751) (.fork (leaf 14796523) (leaf 49930502200)))))) (.fork (.fork (.fork (.fork (leaf 15042313) (leaf 15058699)) (.fork (leaf 123763548905) (.fork (leaf 50064736314) (leaf 125777060587)))) (.fork (.fork (leaf 125911294699) (.fork (leaf 126313997035) (leaf 50198970428))) (.fork (leaf 15648595) (.fork (leaf 15664981) (leaf 128327508717))))) (.fork (.fork (.fork (leaf 128461742829) (leaf 15714139)) (.fork (leaf 50333204542) (.fork (leaf 15959929) (leaf 130743722735)))) (.fork (.fork (leaf 15976315) (.fork (leaf 130877956847) (leaf 16009087))) (.fork (leaf 16254877) (.fork (leaf 16271263) (leaf 16304035))))))) (.fork (.fork (.fork (.fork (.fork (leaf 50601672770) (leaf 135710384883)) (.fork (leaf 135844618995) (.fork (leaf 136113087219) (leaf 50735906884)))) (.fork (.fork (leaf 16861159) (leaf 138260833013)) (.fork (leaf 138395067125) (.fork (leaf 16910317) (leaf 50870140998))))) (.fork (.fork (.fork (leaf 17172493) (leaf 140677047031)) (.fork (leaf 17188879) (.fork (leaf 17205265) (leaf 17467441)))) (.fork (.fork (leaf 17483827) (.fork (leaf 17500213) (leaf 17762389))) (.fork (leaf 17778775) (.fork (leaf 17795161) (leaf 18057337)))))) (.fork (.fork (.fork (.fork (leaf 18073723) (leaf 18090109)) (.fork (leaf 18352285) (.fork (leaf 18368671) (leaf 18385057)))) (.fork (.fork (leaf 51541311568) (.fork (leaf 18647233) (leaf 18663619))) (.fork (leaf 153160819457) (.fork (leaf 51675545682) (leaf 18942181))))) (.fork (.fork (.fork (leaf 18958567) (leaf 155308565251)) (.fork (leaf 155442799363) (.fork (leaf 18991339) (leaf 19237129)))) (.fork (.fork (leaf 19253515) (.fork (leaf 19269901) (leaf 19286287))) (.fork (leaf 19532077) (.fork (leaf 19548463) (leaf 19564849)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 19581235) (leaf 52078248024)) (.fork (leaf 19827025) (.fork (leaf 19843411) (leaf 162557207305)))) (.fork (.fork (leaf 19859797) (leaf 162691441417)) (.fork (leaf 162959909641) (.fork (leaf 52212482138) (leaf 164973421323))))) (.fork (.fork (.fork (leaf 165107655435) (leaf 165241889547)) (.fork (leaf 20187517) (.fork (leaf 20433307) (leaf 20449693)))) (.fork (.fork (leaf 20466079) (.fork (leaf 20482465) (leaf 52480950366))) (.fork (leaf 20744641) (.fork (leaf 169940083471) (leaf 20761027)))))) (.fork (.fork (.fork (.fork (leaf 170074317583) (leaf 20777413)) (.fork (leaf 52615184480) (.fork (leaf 172490531601) (leaf 172624765713)))) (.fork (.fork (leaf 172758999825) (.fork (leaf 21350923) (leaf 21367309))) (.fork (leaf 21383695) (.fork (leaf 52883652708) (leaf 21645871))))) (.fork (.fork (.fork (leaf 21662257) (leaf 177725661973)) (.fork (leaf 53017886822) (.fork (leaf 179873407767) (leaf 180007641879)))) (.fork (.fork (leaf 180276110103) (.fork (leaf 22252153) (leaf 22268539))) (.fork (leaf 22301311) (.fork (leaf 53286355050) (leaf 184840069915))))))) (.fork (.fork (.fork (.fork (.fork (leaf 184974304027) (leaf 22596259)) (.fork (leaf 53420589164) (.fork (leaf 22858435) (leaf 22874821)))) (.fork (.fork (leaf 187390518045) (.fork (leaf 187524752157) (leaf 187658986269))) (.fork (leaf 53554823278) (.fork (leaf 23153383) (leaf 23169769))))) (.fork (.fork (.fork (leaf 23186155) (leaf 189940966175)) (.fork (leaf 23202541) (.fork (leaf 23448331) (leaf 23464717)))) (.fork (.fork (leaf 23481103) (.fork (leaf 23497489) (leaf 53823291506))) (.fork (leaf 194639160099) (.fork (leaf 194773394211) (leaf 23792437)))))) (.fork (.fork (.fork (.fork (leaf 194907628323) (leaf 53957525620)) (.fork (leaf 24070999) (.fork (leaf 197189608229) (leaf 24087385)))) (.fork (.fork (leaf 197323842341) (.fork (leaf 54091759734) (leaf 24365947))) (.fork (leaf 24382333) (.fork (leaf 199740056359) (leaf 24660895))))) (.fork (.fork (.fork (leaf 24677281) (leaf 24955843)) (.fork (leaf 24972229) (.fork (leaf 25250791) (leaf 25267177)))) (.fork (.fork (leaf 25545739) (.fork (leaf 25562125) (leaf 54762930304))) (.fork (leaf 25857073) (.fork (leaf 211821126449) (leaf 3157))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨bLLLLLLL h sub fit,bLLLLLLR h sub fit⟩,⟨bLLLLLRL h sub fit,bLLLLLRR h sub fit⟩⟩,⟨⟨bLLLLRLL h sub fit,bLLLLRLR h sub fit⟩,⟨bLLLLRRL h sub fit,bLLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLLRLLL h sub fit,bLLLRLLR h sub fit⟩,⟨bLLLRLRL h sub fit,bLLLRLRR h sub fit⟩⟩,⟨⟨bLLLRRLL h sub fit,bLLLRRLR h sub fit⟩,⟨bLLLRRRL h sub fit,bLLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLLRLLLL h sub fit,bLLRLLLR h sub fit⟩,⟨bLLRLLRL h sub fit,bLLRLLRR h sub fit⟩⟩,⟨⟨bLLRLRLL h sub fit,bLLRLRLR h sub fit⟩,⟨bLLRLRRL h sub fit,bLLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRRLLL h sub fit,bLLRRLLR h sub fit⟩,⟨bLLRRLRL h sub fit,bLLRRLRR h sub fit⟩⟩,⟨⟨bLLRRRLL h sub fit,bLLRRRLR h sub fit⟩,⟨bLLRRRRL h sub fit,bLLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bLRLLLLL h sub fit,bLRLLLLR h sub fit⟩,⟨bLRLLLRL h sub fit,bLRLLLRR h sub fit⟩⟩,⟨⟨bLRLLRLL h sub fit,bLRLLRLR h sub fit⟩,⟨bLRLLRRL h sub fit,bLRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRLRLLL h sub fit,bLRLRLLR h sub fit⟩,⟨bLRLRLRL h sub fit,bLRLRLRR h sub fit⟩⟩,⟨⟨bLRLRRLL h sub fit,bLRLRRLR h sub fit⟩,⟨bLRLRRRL h sub fit,bLRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRRLLLL h sub fit,bLRRLLLR h sub fit⟩,⟨bLRRLLRL h sub fit,bLRRLLRR h sub fit⟩⟩,⟨⟨bLRRLRLL h sub fit,bLRRLRLR h sub fit⟩,⟨bLRRLRRL h sub fit,bLRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRRLLL h sub fit,bLRRRLLR h sub fit⟩,⟨bLRRRLRL h sub fit,bLRRRLRR h sub fit⟩⟩,⟨⟨bLRRRRLL h sub fit,bLRRRRLR h sub fit⟩,⟨bLRRRRRL h sub fit,bLRRRRRR h sub fit⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨bRLLLLLL h sub fit,bRLLLLLR h sub fit⟩,⟨bRLLLLRL h sub fit,bRLLLLRR h sub fit⟩⟩,⟨⟨bRLLLRLL h sub fit,bRLLLRLR h sub fit⟩,⟨bRLLLRRL h sub fit,bRLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLLRLLL h sub fit,bRLLRLLR h sub fit⟩,⟨bRLLRLRL h sub fit,bRLLRLRR h sub fit⟩⟩,⟨⟨bRLLRRLL h sub fit,bRLLRRLR h sub fit⟩,⟨bRLLRRRL h sub fit,bRLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRLRLLLL h sub fit,bRLRLLLR h sub fit⟩,⟨bRLRLLRL h sub fit,bRLRLLRR h sub fit⟩⟩,⟨⟨bRLRLRLL h sub fit,bRLRLRLR h sub fit⟩,⟨bRLRLRRL h sub fit,bRLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRRLLL h sub fit,bRLRRLLR h sub fit⟩,⟨bRLRRLRL h sub fit,bRLRRLRR h sub fit⟩⟩,⟨⟨bRLRRRLL h sub fit,bRLRRRLR h sub fit⟩,⟨bRLRRRRL h sub fit,bRLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRRLLLLL h sub fit,bRRLLLLR h sub fit⟩,⟨bRRLLLRL h sub fit,bRRLLLRR h sub fit⟩⟩,⟨⟨bRRLLRLL h sub fit,bRRLLRLR h sub fit⟩,⟨bRRLLRRL h sub fit,bRRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRLRLLL h sub fit,bRRLRLLR h sub fit⟩,⟨bRRLRLRL h sub fit,bRRLRLRR h sub fit⟩⟩,⟨⟨bRRLRRLL h sub fit,bRRLRRLR h sub fit⟩,⟨bRRLRRRL h sub fit,bRRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRRLLLL h sub fit,bRRRLLLR h sub fit⟩,⟨bRRRLLRL h sub fit,bRRRLLRR h sub fit⟩⟩,⟨⟨bRRRLRLL h sub fit,bRRRLRLR h sub fit⟩,⟨bRRRLRRL h sub fit,bRRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRRLLL h sub fit,bRRRRLLR h sub fit⟩,⟨bRRRRLRL h sub fit,bRRRRLRR h sub fit⟩⟩,⟨⟨bRRRRRLL h sub fit,bRRRRRLR h sub fit⟩,⟨bRRRRRRL h sub fit,bRRRRRRR h sub fit⟩⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348555,29856974738307892275596510602104845,244597423605448176702958263867608043536,249914984625695158228834904699001540630,200727545178449032575217684647669960729,3644649027684030516660369002522,740639543324,779294511134,204715715923834479875035254791665913891,2795589178279578608743152335584827031729545696354209435687,42512821916204311943080085215842345,180786690887057399296261342489443831851,24907690380234662015093871099580462,65041907921175605201674990179909239969990794612783,180786690887057399296261375476134842417,4536095224758256227553485590578,32886730854116157514563312765433374896712696565814,40161567950068951842328705229721662,334986226631124635566015799560618381375,1644360053834124851059899494347431228936256,13470597561010530488816491844017154292746227777,204715716399240931661029344854877540420,43567269502090665129625028923592775,196739373710084838569004015051107209289,3169205089899514502266808701002,334986226631124635566015735788138664011,140940972109,143085244494,3644650234838908657026756776017,337644439194149424428049649083057311828,3644650234838908665822849798229,41216362200273177183272971102195800,337644682622678749505226878858565652570,271179793743935201530920368754601496667,42269670743487100654289191162679390,139865002082,18174821778778030903185250628276325,140938743910,270831410762619478095171687,3644632100508856551023087980652,148882298479669848091558929442999242861,30506011840789780518678424959225968,30506011848043778176203174583111795,2991094064391856910206391095413,26854801702185222375792807223038071,28337441763843861024889,212692057929625910616795628322530791547,329668097554835392535778668967513034876,2206991148294064896001969964121238533673771585601999573120,39674790119581311752153971198857346,3169281252668872079474821173379,196739374274607258476056057037340283013,25962752021863400093065534578921609,25962752094399687139706233443356810,36348613611995264012430942070116495,24015492156778941693797094019338385,1644360053834124851057981014944967000494226,196739374185455023761037313553412001942,24016036828635119678110564402598040,265862232723678548598829126245079847066,24015571433298488652639064568369311,196735561181581219780415100482062913696,3169205088866370713557492830369,43162096766047774152942870219264164,24989711368122979023220606944546982,24990355211791360284353322327609511,751328401830199965595201289394025873053751355124289704,206045106198743160141951853787515392169,43242750948432238402841872903016619,29856964834787577992554311409111212,563780948141,29858083935000943687662457752916144,285803329997958015855437189731939979442,271179793743935201531046476141237637300,268522230287321814523025502058417098933,12718657954673922230,272509914334104937877626920767195189431,256559178146972442688442053022855467192,309729758609033860721114281497066016954,3723878398533908730527130325181,37889938074459964754846613085688000,265862476172014914599720371986606067905,206045106109543777319842030178771079362,297767842154862020708585894520412967110,1644360053834124907879560590187592115753163,265862395022569459364472591800288678092,265862232723678548598829143839681810638,32454242362093741088905258800255185,2911758290802637286683556647122,2341300877963929563555027474510490168103123,4575694797429831507103958143190,2003742094175831478059071972453712238383322,25962752089563983969351706162401501,289791500535351403257753963260164870367,724429103592760930813319088307002816201993649027813601,271179956122054270383555546618413191395,4912455596463784758257670164709,37321971159045143031472553543995623,4437082994599965164110731022568,670546459621762834774945103569035456607885044357271786,289791500822561956476607493682885169387,2341300881777161219535163002771723456516332,149533593837,311059879228909325849004238567654428910,244597424051106590845695162835050860784,34887794776707811614253449079099634,244597423595537402833829644264231375091,244597423605431251003163465779297947893,25962752089563983807211123655053559,7405832655303098032860190200639126858159774909499028279545,41657524977320113908159717963498964063937754140925,3961659608259324773984574607616,42594189297145527381072347183255810,487103097633259052834498305780437666576614059545738941324945625355,24015016763624158979734246875468046,212692057483966287548203083734434746640,2504646385162247045344412018594736892186899,4575714140242945341170752360724,4912455596463820795857493037333,329669314529129430118844100839923421463,212692057454238801643915383324452229401,370208171786582749821717556676824928538,329669314529127012267078770800868200731,47008578060688222782151017944038001101139749994720218099749149,88431287059663199562172769293745761180961433719072,44542568424457712653901311507501346,196739374274643526250824648695112405285,200727545010123037155373195676716568870,206045106198739534249954757431967027496,212692057454248473050364196373801210154,23447356888771741744569669006987565,41945152189828673927506035142103342,372204367044940739490769006057225261361,334986226591504507170974256626002563378,24016036850396227171037260188619060,3410846323653959661689171363596460951628110154217490283866165580140853,2733473160643470340087429075254,30830976061325863755319075577106745,999813279286761791826310117152228161210990778504024380,2693952182760441666778899550527,3268289863133308068728265838912,40242687689799242288995239051301187,291121134486348403863161126539186868548,364891259803443086330102328435703550280,305741993383089884747231710163694391626,24502874186638529578146048844829003,30830530399284353119650679734309197,2373977959347879584934389398718513078210896,3941850149484205748954369036625,4476666848432088471460024291666,35537218114064400044272287634624851,2674044785497858175912212894039,904031575804392245143645056591249485087655456158093657,24502874109260193320881697697501531,148460835164,204715715824799277322554708348766392669,281149896068993386337162483638041842016,22392612138036380899976930207600993,244597423595537402833757533893366813026,1481023850745307100354381416260042962178403,1101580559825538042718301262144090851154053824177017190,30506011845625926320801133582651752,110356576607101797108096338200095887757124739273067,24015571422417713554258430401974638,357580506064339553743470572625137242479,1481004570367263352856031381048371540398448,83315585216081135436639449606508929205014251966836,380176407275923842260080016913644009504578146004177272,670542075116785507851741543563235924889360527438319996,30506011845625926320801136804270461,362232804049586759298633897336118448511,134470283181828374355261384539073572209962262991232,32453915510862602248077773164024194,25962752096817538833002882751959429,6779657420542355,2115496342393236,277585170837,2278376288915862,2278446619005335,18701063500433559960,2515960458219929,297460470170,2436795620888987,297997406620,2599543206154653,2603941789536670,2678717707162015,2841455628620192,2845854212002209,355985363362,3008611461075363,3004212877627812,24646540691069374885,375316255142,3078988795253159,3171359046341032,3237337797071273,26556300031150363050,3241736380453291,26592333226215838124,3334106631541165,415049552302,415586488751,3558424720544176,3576019054072241,444579877298,3641997804802483,3721181969551796,455856722357,3804755053810102,473575625143,484851290552,492905337273,493442273722,33907071830413578683,4200627558519228,34447569756932641213,4205026141901246,34483602951998116287,524584587712,532638634433,4363375143784898,533175570883,4367773727166916,4460143978320325,4526122729050566,37114026193925542343,37150059388991017416,572371931593,4688870314316234,572908868043,591701643724,592238580173,592775516622,611031355855,611568292304,5018764068295121,630361067986,630898004435,5168315903349204,5172714486731221,631971877334,649690780119,5326664905298392,650227716569,5331063488680410,650764653019,5339860655444444,5485013907116509,5489412490498526,5493811073880543,671168238048,5731324913029601,46951009289480147426,5735723496411619,46987042484545622500,5740122079793637,5894082162037222,5898480745419239,48392416258547159528,6056829747302889,6061228330684906,740433039851,758688879084,759225815533,6223975915950574,6219577332503023,6223975915885040,6382324917834225,759967093234,798422176243,6379583118152180,827416744437,42350324925871564904188193846432246,42674843479529991630971349867008503,41701287818554711450621881805279736,42025806372213138177405037825855993,41701525532058245126122195164402170,42837340469862738669863241236419067,42999599746691952033254819246707196,5268800961895575607762986799613,42675318935560134062768136188400126,43486615319706200879726026239840767]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 17437644086699865429362259208933531998889387882980345472522129070328008200645140193518859400805418643936850959256903074343906644865693929429480517697764040937288960019349581966555056234201884034975175116003773508174880962586745491335131559174796127266404516800517304721265840399904336107334941676453434765228955307915294751865340236998680310284259492485697225848878686059021288234474924288602058726943923408291319357208704586095603457761084238174919203814438753644578282137717633673681943110097656523568319065640383912455959283117603491703526384179629045954522696258825387714050747969307346702460241404467096268686143506071063494463397929255996572968827700476018520575398144436680128615615786383978491534677174113176901125881593059290468721330351290819678167398518609135908849585625618849490155748894086439006335911779418463185759463406595023581153625019644889340524814691532349582822986926260655573832785629325931233207494383704325321670762851029269865716077139293402252595994134035521050401262715219324977533195544597109996451791244853004316296783156820042665934193254490656208041652124561657490006900205710470415018886280664111033133343363509389678240008087946809230142439680610472257999621062581784866757782862804958894664563736785707587924819046052122182679665167909002065174515066855718126685413965276561901370132543575493080866951435924395356541526637556704076770781138548669920912863391173081288303656585301463374438379471428375081617597108786064994595111280643168771304531003143228059139813702777447388009129776764861054107261912091565334978250528560918418606672029586924390473713806029324984858643656076619417545711811831302367771884211834878415198353468891344411015363237256013371158229426225874826349717519252844071378680596825174552027867611275068889453364640497607900904276711118365814092803101103864283245698497999337816029736679021995843150332788342721492673474747168390729017579377474534446480938648680442029543021719881344384273335905714567905336960222073846022860190002662910237198046202110237576631864682825801492837472194880336567879794695492366794710071669637686148494520539499893744709926814312588987469288086240866754249904436785025225410621388364988869810969412245595957044079905732777369879875281700711934069762775184105373649169494026455498502209079886940276059915478279923175895715272906921923392098217065370972555310106833746801765917394679003731531508697887165361687760147574798318043031822261658718618160325109468591030049283095226614668670848343788396524924361680673376131325424811267436283791361649556346385578813013836350053848521051869284033130597073725734993726168865815442532179706535444606325559138299084123141330541312262264209988492151253235590931495797944081383076548895003100334595074676410278269451121708319978372033591634531495527996187107174236976326883453519485070250792932767619546409365612001116141446766431844448467079408487285336558705467297072261229108820326313266821794062302650030720740811483145291624028178737326460366562605882068083238989138854496606730957049861393067505126581640464783223997344441222543006575747377522057876243696431264423530005022913113740467302160193598418391471554256497042942136057378570286587612263956689925686282525528851669707239624166648990820284725252967036569227684778050311754393441042713527217958267494080152222340148802791502706865538323286267382200401901240697658099104846886137942783393623646206769944264457026910688875267358093763744960940289198448635164100084911888587004643543004042529821474842102105814160425225933659362714890641558196793441819262295288102080789180575251631053819495381452846953054358409813679274015429891205567276217407413328730205800956010892280507743845257686556681673222719983784301403211269159208437074895573717293596311646770366773101093631415747852433664207320964288278920853583725376570917526300412991083093539463005685421575352135902654902889496643188688827860565520222539027688889657775721209575606455993648954394669947697017229038318103758810628406232380795266510391253888164561082462440689537722292788466696384737284110995801855425074725817728859581228802723802479016951968377028666050253718161406)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [43163305017288257338825382549656064,364226646043264133107989607926538965509,366885102034833964853797222047099654662,44461359499843887198057040104985097,45110396607160740651623352146137610,45110475893359959425771834543510028,45434994447018386152554990564086285,6383830012924430,428116468541277960016400,6225499801588241,52248051546043519506,52284005576271794707,6067168516379156,50950777357238407701,50986810552303882774,50986810552840819223,2115496879329816,38411225464251290137,42338843729609691674,42374876924675166747,49617549139278893596,49653582334344368669,138791064094,41944676733798531495709248820711967,41944914447302065171209562179834400,139867361825,139865526819,42269195287456958222492404841288228,359574347820303422838487100194582172198,359574348058016927552826283215557759527,146312368680,362232803811873254584294714315142861353,2273827090666026,18665034552262857260,152889137202164522095150,1255007116998648201488962095,21944055306442707504,23277204359028085297,23313237554093560370,41113715096846602805,43636038753577603638,43672071948643078711,43744138338774028856,44933233776471642681,44969266971537117754,45005300166602592827,48284320920782443071,48320354115847918144,3247560071218918670241763905,140937695810,140937761347,140938351172,140939399749,42593713841115384949275560861864518,142013141575,42918232394773811676058716882440776,42918707850803954107855503203832393,143085048394,143084982860,143085179469,143085572686,143086817871,43242988661935772078342186262139473,144159904338,144159576659,144160363092,147384472149,147385389654,147386438231,147386045016,147385913945,148459786843,367549715795012918075909942556264239709,44867086978116139380684467528077918,149531693663,149533397601,370208172024296254536056739697800516194,150607008355,150605435492,372866627778152581567525170797385618022,372866628015866086281864353818361205351,19962229575693832808,168843247157654109885033,174452390421551515243114,174747574355527887032939,24610511742898672236,27313001374957048430,36537499319772713585,37077997245754839666,2490680126233275344200209011,2493098273020409781902447220,46951013536911856245,46987046731977331318,47023079927042806391,3150828886963148346994135672,3153247033750282784696373881,41864200768830801872999792976761466,42269848960903835281478738002481787,43243404621879115461828206064210556,148884245591001468287138688395452256893,148886192702352436609161210752733155966,43162037289307330768059620097659519,43163225779453746131677400647471744,151550165707424217202595871366659052161,43163245588912521484900635319145090,43811946032154885476094455557788291,44542112777886345611356556604084868,148889438561396113901364264429764612741,43893095480028267547037878207058566,44866651141003547727387346268787335,45191169694661974454170502289363592,45515688248320401180953658309939849,148889600840482401890080879241909703306,44461220852975272587126889360790155,148891385910417061623326733896392774284,148891548189500931760440148247207416461,19148456740462739700920832449974926,45110416416619516040888584421905039,156867078403699560462169804471293448848,45435014256477161523720047385776785,162184964378319173657598770715233882770,44136959851301934857934275641283219,24646544938501083796,1654001337200129182779970197,25223076060085621398,25943819126769259159,25979773156997534360,26520271082979660441,26556304278045135514,1782163117026353967805829787,1784581263813488405508067996,29150615160069886621,29294747940331786910,29835245866313912991,30483922543940473504,31168553250184499873,34411540808761938595,34447574003827413668,2275465061998144410688950951,2311737263841194171824935592,2314155410628328609527173801,35744769027258389162,35780802222323864235,25963197756440607443559670334100140,40242836246231619887554211526120109,32778592564370338686892761481745070,37159692081219635016118158491751087,2537306182768653730646776735326635909780144,5031294213900534324130001359537,2931508511770125558515583161010,2931578632419250345192301826739,2931520601028285667213412930228,29857420399139886651724736125899445,37322020676646271670718814619046582,32291636424574613711617968346075831,3169281252668908119266956415672,3169281252668872081673844429497,2852329912262680086762054226619,2852329916837526664636671988412,4437086614293784211702045217469,4437010451524426632295009489598,4437086614293820249297304687295,3723878398533908730527935632064,3723878398533872701730916668097,3723878398533908756916214698690,5070913132336810622118589895363,5070913132336882697304813867716,5070913132336882697309109883589,3723869935610413541557664486086,3763492480381300689683561190087,3723878398533908756920510714568,3644650234838872628229737812681,2674044787859293618926168249034,3327698894432680633322242052811,216680227991626147812073671582868935372,4516285764802221305012859179725,4516285765982939033117443494606,4516285765982939033116906623695,4912455596463784758257938600656,29856974740725743914825768683082449,3941850147122770305940413682387,3307908780684068547398021354196,3307908780684086572792720855765,3406927058127680724413459469014,216680227991626147811965585191812043479,4991683760158784831759117456088,4991683760158820860556136420057,3723878398533908756920509666010,2931567749578026538715247284955,2931509719957967308410813944540,3248480404358026903089242706653,3248480404358026903088705835742,2753243933792595895187973280479,216680227991626146631373964474400740064,3684259481425906158219732587233,4714380351965818014969986159330,5031297842006212819711761978083,4991675297235325671585865274084,4991683760158820886948710453989,4991683760158820886944415486694,4991683760158820886948711502567,4516285765982812925730270483176,4516285765982939033117445460713,4575694797429831507103957062378,4516266421989107470946063880940,215350837706835706419815510222974325485,215350837716757361802056450171237143278,4575714142308998702819847901936,4912455596463820795851050586865,4912437462133768681051288769266,4892646137688395506226247963379,4120135278462438794664872514292,280485769175762097949789580204547707637,4971874301383395579727426818806,4892646137836059539611007259383,4734189810446059357424277459704,4833217762395335503453114077945,4833217761362263787724288037626,3090043418600422826864724939515,4437086614293820240499064181500,4437086614293820249297305211645,4437086614293820249295157203710,3169281252668908119269104423679,3644650234838908665829293298432,3644650234838908665829292249857,3307908780684086572791647113986,3307908780684086572792722690819,2931567749577900431328611144452,2931567749578026538715785073413,2931567749578026538715784155910,2931567748397308810611199841031,3248461060364195340917863093000,3248480403177309174984658391817,3248480404357900795702069695242,24014927634359034497631122274652941,3723878398533854687332139701006,3644649025913053013600563106575,36348613611995264012428742509990672,24015492156778941549673108507726609,40242687689799242252902669551702802,24015571433298488742719854550979347,24015571433298488598595869039923988,36348613544294680262278551577203477,25962722379003041012127721604518678,25962722369331634563314672255537943,29856964829951874714095794441851672,40242836246231324739633639013782297,41216391921713714539212265485669146,2931530272877618485211369181979,24015403004544226530929624579445532,24015492193046716318264766279848733,30506011848043778176238358955201310,40891873368057206489992163032306463,40891873368057206489992155247579936,25962752096817538851015082238055201,244588337076039802588127547318951383842,29856964829951874786206165306413859,244597423605431251003163463579737821988,83315719085894516680591819105786806778409060930341,40891873363220765035519318435795750,88431287059663199562172769293745761110584368042791,670542075116785507851741662411524325383940063627776808,16414829489969283978913743081716961672618578729,59459674890208201036099136939375703364598566099826459122176810,4549711394572603867728902718383357571207631660,380174945595684516549026326257481155495175885068276527,30506011848044368562144912617509681,35374939035030261663501614721930037,3114405128405215571334709015980356638424259097627136955191,3211666669366701461346791100682493295813825337,22392701337419202919728546404504378,354244615838900883189965544579389297468,36997412994932974555177245632369470,212690516020814649356533831414234649407,265862394982955378107340423002442961728,134471353372573996202513605735724408152606538601283,353584789282056866021444330250694628165,24015403025096113002293316307948360,36347989618887365047954577283879754,10544766670267242386942714080437423178983288814222006817611,1481023850745019859579198114395175669470029,108163253709872121097190598311940256327146248868687,203386082170886125924148074849304646480,36347989610424589072672802137445201,252563705030931376126233574522846286675,7239232804119049745371730425634590856876680098575943128531986326590300,2983744684386489142960206819863361318032223,265862395022569459069324686621476655969,265862395022569459364706811967606887266,1481023850745307100354381416260042961982307,305740289611161948329642283204863234918,30830530399283615249872336041448300,345595066740414468456295779262844568961350184391630246117627966708198163157870,305740289611161949215212099532488086384,372203474579307724337596985681841820530,3479275619725248328983523385117586881175982964,244591987919657472651178308204752180085,40242836246231324307301269732037494,163707363415856724000925370810305104239307542401913,212690516020836410021178806148493480826,212690516020761455292052988652118086523,353584951541336113086410922290035364733,351586728002396426389944414199244493695,30506011845625926573037897893188480,24442994367447147274280872673835230526830547841,3746884554131760994724474461358798584930210691,25962752094399687247816819930993540,3961659608259324773984574411654,2989189200878030173784345196095361887769479,2983763960870201307830141863225470468756361,30506011840787713978897221459547018,3054523415326850358769313120722261384369039,285799435537612702230394078295844393872,110356576607101798487359663146507944383646524543889,110356576607101797108096341828201692331500465591186,2880193821469335973430541766318724724396947,1677031144686099795064038543006562897466261,1742330799531637332532295116406770067084183,37240900967143111301280301044536216,25962752094399687139712835882324889,25962752021863695313050305719440282,212686865177187307444816908431369081756,24015403015424558907461287151801245,34888101768912445249923409650324382,265862475865002155865607695309296112543,116933333969600480352114218839570596634801348809636,26611551471292768548348385963545510,24015403003335005581428613681812391,4516285765982921018718397141929,40891873368057206489992157663499178,41216391921715633288841700593537964,37159860451945310204367207345001391,84046336045639610483457954430527132965417652327345,46408252841299297150888702960072397245341115945908,36997581374121130480728698708562869,372204042546194121397460360335843201976,32453905642403350847595833979311036,372203474559489802933572223882201469886,4991680133381362016668612301760,4728248039213607473803321072649480717419746241,265862476172013705378482625205320029122,305742966938750860027394045231904461764,751327671079381300143742187551609514912241527158019013,3114405128404368115794575498863585692045426701708126655431,180786690887019922300633359198328099785,29856974740725743986881163159966668,24014927634359181999515117696553934,5031294214637899650934769095632,7405832655303098032860191661279645585153106096633852203987,269408099156990343750078204944663368059641247310123988,353595011675925481313622101479824364501,116933333724601831631168808249352161979095040955353,4991683760158820886940388955098,34887794776707664004217072038155227,305741587804222453913786439643521487836,341258444614200906683808091031364788934652587824747486,2931567749430452586125570872288,168821191800840131848027118312841203506587338118115,24015403004543931401038843735184356,196739779833653141571135832632496231397,285803329839493228493781202322612229094,24015403015424263777570506307539943,882052314252975424582828020148779294509646996584400318874365531114,16414829489969283978913743081716961676645405679,16414992826172372786782687032019830715854656499,9024219817992744870435958954572464298066815942094332924923,36348613616830967308897256181634045,36348613616830967416983647238525951]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1067461058758256904275760186817707113319334750186561973714993059032269153186738307464830321708968597333416142554571352605646920322924870709729320424459100207465588560280131121285878129244295279247196596625511014931885764727336306368918936519541136964511000038624472539226428747043077163340983792488439666503269818546935794739698117729831857620750771884432441152755606938927620389255455466196500001753964477746555403455835302185662512369675284657423343733432617251659009575007474242149489763731297256893332310898019615361111360540977871112495723483429269130264925837855732547044691124357273761195469589635889329275494599022056018769157994482352784981128120506838772307341812094324838252531793052488229448940320803694418711095957668132142729422704978497649708378704339885962516137584726861525319114513710604195367027410544989929479874218011337397148666716263099855391374701942751304054493205869342171517672125137674143708892273200780279703998885451185271075347763402174169259582893331287153273664135296055648025770502656744419480494935193066620124934228387182337860688745841393626588158534145784238862028179355076904342636503448468700340131013462696720260879830152453666941882745916424719690481680497845453501290545756347554238004164994376880273514795073266111901921813021263679482642050968706875866771431847952307309292650101380019102048209619795770424723109911857915522658125505725641417108621853698449242555469287618861959043869847654975820581198262113472167490049399377337608843414182155456992628503441301356272469690624161419305012976682857358882597630541549358959610325081912985512918085014986565594166789805290045273489135997562161317155539888927475031596965366903409971338847636099429426427470525500543521725738238539352117675232704334501520555590829112730628676966287056941901179716062266850230529080138076297603543924559764675349629274636074648930107115188852069426954274920207767199060903428759644778308830417333038577128526847883876784926100833750568264836767046690109643439995868515668442020670582707473714467514711895977337708582500673062912093986059815953651476877554500090366446123619105551278469540649747061209987221556711453366856169173212947081972533167322031912004035466775906900223828067248487893126459603220634223783921702970750952917699597807813531838843061760032059428276160797536268266395284872764918684898456191143713483863801217789118708980478121974541237980057299138448123043874002404190103356426867057646961439532264924144978428159735892920950904748265130467947694072274867191147188681583661700617114095633082953988290064810647686479737897699351292609326432324306006467332564416345858177904319834678562890298118111180264409268942468518251833465173746391125662265420828641397953524597592353281979106850554187019954229183467238354831082085138636757742624513732591754588962745004866260013980875794765875181320683144249693412571666055734189330401806026026410452594707770247695617739385060490874968275442838224047297157932422337373066580449925451450450808114303066610492769165784296669878875796573861336093777380528131490169333725576426957413176434726643057496174993295521201482663028314175917106794406019753886580742802063964861211687364585125382895257051430617265173999262305134315682271995445380651381368521567852299908208108246515007670888249999382081610208189492852692535284200832310689517321602916550710177679395087380908727147400030443526350080619877819201876836488739291289012032706391936976292922844217114728541760822419594579721453387586727217726283030202292869539133094841275168348301395655429207839361900009112671219050232575987631162498288398187789386495690433823094420053594444715498408866540889617753435756978050012267660396846173624839905402203938674515334407481527439978774169629956933688024341787404636394883067501223906010008618339792556801227615218475963857564695047780929327422192874474805543952542067988674013394897574053874256928729864688883531299341084717017468255291823745962109417621274490317538355949863318375319021402948397939080172237652972328058021211856305536801658058767531513480538921204081858660170084625080461721477821093578610277035630730869307115006515925298072831656440781045775294736178072459726984047025388057392581214398881878321446156203424111426504974528271067136133711349776542470467765020685360980617897637962964114593433165420332628160293771646890689099442547359039473930174460897719978177680787143063945135194837272534674887704722977983438910052755493081178279682061071157342172842671562264654384057255927393666666709303328381597313663562)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [24015571422418008684149211246236672,30506011840789780536692823468708865,24487437937580507170996104203012405320720847874,36348613544294680244259755021210627,24487437937581075444954498247323053247310074885,2901980534962489597410538748409165874566150,37322139518890043049210806425490440,212690516020836418285482280756957942794,134470283546630348015702813886870229444198434116622,36348613544294532688325962169226256,29856974723799896564157659196331026,40242836246231619437187652528804884,108163253709872121097190618865302575331717933470742,2931567749430542671314674816023,2931530272730134617810258924570,180786690877146625427060665297129739292,91720022577360308410196505783194714684869587342367,4912455596463820727671933408289,2931567750906282192812317611042,265862475864986437616253205729169937444,13471261792859106092296916727057369904702592037,24015403015424558925480083706876967,36348613611995264102513930002240552,3248480403915305045320213468202,1742442458415276322546730454003616658527279,30506011845625926320798943149823025,13732668690003615913695771640403435356178099572458784887860,25962128096456232452716146101064758,110356576607101798487359663146360226311469650940985,341258444614200919313745958197302217302307576102360123,200727545178486508242608070025156170814,40242836246231324307301269463536703,30830520495764334128664042811561024,40242806545342526317200218160272450,40242806545342526317202417183528004,110356576607101798487468609130603525259917163533382,11330096293040006539402480719477573655202960455,3114393154319847559569623827010099400595163079416817488969,26449272401930183902095358774318154,1595459959802725429652189596414422045134519129371415628,3248480404358008888690196354126,88431287059663199562113333663126607758584455468111,5493116601971718406396048616201727003842744303270954538067,4437086614293658086717048525910,265862476172014912385984982352971142232,19148842992262549350840910433326170,446096283949101959950210141,311059148814575586827084950650304992351,1030085803425866628615685379170,11683460271360928952060639893886053,1101589333251067489066889520813367703064002036593366119,138253991962742876746046859520825103467,2989189200309805781351708990342802103604333,19148843016445345784024781799429234,14274088589428934525289160130143254015496197235,1101591521132577405905987367026640840396003506486711412,44999611164438374099007414796159526145790207688803851952985205,265862476172049973448723401007897777270,7131445678415403554862624919156131485453484871274688430202735602799739,354245183993966258135752028319805183101,1611651070329456825902422628406545120236671,289791500535351403848500148974770361473,4282233123276535247531950838859133605558686850,40891873363220765035455546491966595,26449272401930184010181749831210116,289791500574969112473386983034631885958,289791500535351403996074101564446774408,2983744684386469326248171696861929534395534,79197344911,29856974740725743914823576639247505,180791640716103037802978328794078909587,40323648915164110636633120400479382,1742442458415038590909604812374814252602521,40242836255903469112283620210807963,337644682622696886934710375181049500830,25962128096455789640779783964759200,285803329829580036330057194135986017442,18174465227865838921866913830409380,40891873363220765341772897511543973,40891873368057206489989958640243880,3054523415326850358770493712342978795672746,36348583901434321181318742463747244,7405832655303098032862185503273322958962461807224272721069,271179793743946081863423007803809993903,25962752096817538851017280993006769,212686865177196978851373818865549481138,200727545634048443732645679314963469492,29856964834787577434037588602557621,3644650234838908665820970751159,148888140576274470902081584110034883769,36348613544293647100473241506714810,270826392383535896152708283,36997502145959059028320866741261500,25962752096817538850997489246409918,157129178440825475785569305188822543174088672089280,40242687689799242252957645939315906,30506011840789780536655439535543491,24015403000916416018380011912565956,3169205089899388377286107468998,19797969284462789753124849940698314,10794834846150292915268020629002363708123714763,29856974738307892383735677410907343,24014917728420868575359661779752144,25962752021863695313034909334672593,904041075565377901303083763644125965554756691874288854,3723877189608053087101741962456,24016086405474498940258565040116954,329669314529129430118826156826532680923,24015403015424706445376282910921948,81853548262850850990378547281160907667366342563038,29856974738307892383735682780533984,312386754247302770771063868641799509219,4437078158896686718790319641830,271180037271499730046202059479529034986,41965017434389698994899431035885241410077246356048445281603365106438444269,291120891097433160043116065561255810286,29856964829951874786206165037913331,1287202962679106736687261877917840783126101621098419444,3763488853013491957046961411317,305742967166545125882749791263095395576,244591987919657472651088141645614847225,16415090826825700055800632573809323406120719610,25962752021862366931282223063635197,212690516020836410021160769758677701886,24015571422416532836517127920325889,1377018814961397298710094143134070100016189727008232706,265862475865004573717246933364547753219,3005522755869429198575167643310796584260869,30506011848043777401511467148940551,3644650234838872628229469377801,29856974723800044570455812294874378,196739779833647096794409754901029819660,24015571421209230582608956893566222,44999611164437278240480919793068331565878333346889178104730895,289791500624483086086589599843102627089,311059148814575586531792921486783288595,353584951580955029456525739244800513301,22068856289649154070303106226591001,29856974738307892383735677411693851,24015095995414188626730668753360156,4152127990820226573958276153550868164364326363594021326639509989856542,25962742186043669632272908510729503,24015016763624011405781651561878817,252563705030939839788697532302248219938,353584951561122601090581810463697343784,29856974740725743986942751649830185,25963197680277837977869680838186283,30505942512518736502702754286441774,305741506674584039602324779197553579312,32453885800303577860326058170488116,309729758638751676104342863199052240181,289786957275600183955413381805773591863,29856974740725743986867969826723128,350936555684355638941192705867319153978,24989711416483701102559725712348476,25962742176372263093350481607529789,291120891117240200523801915211908846911,29856964820279139559226904380085568,27098557110553226165562959485932865,4991680133381109777697224824132,3169280052597579692217973642567,36348613611995264102518327780742472,24015403004542750683297541253535050,41216391921714895004714603023603019,24014927634359919941346655232824653,180789044280397931634582743388680099151,24502874167286566609022247913330001,289791906767859638938543304787067802964,40242836246230733993472114470327637,25962742176372263093370273354126678,212690516010915964745421141548668556632,4009644895757030353743754012298950166021247838335372610163644896184641738275165534,35537247862103076625400500556862816,22124680539817591831485038769703506774580434273,25962752079892577412450068075025762,25962752096817538760938691644265828,36348583891762914624417102766183784,180786690887050145888953636101090940267,37321971167507476194809173950993773,4437082995780556760633517315439,3723877190198438993646545802608,2983744684386489142961387411484078729336178,11280538133259982205459231384879482356524236259778277807475,212690516010925636152086164764332397940,29856974733472189069193388112516469,3307908780684068547398826661239,351586159847331051444157930458828608889,244588337076025294150126596262206150010,353583896776796470836774495817057768828,50825570876210326875584890894081760239762781936426174959850877,212686865157322237048653658938628543870,4912455596463262281318677255551,24015403004542750683273349849847168,521080087233504968323372420,13437678261604955554519995803323697943248515530450399139210,25962752021862366931282220647486860,24978212252213911074837469536513078496516216205,40891873363220765539929073771058575,196739779833645886687998519554443842961,2931567749135250637747737105810,1508709613137687583538751488207286532078436129401607573,4991680133381361948492717266328,30506011840789485334709255087101337,271180037271499730046202059476307809690,271180037271510610378578591138880165275,36347989616469513300632327317919134,29857420400348812579478538015905183,22068687851210498055109441380160929,3723877190198438969444136555938,30506001942105612037725949040301476,40891873363218994166107038874834341,285803330275256584802972368088396666278,26449272401929003310474641363015079,2931588303825807262225699214760,24015403025095965428340726094665130,4912455596463820795849171539372,481302395789063391247842778750925999636317164992543358926863378614856848610736,271179956122054274515806374113321948594,3114405128404368115794575498625901202288844238502920033715,289787362894072024639505948485996910004,36348613544294975410161736666748342,4437086614293820249295156975032,289791500822568000662839593871653606843,81853280653904480938933308399844278000969246053820,13470597561009150968050791407281576255758308797,180786691213873569667601768049503638974,2901971892952276043554826052449351789286847,2901971893439053865579837921443282954589632,36348613616830967290882855793104321,40242836246230734389795478748698050,24015403025095670316473141196264900,688508681458057240396380589740620404389431173062858181,24015571418791378817263514471896518,2831114789719043230672243126990002842011044348622749887382710993536502670351996359,30506011840789780482614431218177481,9024291662490232695854643721978398610828715440780866491853,116933333969600480352173641170382078465030152787407,29856974723800044570442618959861200,3169277634155644630609611986385,289792230989302851790598324310127547858,40242687687381390667784777257948627,271179956122054274515680266722927711700,212690516020814649356425727430185981397,134472424053356800120242930429734680005809680684503,271180036964461581656105927390750479833,27748455833809861944499745350948315,196734181581587359190634474882099353053,24015403025097441311990608369849822,30506011848043777960023795668063711,25962742190879372838667234101859808,119857585710319015125355296985217002404918193133025,3644646608061341673967591003618,3050580465614582504431130121700,40891873363221060651772470755104230,2525822059446141796254522311335577134486967935522488554984,1742442454764204881596593097510663636948459,14274088619335996136739944808491782799710492142,203524094788535277507794292193775661438542757762544,957917871879097844684758795216991301447990069074073075,40891873368057206652088755677861364,24015571384941455868053897580418550,265862394982954168886372903193915430391,4912451970867007538901256017402,265865153450081387399248813215248291325,4912447133983083493446827644415]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 2654771697260406014923252650843637601843176360292105604864346332136866456066217306162089108803525523002152320525295077782649794503689425424019507913464617928772415990197460508979943471719624368385679277499029165770062820584063443784891029992520295006423366578329006805088463157851588574360246338448096634714989614854089126469524263549479870673062549274192004810969389528056335695007126898483691369962837548192261018231010680213451029578078035630357885137066880159744346004330801753433634640403510410368309456727675010671427548583592934930235996998452418966864158228953595075808198702513494776780211842476539855893662436214919260422916312317306215511188032078737155230181693839662138013436306273603547898138492392958814674660492296912627327202424022458184728854698964018447802321862530591148499719405802608949866154512164686518373443291341204656950703189297897821519102632392183509648905916458278346283825008795695864873822208961396190234660598974005615561924233199048084540629226563989947948705283809246793351246596827616718063828918318058620204443916194542092011257896417979034621936985108833147376943407073911971146352040815809713065540719916920122707123644797255616499254959354426900391878466547278323400842936620338235556377477723541973144836926553810955123411451962186830360264888313652125659269287395525700127462861818810832924589511503435108173577258894837201869663818789013745464238847324973597416544279150354541839616806509350978422344771076131193922554372027090077963833394623974526951795333816105108612203415744669886806280632469029570921351389324528998936141170572338764613948423953792378893425490561283753840350325983737270092523107472159284295663948910932332404636599030516507165470553547505886565473573783160863297163549256699853715138249896070252393644140694007494566808534900784629603189545953738490187451987238190543143365646730333605736433354597051847118493487917647852963416569628068705280531285566433880952011798320008384744287533554538994584481348524479645115486147553202054307876418849553371893565526390701665882404482269585674263454666904838825139663064761216609048197892059232740966072661069748157454877101271483495687495276536856122031987687529938019102163098704383712150375695398617024681047702262478996499033865219445742762698451893786462212481472066293564673187311579225378684849394964797664045609598467816280898470756042840713217229834644997806054358108023802468936390641448054816188397850575061608511450787726885120201114739972629539077410878004174760631671856761717487390536272001760777674128435338820434042550225303262428564345995077299373114534302183520757449784705480523457147815275422088270952304288284730721265826642585000060108740702819534546988144529845593794636991590370497269792423149570722485724214049320326845545257359073211669678578722314027922957713087621801109178842255447737300770866832917450533825161848538700302584658212090730421776419081875381112841032784850848033948044543772104195196375518637416284196025954632189824058642644800508748368932695391471794998557770524419645639109263657942909884316334431846763315742844522436790692716176722886804147231856455679192402716688636848490110313998617060949611778980421775995965233761723868624713156491296858463677813156607507358906574322819059929971725227409552169616712564364894213512684877683696261800839966578862724426481344727150568218082335232017539594122268860068444901979572285157033645029776526476800804571539098952249511519451488677138515999979087534114819364439132307447638381598143535513202611940580923916325296948661924428842684392680868615290868900804320809204886807910168239862638725677577632294390100787366066107108986277483090251304110894900977560433859487073673434735024281996440598480591821198136215974241375286863734294194240966410665421231065589022466674251404843127932802785134274158943733697713671498530949295095005746902528432927623049047549762006033493456780523176769572239013862728600548625652412096020844432454337694286791839417974141946973298)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [271182714549567412066698020513477563905,34888101777375073651259213396514306,265862475835275876673440246468148991493,271180036954558061341822885191557486089,33103021987555305858152680596968971,87588128273405443644257707136515034767908467118559427855914509,271179956003212031039557772898600752654,30505982130226771129770626296583696,212690516010925636151978058582066206227,212690516010915964745421159140854601236,16414960158396883624308122157462081696673568279,354244615838900884223001227105633670680,16415090826825700055800632573953440793757128224,285803573386873259675482277098955413025,25962762000337853134059480454010403,35537218121317955232211248051066405,3383679019506195164679838232448158383390542095068301686511282872751656,30506011848043777960030401059362349,25962128094038380849515685307487790,30505982130228837633523022038734383,13535766957149138205338599604282408451505743977426443048498,30506011848043777960023795399169587,36348613616830967290882857672152634,110889710739267280411741359375170992247302579967011519764371007,200727545178482882498184913062997464640,24665843899169320430086783993504240139357918789,271180037271499726651875011740520158795,367551906820223745350826419351454815820,303082807254484881893733984622384092749,4536115777825355249546074101326,54455112777958980425295,37159692092101738334143883918808657,1426203646406363384273394832978,21905774902143333542426947486848595,21905774882800077508576728058009172,23853123972658047252902510973785685,26286983396404664655827450216945238,203386325559850936588295129537867519575,36672854840491326993900825301063256,2931588309728765365812755437147,3169277632975053047279622985308,4437086614293694133112160032350,25963197755239945819331059543709279,3644649027684030448490648082016,24016086405474351366305971874010721,2931508511770089520916028692067,3644646608061449813135206028900,25963197755239945819309065552828005,4437082994599965161911707768422,36672854840491326993900826643240551,5159836853209985630387390551656,25962752096817538851015081432749673,3723874771756197649870732564074,5268813058533514346204580943467,5110298694438806177156432041580,5268815476680301485040866629229,5387812481848380719962680137326,5476886125610784634690838173295,5546266388730122256313482352241,5427395123654208079483262867058,5348137943378281918468561475187,5268822730530457156592939177589,5516500206867916803487610148472,5278658539781617894542712936058,24015403015424558907461287150884475,22068687852418981315028874801878652,4991680133381109777699910096509,1666138785144305195157209197622216601212542,25962752021863695313028312264906368,2931588308253061875310080956034,2693952182761000181303219721860,29856974740725743986867969558222469,25962752094399687139728229582411398,29856905399157844589160423312758408,24015403025097441167866622859056777,24015571384942783979584009139951242,18174980293139174060225129935279755,18174187943807691561866494699771532,18173989825034336628310232526919309,18175237816101187959038104034088590,18173989854052098290133653684360847,18175218006642707717691251696342672,18175000102597949449472763579340433,212686784027751523615891833903737509522,84046469904561297854487083966286508354429724399251,265862475855098635551324661907005347476,180786690887050145741343654714395563669,35374988619123491063346348387079830,2003795266946496588842850655980383863051927,1742442458415038590910637794005344580048536,16414829489969284127477428128339126327112668825,41657524977319446616675792362226858838780171884186,670546460201625782030767653344937378398759303548769947,1611651070329456825902275018425158424860316,13471261792859105785240637401434445707944924836,134471354156624449348985499728125682831998405088933,41657524977319448158416254658033963592196535981735,32886730854124797821054468377034102546341315057320,112692023440327360530429174298585786810371617257181347895056042,122047519106602082881585457265569086092315010897579,904032306555553959089378686600246694100966922827077292,1101598103331327228727746741793955790030711895700281006,107672401642208914133645998553317784974322143137744179550033583,26773830569670458128924066040616626,43162017529416284924488251405866675,45110396607160740651623356712457908,3169280052007283877461758482101,10794834846150292915268020629002363706244437686,2003795266946437167717275608908047674513079,4728297049179121278206568344148675895746467512,1742442454764274234044086929946928127186617,46408252841299297150888686034963186487985784854202,14274088619337862673033919497624092194050938555,110355506171332270396682402819027104447519955097276,107872386159347065404812297706829627713147262336835170689193661,41965017434389698994899431035885241410077246356043609283158967218520299198,870531370080891587672577445133199646812255966464110723176371164863,108524213413721982187621044777635611778373124200135,45515688268875829607345478678320840,3169280043742926342063968491216,29856964820279139541230102888486609,981873342138933371906910622617085846730924689570502357,24989711405600417246976269611570906,24015571433298341060680873818592987,388070205934956382462777054,25962128096456084878763556424652511,30506011840789337598651277476894435,244588255886965757657746647278043043556,271180036964489387983281088936362645221,305891292909531757038409447,244591987919674398055284646012853327593,244591987919674398055284643804702349034,43893184654028370315877685861258987,25962752021863399894898354881599212,24015571384942783979584009139689197,271180036964461581656322210144965105391,30506011848043777960028198278010608,3723878398533908756912188167922,3179184781248341409571515668212,2765985240045113066546607675717258051983094,271180036964489386950173348816080344823,25962752089563983933311912147687160,270830230279067553111611129,270830820466905869969659643,947461096654867912561254950968505957324547,270824916499872821079840516,40891873368057206489985558176896773,291121134763639718960558638954847082247,40242806545342526425350395924059912,270830820394707538443376393,2177945404801116451703865372547618703939338,270830230279190698413922059,291384182857970230688618252,305891292909544951177942797,270832001274611408564524814,305891292909408611736098575,291386101589495107333527312,305893211424870657430001425,291384182857833891246774034,291384182857957036549084947,270830230170981162054719252,270831706018720993224562455,284130627904244862528395032,270824916427797634855868185,270824916716045603193624346,286549217719415873223399196,286550103163131411281876765,270829049507276462326421278,276877072878457502283732767,329668097554835395339629663390030763808,17841815864429237262929107258300729040478672673,17841815864429237262929108439054479344475313954,2177967338442250755864081874106772831606563,2177956038625102553789726595499323050825512,2482865656764937009726005795924714444953388,337644439194134916284836273433900095277,2177956038625102553789726595411356749928238,329669314529129428937621914597735143215,2700651024622628281862016797388379198461744,2700641055169211558626378831779326864004913,2177956038625102553788693577743229015037746,156867322149180224468718531580864632627,2482860339852953873690029509303309229758260,20874826117076427662382508318456552543731717941,12132825074993365497694841476438540854172587830,20874826117076427662380088695929892209265350457,2177956036110063922042825289947217765308218,2765985240045063548945036260506262087014203,2700651024622568860740131099135184040499006,20874875131029949883560059184319911931716966207,22123733193708570964262360432195918963234215744,329669314529112501467426206134460356417,1640341584668573676087893030406873462401469911719614275,17841815868416921250283854877120324578677495621,6277823172065760270932968555895536497827801337409581881158,17841908436519161709717701834695906032013940551,2989189200877901441319624087890808204040008,303082807333722715814591265836850616137,2482860339852953870061480298337217133549386,2482854357677856502461718395660796476921675,36348613616830967416990247798216524,4437010450491282843585693620045,2700641054682354479420796176989162899380046,24015403004543193477223899436586832,13462111371214207508782879554016786871000208145532190070609,116933333969616434252208668891460359412122296522578,23853123972658047252902511779092307,271179956122054274811332581657615800148,7847263242607742227210763747446380634049648053007063193433,329668097554835392978500526735466338138,40242687687381390649757184340432732,2700651024622568860735556252500135892096862,29856974723800044570458016686970720,29856964829951874786137994779203427,2482854357677846591686815312571566045665125,904041075565377921906117698310321995563766126219630439,25962742186043669650285107191519080,2069001871613459173593639282693170227156841,25962722369331634455210688206870378,110287305069233260865778669679364186405463900435964016665696107,1644360053834124854685791491456983064057710,40891873363220765539926882532464496,2700651024622608484495303995781598515959665,2482854357677856495207129289366791554209651,329668746621643598335534879246536546166,2482854357677856495207129289362393507698551,40242766921588976751985115715245949,4991683760158784831759117424511,25962742118342052648240021454493569,116933333969617100732574493059120497116948065425282,34753566459996380427636555832741417969961038425321494710163338,6204293315465299297009779227680581518516675995410050848652,366309541181893057318066063,40242766921589124758353643195340688,11062487351322253089309488979098307659964684178,750438064028993073397543796081174043424105805133524836424424822678,2373964665282911193225364101751031268513688,148891386108538248549245806503316068249,19148813305883960231054804305450906,19148813320391955510145892460402587,19148813320391955618232283517294492,1377611912114159968233722720180398191974301,19554461504001622323286724602894238,19148813311929474880929879294351263,148891386108530993961310450600532940704,20528017164976754929683602988210081,168165516615498042997280550515189880738,168165516674919165768422519248406321059,1370951390824776973459940143336668435235965802811627428,156202464722758443226571297905076213669,19148813320391807936193302783989670,1370952487040207952431251288666435845538823990784956327,156867078720650900277579470503995119528,11329398405630955738087726072570405031810633166315438839721,24799713715872336089708253605927190480959182763,196739779833645886687998519554444138412,93546855017089686658808358024567395024916151932847,1481023850745009956058883831352976476477361,2765985240044865473703047195102971961939890,200601894536733175024275831476404633229847842658228,13756446304436467203405077736248056643063127698991100204982,2765985240044984320782521870067878976690103,9991675846246940621555870503955998455397652423,27720770225519128640881032921110319756117638686674250919492006045171619797,546843977940907122908509659978513331513049743569403184952743630232502798202036682512269114311187043213015776182048107399684390366571420542378327141750599333643771993869498630668917390801520797004426471643135]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 35723362498928271327916958938851205964575655645632484725120371058131642823564405304342909369906582463006481745922205266162652077130770702555512128205795584127293636165238195187384140149851871501144233293756426463554764937336717085683556914353565916889883722183429198577773192059706022933237989669869819591036757903063739775388452452014833440331212108206386087748047582006933208789610048555045254290917546467258126879017096207150170603915958942593974827311077977804286167736457222198319513796838074080565528119272096349405705582933715989482579387333723069541212426874468008847126984968763276986923381600608288708363597371651122650536174093123110770479877471176687575613313398129021093629210870791989290581273947382815157420925582549592035286268765229744390986708853866474021812466513132682498389276227138913309567262588862200536003304290591349640531142437865074937287506886518446043309157141412875604122856490786512850088245890866219189131891629793507157387642318441377463896858426539675185947550664502375611117888410579669044193259490843361277580234645277336515766473389620223334530231415764677526309352962100429643904490523584883596697791134615399618372282404957523298871042219034349855223114114006107761299214012729802732448107108033775098397801610590422692434804570258057688864814673100668169262883016000366016771838601356424028635070016684268456049836605479726801950427511972100309156214395170235670313704425337172469743790372014906846524388645032608225438440957307022932213766727433783296546674528544442476178128024992645743282530775534158960887695065804096266044839806434160846997618360528394418527218343891591553735449687547180234209903681472191550935853762323078733568295783507655857219239819225723516735918498476483784803272211201784300631371277878681700735465432581832195896664366443093950814781217181342894042972306983946961947058700958695339047208676759861303181446883427825146919189788231965787520864490343111170767050880934943439436761667068003144039387625387973634758201565681716885024216046184689907578982522531583391798794142782706710578913564398661158261384941980725925449654358875004987144268173985805181488294874294753334332987999258942658834236964420706939346895192131650180709858214108480109618855901773176830555063099341069113707792610916120117047335392124325120019458414791330891354405520373392930557580398451796820134334390103037008176100784742505169543757531717849221336020800995300942937453530513590538492085606120891688639583924850638295743347086888491595206644559713586727450302272318992915641685961963886125798630611621717553948556978227033742926444187309858102217759188544507784107922510563546336217938253883870982278961577505706716946155015092205366859030983674555210916128178800955340324077650315557852971274347287648815906053729580541535530554564920019629499208904852541418841494172841749628046712084730924809258971054036719492453788683792917288565048914416662529264528675268755826466518311691244660419781259091366644032399047894997204794602027667695715055019532549918746672351667152132260101657477808592014477595469946995584587168656937199358165525610013855797570014175334218322590142144656830649609617513997128357622713806491554099817106814390466590326002243053646075493464931891972074203607251582499531803943831631848866581227529810688055859901876174705290673655717224546004033761344818933348511348343691938589926849405149065899389407399885892248992255145147253680411811701806276672286986104620191401304579037879426059168088753236253066111246592689911702119069344053467494997072840406216014286342347267273423841514312136869615634751977475369675358427118005749778558085698953450396713242774746553627830278420405014612339405277182131534702094331540624171674508080883804072241082799366627754328717624074430360507966217837169384961227421855067101944531985192769261073743318472490610075703275455097730582624168622415693055682513506399641371026418883543850396399550629767702122610431590803824869126183989237318455196368594841519755776542955426133379970186347710502347108780388836457739497667979383266822570622844449949084494217044207920932663830322397850216644345208926654977021820009405373827776601234826142548698)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [30831451429092023647883590702602292,196735561092470088985931060166139615401,3451269786801159909129844243554449776790503594215236544452773165701305,148881324815085863618582248946017671368,15420191354672873053240624871331909448012343380280003528324368042550909673874591739589635927840992,40891873368057206688117553503115490,1219709594451077058103304383760593880881399,291120647708510662520489239448689252601,30506001937267399695855022266554619,8544983082801897327670006876706506728349652520209009844667988896341566172322378329457945552722334,18175237847540638669209475918535079,291120647708517916223070978194240379304,48615614190648504690464444740936719462821785641556808223300009,10691446243238406799847935512444969741368784454776140503527,568963797281909140441464098584027130966575850979336647619276303222079461294131988924591309903771161696759,1377611912600937805978312073067657904429561,226794756688982681811300505431719742613304159712859612592778149888924147615983985585723903]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 3801007552017782627883177730874055212935804419803909170115462870319599677187707664076740593954557803076423719304086604319338917379413727599764145826397432214981682962284525561362395935576399793356077778394565844034633978824655279161236950313940575168541035738499981876010603283240201736516390087129545430318839345011101806751513375035976974017905937895871593356383598206053413716284752566423294681329814038959748289235159826652364538794587017317303311470045162781082309832846190654056227101400103257462500189028696476541106506250468886197394429167767833758312118955194488390415148351239691259097058581582701669133794373096254486454108854881666187915543011706057532981566646667591497846444482931260790481495285066505763894285502890505392782278615763353953754937416810257772059520658254364805884656835382878269760225462808375699804477606109278448975575739946653699448620874014866431199902187491554638732874933138390130350654729603539454731911903302137542849651757343638883907205023836823818743959694501124848498666734124531759102793387868160120770339299463652962084627912804226079695088360240502729958643028199345867822019759358449220873176654113396359361423681106937114219278501438898756686239547730828126404779744944347997928040512168985341907786235031261401750075880934232552884560373507191725219759351921908832304041284734406128292455190439831788717534196034757701892801633377966202439407349929680932684749314929838214837995500795930093607179323402302434480722508344052174526994457351570215070323677232128144516486430581553425613752119516611028193506406044466553317755913922472582323859504051335003060991939685273587531419605879729923600549894261829984375430007241529891773580426231289503227185317364540995798612850669674608758070763738892687794276129947945411235235708919791563792835543834072643728359601265860541044661297722066358290667230477909762170974504236573939793594092359841474953140351800592701827976606853830607978340007084699831038773509872262764971837030270084651460718564018577270194081166824600513292119655576091312967016208036433583897237555871889656426142635991261574289947496695313591328327440774652315595543867589579082803670129375671708468572981187389438393533585276958329195566533313146492781088289863377285452157043562706114070341505105343701118622236016816699119854993811941076871841553218628812332792101449164047497592266909273566649514497425064244825105142538369682646078741291659779168421475895181468770345485794779037694981405348533648225210666005041347613591477409619529273713492426835238665110381082982088477426653203351579961926898702372067450306937637348143533792849741695571353751646687098116169205442431865371967271303879937351186905944264946484159467914804648688094250831716105184037464079140698913366409610990760483247554865356170010415757431496042534804660)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [2786688623718897753881093884508975725205219226332101132427932088126578090022378032,1034939118256998089920052028298269938834430782398764879822465052687269199816129366097204976234,1219705605144397897442557460679384061319789,904041075565377921909525390720205666398356464890059374,73926555940404584250882876622856433726579508461333907841260143,30505982130228099601593102870289011,24487437928939632772381262942787543500650977908,29856945022911246256150563133102709,1643333277851200350167818181110087466559919368892455544,904041075565377933209342845938665680750456446327724667,8478221260739914243916026321543417309393291741160900820144241103048157512858167127675309301799554,162184964378319173657688842706706897808,69453588510942877146938631049926365426907017498279964842696538713494186926806661344844825331553639318,8544979008729397994008697917699010155950856553387480306984621932647544061072509482186262370687914,4660951425692828054222612607475685667448604977937690394556301680537514083420907726866205445663066147612892143,148883840230075568800941529240834448372,2562241955968039402943794336116533747924884751203616887520821769727752116216990705270483050105279286513774608285978382251105191369727]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 7863328831171795610270774779731685276925664477050713683306569703092240346520553829409702813057148481759170569627372552037067155730991497708408482625011486898574104167081242076026463598786552233997905961807699954956163992724903135598559648538803191296478229528036520239598997768670836643538614132549122262439867500959862644518076164358543389877885140185659735983783058752085026632547624145487293360659584473947959465657101903448408212301767889120614914997074585629233664321805809276035077325478340835667031588232921393219443289579934604810919040797881812345738938111624996634932075250900000060850266000379184393693061764948911692262434960916787479082032547590992995047121864334338114138615962573834197691344973211408400618612157311936693482681012637507496705131220241691405516324629300581331996057194510668026031577290010784341864206902295977230434749243148982130723754882789530550244933087637201847132554704818373425112613733213142794366582871611625742724210751690223926414597755088894832126945782657576006399044226927788652226871527770500014060672310199457408833485550099675135000160317068516559155277818031830115841250057732640113806944316578027120902770032151237528991498667788543006244989413187521292148252359091803271693100610232071146352509147899099953810864460221261950338999468917051745302673877011708990032135974153831236105068519099541769756098113098296182997883699938917674851497388222964590573982604272398920722177852599289783537695208337566654071696195539156408112507929743418732737925483266329474089244269113328884574724746272817251095826036563613076223929840787746470213079264326430121162321513726471977064177698266570288000471211625303616007002213145732649167326832310730821267062906285331202636442143715995416855689579809092152162849844338314949165683646915713658351969409274107215755219810302856168553857741103056814031748898221247894370293374978073934084001723191827905044646883602731199747016722305850741962149575523840620979580394879583771921077553294593088738071960140197051949917990242071855550378039644672450386497844946942956252847028769200576656908329024086613808531524431986402767466752549441620671852658404457726146027409824541525076421531122120456950280314679333683538352148146720945618058290539379806029984874022776811211489443269944465339331975392110581990971788095519400261867343471137613658677037945238510437522647243830246257413286761308523803460669827394170823358662091768518779041172499718651386014127152243102882774176096144855480256667140129429677534083321502752567624228602677579392473812258467404261573369855425000097000569511207876962537775937920836215319010796020827438641977629075008657319791581562285897837090584385845135151345433993282606377136251109865831472138804676950690769222203322645153228049982000567307108978638656767245)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [13069553010992042246355860416995210182237063697913593568345,2297891170954439507351533886556,2765985240045113066547640567284596220501085,227991739753979235498165667515899092595048745118509945759641992372658075212899,2700646372324583613533690798339709662010514,1034939117892725412500988930028307013914826926288924748075061340722458566484272542299554159783,44715231907040337173672,30506011848044368562052540487343273,3733735970368301969457898134699,2989189200878030173785525787716079299075245,60630440107964824135576552545940033165931484137719506878597037787204820144,252571250107121857723318209268178918578,9024237776924909151973038054256591992318516038627437878453,190364379786527528689797573576860951731489330011318,37548358071787208051138717797079394281116974416753730153838385439193537720,225985959915726991514644381635132923065,904041075565377921906117698301859367216473538402983117,107065778322923704016007496498118935460474363738904274371976399,37023532609606429421617322060821642192597937257800136502074224407177483888233631137426576456364972410611431803616075781873151]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 41043339429427775213213912481928811223556525963165381776470324463202299528308103905231603171098621927741337465247971110486445683242343076928282613884479617623803467100163887379775492475404823686341479781243109128935910051050467031134302940546790354685930071805475627971933411564911787036576551710364604610650456665101569754803059654921261216777664022179381864235281838182612391066422038997620652565273609314452581881684182485682861041390850259471128843777512892779022831252934220971032883962892378289509724132603671188865268392936942798161581333299358550754853343677590119907914620444172367178264696404877557917082284793332771008129693468053448172690306442808202237454651462146064186994815651600073633261228501805707992103110362267018574282007551588149873895341387859448586345600006014659896255951404270970670066879557467577929893067218945571760458364081213992859986093358555358325064436561997551266082210869033459149596276310427377374401322391854124299466931918662956612920979746647889187987037256274496814694581200914124450279660414543736182730575934997404525147534309139697619177778378213616269101086333999201680620453927253907563479417751300710774818100969350423946772132656832178704296508039395294895110442951150339261804759376339023261233110012219285973120154762795390719212695159342591552281245702895471731531064144647789814802116067317761383684569601821682514937449784393703493854390230412111434184407867647412979648008016372965391337713922371370808863759968842049625006369256265124960468653641402198874096226527003257588700512340345982526434047660608640363710979496848977733308504841689045755796509771351495360513952820792161519403574747553231240560590731039486771672375465899159273101461532400344141993434698912779613837984139298150835783798879024952391914762230284277657816254506379058289722146622842237655065464282110541669435513379290115911863773324400995575156729129092959335297622003840712223631586084877742561254864007480797681741924654881614819716456569200919613562030194504129446394383249823229594033125888289111397618607246318921438906607868655297825960970672502930181806499217998552301059904319699147870042029433457367963766928912571625164566881078741473692630301038861947002319231700888535326400956436942733438893347280228144080896814086095753907138586767787036563338142213836339019667609726012526370154330651234631714355226977377058172317157729677102325934869076676924620730040982807554964910425468629143618525971453110942128447359327769886939701853248352947912580309150224106860501730210565910966353480573731314330755989874156682355152135837732032254570764844130844302333685125196264720748487841820679877527994054694430512408575474721695683016434619720907699850880396286492821078899779507994265813952395680522370036453316504971203937246022487253)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [271179956003212031039557772901821980165,297767842709465203822978041957615836919,5934523215901102108722009969167590409223703261784956739321,1034939117892725412502093371203473507024655255228979594265237559980872363576533432797023543134,8478221253777206638511744843376412354181786658487813667521384188335698279422409619471864208400343,8478221253777206638511744843376412354181786658487814381145230541315638808565394344219432399773687,33353228829574376286690941265004185259957851204184576269815724297513639935]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 71065330981234082324560734929465600474416642682146305006513053346884455520811676833630583476717496784848329191982987101724108813855203804304671121816886681611898422825074166794567390793751626610267829559972414546683297163013512886577725774178996759564945025515791690777462280768863810642945530984394862056888499284372465665309659039512008803616811046849163232423874896378560800152047484496729539364017201211366690201570706163833882568628280898773402220848493902374732490049908068371112465426538323535599127487805995867197689938149912937933252150699960784777573315991552819534935145298480105700846620988072122550390414411800599315069767618533767839671747503663566786132391395318460636280886630956109384188511302324020857787852653138994583279170968198084853885340148809774235223287333152299948137740266272824921339233720169696463389579550914419989412708670429791424058775701166141204831052142312004367854056376008557816979650656481900696566385558167169321886808583854808943735680668754118867465153509449716616461469275500258899047619306365242715170127600941136174331763758545028430981488781248470354924814289727733770428194450432657900462816690415133940243718961022998382871229834292985809735880740187993797498083667489457141311256491246598629288276519418799703669040509753099033553731488142306507164812388671434529564565540914280925394140357600503265105971398524444935679101870072142166917385125724227202443818527758889140303585394694228788754507398483644258913388980408149582031336500415084636884406582872567257408747946836323659224415211055231398305709222410598286345111227008360324377770547411648999996269287556951111451062843738961845338689233732325376478168551139006359647171360638912797300188702689278967499745388229151890222057019559975029782323906250105942993289188535707633439681912199030081151694544422451468516659665591290419689776698106126730786701608384967756196214005147158662347088363213601038875504243818718243690315119561475790759712279786804690174010106765116041215021903804491291908497978985213141666874026022025597483731766655116641705292443319471915488215967553144355184509456811810029959243435902419936808703311106331315041705287979151938508852994638710442414832043847930170938910133350149340138599895438878970932839385416006725223781056837314895266979410630803507343349115091866001487938935739155539293776364692340773280315721517073838518133900045134335045481179009018723620782959961494508942346571195750277660587801202777774956363670310487250082435373344972226027142183994515216750781744002882931512814613511817357658211569850521219924630625908085799257124515552685846204790265917021940199602945874150423151919860234891982861420775859558918745487174158961098148354685980737323266332574710392110957448393041745580505756867205673323356229068)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [126335341539639332580687115374166771877953404816335397607565673303591090516787673050488885,11330145295695090796410666288185233365271650358,482198185592683365638605269843648838196647070945080730246578165364027277025349,200601091584664168746864304965478987153937147502818,2983763960870013061154771224901194987086051,194385382813156274356423149342909619895965866631398,108163253709872121097180694791625973284947055878524,108163253709872121097180715344840718336929064067486,2786688629682006594217131661500889381409405863267425207353892303092253685377507823,30506001942105612037752337856766448,112697712135621746279086168300005195311965973375043914600686066,2482854357677856495207129595611566215406067,2700646372324504364818256684673529566077428,1592398113203467605506002197920665424342311722075398645,29856964834787577992538917440102903,126335341539639334679087633884653656667109729418219633826586070093094356888952948228465144,87584327684476155234213965497525611851893627657050406367175167]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 3798537058472144853417199891818471693093864428650602198145970974079656197112669662127119595308092193540737061637260962059172715726186688017383601127280966402355295609270244915485153098695278427585833779490125172918109144857938872360092554192278659218082831185674681822826880303080822365865848028082129195212522901740767727175320358878563031756477196297438011419966885332271284390683568832743861367120004533807024782876862442067030660481042384169922118979448442673122649155115326406986710870285387958218926632277904044607790898353861282481411384134144341132638581560782668002633278664084405746251993195508621967468880630514037647788551350691130120373012968134865021388240798790970550230777115574793717067364290073792612001429009263000282340837809008877988369443540147225634207756923039983498124856140979903511650014178634839538070239181789486164100905505821902620869343458866432841719081404372192824554717909439166558554609588096086435244276186805798384780926119931879055375581169890538555091355021842025886717956664776158919219378302612087911050673583169639375955646726214958797379670047885540420701411723917826727506763295606519119321965457354141729790625147922240635802019152607942365112528201282889484773573414037442698479501489413333021451838538829587627362490086001377793251284704595074170941244506739853598747054529743225643613461390349246905732182071379447348821945455659664025327610492914573114067226817438933942963077655603019002250939987813968318492309981669303089537407171295541118062427297433767317910521536233866128857879465464703580996595997401906119322462226322850524590678693052995933051352370050515916305450542269397148827048781455914320167190352907234428187420784643968480010090210569300185700551370690555152797659092256684968591196636220215443789180434010614738674228600234148409868959564206215541446799368202504907680828941731397796432854199930606553996801562212351764569786574450016041901548971504762023082060435857712091562646525669222136819992862753116032591132898504946306453916116720322630467404820054352123091810968441118279650456188849170766380515321590203673532351375494021780944490509981272228097659444843751292822642595306476266926640972455420153846576753029057434999688415884884498848229587125603517992873312683519023735121033827910455446895269057671413291770757353429440525136151127786781534567671600962745597446319128803740400838108987325659146731762843081712349854704982067821355029132127560185354612034294910962617177032532631351333548666929080145033361441092815031343940939838705903800637320970817062933694631083346026562854790994062546665298805492743776293160027776677629904864511014714558993208170262720243475637074692420294716824680366776486008405153589982916890156386659122817398700832914441241582865967237461160142975923627563317937450326907030170093991513216683534195197740364)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [15421794621538004465415907638448092270257983986369067090767291686000084530612391748450,40242806535670381890522439967318883,7549680322524564829628023514660438585226997114362181543090767914935152,1643324141993921815036972601808689803552857192405541745,204715715834702797636837746145348461426,3479275619725654016804185228305548730739827571,5486560503535783591158812091441884316251038580,13757044938430388950083760778809227943355221352651824702325,555406625929409567760572181243700776641398,25962742176372263093368073793872759,244591987919674398054834244259546702712,244591987909753951450911032740913128314,903427001531487653220301611037670726281752418127745244162826183547,5665069926917310574834877057890852446125958019,372204042367918662496844026003077866374,2341300877963998888197227455792690379531143,10005052861550576072360632763586792032583479489544934531977,29856945022911246148011396324303754,25962128094038233149460105430836107,13732465152881297704364014811889153839608921599601142277004,30506011848043778176200983613023121,285800165773683075890510620397005120403,1742442458415276322546730273846432054682517,340174603066268696283151367966850207524466668227660254850737586454299049829275,87987705036732405075616722197387228625768682339287801393226654,6154885262410789754812506545413178521960051613177848865697,110287305069234357348862151828874582291225226337673660032492451,271179956003210821818590253090073224100,941986672533550431836393777442716497486759,33103031852386599208192030580417449,15578613941691196005921510479274924,40891804031323239267055699486221230,7847281165733071547641704979845629449909082296541029802931,1132574708316795968929658889488231364567989,14274088619338024991769347297057752874228425654,16415090826825213277970147000060749493430133689,3506280527009316570452534204,16414960158396315637569951852523639932683822013,5934523216631852927383473419713968128796916766191814845374,27098557114180003606381438351909825,112496207391879945482244676823769701351642450470757402611753922,92003064003245270397774893242473136895231566816656835505169347,1034939117892725429688877176192429772101145013516036189826213310572466685256317334603689993178,35421207493800379327452,3179084428597937832759425868765,724429103592760930813319326051947423955206816039707614,2700651024622568860740131405379958701695967,4549711394572603867728902718473438359848068064,107066489577450831630405440836474270603173593462468647604823010,30506011840787713996911619162809316,23728684425434115670648450858329950713468232677,337644682622664241361797356815573722086,1034939117892725394407149770515934872044040411523358035376456601588420067270856341694795850727,148889113616948763062030858734615405545,20446887501162898732544824880145386,2700649030780575183365436605953830222701549,4660955911744164777841549648333259679853409244093684661428194356371745176238531559267050048054622809669870591]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 51945422973807166592144656062414265848812376950969962733118073670878479324840297723350699220674561786329876967352395368001302633393221657055365321397037827304464169087465287748475074531779127981774213419598275170501249197023178587322925454345343782274214970042256000682512845074323254841583705364085954635493259698655275736262467493820171893190928922908326948182092254739396058396798466068753269054116350669167535520308054783741299443513488942404095136703402909856037553513496774153167280130571595311846300827206103529677308915520740748776209800359862322676276139867453222960219235652446684363206473309856919422736962964674369200470884079445662062923214344972192011901618271015298763803297582246309097511778172646856073447548364610062697963509916880941489188199840714466812070837524864840189110856324831758706802019480506153294459376415147314290706473952328685550233358752912130883208595235479066309358298559931955436229452216289544418518089196514288806609879931349187712251149052435202542834475492062937887794870149558674579906777073348236002598749794096173916131015384924434640772977000957874384874648494489966083685588661573077105167524448996312185078551752105116974773274837358373102716020063489665057374464661951854184787196876592551767805334591151378993107009766646571555837730008724308358176418434980159606908855175134603326434324477279134486285254620232942105856049511277087058494058762421891734988797675606213252532112747885157273521468654282261436499489899293082463921252206225051990396438434783035854455016191532273682406830712505729806112163839484649509792499374215905691596246236885866648444487533541641026473290529038415654712129419961143398833197830986019627995217519344929444771030160411169128872569445721654104032874354027668665896667790417336342647331949251573638140545082741394533564919012816772506968049942117083807779470240440494852859718257547463860517928162172748870154752784396174467007451561548867888655306929289380549438936529733889072077550471624106639389429960674342936568368796904563087822299508591331021532546377898666533007313854789862252673352024139004463276671530260123261283387288348950665944301397843508995073634580760688839638719530363611422911106880596160645353252758179945225361449928751589017606035997867928799494606977124409515678343215843047105465517463545352439581127981417623750341014472814143192110354104165783579563954743608312162200470622439688584884544980921831187500791771967137971729539334817939656980089949937677865604133843703198680272017310726087563369093356357955416200419713451455529107393592160599176590251161977810933395928982688711357158559050156256687113253314517018468843585062758702752892584386157041907442898618205517392294172661236964228126744994634400587588313832848654148755609625152913844929956906599468055334487197565416939153982886862395294631606413470686680457194993660819528652369694244197524183133140428053523406071300832822255838379402934838491310904262279367414432060796095325538077387916087423726434149831530161989102429800908)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [1034939117892725419737994507360569227888013489331919108685824003368980713115431208923655414812,329669314529122175382704226822686909474,2177967338442250755864081982281130189399076,5358054767337447548324912800805,29856974723800044570442618154558502,3723874771756359777255073031208,25962128094038233131441308874843177,4991675296792387605841491698731,25962752089563983933305315077923884,3723878398533656487157964776493,5665069926916418109239341557002271729960199214,148889844377978257341536210156234613807,112692023440327360530429174298585885854037240824905744047940659,724429103592755484299740407641238582022685392357434422,4549891071638355204385110300131858758770992183,13462135325958132416240462338698353204270573143310909973562,107066489577462889866352630024235140246282740528980237018571835,957920064176400335405481564922562188691585974896370748,413046755310814839438456815484394333870361783832884797891529516093,27831022919186918395772176210436900930275901400501473536186714388955538494,2060145019929749903983484871745,93546855011640512108453730428153503330167519978563,4549891071638355204385111628441567045143864389,13069553017935022462891540099868034113827436979845639283782,112499002684698207139300233358566396788258353947600656610174023,270829787431001238348014665,126335341539639330371966524721183456060063526797284916427790023329426314489559429303870592,290175256731939309750330499,25962742186043669560208717403038852,8032388858218151860399957738628230,3308064732114816859955184215175,271180037271510610378452472757127750792,2482854357677826785855112566101796834387081,32291636445128713828308099138692234,270828900564168013277078667,19148813305874808844413650293925005,271180037271510610378578591142101394574,148887572540094869322077741347618890899,26726716547044971094636470715650660707761781605117714703496914059447903381,148888221577211851678949990309139588249,5934532196097912688446348617740069516657205567964160861339,3169277634155644667994081371294,156867808927025220104087810597189985442,14318020388172696730525442357800960131483149479,2482854357677826785855113376787113156420777,10750178875345519309982264149505818536550114478,11196291815866810011968004041531986138970039471,25962722369331634527283676212896944,2401198069640581910106023089,2700646372324583613534576242055247720490162,4912451969686253803995791795380,4991680133381271876496947717301,25962742118342347886217193354470583,903462354364638741727435284709487965103947394361520642111629173948,724429103592760930813319088307002816165962643587441853,271179793743935201531046476143653561534,27098388731364037204315770187916481,25513157709174282682218376104739414928141933905928956340708551,30506001937267399984085400833795279,5493116597221481213257741063984317156468531207613872874704,3248480404210452950499029427410,3050580465614672569824460448981,244591987919674398055284643812219462870,340965155879314600617833801350657352919,33103358709663842742498945082860760,43162195814550576900796668442977498,3307929331389984325761059300573,25963197756447100751516811624719583,921570136329438242433468261916099306944085352131808833627187750114,1484751216127785373920747068845963134423286490103031016,212690516020817067208064954489512502507,244591987919674398055266631612733236461,30114984662375819139505163301381798641394352197636061698132325496775204866905178776818,32453915510861569230414072198472948,3054523414758625966336676914969701600208118,36348613611995264102502930590770423,265862394982954168886102676221156926714,36348464991490261164546344451319035,36348613544294089822331009730651389,3308021213146746176319655453950,3235562231649843892758729112044472268794873192149218068328512737092993,25962742176372262967249692041454979,17841815864430616496508433731147424534412928388,2177956038138502986666710582328080458065285,13437591448772582739362559983314141864205213445244276057483,40891873368057206435948964282639757,2177973983284353555562970637712553850807696,3723877190198438901274415637905,40242766921589124326005875112584595,204715715884220399208252957143729350037,2700641054682354472169749980358863191680406,310729504999183520816440727,148883353164984954751981763223150699930,875483959606678701881038528457922768588162967468163322073196570014,923173056023161737465275795854015576995512120717917008730308224415,30506011845625926573037897087493537,148882704207133606149329491150784046499,3367464108536527704703445378470,289791906470745565996116862691509183913,18174069087049725825376173947102634,18173989810528998058725309367461291,18174069087049725825376174484891052,148887571985438482550231238491091772845,18174069087048545107648069899658670,148881324527862015463384864072644437423,18173989809320810216975414136677808,148882704127877638341214017085684065713,18174237467452710618726633237128626,18174158218735063220030781166233011,18173989821410068377084111966447028,148883353244240922560115251686221817269,904014768535905965656997872946021487549635645998900662,18173989831081917709902109922698679,148882704197230085835226601733584201144,14273696584142241604216728793981049191596860857,14273696614051250713230384247941565258011026874,148881973961122235326983922956018787771,148881973961122235326983922956017870268,110353365299793208698363998162799004594255108023741,904014768535905976956815179670921236511063360767567294,18173989831081770226034708812441023,18174069087051054081030271017428416,18174237446897577484368374709921217,13069792483518492617434207284376046660059244944503511033283,14273696614049303522642792997024829739967194564,9991338259553015624027530063710002056175822277,148881973961122235474521837951777908166,148883353244240921379397510383740167623,148881324616991280440293014601931662792,148881973961131906733504802394961651147,148881973961131908209244328291726042572,110353365299793207562301434872272093099240833951181,9024291636183203185781448781416789733741244841039578015182,14273696584141673617501530145650617238275270095,116930122662307182607989278022396735961439362360784,148883353164984956522833156704813491665,148881973961131908209388452277236835794,148883353164984956522833156704813229523,904014768535905965656348499111760393554946786347722196,340174602095710616265728335362857641328189319790174399739256080734099955885525,814220107893535904958917722285204166089506844656051670,814220107893535904958917722264650951344454862647862743,16414568153109622716480595850106793073729349080,148881973961111353961553685568303572441,14273696614051250713230384247761408073407178202,14273696614051169583591969641079712284402034139,148881973961131906438392934810063250908,957891564849625873144080857164061856240553492291528157,148881892861231858511151365459758294494,148883353214530362059987982857672074720,148881973961111353813979732981580047841,116930122662307181228785415299725003049216694822370,148881973961107727184094841680779552227,1219686989704712069604709086795409537148388,297767274722768139061941833841035879909,148883353333372605388608579478210323946,2700646372324643049166080785086193676461547,2341300879343272075559443289185064362354156,291120647708510662520489259239898555886,18173989831083245965556206456219120,29856964829951874786080820175349233,40242806545342526425341584798557682,270827868771628525286335987,957891564849620434608385447308095831990092626630288885,29856974740725743986936139547649526,2786753762401525363667635140436422341988866791477718920624913904167685138564621823]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 2080406210274353328301143590347460550015779590321903394701992374224091091137811315965627922106095630395800344976160100082580182145881067634243772182361906448437332395050753587335741248370275596700317276374305350438548270789469278708253796304194888858883646283031123390816370999141525006861197438565806177486550145240687089650962954443578396596184058762089023724582630091736900708698428097752729106354917053823823967640083607549021486330338396694930938558153896643465515779320732138045629474721806278880640306133978469763681068335894699760052977720732041675213396732848717886143497284416301706986162899969118148206369265983061878942020955508810794745266428522722117586222231287814075767014134930893573631594515640913959328873401851327509292689471576240582069508707307536885608646555156826967639742914917428612960257002735993554282152257825686905100584028118070642525666710089321782160645372069385038565942234087225632423008083096712040032837539168587935525799010045085027989532698142450769036813815338696761487353485262921752639461995206994472101974739304197111557526863909645884548710022994906837123487038200795394130047702806809340253873187462215729667021284152402936687580422951991543341405427001401630845723600609053139457854559273720816518265201738976175856910953107077040916033105789454978998716610718824127970207445177792179771724910818579206909056802995342880940176522976576727084156334806095601890146610034170082170396077260631149795872430726180146804188317645318937292188899382759069480772796178283143075420230813697435117582589417284228865694030790212907394462563385251734840172333819481356346814918195459587316361413823413432109944586728422988214640752373835949588685598663058228324971657894817135343014719588282102870885489917077259707666883110890707070234613109214602535593972907632908306896636643728305286782307182480665334063174989112743189689563898344172183296758681683783677228324150705450386120735250552661489271128490664219161533304497831348585109103195379907762352578998165589403674041011448590488364790698096200028605043235583218410608117129466619502708678316829425930484874759773814870136322938520686215788201290988629042507603237413832730623817565069961601208020855475177492586195267016597597326499613149684532683911899254767718873224757319352035151765302491056713500309997309697289614026480769999831323875630608758698046273449513226262739289751503296967962291601394465399774056671701098164923397379687113655442793205871760665234063457013223362490805373640018631601367858216017281248804574368915355568275435072419091503695383784054383088606510255283256213295603537881068856477167638563145256052352078712127298061959642425286472151901279557293291082029464009999597119967811906495190288599473874126128255519576325349644976438892114693461909424615355031223264518986480499134226297937153419480796001016323052854047331365526649478715623626050384816788405574734691769874926004914400566376390581598579810015583196447620761288934497280568685209228554284366023191766143370515624602008390762385840885470386853683919263230967375206057343042339698289262334145531371570433021809114640131721407443588093075834065021101638016962601503722959107945238572682543913729023163880607812963114927753394494267497171106618309584097302288302547235515461324926959607704206414497378623052737638092390575753602814055625931262082609210206505589981461676686237319493016632884624775650659312116040334941709042221956135834052326184565139160719680241547919146933510873311201025175937127129936044251697557572963851131255422076083762932058040455209421034828062366320910453400390385224563695580816970349555253604571843669416940)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [385094271473157921031381138997559305149317659023375160619102643716,2983762629450863404285775715065275817666058,19447469526699459220180372418938553071981700619,291386101589495114850379279,506617338093538158148531531013125406510229304192832004707016147448689127204369,30506011848043778176200980391798293,2700646372324643044330376948174733630776854,148881973961131908209388452277237098008,310730685590804238227744284,148887572312264330231284818865418348062,4991683760158784794366862730784,980516218044207988565208049185,18174158218735063274073976694023721,18175148697718461636544131926205994,286548478930810848718235179,15421794621538004195796694912253839851081973485996693899876711832205360655463797073452,301058688738050457845376557,270832001274538840797095473,1882543288761963435719715287896495638459226560836067760103429160888682193677821491,126335341539639333464110657636788235826173521646962781822000000411252528456473536245114420,15421794621538004195796694912253800938600701133841250988772220442597189797303518602805,18175029831296173991880137401312826,11419293824663148450738980764903178399165982275,669741501052793603087434263608826733372998,3723877189607818858133502338633,5492981886959093302092308662861460023076864307971636700749,670530014739689067980993253628487552199128679295592014,13756350517618086002249655065745347392963399651854861739599,88431287059663199562172769293450613205405015221842,35537247895951966520913191889479253,84046469904548002978073802455029979783549647070806,35537188440980157873470171854349911,112692023440327360530429174298585885863708942529727956798416475,6621327746147939,112496354532402129203304231190930091179697918961329848215578213,4991683760158784831758849025642,4991683760158766779976407328363,2765985239720346920039897957614006080775788,20339591904075398133268721740194771782806677103,1219686989704712069604856804863187288827506,2896598495838376544081034305819939920324214,310730685897117182609860220,160190148442696377857964793046741558909,1312277696042499402770542985435885551494785,334985658515651581064457875992347682436,29856964820279730287382827313309318,24989711411647998040291584386442888,904014768535905976955435906483554298725514883736282762,36997412994932236667391087615387275,18174950614016206271903980550366860,170159358411083247347465203752570889869,20771406056040435539301661093668494,20771406056040435539284064612656783,170161386959056368887202855352032831121,1287150347995660290856018258656257228931070872035698322,20771406056039107103444198321301139,170161386959056369625216737890026923669,148889195410207675193553634636952774295,18174950605552692354797264937428634,170161386959056369625090604109743007387,170159358411075992611955888678344074908,1355845139961461534816237548706375346333342,2765980586773324557055008603420578835474082,2700646372324583613534723509763070252557987,1219686989704712069606184970436494376543909,329668097495404599686551601277010192038,20203498587135679379647389861160615,148881973961131905552913181677550020266,1219686989704712049051789525688394184894123,4912447133983029388669789578924,40242836255903469112285819234068141,329669314608361219262993334145736156847,289791906777763158809924283651164087985,9991675814341574103911415197468479843557713588,4536115777825301100790985238197,18174296868018282717125833158305463,148883921320069671920802450047618557626,29856905399157844589162622336018107,1219647112864868260494906210761664677127869,270827278331702978504828606,296219886208429174337578687,2700646372324643034656461634063668217259713,40891804032533493234229237238245060,200236920508132952966687878500989401921755034953413,6155190601164377089560262870056494923940076020519360538310,271179956003212031039557772901016676039,30506001942105612253898731960379090,27098388731364037204315770993223379,18174306771538597036205625463285460,148887572223122971421496102340701202133,5070913132336810586925625681622,301058689080418587525523159,270832001382820952440579800,270832001382625231853987545,270832001274611416081376986,270832000265732524266104539,19554461479820449599880519799023324,18174306771538597036205627611293405,303476245229387730981496542,303476245229249192247961311,303475064637628474836657888,18173989849219347229407442240808673,18174069087054448642282786593711842,337643708948161023343454341874561591011,148883921072444186625376514422814058212,18173989821410363669117675414496997,148883921320069671920676349262347380454,148883921320069671920838489844854728423,5492844194870621592198575825620727367527556858027824195304,346282067070104933807632379067717723881,353592821046921971108603317899259619050,351598979053244597299247607308839102187,20403651598235098598081017554668,2983762630992980168922044867527822934025965,354257434866464008331114690610815149807,343623610900184681347884234128572393200,346282066891754513093691848249133082353,20423461056715303911737752954610,44997379644380132930746273297002422379698308535889496679720691,148883921379490793806482706441554011892,6155172605324702005524951871665631437128546437574364047093,1219686991651902647524553446613894183560951,2700646372324583613534575935810480576145144,2896650343518796108607034889882426366043897,44997379644380132083290733163485305608751929703493577669420794,6155172605324702005524951871665631437128546437574364047099,670508456653803694980827389323060695142910816281536252,334985658654310538199737500442068788989,303473440657617243545282302,148881973961148836122810544806665922303,148887572213249678827549997147349853952,18173989821411396686781404029134593,22658951085119932716028367703638635280600147714,18174069087054006046532404737484547,2902076906426459421349584426314167268517636,670501879182572266213445095167600853447395543456261893,1595433652773253493338081866861171245597271226790815494,148883921379490793806500701048048461575,1219686989704712059933302529878376139728648,148883921072444186920596477200500041481,148883921379490793806500720839795058442,18174296898246003090087237704394507,18174069087054448750375774720370444,34014825807220724261847030364354359831201415940912970522350038006374704909,18174277091205374523985245521323790,148891304978905875176866860724834936591,148883921359683753177862554652208834320,16414568153110109494320757405511083264777922321,148883840111203094799856434262088001298,1219686991570862140792775330312296424548115,148883840111203094799856414470341404436,18174296903081706368550151912728341,148883840190431257314102757457390905110,148883921359683753177862576648347887384,1219686991570941368955289702756072234690329,148883840230045338571162862063055185691,1101563021805764847972580589564602080073146415233115932,1219657082074806918670451155665874447804189,1219686991570941368955289594649889968498462,148887572213249678827549975153358972703,1219686991570862140792775330329888610592544,16414568153109622716480595850106793073730135841,170159358411074783243180202703453169442,19554461479820302025927930122610467,329668746621643598335174529711212603172,3383841924859668436507012004113230907249085945087398983421774562174757,303475064637628474836657958,148883921072444186625178347243116734247,2744207168237486091381182090239515598792488,26064068012975758010290780044773834694901962428210755759445822521766979370,13069792491921770160261397680885783057885626829890178361131,13069792491921769953368388472513580335798930012094054115116,18174296868018282591000852457072429,5068838601198309831800346812684596991738959132514922487233992821155632,148883840111203094799856432062527743793,148881324616999744101657975323121166130,134468142310274029293488289920394442303501203679027,7405688983846141768678735506596460454321358759592922130228,148883921320069671920802443453770245941,18174940631905824673532203854997302,107067740180642185041553975019432032993043728287225472281061175,24978168684770965569337239722954062280986208056,81848641581622140194547509480505538065395198568249,81848641581622140194547509481833847773681571440442,670501879182572257573138604011989252719745914837772092,1219686991651902647524553266456709579712317,1219686991570773009109946584760920574568254,9991675835612386488521141982198936145798375231,368618533997659327725395478604487374581523438255639385595170629440,334985658604783261826933890732595881793,148883839942805771280771012491777451842,18174277091205374524022629990704963,148883840190431257314120769656071694148,16414568153110109494320757405511103056524519237,148887572223138692031997665995469629254,1219686991651971972166753445923687044065095,18174069087054301194437583553439561,148883840111203094799730313680775325514,148883840111203094799856434264235485003,2744207168237456380820682269283631431165772,19554461479821335043580664694712141,81848373825636566815188583630173581028830071596878,160190148640780081146455222903160317776,41525867021106561452480116234723470011120528019867433536159299835017668433,18174277081533967967090203429971794,9991675834948502736640056048900411905355818835,160190148442685496344636319703434798932,148883921359683753177970647645704464213,4150444464392494667582623383307368618792783792053443465326400525944074496543991638,148882704127877638193784188481518708568,148881973961111353961553685563740170073,148881973961131906881132806977601316698,285799435537612702230394084892914165595,9991675834947772490638356780469522956144125788,904014768535905976956166003867164792436091829741430622,54778837988807607215658850977566105075723396366829914540611102227724379999,16459169603627815452066651310442417132245460833,483823337256562962930843693410211452471601458590743156677993932644,148883840190431257314030693265477773157,165508439936701846183401986368147040105,18174990124116264383967637599954794,30506001942105611479235611560028011,3644646609242095424266218809197,904014768535905978285393999652081698357567018561382260,148881973961122235031799980174426089333,18174237446897577700541156823312248,160190148591228626700647814478164404091,18174296868018282591000848161613693,271182714410918124272408408377535506302,160190148442687914196275548961784211327,15239469233687916373201965720113430841242273104316357557527354159646567261591537035154,3019750999265338355015131655878943488733104094778202442730654402717590,5796780208520611273451651532735247285956953493068006567891200756688795,4961127174130560951143609756748753073598939530695012431535144851416990,720775994884142181147050636123470128998380962419605837579506952095,50423640151835166092713302978650286263267883255771109715355553,110353365299793208698284732522108448557673186863012,18175099149891826179538136529905574,148890412206203279415075193042462320551,18175099149891826215575729641891752,148890412235913840800754360581580924841,18174465227865838921866913830414250,18174465227861116267153668033488811,148881324765538038311326823065571305388,18175099149889612570161313542023085,19554461455638390766052288844277678,122045378235063024104161797163729408423240086431663,148890331353881572070837862087298394032,18175099149889612570161313541826482,1219710257036606183839483781207043854346163,18175089245164504898464977846282165,904014768535905988254360579120078967004510607143872438,18175089245164504772364188279908279,1219710256955605309323588735814328478869432,1287143771238373969560217180715487998406516067701106617,148887816057755877227802383901211994042,18174465227865691347953906572601275,1219710259551783449153126080907680274196412,160190148581327527189807303707926734781,1219709592422737055280259001635373893167038,160190148244589698484494717813636081599,148889844328460656803138585918773405632,148889844328460656803444830693434599361,9991675846246210454817396435841344244590585794,9991675846246210454817393926903997436487018435,13462111373406772245992740414110354234486895148793336440772,148890331353881572070477574117108754373,18175099149890793197907601907001286,181236953251494689959231103473202161582336993929159,1366722875966893158672272290162644557506504,11196193795268490800330789685898272184629340105,1312277697178215279978695418024215112591306,148890412235913840062758477041683146699,1219710259551773561348847452855649880778700,18175029845803283827174318266656717,148890412206203278528910789406053869518,47487223468209284442777818948233718059958126910569947132386838251088291793,12873633073287180128859430174791954842863242485344290056148,6277817181369478246996372883883208840262420106871218644950,50423321404738577117743034895450078554587955334661623610615771,2373975298700773694362207720182585161820125,368621948152507115376584822492588063123065604171787338489719269342,1219686991083915922653022675623822624597983,148887734928135597837301089783182141408,148885219146658818118404098240689874916,5492981886959182548629245751214342448633338572685531260909,88065465325043782235396957316111217697323457226737,160190148244589691252181952064634791923,170160737921949053066730899773741606901,1219641130689592581170977878575459571640310,160190148700215715160097750032597788664,18174772330093643569872464767363065,270830229162067088552372218,18174772330094676587540592502253563,1219686989623582431190250123167398283716604,1219709592341607398731027047782841527576573,270829049543309657391966206,33999892431190889897453255879371968979342143714777498636583690423319013659277077719039]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 99466012748725093951012837621294627981278043733082082507744820459323841423205701585911794406490475175006082483599857642939901388060339097397726902338496876868242737307941472682338579392962646247947283720994809322197887973435774087206578963660365622074347303241407215745116001174088608979393841234826228092792657902868474741079222793602657047011815106150898165575994983769148220046862055085175277823363884035106032778747987079849926256706003880164832602272951459141464718672718062724019934637526342716932171608091608012550840963100920666335160269735348109837557521133646969752283163049041974840146112989186293877257779324228125999423194153177660255486839170980831588701956429308062825367781546588527653960665362176306887049837893311349783364121458904530107071835360793669228304376042165331750915233797130575850754122703918757534799643266902020782541131337158339058490053126581407933509496014394652026395338952799662615822292722340624058290260450151583273951860529249412800300633770897606686773083624960077728819808028602082173221429474958102188596787302210757175989408538251525822734504918355429093248253821491570491382635829891099069845272648468533079504898371781497095116104166350882162562410133711371977779888220773561720884454212348494211694710443049808779629018929792681887956310359961288883521807992588805275162430654279013246319057522592045462503934212776436764682951885206203614980238852629555385865003495195085605100703335270573819220713306677213734414552315578715781431497334052634681718951244293245006981129175521835961458881746271166324558583376727113954312121310168891174441173838801225029237293578939583299903761900931876961436128614665855029313384176073026590617075505651344349984734508054201752465161142177107090925152962052852226305998056376626840527482205905220882079619433305862133939613941053778364257715952669343259152105412674895726285744939145244133951484239666647616447683873337576058807412942962697005791467944941129317340906210932036812754155392011972232195406523728186092282607416982715616559381891710954750583442645615283143277497115879316051508747403390545078644706238186305980679810710360365329742173007027906761284385155703099965310041212028290920565261802217673237905692217134037747233153438187090033154835625875545305024451415243116005145572780056327813905475452398563854704934472913253253152703632138168273153651768401378621978137003163760714444581583742839173595700257956391910111058293077622989836463948950614859093673400667041390307005135436652219201063653153489744880841671708946396967221747029423293790828243423058457362265876752174290232138541470718244399272870465596617728759185244209944221842757997976181290716385143473522954651626384100197570749263031804086840611931017464692650318312971251091860442200052264444674325230820869513533340072333877589424238794669818508680762392574532932238577927811345293817344906957559170294348769473114703935010319897876655416011377157828756614563288723754136734321124457088740589694709580638483038020607576036778207848141267620056020395236750661184313421622697596201599211462888638615439210776125519467816966828997467522350533138132208060128227049578764905426663365655077061278441872224687627923712338313948172149798535845097315725544186045611895834737108699353190097699995811135536515684096637417564091527690160758869918081462135024145269360952242524608336555166154843111935659266851003332827683027641245513458404016314837306829470787526953689263467250362528381288649108007804674646323466653034455800743934796025547436138511259900974662266613601864691829607646029477109688674871499916038048614485994609779857413873633832921257335030859414986791860598512855505616743423874100686246435919848606004426746644284973630643707569789273657161617826523386073681293676641933999595562946632159777948420980862994269921846268722707190841222220199866129871624298619041168275019402642871564255466620599252600195158185761224182350922119785250990399296483082581498038052700045215050836952756582792550447100087505099589297808642934396863249770864394174019339212394109397816898152203105240406002172072064904737543166063747355569353992160968649025950599416718212558851897429745483285884010725142534032286531280288090121307798970362328754351423585189323206773279996717957811494909254140850353243279716885361865210873771302713762110077108027692663858888390490848061515886233805384619702)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [3186817240631156362672509960388113100024031365057014676973252888188668185929000960,148891304978864766828771235919938594817,29857420399141067405472844320516099,165508439936701847216473697691410376720,1882543288761963402806008481805991611293397743880663233357715066600255552988751889,18175010043588174909981440874915858,170160738060645490591803381676871428115,20771574470294229284067608250820629,19554600181095744274464558539614230,20771574470294229428217980698765335,20771574470292457477763648209692698,157122176235534791809018858957867838003926414043164,170160738001214694790214556671514388509,1393956766192807858927905728744349301647390,20771574453364987282055184934905887,20203667001391982512197085214812192,160191284643912581037947200814337894433,160191122384635752710477889155839830050,20771574463038902560075873161455651,20203666984461855390728297011095588,165508440055581570640315804119492208679,165508440075388611120749485155691145258,506646049547081826529257693584052662732605168918816336817456854274492889212971,165508440015967489235051231968050030636,20203666984461855030378761687148589,165508440075398285036063596221104662574,19554540745463206407450327484737583,165508440015967489382625184557726443568,170161387127459741610647237316708411441,20203666997763433877619176849287219,1393962083348170010315050716168475100227636,270825211647782398479247413,13069792502518013902740597762417923812111283055726625400889,18174277081533967967105596592531515,29856974738309073029344614770059324,2341291573367949163201618596371798473025600,165508439936701845297958145467777165377,18175089245164504466119413618714691,6155229510720995563421516609327807918410180989115360618564,1022708447721854411794374764871155738041197511628037606911618461071178418186037929157478328393,2983762629450863404285775715071872887433290,605596100268429108058159704549318876738441241957828665514302416978,20771574453360264879374188648212563,170160738040842076740696147784287397975,3723874771756359779454096287833,904014768535905976956815209381482179360189958346549338,11196193799921437822669596058860210419024275548,19148813320390183613811737957378141,148881973961111353961553685566156089438,148890412542941108563091719077988149343,148883840230045338571252940652403927136,126335341539639330371966524721183456060063526797284916427790023362067902167186146337073249,18175148663864406238298057375754338,9991675835612386488521140358813380272231557219,270821965020812231458433124,60667404155667593368929079676264951033587699074625457275480165,270830229162067088552241255,148887734928135596508414900951683967081,8544930112406360542870554767899266139916518487526590090747882146257518242119321605572957833799806,3735214908853659902051061811421648251191807872678885903288429391578679105265477770,170161387127468204091258432326779021451,2744207168237595030105081925627446448629900,14511057418806483538809340631122115558207691958501527924829352760762542498466677270673,5904847074818320342438609746604105361152219888970853158920693399955611,1860286771800901343888042244453509682907325498402670711207285403722366163253274781,1022703472728613100273753633552900830387855683699825571198212616132743112443032252683665909933,148883921320069671920586270668435007669,18174950593459300664627651120998582,160190148521903985533882248832760686776,18175029831293221990329420016396482,220755396852147571986199342161304811994442243467211928735098115513704417470660,69453588567981377485967391495091026291550006444268857968071012266895961108101444164531100782912710977,291120323348465313965660352435650767223,50423419490439868750449147441710928817642774969339226553854372,18174039376491291859553187869010397,271180037271520281932709460761685797342,126335341695279282907729433994213897402479008343639246291215990913693223280442400131099103,14117646546336618962276617950439909,60517895810590750626337417058286162928343145913852513156249171172690045415,877098926848599166112858382761471646092991963765621534096393087464,10055260169679554905271814776549289724681035160007092110907488067288337234128127435741322114439912914136705517,15421794634203095927451185800797843528722074581924254977738678332388749461224293509614,6155190601164377089560262869858397917892056644341533256176,50423591111973838318054198121463249155287539639933406396328447]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 70028060218236593945145730071840445734041271935342218153616882311526583048268602705176223820240256639815954066717409650208744293896708861272559513154500464876688041470968085198771944004829308611237537782861240437444635124480413943232034357283499361167568268145980847172490228918821056966256606203084123458953237172098569445203364383899963898156161060782771596769198182941965396303185465034258066786883396692859145491111505067473955845704181741012412393282339940623433349870775210299735975066289759157769931113027518053880043329351125353142987612292723961524329140924854680132591398597663969301198483574371541486756450036401415044483749628855744224677898132205774177635207140324345963237981623316936385427922502932486409270467353642067227022914789825294847240757928768927224003517549931377949396601190463677402986157647316671852344721958670326843556911757627637754716968276072250168314894722541851674340966872358330074410427875468588141533010323633341248466341760487362508178674971404355346014064637441440684356338513552278961878978492779908004324686567316297494495793950948214217505360096944349469358697202954642311096924212596255403023276788240176321225526710197363285410795712535393124582245856853082198901545516880092229842893728125844328061164088739036100401701091524726092238604138597267346815054487451427358183948782884517732383955078528489312969588290270079083732944274619020924240353480063889762358739597880292758228473203001891279033504726879855146783944630176343327235399099300577357486965059523764974152322206647612039650206313466209503032767768805609208420826071774861093106820710807146416242912881887336250187031203041751989627208985955740741077864108325007406536994112135110076035340352525239436060695504487469084695463860500385162923153182781491975493018754694808348657728657239049028999415198523725282417469261316055715481681842962248836147494366970502205282345518437196426414620624038574193609786148308301334221551561451416443004173747111955010492240793695248895523474805744925452740738214488706224045010593489986828493493960803482439173289076362451594284940823012705567459175218974471845572354726838743018572838239182955631431090541201130771498438042650064773243543410910133098115466497396259611030539586657715211088520252032626820403793373907105241019388992716887601008150504944189926124242051587927250118234930897583448891574169578606013289959145130128708592256043000614502777555942230751413631721839541388328671530715956935448285783636782471990201594028098230882458096904274569169730138922641619607450621849630968504411663382317373277140605032483738718407286806067939406129991660224504449775531657798824014910148923448618163986073437317289719635884930648134808097325928952101144403623450779961184133808148349724838168747724247968695771011031788487791092865409071576371902072374311157229214923605084200100540933580082364116754340035180347116059591092740238664133343796511467256576963956188583764355852960062472494851731651226615098630022840110652573040004834033774677371744287722909001402109005695074915544625575970534082236678482930570605826785973625769839486152509164894570578923250894182650669240184171188976005231883725174690959580229434594838936)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [15421794640537021839322440673121813647763550823198150182003462439636082660767592196757,18174772330091134812678440268343958,165508440006063964345957645090378754714,148890331096387623096090179912462740146,91719665743657731128131060167062249999630863444659,1723345525675856762933772135092,126335341702689976618917703416636625981415901621273806655571678733435145230024836976323253,15421794634203095927484099507603972940480454133582374971081296481494389932489489623736,112491940924296367189327442146730673286406016356655846575319738,110353365299793208698284732522108448557673187650238,1393962083348170010315051292629227403651776,11182374607736154216639841230944723188028430322590350256834,271180037132850445646239468687337466565,60668188993944563041758500157874524483598583271329268305767144,51026143874639922245226861710584788272661086083729875284667117,15421794634203095927505491066849148619028468732955620527646072047747626470713021541248,15421794634203095927451185800797885434358700307535641239324676971768188629229978626999,15421794634203095927451185800797843528722074614593357666854058734587097907434881133553,5245275305968400182678221268717541984753505002387363445717829634620267816927322776021425686372619904682957695428632323148311712516280554804442178040744523181055]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 628291719067709986293677816466544475197528339098016084895598631470054268584447835832966996283740834303077662157648243984029869033245289279025460627709201073959275808190934512304864256025299290655938631181182956575850979641421168472545401959754652275309036588635108825871658396702006203329426115998552445028603172380496179919834464732446966326398788613823054033900641397857335069333352396280585346885075073942951826030867054092841832004467458015683329204171006394937502591722664814526887546270323847717374130037649953768989653489686836285865173731125743898515480316422622922599721282357106492128648071617501117297101469337913595576070503922636068081193588437278327135682133074550253883702996218968284732654377836149409527147689714183776897436724819199196196956365559071732288775588382120933512471163240780302129511277878643047170954115498689204853993675759750100151482192667820658367090039537808379688566066021356246809621750991800965905992397618066451290583541048058659543897951785044212026911351022251258303285057977567534880562529005873430274838055473686537796639025988633215968222468685779433979055059481028606445829194956624643467686977040192603336390265661330004044335195807414067078928405845350002394870928729100056178857259678119073870707878721999898660549044155732034302089767072345544675513339512126085516390877510354413418079444884950236542423377106551551802200667031878096312628041798206352322220030754543109352355305663087570162965075674414395876505993710469582561368061567097150851456091888499314507188118021788582824043096028480871558682918828164987120485918357455805380780999679227446833968949412784711840449180671311765744029023952472678843915442264595035079386824568038068084517603367223556691267670342202207528756214521648899339223337633273887284452604458459518246844921795901301120350134516615754775927774098537996259807862408009152749200566867448404963225082922056399423420544035590712853243793553304638232137671882739898743679989199710142672488757160536539522666121753303752196691217015781688350925025328509344823593059656620375915234453046948085378755451724010411512155237092878123853648434789226477779015081977601214783371700208808839284956426782821786833082136297999096997994175788439285640521588078491644618844263727591637396773445789729047461430408829772862652750128363482881786035471846424982113417436520526897234206220723043470283776622567471579757000702308538560968444647220372986010628019517786961690402954085462513788115544720419214787718364324431640467199770744597935534342766732083753905274793816027602961202555186464764423756068886743555067629883518224685755863042806567511445076637412493673425283106971720029415579665895343678356261171672009244848962358758026106547135167259851771624350433282200944693022859899477412226392493753808675527745993650815054623460679977429649956969690)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [1882543290307995108331443579198955508877206369863800656447732864446541457604586945,18198627795581744324238654536557599394764697026,134833517719601436731545171806782991456966558199237,148890412206203272625033887723070729670,19554461479821335043596057857502663,18174069087049725771332973318286792,20203666992927730004681098137710025,2373971975630813948681049157070864621415882,204719286172666702790916339971197283787,204719286172655822458179520338435124684,2373975298701090611850919895269655291801037,204719286172661867087637925436036656590,1366722875398985689770025518270124040531407,2373971975630813947472123337456235446709712,289791906579674614504177907996758257105,148881973961131906881222878970149121490,3644646609242095422067195555283,165508439936701847216419654495881932244,289791500931500679933414677899674004949,289791500931500679933666914663178841558,204719286172631642318383701467625303511,4516285765982921018704706907608,4991675296940123685818729278937,1034939118742665312974275561947635669031245103898271970094498111977504221603817673642700025306,285799435537611493009426565084386635227,6155190601164377089568241564385995917308100001043143732700,921570136329438242433468425258946345230641681065360110999133662685,13731926382360396385415947527677084141406966399737579711967,7405784789299873418182739802624908450905277454816156855776,904031575804392245143645056591249485087679647024524769,13462186212157033268574768973602416131069254575169291824610,4152200415920498567119998689893029794648990181239593968578814328024547,81961393065779619533229163162503129884125169506214344614096356,1860286771690419479150630581068534038103755913468343898642606731825073891976523238,26947680276511759510269284682125775019705654733146254873578642706006420967,218944820214664615836452949021875902041387058586354607380176290898858237963752,7209529537805362983507569036039880699986241140823708249578,7549194845851650009089155957168284282656733239373816110772280987397611,216231605690814309400459239350588583821091028837440998426442491902084203818476,124842339809796681127243013289936003178857118118656934437453425412846763878768346286009837,165507060425827577688016805417186700784,154873235498773781111093505422027959793,2341291573367959069143474858249915947494898,1219686991652130428491781974594472326770164,4061449169065805176353636650478025657868679943034130210171390037127954777360477685,1679242006545062169100535270532404201688401610388549112,160191041254997338250919785993774050810,301058098604464236208074235,164842446318984300246700447406671015421,301055589558883704906198526,270831411014821050784689663]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 251794378155710366316506219670516052726844651977247568681926400933276305284244270671620918174735632306869984476722518574969935448042621967945202929670710275832273168335015877447993797228803686143649427358853494983547392568884592529621875954703103194951004216869122981686457279548273924759789595168235695971982803269823932834138877560988441978184486762000692453442637032960696532031221802739525051151378305809902690331476970687027559734154802601978156627621430816785351115509376213817439948339442636992501456801554470808470830146269948260893990192170811231939158746458189231522420970658867403498787042048043091812774200101318767789234337563856080779834130665909273522486907488577929129060836893025710390917588728881198543425311521341656039341111310047510586805168285297283439201098691765745605221743496363126184418837450270154412111184770726481004716788849445423075113493973017165917258017914662576990205533039020441951444558725229241704312869277112104168689246368557724065659490390297911122756755539029782224167128452873405604831499126735171917095101344827615446951419950772749699229638831238552924362789707504022943953854133972050423755318532700462025010046660713646323173685442975722655915122165948199587474257507590106071730787872301167215505479395986660603295823405722583375052776822677784002832588268517256412329149005240006630199681104816434577485537683954756939254780830725780603180580494207344917163504393911597476820396525933240205673351342114222200022177930647713849954887224193340167437252921457901369872492934669448493730060593050455533428345696021310962734204399449868313792051074996766090058714596685979600396708885031263857972629196036777491671087498362206382341220992023722512793498488478859464235782985820577942445933481149397378065759857313630896638004607560024546063721319235499806526469781754757848527146205572292295202413266630421514563623953711861194825613967705023269945450922800208664286471794916048140299711970929993617940063878336249991017139576444968364818264910643872598559834383965301708922009020760622675512022067073497293442009256246886114516889778025740641147611987190310564335324879556549897374088386817978852715110264791816380978646674201896919815876676493038941642461918814479986622900773254294935078859906826519472766248975599366464961311833042082125657520135694171458967569149142623974127349268048593988324455191214221515006563269227718227656575052481416302820535072512553608182076939167316365142985606388773958823324595311509177307648713728475775405446032547097455993684455789339098697080049059308760835942301487767263847349152819458089224906839567737644513668402854513367011458062542966630716467440783839297911024868725793056673387127828069474385804788182047854834277636518819446880048149488894008833757769654511407145738282747172946218453685890185199120292023660840596140293303798407990534750731023542876332578989131452501777815302034872618130410467562744136620700)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [303082807333722716847608933964585381376,303082807333722716847572905167566417409,270830228279321978632154627,4892646137688395506217654922756,288966331110636989096340997,288966331110513843794030086,37159692092101738279995128829947399,291386396737404684732935688,301056917976814721777806857,301056917940785924758842890,270828753242397206693293579,279294924481435857433406989,288967954802365067677871630,270831409897855775429373455,303082807333722715075604522215118482961,84046469904561297286213155797601261330072211009042,3054523414758625966335643879273971820277267,156202464722758438208462337943410191892,2744207168237624761218944299757479194275349,1219710257036606193511629000656914259324438,1219688989145284709941993143738419554692631,270830820394626169214086680,270828458058463229784632857,276877072806177801528159770,359574347711380417630655850247321038364,148887816057774011115096592342642601501,148887816057774013623853786367141621278,270830229162067088015371807,291384182857726133738417696,160191284643912577348544173546739609121,303082807333722715370752427393934437922,18198627796910972339830611038081534048959475235,2989189200309805781350675954647072323677732,26064068012975758010290763600917829353416742830642625192377168803324538407,154208866157620066048920010077516344872,18174831751215529934697987196595753,1643324141681640598207419824314747894512022647581453866,7549680271303046863955128415671857680957111417333694405033478093811244,13757044938430388950075117632374654470168101311457815440942,2482854357677856429915394428604607403142704,372204042367918659545220689691314236978,18198627796910891190385155802617581079454559795,903427001531466697113610086009204328517731197704298746649091255860,270831410978792253765725749,2482854357677826785848028710044751406313014,2482854357677826785854669844156061506088503,156867808927025211102022569266078035512,2744207168237456380820681962906907857661499,11330145295695090796410666287969016599468813884,157122042387484858836211665671671949137766826552893,160190148640746226353277285872775212606,20339591904075398133268712000241766298942713407,303082807333722707549314925743111941697,1366722874749750487867189023570381028732482,165508440075388606545902742350571384387,7549194845851650009089155957168275641863454337663378941792800889810500,20203666984457722455256905476746821,148890412226026037702681803709456330310,18198627796910972339830611038027490853431029319,18198763915839266468458687368658429811347959368,6155190601164377089566244396037527045368017051493807402569,218944820214664615836134177971639083801046911087082778394731391358235674357322,18198627797578101366417442095714862056828841547,3735214908853659902051061492659581864625986603848325922672109235334723796516351564,18174831727032733231221169956597325,26947680276511759510269284681813493802876101807112806729491870070580981326,216231605690814309400459239346203142217905632758249069198661050231704080756303,160190148244589699664257544251771465296,8544930112406360542870554105318130291665984259266024006452808558142838189112219706969167944494673,51026143874639922245226861709773273988096300695670246559067731,750436456747642869373651156757059134246696747721569211505888931412,148887734928127135355843171855623499349,18198627797575586337723068974299250398476381782,87584229604761538389872423577497525260498242070166725899103841,270823145756565729131376226,16414568165741589141521971372430484164742393444,270827720116710867018460782,1219699622968924134406188945036630335434354,13738614890093280624834095262540862567100493430,8239366564653942637493809243300221730473093699334138506879,1219688324531138258633827183797693178162945,5493125576687540903543879650579147573426729242761271586563,11230878688409110080343131420192559382326603051942889795333,148890412206185144641616569972996681480,110287305069234357348862121252736288216278765020444752739577610,9024237759386889503991569211846115224921544652739003756301,148889113448568362586084776491663273744,310729504999031787138068241,164838389302217861320917777470398574355,18174752507328567309236696284409620,5493086664936751679446394035594613342858289531565689319240,164842446229797004764415489210270003076,1366722873289416996404268753046179473141667,9024004274634252963964484229814408698846244220469498916789,127619924280691027370098519374015410119,1882543288761963417619165157363229540129974885430941756214542817990058610826260424,126335341539639331365979758339027226518389789545427897463472595589160261152373987904434162,65802708799715298992075672227831459829,1219667715249577624681194151699658049695736,1034939119167727885580119644629979734004730290327796981107391124118562329173885203215867293693,50423173982819958829260405732685159746923236339138832135172095]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 837503528679446759985589847705039757557572437692162449585288987449140565453675309132921504228831982767368665802342252913962992153223628305165603631312475656462205511950850357163128010509228613965466959476680823227359436299475176006141185081283734792188516871354606725063233411711156032935193172270798049159774079349865438513778559449143846253418437243747268595433350596333130702667076433941685517891586463581537520999532018638950190797471686591096178557363708431607527118900834838599066857532835445828369279484127505546257934095440521178884224206864984945692193900445179067431458063693339053482238572555205217814283053375444656151151227241449239819847629559770157895042975970378646724825254786093345782927999444938542363620656143518416441803118440389594701188893857991534964575969235756082632635526487984135272657805692385856847291064057975953240548715926366464165858617079747178778865893287638918948533449917394468718021393128097227160791687390370226124418986876272710556557340711026728204173487262793476416420213152580067865900270565335301938766716708285464857341709911240060394384120224147784344456796423071417306149496245060251617190380925173874938600591824678842218117969925339768917017103998912905154882211268013325614829641553571816475744999032071638125175583254022092465080837780712941929596643291871216451310258017822460630884725197076273193520410187784920096376145820297897761121679078563621539521729349595249423784184773809764254681839748694435828748814309854318084969559627836621607275688414124285914210367918408816237682705950110994464128631341149384198254053784932740520186751053074134490403444270309970199227941148080911041857447089434481600592808659040407534265962289789869431798047928549479815796312765144220812744096573212187166095531408239292047525506008431573794403379517593028115359484059521733458316252242866932392978562809565739551570760243343060465869183116992461838658959247473788054851073154714698443068910077832563401550742290384702774417475824561037885906470038283830761169485075706110470857224773951829378064983761606911480683926963511723328037246894053699642425511817725213538434797972480352060280083971629578458109433464522800285032786831118856807567111586070633816843127388898308611686892956938578560170534182811500933012063298125388929132051561283567669544465745571729200962673152807221695088134290088896070295956324042549664517507923022941174854313467354192785799221319455768901060934834145300380920025556360214925488839400581464466860100442752340812635844631153488885814387398072942479366084476229603934282220516391179502969557249863312511734620064490691117229859116229188643923405053626011215647056216179020298361903265600951146034810888092788595020253694238270860740577728901684991118316977845843533589225381245564998048668108932273892720591736825120955161367852107381805550806126509960931000216220966950452287685563146455548767770816167276528098723402876259187882827109526835599369088873144855618637960434627899631774601752248034043972438077159083526900848694188233489198172820882560195646254714779705977899760297617767561504962125910657826573105050814420728684799672244251756936986472937100462860921067138589128805555221671780033825312012743820481702312324238551414252148477033324454096154970002675977535488960385884927796815408081660413304578191917326)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [1882543288761963402806008481767079130020925821670882873124641149049680490695602249,15421794641440101504816361721577159503523448379872217862955280804174705019066784002122,22525015929547492596465647842655086261766991949,9024004274633004040550309978706793574291965542421978722383,148889195360677982149972621353765253204,2003747418876259891016957739668165532889173,229802647553950612502339496748440481530251034138186106162300175456021237575770,1197903489426217458056217950426300112091277229199951256267925817768296100721444743487974125659,119760455403133129389820446514591521604351636746258854193383230616853477589250628620304395419043082332,8478221253777206430977942944731068789302575350800624866311481135593814468671995857295340212432991,8478221253777206430977942944731068789302575350800624955677798130776893764943161533304911631069281,119760455403133129389820446514481066694627391717625346605305766060366035166360593639061854667378110562,14619196216202592458509672823510379603820164197600608704187037245306826706598661633301856211021923,4660951425692827915685266719452998760733382686231963846062150393774125354751608557362402658464303609358168164,80389942357029465427120434789517316247164587701980104588570599802529185598301231175715252548856295525,539371479802812729433693254345781316244017560517919398357735779549171329026651238173471912666586446769892087042256998,119760455403129648370021452375382417302675832854002239448722839292281710101773574265988356952914243687,56519989663295215623848146347857962883797035728041294390141263674415206614228319544830071356291954258178539106408,1882543288761963402806008481767079130110259472889367632131381490487854565580452260,156867078720636389035385110698115084709,148883840190431257313994653473342239142,1882543288761963402806008481767079130020996602398667054395669063466353128351314400,15421794621538004195786821482635912233131424331129866663238447187186552777634018865635,69453588510942875204121508665827233685176423036971557260480942397209018528216155519897111784138584563,3712296990905268523725300349221111292348697733893992641009334880397928391596935817351429904546140962202274245075890450943]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 9444052569535216829650323386183067368482400887455949967638627873389768783249548719746767373015889306589560349671048418188619141224674760245489117662494753954122706890084309263370821136324420354559061068278254206485239092102167694240895902918523373603435135519152042276287751269109224167621472238258515510742121551191884413903156005881165147849906483979091385185397810412912710733597865527687673672844800668603724579124642710751391626140632606696060597412041812418939943178882177165862172028206293063037367113733675577641966735664876051538708341744817454824718588403085408987313028194893862008982651161453939837489396302034446938739859089930329572877395438044748708386170523715858369118036474594834202193879175655091703144958184958665269865651506124800166847007016882159391023093203040789090698029785197189117082060088998596337785644187390057233628150875620450838594237804027028527657353076186728725688861587756479567236491836559907178950150953325890340455406709584235378878221231342734195723699774358420153854956730463587870151195083756449484520706984646471200829343784988139770590776996414402416426346534024576888727720594873904071875955027931839798180554543961454263935582660714467984680120216370789074212448006010357116359130008730846296510713323414170751489326851443506665506949107297891463198249581259067017554731160234146742476880300586202273299253026530199314930568032950436200488088885456236040477523572994072626682367286248184654107924625962360480362635722177647525122716246582112531127779876495438045761177043783778637399905558740874702816586747786226650738291856747568395923019236096316701533494117137506096756642989859300341657172951869245504542039041990180479810787191076131855829328439822398724540575365615742708669122231060669938899401829249007845944462888024279851184815965572602324343567330022844344319961941274714838627086559105182648881222456028175022528167271581000690636439328982550088070213635909185490901703132378219390419463079300238209288589507758219094994913909151251529164362867736445050595904537022625768286565518780599993342754936710481751172237968517244394643061366699929720584092560393634889761577016776668359601104236374821045816307607774897236480643620645004406247482678779325460787237881539048363342432531971189411977198132481884159958205636881889894357070769055616770546407225166030465452792462957324077427365596807558954582238560571544284006107202906496305669592311926752639297184094340784150998637717929070396182423239183289366440008418956163695670412702347360319628460756944349168026790949468569594226710596256886197543321040502643294761551871894291962211200819584148695541000173042937064838892791474133301768919789404297494540142981067965620635244882837277660207552820109140087231209871944586224428988977220947858651861222404350186264903861266206647843640277252324235988875360357152910196603886492681887786677491238648227151792360100461291977664648121400621577621435890376984662018988287243886661)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [229802647553950610694092832246957901613882546590683945679344638941896118481549,148883840190440933295974690501817021073,165507060326764566299423814409425531539,148891386108530992190423019524415992470,126335341702689976618917673795947214790738034036360357866108003632704655667474890741625519,27684877194990588311228042213470056322978300552036113288194918770961655237446303396558,1034939117892725411596363151978641418477545971875045297099502435453967948413613993368706200377,8478221253777206571797406941009030500168056601600371073833679433368170417988911839972929984115695,1882543288761963402807213734405981559887780899462491835697901004294823740038034419,1882543288761963402807213734405981559887780894145579852558237512679595498916656122,4960998821561189228766964748330113395025720406905947033600412569056255]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 23011630546763295622153179837200279625511693878263684187624447204912018742143195084218873079120624783853314378585796560135886378283879872193331493003063380480213788191004997129516023492166384186515736562066902149907371353764415084494304208651930089973538874510379409246663448359955485452005342949646018123826681760103405812374745139439625138398943379223675527035901060043420952757838808135015197353171824301914226629457140402614583970168779152983350210017218533269117342576293435864459324544083634409285289421957998699904443199682538297003532171475651931900793517951076316795054343889924197464858412005916581006037364830502683948351283278511215896135070447142657118755920474613156480714296467103672136685722622317684742295855661204098074798960327382097435749252060956535985151151899556927900760191337702231264533628588149628834066163604403732260173498448164968910815521845920954059680554073970526099872118269885327061740235726471651112308619833698661288682254535734587672210299692139704575110875374808510068558174999136741767227672734697106926141886846430572557037706129048344272731142370781161400091735750407064356573109440542791647468970890910129102484553944093620224233549963518959528779451877714062737350902519008255535155431285633260321973664467276166958144526489027277457011370799033972513769477668041101902465043703117425602067805581016421146726769081951684685823860888309034852371068201601976724593740413122837323725656404912031929479688470331964854530100293142037505920659750270662641180166610663306608264806774383459855235245062739903707766080899552135908957986762134991544328739057530423568016838945580568382035713422989469140632702271102258811757339495149960583311013492237300563821283062942150900853659157038357497619932427349760644411662669519161344313712180636734317979304320376366756074411010914011489084811230674020181718583594564486373215159551346110989978330397633818346038967209240618898535752939583736558150179270488226524544885298761023657010237616720179900994435215531256975548509115872304226157396364780979408039522841588029895910794532251405283590544539217187253690751322041280282183769135143057380724516791047154087973702467715909512565757608049566085883789403124493282319167848260095381400611093523616583261387272629635338250231141461624230667501966822141859022128596465742101090855355101550859928941511304243844458779021518419541245511898123569845380445403903312426647277007307052726447519420328830508877066652579012899021832704494528743731128301852530525788942113776142475372368143720295379361384123712443005768726107440495963649554988008210214270892014341692527027468647619367135514959178156371549856196743919800595858305320998637980389223064928038824044614454067474486497395788917248500297500367538970991032804942124196088801850023320335763520109646957966660007798119995834751802292199655097765232)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [229802647553950610694239957813230170884738877625165318961567009538920046244876,8263886486362586442917522317123824818538075205816014713869,229802647553950610694092832246957901613896503728226676572893293691267461526878,15421794621538004195786821482635912233863245601909699642222206763790843770449267111293,15421794621538004195786821482635912233131424331127870954985758691747284720038300464536,126335341539639330371885641585753393013817378357858019966161419828177118197608491815908807,1034939117892725400740854785980245486145352515195396775813422451103597127804572478840267453930,37684527906675921606450657170184725569414727284570973176455838051181709642486373483653426591400221333471087101554190860531199]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 13323595870890855268177476975373593757583884479249933922962552252789656276214502410485379737524918345334594224327720928282941989459453335168531474115197525287553778594843668585469023945176184331611277892061511968977601554415767111740909404769232858315994911428661745301335993450138241527823660648231944479293462767235978517345876880074445355648296940197061894659873026984369158462649950266738923847811940857906760212583476954532239529886949680073181268331502735936960470174716058832195117097182638644378905996450755765732020287258345466875081061013166376282052546181361141699270815895926351551613974748075487914979771879221495952984652598513112737437833742939764782973637629532257001725421353285480830971425432454222596072454007679048374384050413284549456793253507695419530523219917153024688259038410422621869582675655311261193371665318674590207431964688833887722109592910988994956094178219752330257510390458067446162501518756729355826438272514122773838459936584671251431529624016936097659728828176237585469579229138326713983084936301316204971188792657609031313400314269857327763648358687840481197059267639479242986347521758434741011577550703792281699531090222921735717399654132269190289668915498821794375264782206624025981566266742732811660860854621441438839693831187205241981109148916067649473623027973715706693389827250265713910917283484998608850073612211638358848174413822894108226826843091742376475350598692636538654067571098161933664037615206168637834476872193558163070357056263175494704818853990717203793528547495880478949264540344827705699361270827522214343289680363389438601693796976213929573380227704344977508978565966302164348545497087339909228973161571903997360921625600923405767901343688849354184050612826005362912542242603864254567415636406507772428359092006154558508437155340233730600052919820920658973203749753178204878261991890171611002088781475476920551895230400642879978911359041845578126149036130429397452634396264494472330032136670862628864065680044856100116042363912872345317979483831458333337594221482668177948200614977594768941833205443033863794792389422419384410299553188632518418929431502945115239343617643228151855234435198789080172893898351876781482538980230544928257341593636626190620721100123311674846381214411847149150542979749383516521052029193650069070090867646927142637775742240577421213830158808452572466526128581033159536563264648393873785557735040154040711943781639583348973008466727554100134571127263379931942508002408432573513867037702146521198105292645006655463724367565854517065889246665862202998771044481595026367775477452721130238641761766332053434609314167896644873886937941918724262951132775313645165270064026271311026504414582619001318218989993075536846396842906571067561277311171608603303044)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [28052081000238111656993753936396228224350896800620594705667863977117464338]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 275 s19 13824 (Replay.Compact.unpack 275 13824 46457349725528031449546864690924705094863715232669793676312806415346613775531609345639941613663497577853584401586323683615580596809979959793118130525561521318263331603935482561574288983862727176553689618307834276940493054886667204527420382808849171497061640799605069294010486417659839264351729869229773059322005959900764250140920159467599064993167565452363310205705901031249108768674022608257572835685393103596705293960158446731132041411949890351858243961684672571712523890503320729818773363014245136532733866251266554353250376735891909389427428978912666386157606556997087372381453894930574833361517904562485341748640627571268089306659838679065646953299780437462628212838727377973367526686104851046677585699049417163520666816253186786359834348001506642946203095912588371765446338792896814894182591845249022619890538061040489827016751594732252664930060012592233017251651118726494908907065580868327938716796881211450070539052281479273249932519417868176539103826603606578950550581371315288705851487589998864132253007961788044869061650121587605579991335096507405549302646118803727121807812855938707232080002660593268927484905496954676914941387097407789117363937304372722058378475839268736341617351949532361562347388496307310052443330853062929196770998927886894395157857047785321246165140635184306134099418373226717001389106657371508825636247699171152376290230147561363666991328182591070787357447545174134374973941007591636847374283019341522902472265658206345157538785894653270212)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566525340634699967235109658375112792276837513281499294139232080304783228936 := by
  have h := step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))))) 14098
  rw [show get s20 14098 = 32566525340634699967235109658375112792276837513281499294139232080304783228936 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566525340634699967235109658375112792276837513281499294139232080304783228936)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = true)
    (b22 : f 22 = true)
    (b38 : f 38 = false)
    (b48 : f 48 = false)
    (b49 : f 49 = true)
    (b61 : f 61 = true)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566525340634699967235109658375112792276837513281499294139232080304783228936 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566525340634699967235109658375112792276837513281499294139232080304783228936 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=41 ∨ z.val=45 ∨ z.val=76 ∨ z.val=96 ∨ z.val=99 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=173 ∨ z.val=224 ∨ z.val=227 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b38,b48,b49,b61,b63,b65,b76,b77,b86,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has j0 j1 j2 j3 j4 j5 j6 j7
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
    exact Bool.eq_false_iff.mpr (fun z => j7.mp (eq.mp z))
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
  have b112 : total t p u 112 = false := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j5.mp (eq.mp z))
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
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b38 b48 b49 b61 b63 b65 b76 b77 b86 b112 b113 b125 b127
