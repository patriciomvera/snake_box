import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 72022507954179)) (.fork (leaf 72018749874179) (leaf 72022507970563))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483))))) (.fork (.fork (.fork (leaf 4309251) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4399639)))) (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 37933755179011) (.fork (leaf 8246941245443) (leaf 12644987756547)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 18] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 39033266823171) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 13745036271623) (leaf 40133315338247)))) (.fork (.fork (leaf 40133852209159) (leaf 13745036271621)) (.fork (leaf 40133315338245) (.fork (leaf 40133852209157) (leaf 40133852274697))))) (.fork (.fork (.fork (leaf 653673445696395303623195672580) (leaf 44535120011273)) (.fork (leaf 4227337) (.fork (leaf 4374793) (leaf 14844279480323)))) (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (.fork (leaf 24740152582149) (leaf 24740957921293)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 8, 12, 20, 68] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 36, 40] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 42334217707533) (leaf 42334217674757)) (.fork (leaf 42334217805837) (.fork (leaf 25839664226311) (leaf 43431850270727)))) (.fork (.fork (leaf 25840603766799) (leaf 43432789811215)) (.fork (leaf 43433863553039) (.fork (leaf 25840603750407) (leaf 43432789794823))))) (.fork (.fork (.fork (leaf 668530540958600925356459376646) (leaf 668530540958528860065840054278)) (.fork (leaf 668530539777937239348428750854) (.fork (leaf 44535522664463) (leaf 61028197326863)))) (.fork (.fork (leaf 4210959) (leaf 4260111)) (.fork (leaf 4309263) (.fork (leaf 4342031) (leaf 18143082831881)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)) (.fork (leaf 673482905652448238364382052364) (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)))) (.fork (.fork (leaf 673482904471784551806394269704) (leaf 673463561658670717739598970888)) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881))))) (.fork (.fork (.fork (leaf 4309265) (leaf 4342033)) (.fork (leaf 4374801) (.fork (leaf 29139004497941) (leaf 46732801155093)))) (.fork (.fork (leaf 683387635040034771392100712452) (leaf 64327134912533)) (.fork (leaf 4342037) (.fork (leaf 48932092846089) (leaf 35737953378329)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [4, 28, 44] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (leaf 4243739))) (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 4374811) (leaf 51129505521691))))) (.fork (.fork (.fork (leaf 703197093815532109814848192524) (leaf 4243741)) (.fork (leaf 4374813) (.fork (leaf 52229017165851) (leaf 52228882915343)))) (.fork (.fork (leaf 52231030431771) (leaf 35736342749209)) (.fork (leaf 53328528793625) (.fork (leaf 35736342749201) (leaf 53330676293663)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 35736342732817)) (.fork (leaf 53330676293661) (.fork (leaf 35736342700049) (leaf 53328528744465)))) (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 713101823203087120943374598160) (.fork (leaf 70925010083873) (leaf 4325665))))) (.fork (.fork (.fork (leaf 4342049) (leaf 55528894341157)) (.fork (leaf 56628003266567) (.fork (leaf 727958917284696616160911966214) (leaf 4210983)))) (.fork (.fork (leaf 4260135) (leaf 4374823)) (.fork (leaf 32438747504683) (.fork (leaf 58827026571307) (leaf 95111044505643)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 3, 51] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95111849812011) (leaf 95110776053773)) (.fork (leaf 95115071037483) (.fork (leaf 95111044505637) (leaf 95111849844781)))) (.fork (.fork (leaf 95111044505613) (leaf 95115071070253)) (.fork (leaf 95110776004621) (.fork (leaf 95115071037477) (leaf 95111849811981))))) (.fork (.fork (.fork (leaf 95115071168557) (leaf 95115071037453)) (.fork (leaf 742796666782183246296282071052) (.fork (leaf 4243757) (leaf 61027123585039)))) (.fork (.fork (leaf 96214717030447) (leaf 747768376060085867642511212558)) (.fork (leaf 747768376060085868192602570766) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)) (.fork (leaf 747749031476021552104815771662) (.fork (leaf 69826437963823) (leaf 4210991)))) (.fork (.fork (leaf 4292911) (leaf 4358447)) (.fork (leaf 4374831) (.fork (leaf 35737416622125) (leaf 26941189365777))))) (.fork (.fork (.fork (leaf 62125695688749) (leaf 35737416605713)) (.fork (leaf 62126769446957) (.fork (leaf 62125695672337) (leaf 99513654517813)))) (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591779518863261732)) (.fork (leaf 762625468075538427215415115796) (.fork (leaf 762606125262424593148619816980) (leaf 66528305684533)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [23, 31, 55, 63] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 58, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4374837)) (.fork (leaf 100609542250547) (leaf 35738356228151))) (.fork (.fork (leaf 35737953558581) (leaf 35737953558553)) (.fork (leaf 66524816023607) (.fork (leaf 35737953542169) (leaf 66524816023605))))) (.fork (.fork (.fork (leaf 66524279119897) (leaf 66524816023577)) (.fork (leaf 772530199529254877038446444568) (.fork (leaf 70926620696633) (leaf 4260153)))) (.fork (.fork (leaf 34638576115739) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 35738222026797) (leaf 33539064504365)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 91] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20, 12, 60, 92] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [28, 32, 60, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 1 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 25, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68723570860077) (leaf 35738221977645)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723570810925)))) (.fork (.fork (leaf 68723570745373) (leaf 35738356244527)) (.fork (leaf 69823350956091) (.fork (leaf 35738356211759) (leaf 69823350956087))))) (.fork (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (.fork (leaf 69823216672815) (leaf 69823216607263)))) (.fork (.fork (leaf 70927023349823) (leaf 35738356162593)) (.fork (leaf 35737953509409) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 24, 16] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [28, 24, 16] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)) (.fork (leaf 792339658304644129070137147440) (.fork (leaf 792339655980340863884071403552) (leaf 4227393)))) (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4374849))))) (.fork (.fork (.fork (leaf 4399639) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491)))) (.fork (.fork (leaf 46734412161093) (leaf 55530505183301)) (.fork (leaf 42336097181701) (.fork (leaf 46734412128261) (leaf 48933972287557)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 51132995575877) (leaf 47834058006599)) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719)))) (.fork (.fork (leaf 47833655336967) (leaf 807196751205662006868798095366)) (.fork (leaf 44535523123271) (.fork (leaf 4211015) (leaf 40136939708425))))) (.fork (.fork (.fork (leaf 57729259986953) (leaf 57730333745221)) (.fork (leaf 57729259970569) (.fork (leaf 57730333745161) (leaf 812149115899509319876720754696)))) (.fork (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)) (.fork (leaf 812149115899473287231209766920) (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 52, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 52, 4] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [44, 52, 4] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62129454063689) (leaf 66527500640329)) (.fork (leaf 4227401) (leaf 4276553))) (.fork (.fork (leaf 4309321) (leaf 4342089)) (.fork (leaf 4391241) (.fork (leaf 50033081294923) (leaf 58829174317131))))) (.fork (.fork (.fork (leaf 817101480593356630685620125706) (leaf 44535523156043)) (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4309323)))) (.fork (.fork (leaf 4342091) (leaf 4391243)) (.fork (leaf 51132458688581) (.fork (leaf 42336231399437) (leaf 822053845287203943693542785036)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 6] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188)) (.fork (leaf 822053845287149898848545570828) (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244)))) (.fork (.fork (leaf 53332555735117) (leaf 4227405)) (.fork (leaf 4243789) (.fork (leaf 4309325) (leaf 4342093))))) (.fork (.fork (.fork (leaf 52232104534087) (leaf 61028197556295)) (.fork (leaf 61029271330891) (.fork (leaf 61029271330831) (leaf 827006209981051255051862458382)))) (.fork (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358)) (.fork (leaf 827006209980988204657079271438) (.fork (leaf 827006209390692394298373619726) (leaf 827006209981051255601953849414)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 55] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [47, 55, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62129856716879) (leaf 69826438225999)) (.fork (leaf 4211023) (.fork (leaf 4342095) (leaf 44535523156041)))) (.fork (.fork (leaf 53331750412365) (leaf 62127843434573)) (.fork (leaf 44535523155985) (.fork (leaf 53331750412361) (leaf 62127843434569))))) (.fork (.fork (.fork (leaf 44535523123217) (leaf 62128917192783)) (.fork (leaf 53331750412305) (.fork (leaf 53331750395977) (leaf 62127843418185)))) (.fork (.fork (leaf 44535388905489) (leaf 62128917192781)) (.fork (leaf 53331750395921) (.fork (leaf 62127843418129) (leaf 62128917192777)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 47, 55, 63] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53331750363153) (leaf 62127843385361)) (.fork (leaf 62128917192721) (.fork (leaf 63227757764691) (leaf 836910939368709853920291733522)))) (.fork (.fork (leaf 836910939368709852820780105746) (leaf 4211027)) (.fork (leaf 4342099) (.fork (leaf 841863304062557166928214392852) (leaf 841863303177095435342177665044))))) (.fork (.fork (.fork (leaf 841863304062557166928214507588) (leaf 53332555800661)) (.fork (leaf 4243797) (.fork (leaf 4342101) (leaf 65427317907527)))) (.fork (.fork (leaf 846815668756404478836625424406) (leaf 846815667870933741150711365654)) (.fork (leaf 846815668756404478836625522758) (.fork (leaf 4211031) (leaf 4260183)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 57] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 43 [47, 35, 59] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4342103) (leaf 53332287348821)) (.fork (leaf 48934106603593) (leaf 53332287348809))) (.fork (.fork (leaf 66526963769431) (leaf 66526426882121)) (.fork (leaf 53332287332425) (.fork (leaf 66526963769429) (leaf 53332287332377))))) (.fork (.fork (.fork (leaf 66526426865737) (leaf 48933972287513)) (.fork (leaf 66526963769417) (.fork (leaf 53332287234073) (leaf 66526963769369)))) (.fork (.fork (leaf 66526426767385) (leaf 52233044189211)) (.fork (leaf 51133398212635) (.fork (leaf 67626206978075) (leaf 52232909840411)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 67626341195803) (leaf 67626072694811)) (.fork (leaf 67626072629275) (.fork (leaf 53332555817045) (leaf 53332555817037)))) (.fork (.fork (leaf 68725987057755) (leaf 51133398294605)) (.fork (leaf 53332555767885) (.fork (leaf 68725987057749) (leaf 53332555767837))))) (.fork (.fork (.fork (leaf 68725987057741) (leaf 53332555702301)) (.fork (leaf 68725987057693) (.fork (leaf 68725718556749) (leaf 68725718491165)))) (.fork (.fork (leaf 861672762837928402911926845468) (leaf 4391261)) (.fork (leaf 53332690034775) (.fork (leaf 53332690034767) (leaf 69825498701915)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53332690001999) (leaf 69825498701911)) (.fork (leaf 69825498701903) (.fork (leaf 53332689936415) (leaf 69825498701855)))) (.fork (.fork (leaf 69825364451407) (leaf 69825364418639)) (.fork (leaf 70927023611999) (.fork (leaf 53332690051161) (leaf 53332690051105))))) (.fork (.fork (.fork (leaf 53332555800609) (leaf 871577492225609515379708264480)) (.fork (leaf 871577492225609516479219892256) (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248)))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296)) (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 39, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [47, 48, 63, 64] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4325729) (leaf 4342113)) (.fork (leaf 4366867) (.fork (leaf 4391265) (leaf 124801348558915)))) (.fork (.fork (leaf 124802288115811) (leaf 124801482776643)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 4211043) (leaf 4243811))))) (.fork (.fork (.fork (leaf 4276579) (leaf 4358499)) (.fork (leaf 4391267) (.fork (leaf 59930430972003) (leaf 64328477483107)))) (.fork (.fork (leaf 57731139264581) (leaf 881482221023039860632889884708)) (.fork (leaf 4358501) (.fork (leaf 4391269) (leaf 61029942616163)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 33, 113] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 65428391780451) (leaf 65427854876743)) (.fork (leaf 65427854876711) (leaf 62129454243913))) (.fork (.fork (leaf 66527500755017) (leaf 62129454227529)) (.fork (leaf 66527500738633) (.fork (leaf 66528037642313) (leaf 891386950410734484999266664488))))) (.fork (.fork (.fork (leaf 70926621089897) (leaf 4276585)) (.fork (leaf 4391273) (.fork (leaf 59930565173323) (leaf 67627415068771)))) (.fork (.fork (leaf 61030076801099) (leaf 67627146567755)) (.fork (leaf 67627146567723) (.fork (leaf 58830516477995) (leaf 62129722712109)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 20, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 37, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 59930564993069) (leaf 62129722662957)) (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 68726792429613)))) (.fork (.fork (leaf 59930162339885) (leaf 68726792233005)) (.fork (leaf 69826572574827) (.fork (leaf 69826572574823) (leaf 69826572574799))))) (.fork (.fork (.fork (leaf 69826572574767) (leaf 62129856700463)) (.fork (leaf 69826438324303) (.fork (leaf 69826438324271) (leaf 69826438291535)))) (.fork (.fork (leaf 69826438291503) (leaf 69826438094895)) (.fork (leaf 906244043975736062012593651758) (.fork (leaf 70927023743087) (leaf 4260207)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 39] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 39, 23, 119] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62129856946281) (leaf 70926084202601)) (.fork (leaf 70926084186217) (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112)))) (.fork (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368)) (.fork (leaf 911196409186092210184164016176) (.fork (leaf 911196409186092210184164016208) (leaf 4227441))))) (.fork (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (.fork (leaf 4334095) (leaf 4358513)))) (.fork (.fork (leaf 4391281) (leaf 65428794531939)) (.fork (leaf 67627817787491) (.fork (leaf 64329148555347) (leaf 65428660183123)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 67627683438675) (leaf 68727597867123)) (.fork (leaf 66528306159669) (.fork (leaf 68727597867109) (leaf 68727597867093)))) (.fork (.fork (leaf 68727597867061) (leaf 66528306044981)) (.fork (leaf 66528305913909) (.fork (leaf 68727329300565) (leaf 68727329169461))))) (.fork (.fork (.fork (leaf 921101138278638931019851006004) (leaf 921101138131064978430174593076)) (.fork (leaf 4243829) (.fork (leaf 69827109511283) (leaf 69827109511271)))) (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 66528440279127) (.fork (leaf 66528440148023) (leaf 69826975260759)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 50, 42, 26, 122] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 50, 42, 26, 122] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70927023808631) (leaf 66528440393833)) (.fork (leaf 66528440393785) (leaf 66528306077785))) (.fork (.fork (leaf 66528306077753) (leaf 66527500640313)) (.fork (leaf 931005867666333555936184696888) (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776))))) (.fork (.fork (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104)) (.fork (leaf 931005867666333557036501762136) (.fork (leaf 4260217) (leaf 4276601)))) (.fork (.fork (leaf 4301323) (leaf 4358521)) (.fork (leaf 69827377979507) (.fork (leaf 69827377979499) (leaf 69827377979483)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [59, 60, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 28] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 44] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 28] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [52, 44, 28] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69827377979451) (leaf 137997233135739)) (.fork (leaf 137997098901619) (.fork (leaf 137997098901611) (leaf 137997098901595)))) (.fork (.fork (leaf 137997098901563) (leaf 69827243696219)) (.fork (leaf 69827243696187) (.fork (leaf 137997233119347) (leaf 69827243630651))))) (.fork (.fork (.fork (leaf 137997233119339) (leaf 137997233119323)) (.fork (leaf 137997233119291) (.fork (leaf 70927023841403) (leaf 68727732084845)))) (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4243837)) (.fork (leaf 4268551) (.fork (leaf 4292989) (leaf 4358525)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 54] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4391293) (leaf 69827243728959)) (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 69827243532351)))) (.fork (.fork (leaf 69826975227967) (leaf 945862961526514563876414799934)) (.fork (leaf 4211071) (.fork (leaf 4235779) (leaf 4260223))))) (.fork (.fork (.fork (leaf 4292991) (leaf 4325759)) (.fork (leaf 4358527) (.fork (leaf 4391295) (leaf 70927023841377)))) (.fork (.fork (leaf 70927023841345) (leaf 70927023808625)) (.fork (leaf 70927023808609) (.fork (leaf 70927023808577) (leaf 70927023743073)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 55, 31] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 48] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70927023743041) (leaf 70927023611969)) (.fork (leaf 70926889590881) (.fork (leaf 70926889590849) (leaf 70926889525345)))) (.fork (.fork (leaf 70926889525313) (leaf 70926889394241)) (.fork (leaf 70926621089889) (.fork (leaf 70926621089857) (leaf 70926620958785))))) (.fork (.fork (.fork (leaf 70926084087873) (leaf 74225961426947)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4407683) (leaf 4432411)))) (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4538755)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4571523) (leaf 81922811273347)) (.fork (leaf 108311895646339) (leaf 960700713901814876047806603268))) (.fork (.fork (leaf 4440453) (leaf 4538757)) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 91818818592899))))) (.fork (.fork (.fork (leaf 91819355463811) (leaf 965653078595662189055595044870)) (.fork (leaf 4407687) (.fork (leaf 4538759) (leaf 84122371432583)))) (.fork (.fork (leaf 92918464454791) (leaf 92919001325703)) (.fork (leaf 84122371432581) (.fork (leaf 92918464454789) (leaf 92919001325701)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 84] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 92919001391241) (leaf 110512261243017)) (.fork (leaf 88520954880137) (.fork (leaf 101716168220809) (leaf 85221614641283)))) (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 95117487743109) (.fork (leaf 95118293082253) (leaf 87420906365063))))) (.fork (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062)))) (.fork (.fork (leaf 985462536780692576485103419406) (leaf 114912857825423)) (.fork (leaf 131405532487823) (.fork (leaf 4407695) (leaf 4456847)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 84, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4489615) (leaf 114908697059465)) (.fork (leaf 114909770817673) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)))) (.fork (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)) (.fork (leaf 990414901474535384244131266576) (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008))))) (.fork (.fork (.fork (leaf 4424081) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4571537)))) (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 99516339658901) (leaf 99516071190661)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 104] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 117110136283269) (.fork (leaf 1000319631452557347465475424276) (leaf 101716973527189)))) (.fork (.fork (leaf 119311307055253) (leaf 4522389)) (.fork (leaf 100615985504407) (.fork (leaf 100615582834823) (leaf 118207768879239))))) (.fork (.fork (.fork (leaf 118209782161559) (leaf 118209782145159)) (.fork (leaf 101717107744919) (.fork (leaf 119311441272983) (leaf 84122774183961)))) (.fork (.fork (leaf 119307280490521) (leaf 119307280392217)) (.fork (leaf 1010224360840251973481186525208) (.fork (leaf 1010224360840251973481320742936) (leaf 1010224360840220446634527490072)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 78, 66, 90, 106, 10] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 90, 92] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 106, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 91, 92] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 108, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [68, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1010224360840251973481320841240) (leaf 1010224359954776731096469012504)) (.fork (leaf 1010214688548219814063071363096) (leaf 136903761797273))) (.fork (.fork (leaf 4424089) (leaf 4456857)) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777))))) (.fork (.fork (.fork (leaf 4571545) (leaf 87421711769627)) (.fork (leaf 86322065858587) (.fork (leaf 87421577486363) (leaf 1015176725534081272640691126410)))) (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (.fork (leaf 4571547) (leaf 1020129090227928585098253926428)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [76, 92, 108, 124] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4440477) (leaf 87421577519247)) (.fork (leaf 88521357598865) (.fork (leaf 88521223381137) (leaf 1030033819615609698666218127392)))) (.fork (.fork (leaf 4424097) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659))))) (.fork (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 99517413499013) (leaf 100617059377319)))) (.fork (.fork (leaf 96218610196615) (leaf 100616656707719)) (.fork (leaf 127005875314855) (.fork (leaf 100617059360903) (leaf 101717107876007)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 105015642808487) (leaf 92919941079177)) (.fork (leaf 101716168319113) (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792)))) (.fork (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072)) (.fork (leaf 1049843277800734667185996464168) (.fork (leaf 1049828770395719859609753681960) (leaf 4424105))))) (.fork (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4571561)))) (.fork (.fork (leaf 129204361732267) (leaf 97318390292525)) (.fork (leaf 95119232770093) (.fork (leaf 95119232573485) (leaf 130303739125805)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 68] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [82, 92, 68] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 97318390243373) (leaf 103915728511021)) (.fork (leaf 97318390046765) (.fork (leaf 130304007577645) (leaf 103915460010029)))) (.fork (.fork (leaf 95118829920301) (leaf 130303739076653)) (.fork (leaf 103915459813421) (.fork (leaf 130304812884013) (leaf 130303738880045))))) (.fork (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 1064700371882245078263190896686)) (.fork (leaf 1064700371882249584611597336622) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)))) (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)) (.fork (leaf 4407727) (.fork (leaf 4489647) (leaf 4555183)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 97318524526737)) (.fork (leaf 132503030849709) (leaf 97318390276241))) (.fork (.fork (leaf 132503030833321) (leaf 132503030833297)) (.fork (leaf 102816619602099) (.fork (leaf 133602945179827) (leaf 1074605100974796305447552958514))))) (.fork (.fork (.fork (leaf 4522419) (leaf 4555187)) (.fork (leaf 1079557465668652625654730358836) (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756)))) (.fork (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)) (.fork (leaf 1079540540559590555808458506292) (.fork (leaf 1079557465668652625655670014100) (leaf 136905640845493)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 89 [90, 93, 81, 73, 121, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 4 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (.fork (leaf 4522421) (leaf 4555189)))) (.fork (.fork (leaf 105015642841239) (leaf 100617327796375)) (.fork (leaf 135801968418983) (.fork (leaf 135801968418967) (leaf 100617327665207))))) (.fork (.fork (.fork (leaf 135801968320663) (leaf 1084509830362486425114991837238)) (.fork (leaf 1084509830362490931463398277174) (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542)))) (.fork (.fork (leaf 1084509830362490931464203714614) (leaf 1084492905179650891422031331382)) (.fork (leaf 136905775063223) (.fork (leaf 4407735) (leaf 4473271)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 123] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 75, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [83, 75, 123] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 123, 124] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 101717107974313) (leaf 101717107974297)) (.fork (leaf 136901614297269) (.fork (leaf 101717107875993) (leaf 136901614297257)))) (.fork (.fork (leaf 136901614297241) (leaf 101716973658265)) (.fork (leaf 136901614280873) (.fork (leaf 136901614280857) (leaf 136902151184537))))) (.fork (.fork (.fork (leaf 136901614182553) (leaf 105015911276699)) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 139100906021037)))) (.fork (.fork (leaf 103915996946589) (leaf 139100905971885)) (.fork (leaf 105015642808479) (.fork (leaf 1104319288916514748262167855166) (leaf 4407743)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [84, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 89, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87, 79, 127, 31] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 124808731320451) (leaf 1119166711812874212685653246020)))) (.fork (.fork (leaf 1119161876109595754168954421316) (leaf 4424133)) (.fork (leaf 4506053) (.fork (leaf 4587973) (leaf 118211393151111))))) (.fork (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 4407751)) (.fork (leaf 131405666967751) (.fork (leaf 114912858267791) (leaf 131406606508239)))) (.fork (.fork (leaf 1143928535060736335292688089166) (leaf 132507191877839)) (.fork (leaf 4538831) (.fork (leaf 132505178595473) (leaf 132505178546321)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 119] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [104, 111, 119] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1148876064014398190837610709072) (leaf 1148880900271092483464258715728)) (.fork (leaf 4489681) (leaf 4506065))) (.fork (.fork (leaf 4538833) (leaf 4587985)) (.fork (leaf 120410953392339) (.fork (leaf 133605092925651) (leaf 1153833264669796396540917596242))))) (.fork (.fork (.fork (leaf 4473299) (leaf 121510599237829)) (.fork (leaf 134704738771141) (.fork (leaf 1158785629363652716749034520660) (leaf 1158785629363652716749034913876)))) (.fork (.fork (leaf 136905641107669) (leaf 1163737994057491022556762914902)) (.fork (leaf 1163737993836125587323841855574) (.fork (leaf 1163737994057491022557568221270) (leaf 136905775325399)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 72, 40] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 120, 40] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 121] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 122] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4407767) (leaf 4473303)) (.fork (leaf 136903762043093) (.fork (leaf 119311441764505) (leaf 136903762043033)))) (.fork (.fork (leaf 136903762026649) (leaf 136903761928345)) (.fork (leaf 138003542139035) (.fork (leaf 122610245066907) (leaf 4563499))))) (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4555235) (leaf 4588003)))) (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 4588005)) (.fork (leaf 135805726941411) (.fork (leaf 131407143526567) (leaf 1203352075904991068102371623014)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 105, 77] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 138004750229731)) (.fork (leaf 132507057873069) (.fork (leaf 132507057823917) (leaf 139104396091565)))) (.fork (.fork (leaf 132507192090831) (leaf 132507192090799)) (.fork (leaf 132507192058063) (.fork (leaf 132507192058031) (leaf 132507191861423))))) (.fork (.fork (.fork (leaf 131407411798191) (leaf 131407143362735)) (.fork (leaf 1223161534422098876556561989742) (.fork (leaf 4407791) (leaf 4456943)))) (.fork (.fork (leaf 4588015) (leaf 141303419363537)) (.fork (leaf 1228113899115946189564484649072) (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 103, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 128, 104] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 4424177)) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4530727)))) (.fork (.fork (leaf 4555249) (leaf 4588017)) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 135805995344051))))) (.fork (.fork (.fork (leaf 138005018599603) (leaf 139104933028083)) (.fork (leaf 136905641320629) (.fork (leaf 139104664576181) (leaf 139104933028069)))) (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641074869) (.fork (leaf 139104664461493) (leaf 139104664330421)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 114] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 141304224751861) (leaf 136905775538359)) (.fork (leaf 136905775440055) (leaf 136905775308983))) (.fork (.fork (leaf 135805995245751) (leaf 135805189939383)) (.fork (leaf 136905641107641) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928))))) (.fork (.fork (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221737177612408)) (.fork (leaf 1247920940039705221737177874552) (.fork (leaf 4424185) (leaf 4456953)))) (.fork (.fork (leaf 4473337) (leaf 4497955)) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4588025)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [122, 124, 126, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 107, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 108, 92] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139105067229307) (leaf 139105067163771)) (.fork (leaf 139105067032699) (.fork (leaf 139105066770555) (leaf 1257824460501553204927940493436)))) (.fork (.fork (leaf 4440573) (leaf 4465183)) (.fork (leaf 4522493) (.fork (leaf 4432411) (leaf 141304224751857))))) (.fork (.fork (.fork (leaf 1267728283084220674326203465856) (leaf 4489729)) (.fork (leaf 1089541) (.fork (leaf 1105927) (leaf 1122313)))) (.fork (.fork (leaf 1155085) (leaf 1171471)) (.fork (leaf 1220629) (.fork (leaf 1237015) (leaf 1286173)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 1 (by decide)),⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 9 (by decide)),⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 13 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1318945) (leaf 1351717)) (.fork (leaf 1368103) (.fork (leaf 1450033) (leaf 1515577)))) (.fork (.fork (leaf 1548349) (leaf 1564735)) (.fork (leaf 1581121) (.fork (leaf 1613893) (leaf 1630279))))) (.fork (.fork (.fork (leaf 1646665) (leaf 1663051)) (.fork (leaf 1679437) (.fork (leaf 1695823) (leaf 1712209)))) (.fork (.fork (leaf 1728595) (leaf 1777753)) (.fork (leaf 1794139) (.fork (leaf 1810525) (leaf 1876069)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 15 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 18 (by decide)),⟨(Wedge.Fifth.gone h fit 23 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 29 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 31 (by decide)),⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 35 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 37 (by decide)),⟨(Wedge.Fifth.gone h fit 38 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 40 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 44 (by decide)),⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 49 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1892455) (leaf 1941613)) (.fork (leaf 1957999) (.fork (leaf 1974385) (leaf 2007157)))) (.fork (.fork (leaf 2023543) (leaf 2039929)) (.fork (leaf 2072701) (.fork (leaf 2105473) (leaf 84122370514961))))) (.fork (.fork (.fork (leaf 96216998600721) (leaf 137998441078801)) (.fork (leaf 99516070404121) (.fork (leaf 138000722780211) (leaf 138000991215671)))) (.fork (.fork (leaf 138003004481621) (leaf 9663807499)) (.fork (leaf 9664815120) (.fork (leaf 1204235) (leaf 11677319179)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 50 (by decide)),(Wedge.Fifth.gone h fit 53 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 54 (by decide)),⟨(Wedge.Fifth.gone h fit 55 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 59 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 61 (by decide)),⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 7 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨(uniqueC h sub rfl (by decide) 7 22 (by decide)),(uniqueC h sub rfl (by decide) 7 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 11 25 (by decide)),⟨(uniqueC h sub rfl (by decide) 24 60 (by decide)),(uniqueC h sub rfl (by decide) 26 60 (by decide))⟩⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 41 60 (by decide)),(jointC h 4 0 7 0 (by decide))⟩,⟨(jointC h 4 1 7 0 (by decide)),⟨(jointC h 4 0 8 1 (by decide)),(jointC h 4 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 11678081070) (leaf 12080021515)) (.fork (leaf 13825064971) (leaf 13825564750))) (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 16643981323))))) (.fork (.fork (.fork (leaf 16644137080) (leaf 16912449547)) (.fork (leaf 16912572540) (.fork (leaf 9866182672) (leaf 9663963152)))) (.fork (.fork (leaf 10939924496) (leaf 95667175669776)) (.fork (leaf 98965710602256) (.fork (leaf 9664225296) (leaf 13087408144)))))) :=
  ⟨⟨⟨⟨(jointC h 4 1 22 0 (by decide)),(jointC h 4 0 25 0 (by decide))⟩,⟨(jointC h 4 0 38 0 (by decide)),(jointC h 4 1 38 0 (by decide))⟩⟩,⟨⟨(jointC h 4 0 47 0 (by decide)),(jointC h 4 1 47 0 (by decide))⟩,⟨(jointC h 4 0 55 0 (by decide)),⟨(jointC h 4 1 55 0 (by decide)),(jointC h 4 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 1 59 0 (by decide)),(jointC h 4 0 61 0 (by decide))⟩,⟨(jointC h 4 1 61 0 (by decide)),⟨(jointC h 7 0 8 1 (by decide)),(jointC h 7 0 16 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 16 1 (by decide)),(jointC h 7 0 22 0 (by decide))⟩,⟨(jointC h 7 0 25 0 (by decide)),⟨(jointC h 7 0 32 0 (by decide)),(jointC h 7 0 32 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 113259361976336) (leaf 116557896908816)) (.fork (leaf 117657408552976) (.fork (leaf 123154966773776) (leaf 131951059927056)))) (.fork (.fork (leaf 136349106503696) (leaf 138548129792016)) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11678146606))))) (.fork (.fork (.fork (leaf 12080799796) (leaf 1204291)) (.fork (leaf 1597587) (.fork (leaf 13825630286) (leaf 14228283476)))) (.fork (.fork (leaf 14362501206) (leaf 15033589856)) (.fork (leaf 16107331696) (.fork (leaf 16644202616) (leaf 16912638076)))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 38 0 (by decide)),(jointC h 7 0 41 0 (by decide))⟩,⟨(jointC h 7 0 42 0 (by decide)),⟨(jointC h 7 0 47 0 (by decide)),(jointC h 7 0 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 59 0 (by decide)),(jointC h 7 0 61 0 (by decide))⟩,⟨(jointC h 8 1 16 0 (by decide)),⟨(jointC h 8 1 16 1 (by decide)),(jointC h 8 1 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 8 1 25 0 (by decide)),(jointC h 8 1 32 0 (by decide))⟩,⟨(jointC h 8 1 32 1 (by decide)),⟨(jointC h 8 1 38 0 (by decide)),(jointC h 8 1 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 42 0 (by decide)),(jointC h 8 1 47 0 (by decide))⟩,⟨(jointC h 8 1 55 0 (by decide)),⟨(jointC h 8 1 59 0 (by decide)),(jointC h 8 1 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 11677319203) (leaf 11678277678)) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 13825064995)))) (.fork (.fork (leaf 13825761358) (leaf 15033172003)) (.fork (leaf 15033720928) (.fork (leaf 16107044899) (leaf 16107462768))))) (.fork (.fork (.fork (leaf 16643981347) (leaf 16644333688)) (.fork (leaf 16912449571) (.fork (leaf 16912769148) (leaf 98967723868206)))) (.fork (.fork (leaf 11677491246) (leaf 13087653934)) (.fork (leaf 113261375242286) (.fork (leaf 116559910174766) (leaf 117659421818926)))))) :=
  ⟨⟨⟨⟨(jointC h 16 0 22 0 (by decide)),(jointC h 16 1 22 0 (by decide))⟩,⟨(jointC h 16 0 25 0 (by decide)),⟨(jointC h 16 1 25 0 (by decide)),(jointC h 16 0 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 1 38 0 (by decide)),(jointC h 16 0 47 0 (by decide))⟩,⟨(jointC h 16 1 47 0 (by decide)),⟨(jointC h 16 0 55 0 (by decide)),(jointC h 16 1 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 16 0 59 0 (by decide)),(jointC h 16 1 59 0 (by decide))⟩,⟨(jointC h 16 0 61 0 (by decide)),⟨(jointC h 16 1 61 0 (by decide)),(jointC h 22 0 25 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 32 0 (by decide)),(jointC h 22 0 32 1 (by decide))⟩,⟨(jointC h 22 0 38 0 (by decide)),⟨(jointC h 22 0 41 0 (by decide)),(jointC h 22 0 42 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123156980039726) (leaf 131953073193006)) (.fork (leaf 136351119769646) (.fork (leaf 138550143057966) (leaf 12080144436)))) (.fork (.fork (leaf 13087703092) (leaf 113261777895476)) (.fork (leaf 116560312827956) (.fork (leaf 117659824472116) (leaf 123157382692916))))) (.fork (.fork (.fork (leaf 131953475846196) (leaf 136351522422836)) (.fork (leaf 138550545711156) (.fork (leaf 13825065027) (leaf 13826023502)))) (.fork (.fork (leaf 14362894422) (leaf 15033172035)) (.fork (leaf 15033983072) (.fork (leaf 16107044931) (leaf 16107724912)))))) :=
  ⟨⟨⟨⟨(jointC h 22 0 47 0 (by decide)),(jointC h 22 0 55 0 (by decide))⟩,⟨(jointC h 22 0 59 0 (by decide)),⟨(jointC h 22 0 61 0 (by decide)),(jointC h 25 0 32 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 25 0 32 1 (by decide)),(jointC h 25 0 38 0 (by decide))⟩,⟨(jointC h 25 0 41 0 (by decide)),⟨(jointC h 25 0 42 0 (by decide)),(jointC h 25 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 25 0 55 0 (by decide)),(jointC h 25 0 59 0 (by decide))⟩,⟨(jointC h 25 0 61 0 (by decide)),⟨(jointC h 32 0 38 0 (by decide)),(jointC h 32 1 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 1 42 0 (by decide)),(jointC h 32 0 47 0 (by decide))⟩,⟨(jointC h 32 1 47 0 (by decide)),⟨(jointC h 32 0 55 0 (by decide)),(jointC h 32 1 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 16643981379) (leaf 16644595832)) (.fork (leaf 16912449603) (leaf 16913031292))) (.fork (.fork (leaf 116562057658446) (leaf 123159127523406)) (.fork (leaf 131955220676686) (.fork (leaf 136353267253326) (leaf 138552290541646))))) (.fork (.fork (.fork (leaf 117661971955796) (leaf 123159530176596)) (.fork (leaf 131955623329876) (.fork (leaf 136353669906516) (leaf 123159664394326)))) (.fork (.fork (leaf 131955757547606) (leaf 136353804124246)) (.fork (leaf 131956428636256) (.fork (leaf 136354475212896) (leaf 138553498501216)))))) :=
  ⟨⟨⟨⟨(jointC h 32 0 59 0 (by decide)),(jointC h 32 1 59 0 (by decide))⟩,⟨(jointC h 32 0 61 0 (by decide)),(jointC h 32 1 61 0 (by decide))⟩⟩,⟨⟨(jointC h 38 0 41 0 (by decide)),(jointC h 38 0 47 0 (by decide))⟩,⟨(jointC h 38 0 55 0 (by decide)),⟨(jointC h 38 0 59 0 (by decide)),(jointC h 38 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 41 0 42 0 (by decide)),(jointC h 41 0 47 0 (by decide))⟩,⟨(jointC h 41 0 55 0 (by decide)),⟨(jointC h 41 0 59 0 (by decide)),(jointC h 42 0 47 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 42 0 55 0 (by decide)),(jointC h 42 0 59 0 (by decide))⟩,⟨(jointC h 47 0 55 0 (by decide)),⟨(jointC h 47 0 59 0 (by decide)),(jointC h 47 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136355548954736) (leaf 138554572243056)) (.fork (leaf 138555109113976) (.fork (leaf 2236427) (leaf 2236555)))) (.fork (.fork (leaf 2482187) (leaf 2629643)) (.fork (leaf 2629771) (.fork (leaf 2695179) (leaf 2695307))))) (.fork (.fork (.fork (leaf 2727947) (leaf 2891787)) (.fork (leaf 2891915) (.fork (leaf 3022859) (leaf 3022987)))) (.fork (.fork (leaf 3285131) (leaf 3350667)) (.fork (leaf 3481611) (.fork (leaf 3481739) (leaf 3514507)))))) :=
  ⟨⟨⟨⟨(jointC h 55 0 59 0 (by decide)),(jointC h 55 0 61 0 (by decide))⟩,⟨(jointC h 59 0 61 0 (by decide)),⟨(endpointC h 4 0 7 0 (by decide)),(endpointC h 4 1 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 22 0 (by decide)),(endpointC h 4 0 31 0 (by decide))⟩,⟨(endpointC h 4 1 31 0 (by decide)),⟨(endpointC h 4 0 35 0 (by decide)),(endpointC h 4 1 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 0 37 0 (by decide)),(endpointC h 4 0 47 0 (by decide))⟩,⟨(endpointC h 4 1 47 0 (by decide)),⟨(endpointC h 4 0 55 0 (by decide)),(endpointC h 4 1 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 7 1 (by decide)),(endpointC h 4 1 11 1 (by decide))⟩,⟨(endpointC h 4 0 19 1 (by decide)),⟨(endpointC h 4 1 19 1 (by decide)),(endpointC h 4 1 21 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3530891) (leaf 3580043)) (.fork (leaf 4071435) (.fork (leaf 4071563) (leaf 4137099)))) (.fork (.fork (leaf 20335165456) (leaf 20737818640)) (.fork (leaf 21543125008) (.fork (leaf 22079995920) (leaf 22348431376))))) (.fork (.fork (.fork (leaf 22482649104) (leaf 23690608656)) (.fork (leaf 24764350480) (.fork (leaf 25301221392) (leaf 25569656848)))) (.fork (.fork (leaf 25703874576) (leaf 27448705040)) (.fork (leaf 28522446864) (.fork (leaf 28925100048) (leaf 29327753232)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 22 1 (by decide)),(endpointC h 4 1 25 1 (by decide))⟩,⟨(endpointC h 4 0 55 1 (by decide)),⟨(endpointC h 4 1 55 1 (by decide)),(endpointC h 4 1 59 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 22 0 (by decide)),(endpointC h 7 0 25 0 (by decide))⟩,⟨(endpointC h 7 0 31 0 (by decide)),⟨(endpointC h 7 0 35 0 (by decide)),(endpointC h 7 0 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 38 0 (by decide)),(endpointC h 7 0 47 0 (by decide))⟩,⟨(endpointC h 7 0 55 0 (by decide)),⟨(endpointC h 7 0 59 0 (by decide)),(endpointC h 7 0 61 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 62 0 (by decide)),(endpointC h 7 0 11 1 (by decide))⟩,⟨(endpointC h 7 0 19 1 (by decide)),⟨(endpointC h 7 0 22 1 (by decide)),(endpointC h 7 0 25 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 29461970960) (leaf 33354285072)) (.fork (leaf 33891155984) (.fork (leaf 34159591440) (leaf 2236563)))) (.fork (.fork (leaf 2629779) (leaf 2793619)) (.fork (leaf 2891923) (.fork (leaf 3088531) (leaf 3121299))))) (.fork (.fork (.fork (leaf 3350675) (leaf 3481747)) (.fork (leaf 3580051) (.fork (leaf 3596435) (leaf 4071571)))) (.fork (.fork (leaf 4137107) (leaf 2236451)) (.fork (leaf 2236579) (.fork (leaf 2629667) (leaf 2629795)))))) :=
  ⟨⟨⟨⟨(endpointC h 7 0 26 1 (by decide)),(endpointC h 7 0 55 1 (by decide))⟩,⟨(endpointC h 7 0 59 1 (by decide)),⟨(endpointC h 7 0 61 1 (by decide)),(endpointC h 8 1 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 31 0 (by decide)),(endpointC h 8 1 41 0 (by decide))⟩,⟨(endpointC h 8 1 47 0 (by decide)),⟨(endpointC h 8 1 59 0 (by decide)),(endpointC h 8 1 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 11 1 (by decide)),(endpointC h 8 1 19 1 (by decide))⟩,⟨(endpointC h 8 1 25 1 (by decide)),⟨(endpointC h 8 1 26 1 (by decide)),(endpointC h 8 1 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 59 1 (by decide)),(endpointC h 16 0 7 0 (by decide))⟩,⟨(endpointC h 16 1 7 0 (by decide)),⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 1 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2695203) (leaf 2695331)) (.fork (leaf 2727971) (leaf 2891811))) (.fork (.fork (leaf 3022883) (leaf 3023011)) (.fork (leaf 3285155) (.fork (leaf 3350691) (leaf 3481635))))) (.fork (.fork (.fork (leaf 3481763) (leaf 3530915)) (.fork (leaf 3580067) (.fork (leaf 4071459) (leaf 4071587)))) (.fork (.fork (leaf 4137123) (leaf 18322145326)) (.fork (leaf 21543370798) (.fork (leaf 22080241710) (leaf 22348677166)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 35 0 (by decide)),(endpointC h 16 1 35 0 (by decide))⟩,⟨(endpointC h 16 0 37 0 (by decide)),(endpointC h 16 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 55 0 (by decide)),(endpointC h 16 1 55 0 (by decide))⟩,⟨(endpointC h 16 1 7 1 (by decide)),⟨(endpointC h 16 1 11 1 (by decide)),(endpointC h 16 0 19 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 19 1 (by decide)),(endpointC h 16 1 22 1 (by decide))⟩,⟨(endpointC h 16 1 25 1 (by decide)),⟨(endpointC h 16 0 55 1 (by decide)),(endpointC h 16 1 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 59 1 (by decide)),(endpointC h 22 0 7 0 (by decide))⟩,⟨(endpointC h 22 0 31 0 (by decide)),⟨(endpointC h 22 0 35 0 (by decide)),(endpointC h 22 0 37 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 23690854446) (leaf 24764596270)) (.fork (leaf 25569902638) (.fork (leaf 26912079918) (leaf 27448950830)))) (.fork (.fork (leaf 28522692654) (leaf 33354530862)) (.fork (leaf 33891401774) (.fork (leaf 18322194484) (leaf 20335460404))))) (.fork (.fork (.fork (leaf 21543419956) (leaf 22080290868)) (.fork (leaf 22348726324) (.fork (leaf 22482944052) (leaf 22885597236)))) (.fork (.fork (leaf 23690903604) (leaf 24764645428)) (.fork (leaf 25301516340) (.fork (leaf 25704169524) (leaf 26912129076)))))) :=
  ⟨⟨⟨⟨(endpointC h 22 0 47 0 (by decide)),(endpointC h 22 0 55 0 (by decide))⟩,⟨(endpointC h 22 0 61 0 (by decide)),⟨(endpointC h 22 0 7 1 (by decide)),(endpointC h 22 0 11 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 19 1 (by decide)),(endpointC h 22 0 55 1 (by decide))⟩,⟨(endpointC h 22 0 59 1 (by decide)),⟨(endpointC h 25 0 7 0 (by decide)),(endpointC h 25 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 31 0 (by decide)),(endpointC h 25 0 35 0 (by decide))⟩,⟨(endpointC h 25 0 37 0 (by decide)),⟨(endpointC h 25 0 38 0 (by decide)),(endpointC h 25 0 41 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 47 0 (by decide)),(endpointC h 25 0 55 0 (by decide))⟩,⟨(endpointC h 25 0 59 0 (by decide)),⟨(endpointC h 25 0 62 0 (by decide)),(endpointC h 25 0 7 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 27448999988) (leaf 28522741812)) (.fork (leaf 28925394996) (.fork (leaf 33354580020) (leaf 33891450932)))) (.fork (.fork (leaf 2236483) (leaf 2236611)) (.fork (leaf 2629699) (.fork (leaf 2629827) (leaf 2695235))))) (.fork (.fork (.fork (leaf 2695363) (leaf 2728003)) (.fork (leaf 2744387) (.fork (leaf 2744515) (leaf 2891843)))) (.fork (.fork (leaf 2891971) (leaf 3022915)) (.fork (leaf 3023043) (.fork (leaf 3285059) (leaf 3285187)))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 11 1 (by decide)),(endpointC h 25 0 19 1 (by decide))⟩,⟨(endpointC h 25 0 22 1 (by decide)),⟨(endpointC h 25 0 55 1 (by decide)),(endpointC h 25 0 59 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 7 0 (by decide)),(endpointC h 32 1 7 0 (by decide))⟩,⟨(endpointC h 32 0 31 0 (by decide)),⟨(endpointC h 32 1 31 0 (by decide)),(endpointC h 32 0 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 35 0 (by decide)),(endpointC h 32 0 37 0 (by decide))⟩,⟨(endpointC h 32 0 38 0 (by decide)),⟨(endpointC h 32 1 38 0 (by decide)),(endpointC h 32 0 47 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 47 0 (by decide)),(endpointC h 32 0 55 0 (by decide))⟩,⟨(endpointC h 32 1 55 0 (by decide)),⟨(endpointC h 32 0 7 1 (by decide)),(endpointC h 32 1 7 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3350723) (leaf 3481667)) (.fork (leaf 3481795) (.fork (leaf 3530819) (leaf 3530947)))) (.fork (.fork (leaf 3580099) (leaf 4071491)) (.fork (leaf 4071619) (.fork (leaf 4137155) (leaf 18322407502))))) (.fork (.fork (.fork (leaf 20335673422) (leaf 21543632974)) (.fork (leaf 22080503886) (.fork (leaf 23691116622) (leaf 24764858446)))) (.fork (.fork (leaf 25301729358) (leaf 25570164814)) (.fork (leaf 27449213006) (.fork (leaf 28522954830) (leaf 28925608014)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 11 1 (by decide)),(endpointC h 32 0 19 1 (by decide))⟩,⟨(endpointC h 32 1 19 1 (by decide)),⟨(endpointC h 32 0 22 1 (by decide)),(endpointC h 32 1 22 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 25 1 (by decide)),(endpointC h 32 0 55 1 (by decide))⟩,⟨(endpointC h 32 1 55 1 (by decide)),⟨(endpointC h 32 1 59 1 (by decide)),(endpointC h 38 0 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 38 0 22 0 (by decide)),(endpointC h 38 0 31 0 (by decide))⟩,⟨(endpointC h 38 0 35 0 (by decide)),⟨(endpointC h 38 0 47 0 (by decide)),(endpointC h 38 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 59 0 (by decide)),(endpointC h 38 0 61 0 (by decide))⟩,⟨(endpointC h 38 0 11 1 (by decide)),⟨(endpointC h 38 0 19 1 (by decide)),(endpointC h 38 0 22 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 29328261198) (leaf 29462478926)) (.fork (leaf 33354793038) (leaf 18322456660))) (.fork (.fork (leaf 20335722580) (leaf 21543682132)) (.fork (leaf 22080553044) (.fork (leaf 23691165780) (leaf 24764907604))))) (.fork (.fork (.fork (leaf 28523003988) (leaf 33354842196)) (.fork (leaf 18322473046) (.fork (leaf 21543698518) (leaf 22080569430)))) (.fork (.fork (leaf 23691182166) (leaf 24764923990)) (.fork (leaf 25570230358) (.fork (leaf 28523020374) (leaf 28925673558)))))) :=
  ⟨⟨⟨⟨(endpointC h 38 0 25 1 (by decide)),(endpointC h 38 0 26 1 (by decide))⟩,⟨(endpointC h 38 0 55 1 (by decide)),(endpointC h 41 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 22 0 (by decide)),(endpointC h 41 0 31 0 (by decide))⟩,⟨(endpointC h 41 0 35 0 (by decide)),⟨(endpointC h 41 0 47 0 (by decide)),(endpointC h 41 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 19 1 (by decide)),(endpointC h 41 0 55 1 (by decide))⟩,⟨(endpointC h 42 0 7 0 (by decide)),⟨(endpointC h 42 0 31 0 (by decide)),(endpointC h 42 0 35 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 47 0 (by decide)),(endpointC h 42 0 55 0 (by decide))⟩,⟨(endpointC h 42 0 61 0 (by decide)),⟨(endpointC h 42 0 19 1 (by decide)),(endpointC h 42 0 22 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 29328326742) (leaf 33354858582)) (.fork (leaf 18322554976) (.fork (leaf 20335820896) (leaf 20738474080)))) (.fork (.fork (leaf 21543780448) (leaf 22080651360)) (.fork (leaf 22349086816) (.fork (leaf 23020175456) (leaf 24765005920))))) (.fork (.fork (.fork (leaf 25301876832) (leaf 26912489568)) (.fork (leaf 27449360480) (.fork (leaf 28523102304) (leaf 28925755488)))) (.fork (.fork (leaf 29328408672) (leaf 29462626400)) (.fork (leaf 33354940512) (.fork (leaf 33891811424) (leaf 18322686064)))))) :=
  ⟨⟨⟨⟨(endpointC h 42 0 25 1 (by decide)),(endpointC h 42 0 55 1 (by decide))⟩,⟨(endpointC h 47 0 7 0 (by decide)),⟨(endpointC h 47 0 22 0 (by decide)),(endpointC h 47 0 25 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 47 0 31 0 (by decide)),(endpointC h 47 0 35 0 (by decide))⟩,⟨(endpointC h 47 0 37 0 (by decide)),⟨(endpointC h 47 0 42 0 (by decide)),(endpointC h 47 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 47 0 59 0 (by decide)),(endpointC h 47 0 7 1 (by decide))⟩,⟨(endpointC h 47 0 11 1 (by decide)),⟨(endpointC h 47 0 19 1 (by decide)),(endpointC h 47 0 22 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 47 0 25 1 (by decide)),(endpointC h 47 0 26 1 (by decide))⟩,⟨(endpointC h 47 0 55 1 (by decide)),⟨(endpointC h 47 0 59 1 (by decide)),(endpointC h 55 0 7 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 20335951984) (leaf 21543911536)) (.fork (leaf 22080782448) (.fork (leaf 22349217904) (leaf 23691395184)))) (.fork (.fork (leaf 25570443376) (leaf 26241532016)) (.fork (leaf 26912620656) (.fork (leaf 27449491568) (leaf 28523233392))))) (.fork (.fork (.fork (leaf 28925886576) (leaf 29328539760)) (.fork (leaf 29462757488) (.fork (leaf 31476023408) (leaf 33355071600)))) (.fork (.fork (leaf 18322751608) (leaf 21543977080)) (.fork (leaf 22080847992) (.fork (leaf 22349283448) (leaf 22886154360)))))) :=
  ⟨⟨⟨⟨(endpointC h 55 0 22 0 (by decide)),(endpointC h 55 0 31 0 (by decide))⟩,⟨(endpointC h 55 0 35 0 (by decide)),⟨(endpointC h 55 0 37 0 (by decide)),(endpointC h 55 0 47 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 61 0 (by decide)),(endpointC h 55 0 2 1 (by decide))⟩,⟨(endpointC h 55 0 7 1 (by decide)),⟨(endpointC h 55 0 11 1 (by decide)),(endpointC h 55 0 19 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 22 1 (by decide)),(endpointC h 55 0 25 1 (by decide))⟩,⟨(endpointC h 55 0 26 1 (by decide)),⟨(endpointC h 55 0 41 1 (by decide)),(endpointC h 55 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 7 0 (by decide)),(endpointC h 59 0 31 0 (by decide))⟩,⟨(endpointC h 59 0 35 0 (by decide)),⟨(endpointC h 59 0 37 0 (by decide)),(endpointC h 59 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 23691460728) (leaf 24765202552)) (.fork (leaf 26912686200) (.fork (leaf 27449557112) (leaf 28523298936)))) (.fork (.fork (leaf 28925952120) (leaf 29328605304)) (.fork (leaf 33355137144) (.fork (leaf 34160443512) (leaf 18322784380))))) (.fork (.fork (.fork (leaf 20336050300) (leaf 21544009852)) (.fork (leaf 22349316220) (.fork (leaf 23691493500) (leaf 24765235324)))) (.fork (.fork (leaf 26912718972) (leaf 27449589884)) (.fork (leaf 28523331708) (.fork (leaf 28925984892) (leaf 33355169916)))))) :=
  ⟨⟨⟨⟨(endpointC h 59 0 47 0 (by decide)),(endpointC h 59 0 55 0 (by decide))⟩,⟨(endpointC h 59 0 7 1 (by decide)),⟨(endpointC h 59 0 11 1 (by decide)),(endpointC h 59 0 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 22 1 (by decide)),(endpointC h 59 0 25 1 (by decide))⟩,⟨(endpointC h 59 0 55 1 (by decide)),⟨(endpointC h 59 0 61 1 (by decide)),(endpointC h 61 0 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 22 0 (by decide)),(endpointC h 61 0 31 0 (by decide))⟩,⟨(endpointC h 61 0 37 0 (by decide)),⟨(endpointC h 61 0 47 0 (by decide)),(endpointC h 61 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 7 1 (by decide)),(endpointC h 61 0 11 1 (by decide))⟩,⟨(endpointC h 61 0 19 1 (by decide)),⟨(endpointC h 61 0 22 1 (by decide)),(endpointC h 61 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 72022507954179)) (.fork (leaf 72018749874179) (leaf 72022507970563))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483))))) (.fork (.fork (.fork (leaf 4309251) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4399639)))) (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 37933755179011) (.fork (leaf 8246941245443) (leaf 12644987756547)))))) (.fork (.fork (.fork (.fork (leaf 39033266823171) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 13745036271623) (leaf 40133315338247)))) (.fork (.fork (leaf 40133852209159) (leaf 13745036271621)) (.fork (leaf 40133315338245) (.fork (leaf 40133852209157) (leaf 40133852274697))))) (.fork (.fork (.fork (leaf 653673445696395303623195672580) (leaf 44535120011273)) (.fork (leaf 4227337) (.fork (leaf 4374793) (leaf 14844279480323)))) (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (.fork (leaf 24740152582149) (leaf 24740957921293))))))) (.fork (.fork (.fork (.fork (.fork (leaf 42334217707533) (leaf 42334217674757)) (.fork (leaf 42334217805837) (.fork (leaf 25839664226311) (leaf 43431850270727)))) (.fork (.fork (leaf 25840603766799) (leaf 43432789811215)) (.fork (leaf 43433863553039) (.fork (leaf 25840603750407) (leaf 43432789794823))))) (.fork (.fork (.fork (leaf 668530540958600925356459376646) (leaf 668530540958528860065840054278)) (.fork (leaf 668530539777937239348428750854) (.fork (leaf 44535522664463) (leaf 61028197326863)))) (.fork (.fork (leaf 4210959) (leaf 4260111)) (.fork (leaf 4309263) (.fork (leaf 4342031) (leaf 18143082831881)))))) (.fork (.fork (.fork (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)) (.fork (leaf 673482905652448238364382052364) (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)))) (.fork (.fork (leaf 673482904471784551806394269704) (leaf 673463561658670717739598970888)) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881))))) (.fork (.fork (.fork (leaf 4309265) (leaf 4342033)) (.fork (leaf 4374801) (.fork (leaf 29139004497941) (leaf 46732801155093)))) (.fork (.fork (leaf 683387635040034771392100712452) (leaf 64327134912533)) (.fork (leaf 4342037) (.fork (leaf 48932092846089) (leaf 35737953378329)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (leaf 4243739))) (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 4374811) (leaf 51129505521691))))) (.fork (.fork (.fork (leaf 703197093815532109814848192524) (leaf 4243741)) (.fork (leaf 4374813) (.fork (leaf 52229017165851) (leaf 52228882915343)))) (.fork (.fork (leaf 52231030431771) (leaf 35736342749209)) (.fork (leaf 53328528793625) (.fork (leaf 35736342749201) (leaf 53330676293663)))))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 35736342732817)) (.fork (leaf 53330676293661) (.fork (leaf 35736342700049) (leaf 53328528744465)))) (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 713101823203087120943374598160) (.fork (leaf 70925010083873) (leaf 4325665))))) (.fork (.fork (.fork (leaf 4342049) (leaf 55528894341157)) (.fork (leaf 56628003266567) (.fork (leaf 727958917284696616160911966214) (leaf 4210983)))) (.fork (.fork (leaf 4260135) (leaf 4374823)) (.fork (leaf 32438747504683) (.fork (leaf 58827026571307) (leaf 95111044505643))))))) (.fork (.fork (.fork (.fork (.fork (leaf 95111849812011) (leaf 95110776053773)) (.fork (leaf 95115071037483) (.fork (leaf 95111044505637) (leaf 95111849844781)))) (.fork (.fork (leaf 95111044505613) (leaf 95115071070253)) (.fork (leaf 95110776004621) (.fork (leaf 95115071037477) (leaf 95111849811981))))) (.fork (.fork (.fork (leaf 95115071168557) (leaf 95115071037453)) (.fork (leaf 742796666782183246296282071052) (.fork (leaf 4243757) (leaf 61027123585039)))) (.fork (.fork (leaf 96214717030447) (leaf 747768376060085867642511212558)) (.fork (leaf 747768376060085868192602570766) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)))))) (.fork (.fork (.fork (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)) (.fork (leaf 747749031476021552104815771662) (.fork (leaf 69826437963823) (leaf 4210991)))) (.fork (.fork (leaf 4292911) (leaf 4358447)) (.fork (leaf 4374831) (.fork (leaf 35737416622125) (leaf 26941189365777))))) (.fork (.fork (.fork (leaf 62125695688749) (leaf 35737416605713)) (.fork (leaf 62126769446957) (.fork (leaf 62125695672337) (leaf 99513654517813)))) (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591779518863261732)) (.fork (leaf 762625468075538427215415115796) (.fork (leaf 762606125262424593148619816980) (leaf 66528305684533))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4374837)) (.fork (leaf 100609542250547) (leaf 35738356228151))) (.fork (.fork (leaf 35737953558581) (leaf 35737953558553)) (.fork (leaf 66524816023607) (.fork (leaf 35737953542169) (leaf 66524816023605))))) (.fork (.fork (.fork (leaf 66524279119897) (leaf 66524816023577)) (.fork (leaf 772530199529254877038446444568) (.fork (leaf 70926620696633) (leaf 4260153)))) (.fork (.fork (leaf 34638576115739) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 35738222026797) (leaf 33539064504365)))))) (.fork (.fork (.fork (.fork (leaf 68723570860077) (leaf 35738221977645)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723570810925)))) (.fork (.fork (leaf 68723570745373) (leaf 35738356244527)) (.fork (leaf 69823350956091) (.fork (leaf 35738356211759) (leaf 69823350956087))))) (.fork (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (.fork (leaf 69823216672815) (leaf 69823216607263)))) (.fork (.fork (leaf 70927023349823) (leaf 35738356162593)) (.fork (leaf 35737953509409) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432))))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)) (.fork (leaf 792339658304644129070137147440) (.fork (leaf 792339655980340863884071403552) (leaf 4227393)))) (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4374849))))) (.fork (.fork (.fork (leaf 4399639) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491)))) (.fork (.fork (leaf 46734412161093) (leaf 55530505183301)) (.fork (leaf 42336097181701) (.fork (leaf 46734412128261) (leaf 48933972287557)))))) (.fork (.fork (.fork (.fork (leaf 51132995575877) (leaf 47834058006599)) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719)))) (.fork (.fork (leaf 47833655336967) (leaf 807196751205662006868798095366)) (.fork (leaf 44535523123271) (.fork (leaf 4211015) (leaf 40136939708425))))) (.fork (.fork (.fork (leaf 57729259986953) (leaf 57730333745221)) (.fork (leaf 57729259970569) (.fork (leaf 57730333745161) (leaf 812149115899509319876720754696)))) (.fork (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)) (.fork (leaf 812149115899473287231209766920) (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129454063689) (leaf 66527500640329)) (.fork (leaf 4227401) (leaf 4276553))) (.fork (.fork (leaf 4309321) (leaf 4342089)) (.fork (leaf 4391241) (.fork (leaf 50033081294923) (leaf 58829174317131))))) (.fork (.fork (.fork (leaf 817101480593356630685620125706) (leaf 44535523156043)) (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4309323)))) (.fork (.fork (leaf 4342091) (leaf 4391243)) (.fork (leaf 51132458688581) (.fork (leaf 42336231399437) (leaf 822053845287203943693542785036)))))) (.fork (.fork (.fork (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188)) (.fork (leaf 822053845287149898848545570828) (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244)))) (.fork (.fork (leaf 53332555735117) (leaf 4227405)) (.fork (leaf 4243789) (.fork (leaf 4309325) (leaf 4342093))))) (.fork (.fork (.fork (leaf 52232104534087) (leaf 61028197556295)) (.fork (leaf 61029271330891) (.fork (leaf 61029271330831) (leaf 827006209981051255051862458382)))) (.fork (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358)) (.fork (leaf 827006209980988204657079271438) (.fork (leaf 827006209390692394298373619726) (leaf 827006209981051255601953849414))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129856716879) (leaf 69826438225999)) (.fork (leaf 4211023) (.fork (leaf 4342095) (leaf 44535523156041)))) (.fork (.fork (leaf 53331750412365) (leaf 62127843434573)) (.fork (leaf 44535523155985) (.fork (leaf 53331750412361) (leaf 62127843434569))))) (.fork (.fork (.fork (leaf 44535523123217) (leaf 62128917192783)) (.fork (leaf 53331750412305) (.fork (leaf 53331750395977) (leaf 62127843418185)))) (.fork (.fork (leaf 44535388905489) (leaf 62128917192781)) (.fork (leaf 53331750395921) (.fork (leaf 62127843418129) (leaf 62128917192777)))))) (.fork (.fork (.fork (.fork (leaf 53331750363153) (leaf 62127843385361)) (.fork (leaf 62128917192721) (.fork (leaf 63227757764691) (leaf 836910939368709853920291733522)))) (.fork (.fork (leaf 836910939368709852820780105746) (leaf 4211027)) (.fork (leaf 4342099) (.fork (leaf 841863304062557166928214392852) (leaf 841863303177095435342177665044))))) (.fork (.fork (.fork (leaf 841863304062557166928214507588) (leaf 53332555800661)) (.fork (leaf 4243797) (.fork (leaf 4342101) (leaf 65427317907527)))) (.fork (.fork (leaf 846815668756404478836625424406) (leaf 846815667870933741150711365654)) (.fork (leaf 846815668756404478836625522758) (.fork (leaf 4211031) (leaf 4260183)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4342103) (leaf 53332287348821)) (.fork (leaf 48934106603593) (leaf 53332287348809))) (.fork (.fork (leaf 66526963769431) (leaf 66526426882121)) (.fork (leaf 53332287332425) (.fork (leaf 66526963769429) (leaf 53332287332377))))) (.fork (.fork (.fork (leaf 66526426865737) (leaf 48933972287513)) (.fork (leaf 66526963769417) (.fork (leaf 53332287234073) (leaf 66526963769369)))) (.fork (.fork (leaf 66526426767385) (leaf 52233044189211)) (.fork (leaf 51133398212635) (.fork (leaf 67626206978075) (leaf 52232909840411)))))) (.fork (.fork (.fork (.fork (leaf 67626341195803) (leaf 67626072694811)) (.fork (leaf 67626072629275) (.fork (leaf 53332555817045) (leaf 53332555817037)))) (.fork (.fork (leaf 68725987057755) (leaf 51133398294605)) (.fork (leaf 53332555767885) (.fork (leaf 68725987057749) (leaf 53332555767837))))) (.fork (.fork (.fork (leaf 68725987057741) (leaf 53332555702301)) (.fork (leaf 68725987057693) (.fork (leaf 68725718556749) (leaf 68725718491165)))) (.fork (.fork (leaf 861672762837928402911926845468) (leaf 4391261)) (.fork (leaf 53332690034775) (.fork (leaf 53332690034767) (leaf 69825498701915))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53332690001999) (leaf 69825498701911)) (.fork (leaf 69825498701903) (.fork (leaf 53332689936415) (leaf 69825498701855)))) (.fork (.fork (leaf 69825364451407) (leaf 69825364418639)) (.fork (leaf 70927023611999) (.fork (leaf 53332690051161) (leaf 53332690051105))))) (.fork (.fork (.fork (leaf 53332555800609) (leaf 871577492225609515379708264480)) (.fork (leaf 871577492225609516479219892256) (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248)))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296)) (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961)))))) (.fork (.fork (.fork (.fork (leaf 4325729) (leaf 4342113)) (.fork (leaf 4366867) (.fork (leaf 4391265) (leaf 124801348558915)))) (.fork (.fork (leaf 124802288115811) (leaf 124801482776643)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 4211043) (leaf 4243811))))) (.fork (.fork (.fork (leaf 4276579) (leaf 4358499)) (.fork (leaf 4391267) (.fork (leaf 59930430972003) (leaf 64328477483107)))) (.fork (.fork (leaf 57731139264581) (leaf 881482221023039860632889884708)) (.fork (leaf 4358501) (.fork (leaf 4391269) (leaf 61029942616163)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65428391780451) (leaf 65427854876743)) (.fork (leaf 65427854876711) (leaf 62129454243913))) (.fork (.fork (leaf 66527500755017) (leaf 62129454227529)) (.fork (leaf 66527500738633) (.fork (leaf 66528037642313) (leaf 891386950410734484999266664488))))) (.fork (.fork (.fork (leaf 70926621089897) (leaf 4276585)) (.fork (leaf 4391273) (.fork (leaf 59930565173323) (leaf 67627415068771)))) (.fork (.fork (leaf 61030076801099) (leaf 67627146567755)) (.fork (leaf 67627146567723) (.fork (leaf 58830516477995) (leaf 62129722712109)))))) (.fork (.fork (.fork (.fork (leaf 59930564993069) (leaf 62129722662957)) (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 68726792429613)))) (.fork (.fork (leaf 59930162339885) (leaf 68726792233005)) (.fork (leaf 69826572574827) (.fork (leaf 69826572574823) (leaf 69826572574799))))) (.fork (.fork (.fork (leaf 69826572574767) (leaf 62129856700463)) (.fork (leaf 69826438324303) (.fork (leaf 69826438324271) (leaf 69826438291535)))) (.fork (.fork (leaf 69826438291503) (leaf 69826438094895)) (.fork (leaf 906244043975736062012593651758) (.fork (leaf 70927023743087) (leaf 4260207))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129856946281) (leaf 70926084202601)) (.fork (leaf 70926084186217) (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112)))) (.fork (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368)) (.fork (leaf 911196409186092210184164016176) (.fork (leaf 911196409186092210184164016208) (leaf 4227441))))) (.fork (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (.fork (leaf 4334095) (leaf 4358513)))) (.fork (.fork (leaf 4391281) (leaf 65428794531939)) (.fork (leaf 67627817787491) (.fork (leaf 64329148555347) (leaf 65428660183123)))))) (.fork (.fork (.fork (.fork (leaf 67627683438675) (leaf 68727597867123)) (.fork (leaf 66528306159669) (.fork (leaf 68727597867109) (leaf 68727597867093)))) (.fork (.fork (leaf 68727597867061) (leaf 66528306044981)) (.fork (leaf 66528305913909) (.fork (leaf 68727329300565) (leaf 68727329169461))))) (.fork (.fork (.fork (leaf 921101138278638931019851006004) (leaf 921101138131064978430174593076)) (.fork (leaf 4243829) (.fork (leaf 69827109511283) (leaf 69827109511271)))) (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 66528440279127) (.fork (leaf 66528440148023) (leaf 69826975260759))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70927023808631) (leaf 66528440393833)) (.fork (leaf 66528440393785) (leaf 66528306077785))) (.fork (.fork (leaf 66528306077753) (leaf 66527500640313)) (.fork (leaf 931005867666333555936184696888) (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776))))) (.fork (.fork (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104)) (.fork (leaf 931005867666333557036501762136) (.fork (leaf 4260217) (leaf 4276601)))) (.fork (.fork (leaf 4301323) (leaf 4358521)) (.fork (leaf 69827377979507) (.fork (leaf 69827377979499) (leaf 69827377979483)))))) (.fork (.fork (.fork (.fork (leaf 69827377979451) (leaf 137997233135739)) (.fork (leaf 137997098901619) (.fork (leaf 137997098901611) (leaf 137997098901595)))) (.fork (.fork (leaf 137997098901563) (leaf 69827243696219)) (.fork (leaf 69827243696187) (.fork (leaf 137997233119347) (leaf 69827243630651))))) (.fork (.fork (.fork (leaf 137997233119339) (leaf 137997233119323)) (.fork (leaf 137997233119291) (.fork (leaf 70927023841403) (leaf 68727732084845)))) (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4243837)) (.fork (leaf 4268551) (.fork (leaf 4292989) (leaf 4358525))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391293) (leaf 69827243728959)) (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 69827243532351)))) (.fork (.fork (leaf 69826975227967) (leaf 945862961526514563876414799934)) (.fork (leaf 4211071) (.fork (leaf 4235779) (leaf 4260223))))) (.fork (.fork (.fork (leaf 4292991) (leaf 4325759)) (.fork (leaf 4358527) (.fork (leaf 4391295) (leaf 70927023841377)))) (.fork (.fork (leaf 70927023841345) (leaf 70927023808625)) (.fork (leaf 70927023808609) (.fork (leaf 70927023808577) (leaf 70927023743073)))))) (.fork (.fork (.fork (.fork (leaf 70927023743041) (leaf 70927023611969)) (.fork (leaf 70926889590881) (.fork (leaf 70926889590849) (leaf 70926889525345)))) (.fork (.fork (leaf 70926889525313) (leaf 70926889394241)) (.fork (leaf 70926621089889) (.fork (leaf 70926621089857) (leaf 70926620958785))))) (.fork (.fork (.fork (leaf 70926084087873) (leaf 74225961426947)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4407683) (leaf 4432411)))) (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4538755)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4571523) (leaf 81922811273347)) (.fork (leaf 108311895646339) (leaf 960700713901814876047806603268))) (.fork (.fork (leaf 4440453) (leaf 4538757)) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 91818818592899))))) (.fork (.fork (.fork (leaf 91819355463811) (leaf 965653078595662189055595044870)) (.fork (leaf 4407687) (.fork (leaf 4538759) (leaf 84122371432583)))) (.fork (.fork (leaf 92918464454791) (leaf 92919001325703)) (.fork (leaf 84122371432581) (.fork (leaf 92918464454789) (leaf 92919001325701)))))) (.fork (.fork (.fork (.fork (leaf 92919001391241) (leaf 110512261243017)) (.fork (leaf 88520954880137) (.fork (leaf 101716168220809) (leaf 85221614641283)))) (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 95117487743109) (.fork (leaf 95118293082253) (leaf 87420906365063))))) (.fork (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062)))) (.fork (.fork (leaf 985462536780692576485103419406) (leaf 114912857825423)) (.fork (leaf 131405532487823) (.fork (leaf 4407695) (leaf 4456847))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489615) (leaf 114908697059465)) (.fork (leaf 114909770817673) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)))) (.fork (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)) (.fork (leaf 990414901474535384244131266576) (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008))))) (.fork (.fork (.fork (leaf 4424081) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4571537)))) (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 99516339658901) (leaf 99516071190661)))))) (.fork (.fork (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 117110136283269) (.fork (leaf 1000319631452557347465475424276) (leaf 101716973527189)))) (.fork (.fork (leaf 119311307055253) (leaf 4522389)) (.fork (leaf 100615985504407) (.fork (leaf 100615582834823) (leaf 118207768879239))))) (.fork (.fork (.fork (leaf 118209782161559) (leaf 118209782145159)) (.fork (leaf 101717107744919) (.fork (leaf 119311441272983) (leaf 84122774183961)))) (.fork (.fork (leaf 119307280490521) (leaf 119307280392217)) (.fork (leaf 1010224360840251973481186525208) (.fork (leaf 1010224360840251973481320742936) (leaf 1010224360840220446634527490072))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1010224360840251973481320841240) (leaf 1010224359954776731096469012504)) (.fork (leaf 1010214688548219814063071363096) (leaf 136903761797273))) (.fork (.fork (leaf 4424089) (leaf 4456857)) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777))))) (.fork (.fork (.fork (leaf 4571545) (leaf 87421711769627)) (.fork (leaf 86322065858587) (.fork (leaf 87421577486363) (leaf 1015176725534081272640691126410)))) (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (.fork (leaf 4571547) (leaf 1020129090227928585098253926428)))))) (.fork (.fork (.fork (.fork (leaf 4440477) (leaf 87421577519247)) (.fork (leaf 88521357598865) (.fork (leaf 88521223381137) (leaf 1030033819615609698666218127392)))) (.fork (.fork (leaf 4424097) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659))))) (.fork (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 99517413499013) (leaf 100617059377319)))) (.fork (.fork (leaf 96218610196615) (leaf 100616656707719)) (.fork (leaf 127005875314855) (.fork (leaf 100617059360903) (leaf 101717107876007))))))) (.fork (.fork (.fork (.fork (.fork (leaf 105015642808487) (leaf 92919941079177)) (.fork (leaf 101716168319113) (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792)))) (.fork (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072)) (.fork (leaf 1049843277800734667185996464168) (.fork (leaf 1049828770395719859609753681960) (leaf 4424105))))) (.fork (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4571561)))) (.fork (.fork (leaf 129204361732267) (leaf 97318390292525)) (.fork (leaf 95119232770093) (.fork (leaf 95119232573485) (leaf 130303739125805)))))) (.fork (.fork (.fork (.fork (leaf 97318390243373) (leaf 103915728511021)) (.fork (leaf 97318390046765) (.fork (leaf 130304007577645) (leaf 103915460010029)))) (.fork (.fork (leaf 95118829920301) (leaf 130303739076653)) (.fork (leaf 103915459813421) (.fork (leaf 130304812884013) (leaf 130303738880045))))) (.fork (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 1064700371882245078263190896686)) (.fork (leaf 1064700371882249584611597336622) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)))) (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)) (.fork (leaf 4407727) (.fork (leaf 4489647) (leaf 4555183)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 97318524526737)) (.fork (leaf 132503030849709) (leaf 97318390276241))) (.fork (.fork (leaf 132503030833321) (leaf 132503030833297)) (.fork (leaf 102816619602099) (.fork (leaf 133602945179827) (leaf 1074605100974796305447552958514))))) (.fork (.fork (.fork (leaf 4522419) (leaf 4555187)) (.fork (leaf 1079557465668652625654730358836) (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756)))) (.fork (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)) (.fork (leaf 1079540540559590555808458506292) (.fork (leaf 1079557465668652625655670014100) (leaf 136905640845493)))))) (.fork (.fork (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (.fork (leaf 4522421) (leaf 4555189)))) (.fork (.fork (leaf 105015642841239) (leaf 100617327796375)) (.fork (leaf 135801968418983) (.fork (leaf 135801968418967) (leaf 100617327665207))))) (.fork (.fork (.fork (leaf 135801968320663) (leaf 1084509830362486425114991837238)) (.fork (leaf 1084509830362490931463398277174) (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542)))) (.fork (.fork (leaf 1084509830362490931464203714614) (leaf 1084492905179650891422031331382)) (.fork (leaf 136905775063223) (.fork (leaf 4407735) (leaf 4473271))))))) (.fork (.fork (.fork (.fork (.fork (leaf 101717107974313) (leaf 101717107974297)) (.fork (leaf 136901614297269) (.fork (leaf 101717107875993) (leaf 136901614297257)))) (.fork (.fork (leaf 136901614297241) (leaf 101716973658265)) (.fork (leaf 136901614280873) (.fork (leaf 136901614280857) (leaf 136902151184537))))) (.fork (.fork (.fork (leaf 136901614182553) (leaf 105015911276699)) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 139100906021037)))) (.fork (.fork (leaf 103915996946589) (leaf 139100905971885)) (.fork (leaf 105015642808479) (.fork (leaf 1104319288916514748262167855166) (leaf 4407743)))))) (.fork (.fork (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 124808731320451) (leaf 1119166711812874212685653246020)))) (.fork (.fork (leaf 1119161876109595754168954421316) (leaf 4424133)) (.fork (leaf 4506053) (.fork (leaf 4587973) (leaf 118211393151111))))) (.fork (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 4407751)) (.fork (leaf 131405666967751) (.fork (leaf 114912858267791) (leaf 131406606508239)))) (.fork (.fork (leaf 1143928535060736335292688089166) (leaf 132507191877839)) (.fork (leaf 4538831) (.fork (leaf 132505178595473) (leaf 132505178546321))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1148876064014398190837610709072) (leaf 1148880900271092483464258715728)) (.fork (leaf 4489681) (leaf 4506065))) (.fork (.fork (leaf 4538833) (leaf 4587985)) (.fork (leaf 120410953392339) (.fork (leaf 133605092925651) (leaf 1153833264669796396540917596242))))) (.fork (.fork (.fork (leaf 4473299) (leaf 121510599237829)) (.fork (leaf 134704738771141) (.fork (leaf 1158785629363652716749034520660) (leaf 1158785629363652716749034913876)))) (.fork (.fork (leaf 136905641107669) (leaf 1163737994057491022556762914902)) (.fork (leaf 1163737993836125587323841855574) (.fork (leaf 1163737994057491022557568221270) (leaf 136905775325399)))))) (.fork (.fork (.fork (.fork (leaf 4407767) (leaf 4473303)) (.fork (leaf 136903762043093) (.fork (leaf 119311441764505) (leaf 136903762043033)))) (.fork (.fork (leaf 136903762026649) (leaf 136903761928345)) (.fork (leaf 138003542139035) (.fork (leaf 122610245066907) (leaf 4563499))))) (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4555235) (leaf 4588003)))) (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 4588005)) (.fork (leaf 135805726941411) (.fork (leaf 131407143526567) (leaf 1203352075904991068102371623014))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 138004750229731)) (.fork (leaf 132507057873069) (.fork (leaf 132507057823917) (leaf 139104396091565)))) (.fork (.fork (leaf 132507192090831) (leaf 132507192090799)) (.fork (leaf 132507192058063) (.fork (leaf 132507192058031) (leaf 132507191861423))))) (.fork (.fork (.fork (leaf 131407411798191) (leaf 131407143362735)) (.fork (leaf 1223161534422098876556561989742) (.fork (leaf 4407791) (leaf 4456943)))) (.fork (.fork (leaf 4588015) (leaf 141303419363537)) (.fork (leaf 1228113899115946189564484649072) (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)))))) (.fork (.fork (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 4424177)) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4530727)))) (.fork (.fork (leaf 4555249) (leaf 4588017)) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 135805995344051))))) (.fork (.fork (.fork (leaf 138005018599603) (leaf 139104933028083)) (.fork (leaf 136905641320629) (.fork (leaf 139104664576181) (leaf 139104933028069)))) (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641074869) (.fork (leaf 139104664461493) (leaf 139104664330421)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224751861) (leaf 136905775538359)) (.fork (leaf 136905775440055) (leaf 136905775308983))) (.fork (.fork (leaf 135805995245751) (leaf 135805189939383)) (.fork (leaf 136905641107641) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928))))) (.fork (.fork (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221737177612408)) (.fork (leaf 1247920940039705221737177874552) (.fork (leaf 4424185) (leaf 4456953)))) (.fork (.fork (leaf 4473337) (leaf 4497955)) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4588025)))))) (.fork (.fork (.fork (.fork (leaf 139105067229307) (leaf 139105067163771)) (.fork (leaf 139105067032699) (.fork (leaf 139105066770555) (leaf 1257824460501553204927940493436)))) (.fork (.fork (leaf 4440573) (leaf 4465183)) (.fork (leaf 4522493) (.fork (leaf 4432411) (leaf 141304224751857))))) (.fork (.fork (.fork (leaf 1267728283084220674326203465856) (leaf 4489729)) (.fork (leaf 1089541) (.fork (leaf 1105927) (leaf 1122313)))) (.fork (.fork (leaf 1155085) (leaf 1171471)) (.fork (leaf 1220629) (.fork (leaf 1237015) (leaf 1286173))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1318945) (leaf 1351717)) (.fork (leaf 1368103) (.fork (leaf 1450033) (leaf 1515577)))) (.fork (.fork (leaf 1548349) (leaf 1564735)) (.fork (leaf 1581121) (.fork (leaf 1613893) (leaf 1630279))))) (.fork (.fork (.fork (leaf 1646665) (leaf 1663051)) (.fork (leaf 1679437) (.fork (leaf 1695823) (leaf 1712209)))) (.fork (.fork (leaf 1728595) (leaf 1777753)) (.fork (leaf 1794139) (.fork (leaf 1810525) (leaf 1876069)))))) (.fork (.fork (.fork (.fork (leaf 1892455) (leaf 1941613)) (.fork (leaf 1957999) (.fork (leaf 1974385) (leaf 2007157)))) (.fork (.fork (leaf 2023543) (leaf 2039929)) (.fork (leaf 2072701) (.fork (leaf 2105473) (leaf 84122370514961))))) (.fork (.fork (.fork (leaf 96216998600721) (leaf 137998441078801)) (.fork (leaf 99516070404121) (.fork (leaf 138000722780211) (leaf 138000991215671)))) (.fork (.fork (leaf 138003004481621) (leaf 9663807499)) (.fork (leaf 9664815120) (.fork (leaf 1204235) (leaf 11677319179)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11678081070) (leaf 12080021515)) (.fork (leaf 13825064971) (leaf 13825564750))) (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 16643981323))))) (.fork (.fork (.fork (leaf 16644137080) (leaf 16912449547)) (.fork (leaf 16912572540) (.fork (leaf 9866182672) (leaf 9663963152)))) (.fork (.fork (leaf 10939924496) (leaf 95667175669776)) (.fork (leaf 98965710602256) (.fork (leaf 9664225296) (leaf 13087408144)))))) (.fork (.fork (.fork (.fork (leaf 113259361976336) (leaf 116557896908816)) (.fork (leaf 117657408552976) (.fork (leaf 123154966773776) (leaf 131951059927056)))) (.fork (.fork (leaf 136349106503696) (leaf 138548129792016)) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11678146606))))) (.fork (.fork (.fork (leaf 12080799796) (leaf 1204291)) (.fork (leaf 1597587) (.fork (leaf 13825630286) (leaf 14228283476)))) (.fork (.fork (leaf 14362501206) (leaf 15033589856)) (.fork (leaf 16107331696) (.fork (leaf 16644202616) (leaf 16912638076))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11677319203) (leaf 11678277678)) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 13825064995)))) (.fork (.fork (leaf 13825761358) (leaf 15033172003)) (.fork (leaf 15033720928) (.fork (leaf 16107044899) (leaf 16107462768))))) (.fork (.fork (.fork (leaf 16643981347) (leaf 16644333688)) (.fork (leaf 16912449571) (.fork (leaf 16912769148) (leaf 98967723868206)))) (.fork (.fork (leaf 11677491246) (leaf 13087653934)) (.fork (leaf 113261375242286) (.fork (leaf 116559910174766) (leaf 117659421818926)))))) (.fork (.fork (.fork (.fork (leaf 123156980039726) (leaf 131953073193006)) (.fork (leaf 136351119769646) (.fork (leaf 138550143057966) (leaf 12080144436)))) (.fork (.fork (leaf 13087703092) (leaf 113261777895476)) (.fork (leaf 116560312827956) (.fork (leaf 117659824472116) (leaf 123157382692916))))) (.fork (.fork (.fork (leaf 131953475846196) (leaf 136351522422836)) (.fork (leaf 138550545711156) (.fork (leaf 13825065027) (leaf 13826023502)))) (.fork (.fork (leaf 14362894422) (leaf 15033172035)) (.fork (leaf 15033983072) (.fork (leaf 16107044931) (leaf 16107724912)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16643981379) (leaf 16644595832)) (.fork (leaf 16912449603) (leaf 16913031292))) (.fork (.fork (leaf 116562057658446) (leaf 123159127523406)) (.fork (leaf 131955220676686) (.fork (leaf 136353267253326) (leaf 138552290541646))))) (.fork (.fork (.fork (leaf 117661971955796) (leaf 123159530176596)) (.fork (leaf 131955623329876) (.fork (leaf 136353669906516) (leaf 123159664394326)))) (.fork (.fork (leaf 131955757547606) (leaf 136353804124246)) (.fork (leaf 131956428636256) (.fork (leaf 136354475212896) (leaf 138553498501216)))))) (.fork (.fork (.fork (.fork (leaf 136355548954736) (leaf 138554572243056)) (.fork (leaf 138555109113976) (.fork (leaf 2236427) (leaf 2236555)))) (.fork (.fork (leaf 2482187) (leaf 2629643)) (.fork (leaf 2629771) (.fork (leaf 2695179) (leaf 2695307))))) (.fork (.fork (.fork (leaf 2727947) (leaf 2891787)) (.fork (leaf 2891915) (.fork (leaf 3022859) (leaf 3022987)))) (.fork (.fork (leaf 3285131) (leaf 3350667)) (.fork (leaf 3481611) (.fork (leaf 3481739) (leaf 3514507))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3530891) (leaf 3580043)) (.fork (leaf 4071435) (.fork (leaf 4071563) (leaf 4137099)))) (.fork (.fork (leaf 20335165456) (leaf 20737818640)) (.fork (leaf 21543125008) (.fork (leaf 22079995920) (leaf 22348431376))))) (.fork (.fork (.fork (leaf 22482649104) (leaf 23690608656)) (.fork (leaf 24764350480) (.fork (leaf 25301221392) (leaf 25569656848)))) (.fork (.fork (leaf 25703874576) (leaf 27448705040)) (.fork (leaf 28522446864) (.fork (leaf 28925100048) (leaf 29327753232)))))) (.fork (.fork (.fork (.fork (leaf 29461970960) (leaf 33354285072)) (.fork (leaf 33891155984) (.fork (leaf 34159591440) (leaf 2236563)))) (.fork (.fork (leaf 2629779) (leaf 2793619)) (.fork (leaf 2891923) (.fork (leaf 3088531) (leaf 3121299))))) (.fork (.fork (.fork (leaf 3350675) (leaf 3481747)) (.fork (leaf 3580051) (.fork (leaf 3596435) (leaf 4071571)))) (.fork (.fork (leaf 4137107) (leaf 2236451)) (.fork (leaf 2236579) (.fork (leaf 2629667) (leaf 2629795))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2695203) (leaf 2695331)) (.fork (leaf 2727971) (leaf 2891811))) (.fork (.fork (leaf 3022883) (leaf 3023011)) (.fork (leaf 3285155) (.fork (leaf 3350691) (leaf 3481635))))) (.fork (.fork (.fork (leaf 3481763) (leaf 3530915)) (.fork (leaf 3580067) (.fork (leaf 4071459) (leaf 4071587)))) (.fork (.fork (leaf 4137123) (leaf 18322145326)) (.fork (leaf 21543370798) (.fork (leaf 22080241710) (leaf 22348677166)))))) (.fork (.fork (.fork (.fork (leaf 23690854446) (leaf 24764596270)) (.fork (leaf 25569902638) (.fork (leaf 26912079918) (leaf 27448950830)))) (.fork (.fork (leaf 28522692654) (leaf 33354530862)) (.fork (leaf 33891401774) (.fork (leaf 18322194484) (leaf 20335460404))))) (.fork (.fork (.fork (leaf 21543419956) (leaf 22080290868)) (.fork (leaf 22348726324) (.fork (leaf 22482944052) (leaf 22885597236)))) (.fork (.fork (leaf 23690903604) (leaf 24764645428)) (.fork (leaf 25301516340) (.fork (leaf 25704169524) (leaf 26912129076))))))) (.fork (.fork (.fork (.fork (.fork (leaf 27448999988) (leaf 28522741812)) (.fork (leaf 28925394996) (.fork (leaf 33354580020) (leaf 33891450932)))) (.fork (.fork (leaf 2236483) (leaf 2236611)) (.fork (leaf 2629699) (.fork (leaf 2629827) (leaf 2695235))))) (.fork (.fork (.fork (leaf 2695363) (leaf 2728003)) (.fork (leaf 2744387) (.fork (leaf 2744515) (leaf 2891843)))) (.fork (.fork (leaf 2891971) (leaf 3022915)) (.fork (leaf 3023043) (.fork (leaf 3285059) (leaf 3285187)))))) (.fork (.fork (.fork (.fork (leaf 3350723) (leaf 3481667)) (.fork (leaf 3481795) (.fork (leaf 3530819) (leaf 3530947)))) (.fork (.fork (leaf 3580099) (leaf 4071491)) (.fork (leaf 4071619) (.fork (leaf 4137155) (leaf 18322407502))))) (.fork (.fork (.fork (leaf 20335673422) (leaf 21543632974)) (.fork (leaf 22080503886) (.fork (leaf 23691116622) (leaf 24764858446)))) (.fork (.fork (leaf 25301729358) (leaf 25570164814)) (.fork (leaf 27449213006) (.fork (leaf 28522954830) (leaf 28925608014)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 29328261198) (leaf 29462478926)) (.fork (leaf 33354793038) (leaf 18322456660))) (.fork (.fork (leaf 20335722580) (leaf 21543682132)) (.fork (leaf 22080553044) (.fork (leaf 23691165780) (leaf 24764907604))))) (.fork (.fork (.fork (leaf 28523003988) (leaf 33354842196)) (.fork (leaf 18322473046) (.fork (leaf 21543698518) (leaf 22080569430)))) (.fork (.fork (leaf 23691182166) (leaf 24764923990)) (.fork (leaf 25570230358) (.fork (leaf 28523020374) (leaf 28925673558)))))) (.fork (.fork (.fork (.fork (leaf 29328326742) (leaf 33354858582)) (.fork (leaf 18322554976) (.fork (leaf 20335820896) (leaf 20738474080)))) (.fork (.fork (leaf 21543780448) (leaf 22080651360)) (.fork (leaf 22349086816) (.fork (leaf 23020175456) (leaf 24765005920))))) (.fork (.fork (.fork (leaf 25301876832) (leaf 26912489568)) (.fork (leaf 27449360480) (.fork (leaf 28523102304) (leaf 28925755488)))) (.fork (.fork (leaf 29328408672) (leaf 29462626400)) (.fork (leaf 33354940512) (.fork (leaf 33891811424) (leaf 18322686064))))))) (.fork (.fork (.fork (.fork (.fork (leaf 20335951984) (leaf 21543911536)) (.fork (leaf 22080782448) (.fork (leaf 22349217904) (leaf 23691395184)))) (.fork (.fork (leaf 25570443376) (leaf 26241532016)) (.fork (leaf 26912620656) (.fork (leaf 27449491568) (leaf 28523233392))))) (.fork (.fork (.fork (leaf 28925886576) (leaf 29328539760)) (.fork (leaf 29462757488) (.fork (leaf 31476023408) (leaf 33355071600)))) (.fork (.fork (leaf 18322751608) (leaf 21543977080)) (.fork (leaf 22080847992) (.fork (leaf 22349283448) (leaf 22886154360)))))) (.fork (.fork (.fork (.fork (leaf 23691460728) (leaf 24765202552)) (.fork (leaf 26912686200) (.fork (leaf 27449557112) (leaf 28523298936)))) (.fork (.fork (leaf 28925952120) (leaf 29328605304)) (.fork (leaf 33355137144) (.fork (leaf 34160443512) (leaf 18322784380))))) (.fork (.fork (.fork (leaf 20336050300) (leaf 21544009852)) (.fork (leaf 22349316220) (.fork (leaf 23691493500) (leaf 24765235324)))) (.fork (.fork (leaf 26912718972) (leaf 27449589884)) (.fork (leaf 28523331708) (.fork (leaf 28925984892) (leaf 33355169916))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [35420883269812655394817,37192959747954937597955,62721974620447916003340,1862084285640941804983915515922,29856945013238511299420266272559123,249914984625692740376979467474434691092,1644360053834124907879560590187592116539421,26611551472501694385986224773140511,200727545178449032575217684647669960738,2535586541190792238241093783587,2070030404437952947544103751725,4476666847251496850742612987950,252573765106094788093570493781053444144,180786690887054981592196098807461842993,2795589178279578608743152335584827031729545696354209435701,43567507215594198805125342282715191,252573765135816230549585931142220648504,180786690887057399296261342489443831866,252573765106100831984798803976665862206,24502874215652749248897149037776959,2341300876828104719811335405163223560130624,180786690887057399296261375476134842437,32886730854116157514563312765433374896712696565833,21499263328153734357297804206232538791470895180,29856974738307891843248747082846288,329669314529127012267222960764056244305,40161567950068951842328705229721684,334986226631124635566015799560618381397,244597423605431251298329449129104019542,13470597561010530488816491844017154292746227800,22068687851214777970012097658523740,233962301564917945434038904101108486238,180781498580256658232740009300354928737,17525824332698954829484502415052900,244597423595527730689204753130610757734,180786691055414826934773596026428461159,180786691055417244786286724495748370537,233962301555033768375663631139632320619,3169205089899514502266808701036,139864739949,334986226631124635566015735788138664046,140940972143,145237708912,3644650234838908657026756776049,36602663981582066421875,1306811905249702041557340940604628504842357,281815159004971260743622292214492958839,3644650234838908665822849798264,337644682622678749505226878858565652603,147387617404,42269670743487100654289191162679423,29856974738307892383682901658996864,2308629782568823610469485178274284269998209,149531234434,129667010691,146314006660,139865002117,212692057483959033993285391561339703430,29856826167367962444069992996016263,212692057414605377573633345066795798664,18174821778778030903185250628276362,3347527697054309484932488564875,146311647372,281811264772426257750606996552715341966,139864215695,142013272208,3644632100508856551023087980691,142011240596,1287211731688800043706501192404475069912759643485245590,3288099320137791868688260272279,329669314647975301553575518833496035480,3288099321908733349556975440025,1484759985806680735895459857299617038740705919328587931,3268289863133344097525284802716,26854801702185222375792807223038112,47868906886961167018766050741913423851651367800995,304675872088281061843701924,233962301564917945434128989302559871141,212692057929625910616795628322530791648,233962301564951795799709967101868380398,233962301564954213651349200758264303855,6154882267793533346930356730734165266135311712500276597015,2206991148294064896001969964121238533673771585601999573276,224372795199554604014988718014668464040861954128943429745532995176834810351964,3169281252668872079474821173603,165503733912548318768011936215374139753,289791906223162394432705172794662064490,1677031139817766893050037790876274155721067,25962752094399687139706233443357039,212692057335377215059369014069516308849,225985960004859882678661500509356691836,2384825118971202346678136931174883272364421,20528264717921630841987060077302183,14929606600550300934881348075033025,209897900526997877059850313958497551295376584946059915952229732688882386964972,15118111801228816868808443188090170613061315978453313348379852021343418543464723354101,117650714728283445660300809837332140543]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 761126757293953626965800728853121868873850998395073295669922708700847198027182133275412017050172720907327295239063967994527838862036447614223018207449502303072144444565426290977387537420749609103630003054844110882024713735709245225348303519823146858207992319744968849333898286287391115821187280540890344629003039893814209140490275337131457120171160275184880560558338743998152796225582388462982624864099867765129128478472335931243284663258726473683573033481076986848022775719630574443118666661844072199574021202018832010876726948252901339360692170434813125324488290317603429593355860057721615236256117814128568108912125720606977956821394095166641913812636856578194204466961392388347430046078747577099597503820969415835318916298260177941972618563316853249626060921291856707322065500988545364236387521839117938706976669012191810501379691628195515500462835601534677728090534186536482324123323419074013433858144285208705968353494416840310181893163461034743690165218038554381965966315724316263994921525487750968557102326658018686928720427578869060801193195076736739541075436551951976433173622710245098425834571222091330154803631128452947973664784333871683578734745555383864365767187803998924156396314792091791503980830243136928168885901849465685044870109492698186230503032066716431772703407883721925692305956975028383355203860801225693268448389366670594561661704945690493630908535351366268393307853851461868348323143496669553682223155420521177949895229123251590497684784688570528333570257811677652568827013238425099478685369146924907706372321862882687484323290314637741576595681177514517830796453977875460717606622743091303588100430103386850928912709067437219678637166250280788681242387621851599691113580425674090518437002929709859457695877674308352510526234392686860715064597670972972444778705477758812430474667689422631952416366955382395274315410598219029630030319254231333816400475027114285819983758222331272092554221659490920818716395953205402316921164132885323136941029674490785817637672222778647049204864473833925931185509835465341009736943195398328616863910728343365507100291684073450384259419097761334176966877102238969733808069152882349109930578171994982458836481779564715250230425971503251395691851859192349757057961693800635470255119026838131128818042658656479524588628562956876047486270933910337245534349278986652371812250271191949405805489069932348770669451848716748688646508009422066396237633763362814596613682334253616439339010876078988509747149421755974715170417422465443413970115563022889000821020526991003964092759021323558745308327770277656188195140871572397878298183071556778567487257112135339165623457697551842509375186106771126937902977041606372083553252376210125022363962767691228807969143276303171739926431686899951088934445109756120669910579683267969432486648114239492856310239789045095859061411192900972206724008570410038313691730101441000344473456212654918494281160947730520382536978829427910371283134242400610764794805094759471130330142388197102244560071271275220502510113278261914051959522740456501835800437313681695561253590996411783508707512703643967511505690969803027400663280710156421071954041669977789755200845177068545855303332030601260680501483228598063488202023738804430)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [34401264525765547754731697400451633,43162096766047774152942870219264589,2308641084901010426155525582032168899842704,751328401830199965595201289394025873053751355124290194,244597423605431251298635693903765213843,220668398865760987745790957904384791189,43242750948432238402841872903017111,180786690857339584946068513693184037528,1807715528375983369304425462182405211591325,29858083935000943687662457752916674,285803329997958015855437189731939979972,29856945013239396743135804331037386,25962722349988821341376621411570383,244597423605431250413191978365706736338,265862475835286759219624245176182510292,2341300877963929563555027474510490168103637,25962752089563983969351706162402010,25962752089568706389893164498195164,309095864624440290255015109626097094126992086434771838287440708077061589244429178413635865233604436629442148553560798,271179956122054270383555546618413191903,271179956122054274810828167504234025696,4912455596463784758257670165218,25962682735907564155164629111149284,29856945013238511299404873109770981,180786691213871151963536491380830638822,25962603507745050016945417319125736,289791500822561956476607493682885169897,2341300881777161219535163002771723456516842,34887794776707811614253449079100140,25962752089563983807211123655054062,122047429718497046194311240301905140033911867413237,42594189297145527381072347183256311,281815565128544398711162796566763541241,244591987919657472650655796081387279098,4575714140242945341170752361211,4912455596463820795857493037820,244587769029903480873579303445681705727,1916619174338915858696245878534242788872961,29856974723800339286011030179058434,244588337076025290608459886472533021443,1247606454128404943238361185163913220352555050375189754348243787130097871888351758161038533449113544004356,329669314529127012267078770800868201221,200727545010123037155373195676716569350,212692057454248473050364196373801210632,41945152189828673927506035142103817,27099339509208760423651869536490251,1807715528375983369304425462184607456072463,10544766670265815057580245487241964792448763014180277588753,2733473160643470340087429075732,30830530399281991810323858977592087,30830976061325863755319076650914586,291121134486348403863161126539186869019,34400779250852148744550678072136477,200727545010068633427437175704557556511,1229688496190982509553901646919365666127581886397312558069043874322387536918910470597991513502940687078177,30830530399284353119650679734309667,2911758290802529200292499755812,233962301564954213651421278145123488550,2373977959347879584934389398718513078211369,1916619174420104918231852760711298420085546,26611551472501694331934218119287595,29856974723799453788243500499112749,2674044785497858175912212894510,904031575804392245143645056591249485087655456158094128,253903155380969617994779963607809233713,24502874109260193320881697697502003,233962301564917944991317048545599984437,265862475864968302991017218532130722615,26936099741556029352577140663915322,265862475865002157194043504385235358526,380176407275923842260080016913644009504578146004177728,2532101008824184569737058193643295608355790866063711497042980303951869381898633593214958152710462319505683254002868917060,1644360053834124834132871930343372253205317,180786690887057403723516010550748517190,30506011845625926320801136804270919,1807715528375983369304425462182401990366025,281815158995077412869076046160164295498,253903155380969617994779963608614540107,30506011848043778158188776342065998,25962752096817538833002882751959889,42837340469862738669863241236419416,43486615319706200879726026239841114,1227448751448804705344801228549094350995155631471091413566224783795131921862290404141431707409427359437662,1236407730417515922187030997671368128107642213460030011705824740198987089347011047922955217382513787900767,45110475893359959425771834543510370,45434994447018386152554990564086627,138791064420,138792375141,138790015846,138790802279,138791850856,138791981929,138792113002,138792244075,138793685868,41944676733798531495709248820712301,41944914447302065171209562179834734,139867362159,139865789296,139866051441,139867100018,42269195287456958222492404841288563,42269433000960491897992718200410996,145238496117,145239020406,145236661112,145237971833,145238233978,145239806843,1211770538253560075869442108674818111902608722419435361789843961514677201949469183034944493556767830152060,140939400063,140940448640,42593713841115384949275560861864833,142011306882,142013141891,142013207428,142014452613,42918232394773811676058716882441094,143087670151,143087342472,143086883721,143085048714,143084983179,143085179788,143085573005,143086949262,143087014799,143087080336,143087211409,143087276946,43242988661935772078342186262139795,144159773588,144159970197,144158790550,144158528407,144159511449,144160363418,147384472475,147385389980,147386504093,147384996766,147385455519,147386373024,148457952161,148461097890,148458738595,148459656100,148460049317,1238647475159693726396131416041639443240068468386251156208643830726242704403631114379515023476027115541414,149531956135,149531693992,149533725611,149533791148,1247606454128404943239818209074210349498250440946203259380324685703806048702911852649859604848871823479725,150605697966,150605435823,150606222256,1256565433097116160080590954286186997465041632364128352487843743533953039373072401942562043422199972467633,1256565433097116160082047978196484126610737022935141857519924642107661216187632496431383114821958251942834,42270086674409139736314939791774643,43568160889042846643447563874079668,42269611266746657269405941041075125,43163225779453746131677400647472054,43487744333112172858460556668048311,44217594224227918884573400583508920,45191149885203199064922868645237689,43893095480028267547037878207058874,45191169694661974454170502289363899,159523424806761728873311335728447427516,44217831937731452542039522345358269,19148456740462739700920826275926974,45435014256477161523720047385777087,45435034065935641765066899723588544,37191878787283050468289,25963197756440607443559670334100418,904925508575200899024165267495151040088628869895872454339832003010544641533107489342481024594964635554755,972117851174303371555992313446029553132524059081147924661078951088632965457166157748539613029412886385604,26936753373896771997326899487871941,1043789682923993106293830703592656096593922294445626656089986459518076381959527398701372400329046746043334,36672854840490146402280107889759175,26936753365434291260024493385880520,40242806545342526425341583993115593,26936753373896771997313700248064970,32291636424574613711617968346076107,3169281252668908119266956415948,3169281252668872081673844429773,2852329912262680086762054226894,4417277155666058993048671425487,30830500683885788332523516058833872,30830500677841897104213320446415825,3723878398533908730527935632338,3723878398533872701730916668371,3723878398533908756916214698964,5070913132336882697304813867989,3723869935610413541557664486358,3763492480381300689683561190359,3723878398533908756920510714840,2614577723545570838075144279001,3644650234838872628229737812954,2674044787859293618926168249307,3624823851102008771389601289180,216680227991626147812073671582868935645,4912455596463784758257938600926,3941850147122770305940413682655,3307908780684068547398021354464,3307889435804919377075756274657,3307908780684086572792720856034,4991683760158784831759117456355,4991683760158820860556136420324,3723878398533908756920509666277,3248480404358026903089242706918,3248480404358026903088705836007,3347527697054273456135469601768,3684254645279851767947855533033,5031297842006212819711761978346,4991675297235325671585865274347,4991683760158820886948710454252,4991683760158820886948711502829,3288099321908733349558586053614,3288099321908679299764377228271,4912455596463820795851050587120,4912437462133768681051288769521,4892646137688395506226247963634,3446574990340905884941785371635,4595504256057592763350442841076,3684259480983130226464554357749,3090043417567351111140193866742,3169281252668908119269104423927,3644650234838908665829293298680,3644650234838908665829292250105,3307908780684086572791647114234,3307908780684086572792722691067,4595523601084369933857034867708,3248480404358026903089244673021,3248461060364195340917863093246,3248480403177309174984658392063]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 44158827911296686852494081511202223483062425273776395382416368233368103396302199236996017358043325368329491602631416428297086215067705582056622129351224109846440978752489923742939905438908685837466409530440549725697314650262746739344403830118670620349220025145721910478959437892541674811505491769984530647574083870679582808595835527404080306338808353390375765198121521841485216579122338779714095201081700821073359704873166454022438325077529109932969787719136693538382977200125458821937329595139277669625538138619921714508398751689569273861060247502601769875541909734785984637084456132787458453002237310805425558907399500947856985576555165058767731794360726723623230526961640904336378105583507492281881517797086799070570258554507674144743756405803179019159848434968146520091833073580348499418550276546954438926164046705230179238439679892580400868557200819373646572589318224038535040162454474967091172803920206134178993727015409129215893837298076443899295183104800377389397427778136639485752612393498785881123195147677238774458872381141650636416596313893734424593039763016200707541219085498360402740099751113631303087950344436873150460121024673951317967501709210439664007017848512093362488552376688838085676111500057787379515837175958200431179540136839531819704909571685685808786222394798155641752671027746556046018904715473985196795260311005316597352041507898397595754446526673732398928732612069382450342005500626791617644962833775855768148391485869661948258882288860055897759974486411107249486493620046044988562606648127064508846767373189896038688474895870654357338234079155501402000074985545000242572390237537486263375345234414228876992977484897223502177454597321217152038215259014880113919949115874040401827183848481199617980067376385084639435594305670190722286680359434144876856145533102988035007603003113975720567124409303919274447009559463178022372371787592919415196498201498794407456064644362599926182639147912228244638420853021301157414562690296030939960172549805638404762319432452218333745095654057309732650466290834558846228947398341161932592305953327191401455919241010166450930356284620793166835695056877247145141750526073797826767476942575026562051883956647658939382842096237487324227513869014240818092270927537861207634181822410922348581246622444565481099199813468741203166852933610087708766562533826212886153583916408749053859440745061370502188892305429104961096626793447164026025466454772574386171113770264449398065305709769804009283820628186595724681575041993629797619067034405389548840749521679175655882337255612038857359291491339738762831696846998894150009707972604376209856308176796075918377896650904017579107602701693475463315274718100986837945120942692203582104482535448303073397814723166551431004953651797382489466581359718544092619012716194974638500237390274093630831856501225391753810983818275951347699393210692174191414924827152317564279499504231000676018027891080167734054506512431635267087248677123964014079921643413430978475114695012795908789427722549920182043487666509388133429726704798796683269034064475821727304439048475994899713225896859154467340390213510929575052479106735138483703204030036898637880423214261004368195336700453746667689045825732508300849541310313365760483990221463579601257699076346110908067244021093366469557780821111950654122360965066405742367860458446805109201411615586667587405011765037235235835427077314671799950133815566930715448859989359349489524025853516135740103135103250242729707115051993152643997047962239676621195061637166928845137565589231649526392652856798470930142363233685377345801702721637546672234688578011604298015069853205539677681795534764535310529489888124603204637863857092687754621149932105988179753144290847519532936495889222393660008405768290000076819135058228610960865799888235241176674034351045022893697964068897818320397867646598500800216822631684439559065944593001815511940011368170443266336727628650786361076497423099668445220409550194605532238094673669859854292)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [4496476307207549783285583385601,4476647504438383016675817690114,29856826167367962444069992995918851,28559851265248772635984480359683076,25962603507745050016945417319617541,3644649025913053013600563106822,220665883688486002845391156710414390279,281815889647099266063709255949037605897,29856974723800339592255804840252426,29856974723799454148540266781774859,3169272794910591342927906903052,29856974740725743464459209144701965,25962722379003041012127721604518926,40242836246231324739633639013782543,3307929330356966659838521578512,220668399459958907385740074008964404241,41216391921713714539212265485669394,34401264525766285732600836907078675,220665883688486002845391156707193164820,29858083935000943687647064321692693,40891873368057206489992163032306710,40891873368057206489992155247580183,233962301555043439782256570371100021784,28559851265248772581947881634042905,181245115454917082018488752111769658049384592708635,1287202962678927056298359362745851655836206944544625692,265862475865004575045682733644121642014,999812544253998590460794385441513639343217746919920672,26936753373896771997313703469290530,233962301564954213651403246153889748004,3307948677597569300769808782374,29856964820279139505146324918506536,2308633109533045621389528261846635585475625,30506011845625926320801142173078573,353584789282056866021444330250694628399,285803330275256584802972368094839116849,26936753373896771997313699174061108,666203901915185218680029437335069074297689987163167823870658014421693812507622967240891405630869356265041940696896568,25513157721147634890832986995585722050992880147189117816738878,91714892801540740355956259979051239932860737852482,29856974723800339718400574065513540,2814898823222011153470953464510555282019398,372203474579307724337596985681841820744,3248595254672217664877708317769,3248592836820578435619358970954,29856974733472188510733840984478797,29856974733472188510733840178254927,212690516020836410021178806148493481040,353584951541336113086410922290035364946,26611719851689850257485671195481171,1227449298895627424238899806893188134543410991115729486724265744352683291558881874395842345533926421926996,27098557110553816461373319267161174,40242836246231324739699610249237592,25962752094399687247816819930993753,233962301564954213651421258353375974492,106066052055253374378616006709090222466923001871917217854329950,285799435537612702230394078295844394079,1677031144686099795064038543006562897466465,25962752094399687139712835882325090,26773880095735248403402004212552803,10544838505996790911257796658915108377841251429427411424357,26936159168723281982628836965651562,26611551471292768566371595600467052,233962301564917944105729211220783797358,233962301564917945138872997732151694448,10544838505996790878585371873455051089480949450164382471281,26936109651121710621469840138179700,26611383109028836191610010159289463,8141604095638547892120304075643675190909192072249525736573,1256565433097116160080590954286186997465041632364300003962869013147509508812453992223813192999853843649663,2068999877609126981555367684919829447742592,26854563988681688700292493863916673,22068687921332918247471179847046274,1916619174419807806578237947275339799303300,265862475865002155865607695309296112773,281816538684205374434173162794622653576,1238647475159693726396131416041639443240068468386422807683669100339799173843012704660766173053680986723466,2308629786381926529147720057935600102413453,281815159004974888111430989679873496206,233962301564954213651331188558778078351,372204042546194121397460360335843202193,372203474559489802933572223882201470102,4991680133381362016668612301976,265862476172013705378482625205320029337,751327671079381300143742187551609514912241527158019226,1481023850745019875295676635358312045745307,269408099156990343750078204944663368059641247310124188,3666789717468756055520180534594975302442822852179804280407148453794976,353595011675925481313622101479824364706,47489730822237565450709589855320293242477733425583309436134607643176473770,233962301564946960096377471987784619180,233962301564917944548577176378059789485,212690516020836418285482280756957942958,281816538773396295365715393560767108272,70713415545545460784008519118240854196401973908633625456546999,27098388734991847698855393933857977,3248480404210543035688134415548,180786690857339584945564070951157765309,22068687851214777970012093631698110,5716005690453829319751669583890992020991286702870328944601574228399296,3248480403915305045320213468354,1916619174419807806577795081300183672394947,233962301564917945138872986736766784708,348928272010818129802198241841128772806,200727545010089187232423986059018802375,25962128096456232452716146101064904,30830530399283615249898732911465673,30830530399283615051696364278158538,40242836246231324307301269463536843,30830520495764334128664042811561165,40891843652659379770786331343197390,40242806545342526317200218160272592,40891804034950016725963358953182417,40242806545342526317202417183528147,26611393006504373730557868005102804,11330096293040006539402480719477573655202960598,3248480404358008888690196354264,291120890849837898483242083660603266265,156864157617870762744337563727712851162,150108459007688294623279009633711629165964585741859444219744187041791028849654920481687119690662515932,245263012109722632767888566563999061216,446096283949101959950210275,271182714529760371142984030935738750181,1851276988902834225634026231959291540673766,52093929536524157818090,1211811549838791280485598579979282868249312712128662598557940603957736260417484701051238944888945725510891,233962301257902770029004739477327877359,1256565433097116160082047978196484126610741959247897501803126788099482747742461010206247847643990533969137,244588336937369965121498335071832544499,26449272401930184010181749831210228,236968727547448260767086522290024252662352056466834517009813837049,28559851264039846780347651235779835,233962301555014424824607943539160552703,289791500574969112473386983034631886081,446104400660633770826765570,343615741612568149783125404800753407236,159521477319078196647846131822777865479,289791500535351403996074101564446774537,16588297041731555581231911882717764111850055917771961346848272019224398524029667109049243441141007,26611551483382321910427464744834320,16588297033276210585309783344414928012652594068497513642786266724373806295895014058944382160180499,233962301564917944400877120798183134484,28559851264043978941085557385893143,180786690877151461277913056608269047065,337644682622696886934710375181049500955,2308629782487614741473922008970908514129181,3307889435804919377075757356319,25962128096455789640779783964759329,285803329829580036330057194135986017571,40891873363220765341772897511544100,35537218114064400044272287634527526,29856945013239396436858044321010983,25962752096817538851017280993006890,212686865177196978851373818865549481259,200727545634048443732645679314963469613,3644650234838908665820970751279,25962752096817538850997489246410033,157129178440825475785569305188822543174088672089395,281811264772427466086040704641112741173,281815889647099266063709260354600310070,3723877189608053087101741962554,134472423808343525672186717381100637300792832267579,309094361428733469625918780118965491139704392175335341761544592180543799745451744249675739479119039241380002827179325,30830530399283615249872344632399166,1287202962679106736687261877917840783126101621098419523,26936109645077081469344695127151940,265862475865004573717246933364547753285,271175493397689143943090824959410083143,3723878398533908730527935534410,3644650234838872628229469377868,35375028196935940409237765856302416,99640555960142467707425384228095964559872417039984628969248082,127415732778807752233133630809650402416250280083694660167234675234139777656853043263121905936052098387,312388539069637331913081823360327554390,34401264526974473574346300805322071,29856974740725743986867969826723160,350936555684355638941192705867319154010,116932263533857540553524040141639520911905914099038,25962742176372263093350481607529823,27098557110553226165562959485932896,4991680133381109777697224824163,26936099727048771907200412662764901,29856974740725743986942745207379302,354245183993957794326849152608494523754,180789044280397931634582743388680099180,24502874167286566609022247913330030,289791906767859638938543304787067802992,25962742176372263093370273354126705,212690516020836410021178788556307436914,40891873363220765341737700790408564,35537247862103076625400500556862838,22124680539817591831485038769703506774580434295,25962752096817538760938691644265849,271182714549567412066571908728794912123,153389335094862812509837762974388061213994339888199262874382842951405958348453984366522389456197096829,84329853001461163046420503086336343534373861231956590493988624456463863802818305481112900626602976262367251371391,212690516010925636152086164764332397952,170823972389148109520829347022620759428,29856826167367962137818615895332230,30830520495764333570149508827223431,84329853001456514671350566088581400502740761816750490837231268097002842087782311584354103954589045519286523762058,2308629782568744379888528690664498496017804,281816538684202956582497904731738084749,265862476172014913714006429475520648591,227315350279731086245170045999448266129,34401264526974473574346300804339090,180786691055417244786286724494137726355,29856826160113374148393130110915988,233962301564917944991317048532981880215,2703702151933648721566110946712,281816538773396295365715393568820172187,14585809187100357383054498507878794146311936896744864711760140702814660584272214030563630456608158,1756049853818697761575923489126634169510965784135227828411915878791257105979016106997962610082,281815159470450015765156589337761289635,116206072773551609795505225113388498002990459563002677006854681222102185021308940985871869477497443749,25962752021862366931282220647486887,30506011840789780320504644432991656,29856964820279730161315023364265386,233962301555033768375591571344690517419,233962301555033768375573541551139198380,271180037271499730046202059476307809709,2308629782568754283408842757536114598483374,29857420400348812579478538015905199,233962301564954213651421278145392121264,28315135193648142646317009315632561,22068687851210498055109441380160947,233962301555048275485498989095393695156,233962301564954213651187057966533350837,40891873363218994166107038874834358,30506011845625926320820924791428536,291118375831047045676109500998177461690,271179956122054274515806374113321948604,30994037522091017587401644041541054,269412849394183482057630422354510742272736904391792064,233962301555033768375663628940072195521,37731245291593440916196378970791334038314087183232776776596598333624070889931229223821998743527143189936034911682,29856945022911246021895213595137475,253903155390880393487528398838243988934,233962301564954213651349200745378911687,252563623901301424001135972225541379528,4991683760158820860555331114442,2079974648880942740413629626335090896770507,200727545010068635050768679594825553356,904040344814216246511890287541567807235314452946589133,281815158975264327168581900466495165903,29856974723800044570442618959861200,3169272790188170816862733473234,289792230989302851790598324310127547859,271179956122054274515680266722927711700,212690516020814649356425727430185981397,1287211729547928504647561370817046115738516938911126999,281811021314183953288591506789509633496,34401264523347253393620483181909466,281815158975264327168581929058360890844,2896650335486922270927977336381814061733341,351586728002387961548005855961689462239,281815889647099267244372945263656179168,10055260171868608146184611482134156317963881106395335899992034782331840902283366249074520872617649415865341410,30506011840787713996911622384948707,16415090826825781324099216635502869290706048488,30830530399281401352353118770599402,25962722349988821341376621411341803,265865153450081387399248813215248291310,271182714549567412066698020513477563888,34888101777375073651259213396514289,265862394705648344612942549387177367029,2943916169519694873247561717574021342166095351,309095864624440290255015109626097094126992086434812289726375437607163792397888904444855350546252074807589097040877048,34887487749443295939819111531877881,27098557110554702031189645816436218,281815158995077412426246040418568639995,265862475835275876673440246468148991485,33103002145452433817909320525551103]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 7592238856610605344811317758442749677797659328044074618049145032720408430823798393433402601608920008071858488131733211616589319761036649311403886608197074077758308108591783152311450613004322707472746534265155985926014152238046234906407471319502283840098585603060691322639165021945544272529068794792398557976448019016797366785162705775955215794811436593835589469378221008817255069517760809291246231646575687048517929828132763358547300697482017280236415708240930486921910316731387227315213363803080072341904379558332267578024847255584739799468508741268935033857079621827172626639242258519271639573377965079615690704603781216964176318165939414038452658628109052739263572605783505375074773223898140689341539206375460903457538004086363626735097593675244985965815837279878041736016292920978273473403438566582932173102036943797622588049718501264432887316695963837689673071255575945402202098762345708103758564167751116654578194097215280731546413563517887944598447354149392842682183423282455947841477167130655761167401355432325778262562000208812784822762411714744245435059249624366498365804336322421047531430297361199979915974255098164486264958326038378559802277877027947334656009274208354786346258928856448713981910697076412630552265516950970182776069139293847685741758560816903279576193648580330951281797535513394472051491618831972895583770463249197953442540685991914128723027306004861007196493026191745102693979519378793167616034147298519290784531155290226866521738502870281294214727163482693214465286992930516214434138075025768422976592767077862810588603581912777923203778173772216710795177180552700092359413085740725753354074777880545780040709129320783578792485363361987137100145427230864602683160976454695888820683013627828383454736402399988893909853842999541283344217948246913170952964600951910993747506025843633797257462505304063856100392433568517390538029537068853225281961679341091365622802072505523819231511827813378312482068884373141587583857493297423343555446992168174488301377219306097761369244768872901611973537803963591602811658839256900629627088363407032152490341624304634792935381232736251793776999336838682315426737038053844445585317441907744913621926922973815978804839627128579943484144580104312355996350799954309732160460546267313099097453561047715974159629239236081079855710570448964494719537021866743552940017151070602270073149959775378633099362391767260718640897894902766750037981735564853030350891348324138810380580522141323824976665558288966891624318244623147333392006330844188998650031173278922606441408708853717996026788377251989422108096258137781007460755465135441427190296494720998620074181561023907416533858402397204992418322979140218741640213116135782317906177074163149959329203292056007415779974228386906215867399527630807053893288110941330242714603218678651996439716081917851960253957886531265991506447627008621489658153304919500920516148911859382981843278075268720079641878327155546380395024422933506699369190617820838574787344453500280180185565753056778748828783209328969981995731272158603316259837836073682341961401835554028732969126712720276628567615737185455101363351104508947495376977573762449731702158151193174982415960795136861083629960867681376921994740107220062118787088487812126112273549369559876980886082506801193466631310164051546031779416036840549001401810087255808893585260052571053444015552864989060133780360318939681621720122664709771301573606795289070724309013276294225622364392781629434707896644801786231321734072743418798475377831050985430268915722689851680321826982264500497374310420836146613678925201300415455606601481976973208395308527279201526083805795131141754247172071169863420657832848854561010841723839873514251515341075179077583137768197979383798095269893485118045660872394704754105758817009108597139649163112187033051270140736114581376171013746157361241101519156820562765404137429061725104379444373762919337394982314010766689645385435213427080007310453833352293276894144133326137624961186846047202842127013431126026103953010209210926354525533091510923536534959614617848786)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [281811183563557262187635827371307963904,33103021987555305858152680596968963,3169280052597579674625787074061,40242806545342526317200217354835470,212690516010925636151978058582066206223,30505942510100885079679265815664144,28559851227771334232054041977853457,10544838510016188251533900306310942291436749129148376815128,285803573386873259675482277098955413017,25962762000337853134059480454010394,351586728002387962581041538487933834780,30506011848043777960030401059362335,180786691055414826935007816193742738980,5568291553706675194336338368177337040846045249729756636536299431155693108069476509755958543783113303102070529352429311528,200727545178482882498184913062997464617,29856974740725743986883362989512234,2177924133907869592566920800272141586535982,22068687892318255800852101250422319,54455112777958980425264,2024938602694849924963358319996672086769792538634894250740456358472552910866997135632414905905,27422946905149826026989546490664499,19148456740462739592814643741038132,21905774882800077508576728058009141,32291636405231357677767748917237302,36835133924361464179374987161998903,26936753379942138965160792841164346,26936753379942138965160789619938875,25963197755239945819331059543709245,3644646608061449760358647895614,25963197755239945819309065552827968,3644649025913052998207131883073,3723874771756197649870732564035,32453915507237153225034192329905732,5308427139790646515001352918598,5546268806876909395149768037959,5546266388730122256313482352200,5318301638800411886760642352713,5159845313771883211573554452042,5397655544949697129464526444107,5516497788721093635854842369612,5358043881839388128300522247757,5516500206867916803487610148430,5397684562711358952885683885647,28559851265248772473837299709253201,28559851265248772599960081120138834,3248480405686318590380841637459,28559851265248772509870494774728276,34400779244806634040597222914266709,29856974740725743968868964479964759,29856974740725743986867969558222424,28559851264042208053658877703493209,281816538684263403906550347521252922970,3723874771756197669658719721051,281816538684205374286563181407927277149,29856964820279730161315023095764574,265862475855098636879760462186579236447,19473074317231656356605387662169696,265862475855098635551324661907005347425,35374988619123491063346348387079778,265862476172011286936547585587996530275,22068687872975737888951016173573732,2003795266946496588841817638312256127669861,10293784032579950653317198913237990764468031180402292225665811939399032575596906341896528930449446461121861223,12163153803728328577566575223156245673369756920245986268776,81323718495506008139652030924691049107699888154147841402725935654903116172966515694924254069372824599061579535978,1287211731689061386545984753071077159515751818330379883,993848156205877428237179536917616913653569662451258988,32886730854124797821054468377034102546341315057261,32887310717063413337113088666322112093838343509615,87588128273402520507124119655136813270384987553759181552391794,447606166683197760683615782468577704922341420401486074406953391731,1780494285534711594611144837387546707443583404859219063419549564183509681576176147472163378804,1731605422102683928540702140865721631578348163411236593404282193399004530381856066523761841781,27422946905149825990960749471700599,26773830569670458164952863059580536,3644641772358171295239509677689,3169280052007283877461758482043,135576196738,81325057898697746341414811644093905526473313348101515678902198406785318135926151370052166960207840912462527436420,233962301564937288689874613543615075973,25962752096817538832985289760183943,350926495242691863256592653627729188489,43893095500583696027472894103885451,9266296647968023546178553397199624181891754859155245524875012678331976091115368389084488604725367072817780364,10544838505995675841330097640283221506023319266025803093646,117856573072,3644649025912530536666133599890,25962128096456084878763556424652439,33103021952493062383989320865027737,28559851264042208053654481267594908,26611551472500956498200064340235937,30506011840789337598651277476894371,281815159450642974103518793608595773093,84332000103642116662403146214180593331227036007507508513045806235209458724030640403577526718257688033167421839015,30506011840787713942842038577436330,271180036964461581656322210144965105326,1481023850745346749501718801246537436632752,30506011848043777960028198278010545,3723878398533908756912188167859,366248146200806391344508989826184452950633307143387277122170031283107488479192146941565868202300099425491069474755001892055652024,87588128090819312850985819501747450041106151140857559750448825,244591987919657472651088220817162933946,40891873368057206489985558176896704,40242806545342526425350395924059841,218001829662727834747757170540064904898,65887010150625506511631089732596156705984235308453672570164933,271179956122054274810954279288916678343,2177945404801116451703865372547618703939274,2896563935017990779398043879188531699062475,4595504256057592754539315238604,4595523601084369933855957096141,36672844918835354475021980060260046,36672854840489556052283616873846479,26936753379942138965162995085645520,1053712003611705592288799963523620009300319538963027665,281815159004974887521045105129060308692,180786691213895330036846605238414874326,1481004571746467187767210688394810408146647,30506011848043777960030401059264216,26936278024267008336379222115620570,1595471651057511637145781069908116348316134054427727579,26936436480592036955133001238615772,350924061353539424318362089001740211934,84329853001456514671350566088520677278471285406811243435556972973397786887324484767654076835921746064426102003423,3169272794910591327533938546401,271179956122054274811332581657615800035,329668097554835392978500526735466338020,312388539307329073158672848823694071529,29856974723800044570458016686970602,2923770571688446628979705273270462346237675,29856964829951874786137994779203310,353584464634741726735062828236680894193,354247131343001714000621606652441073395,94768633588,2901992500205506567318049298394829180704501,271180036964486970131641859677476361974,3496097431895658550305350358775,26611551483382469574447648922146552,23773814068625296102186661914524421141567903489,84329853001461162746026954306403975501449627409907554455561979341477987090015312279128133674722705008000367695619,281815158925743098229357954644571330308,233962301555014423791446169010584721158,1921986594551649649267268345641602916652809,291121134486348403715443065359309674250,33103358707245695955364507380619019,4991683760158784831759117424397,25962742118342052648240021454493455,3169280052597579674625787303697,26611551472500808888218682208196372,3644646608061215570974169536278,40080557174451183692190109838808855,40288013329350044784417,2308629782568823608051042648757317378774818,281815158995071367797147947480680503077,369545748764389562217864992091783894831,252563623901301424001135972223662069552,18824324433768419273541641257097009,446104105512724192085251890,45191149905757299415808976963671859,27098557114181036642074975015212852,149835119494095144560412571368659704851927117864647459040000734508368870807972074381184836677132195637,22068687843956943137421666868926266,10293784027931575583380201158294959131368615979240555260146554051593029105574558987723458605627014555665274683,3179183572912907672899575453504,26043871829302538359198280382486338,47371563053654512604995,14117824871366348321472746102396740,281815889647119818983306393956136523593,33103031854804450847416890883315534,89890825980938897882577792926749163330785217091408,7798457533734377778758569135407302036216144245007689857977371263090907195652172510796188857310017768017467220,1256565433097116160080590954286186997532453017966008522383983161262033249807093016596382652540424103761751,281815158995067740428888890052562917210,29938936276057447151195979118974811,244591987919657472650655767493279586140,200727545178449033017939542416699201373,16415090826825213277970147000060749493430130528,44541984052677983956524303715145569,180786690877116401986188172019386980197,2703769857682865580741826778987,426754503997075399563646828,5085179765047258916011428637939731476847335278,5538024655332063811801504745303006281617283008075068942257228127425186081948658847984529848835863743454392490211919632241,16458891953818143569227199245740157480716048242,3307929332865723853856846681973,133427599222,3268295909090913988742438033271,3763488853013203693685460866937,11195665625187754118371030811754408379378931578,3248457433439234608620227499899,28559851264043978941072362708146045,3288099322646693184499247093630,3723874771756449818464516478847,29856974723800044570442618154555264,28559851261625537006028346532829058,34888131550802225155689387042215811,380175675588462988768275641928414807704264011692480389,1053712003611705592291315170503120633263531596153526150,134472423808343525672186717381100619281996276275080,1101580559825538052688241634982946502166177450197292937,5528167997971104023804396381890947135620548244289855015178675442548909923964103056207662710971270241505728073750974404490,1666420270859980373780111878836621530424701174813926633383925699019664328789429291925893126028,135891329296598717114961494869624635416778672672709705879619609902863346158433032204529654983739676557,148883677931155638797698606565929523086,1229688496190982509553901654339106407431377305951699612244696593351636402963683390761013595093118631384975,4418377245451454102566310932709433808124284635238944414474519403446902454421547770560996983116948905590262240671122429840,28559851264043388645262002928752530,7847191370705805084412167605471063278983154255849974929299,25962742186043669632255315518953384,15746111981151217004351306873393275298763610026,426761587546799704031467436,26694028038038880557350242817054639,757356002188401279732331592735257300405439771015944116,220665883638975654828929671084488693685,220665883629064880959728941110247462838,290175255597014604755015607,359575483595642867276218485981545142200,26611719850481367213785215750379449,980554908393378670689491457980,271179956122050645967460099145922779070,271179956122053063819099328404272191423,3496198979155406643385023731650,122050016572272969576960012746510266573359180879813,271844407573464186166708255270979114951,81849667535685986160247000994390117360796541491146,10348705576728337486234705991616434048685316046,6179716499684635618742516073676149227815856116195845740496,154929522322541468982087363342101755881785834870737,154207648707907483289269317788803274707,2024938602694849924963358360443176917915678310222178020081946592472942811273352236423362746330,1023782637246374174374468139226923248000974142375565277,249905167909731594173447424219434096606,271180037271498519054347108591663323103,25962742186043669560208717403035616,26936109643867417779956117622101986,3763488853012987520906568308708,26773830569671196034715811441645541,282480259840127418054408643319870986217,282476365548146784884781573071802144746,66690969631197032296141588486259545276733544048763995127125999,343613469487408930241038062815040083953,1069699889406013868998261839860,343615579006593158382684746884321712117,200727545178449032575235703445299697654,20447045878908191852312442534664184,5457522663486099114187195745415120102482831569388687969618056826470190465439853609099219565230176193539009590208749475834,1211837796847488676628691131532685801554089864054382881532978323242316766245139570789670926453944440952827,106066052055253374378616006709414770746860620748134792890226684,1559562561180688010719220012145944457417380321639274495]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 195166373493467693459749796357888660165990123648706436944999905234810408600020958474191460726549642349637183898520476775131064723660288777991858612623758688034816391403720680751164467128600421051836153270764198982253225478123638208284996504053615864347508150179582270381744039130518456204316420274651143038619888041646226973326832746096156838856330113562008047877577788044392274690210607483645540925271135847136647149928910336246596007590788386548884534139469432822832328510714619999515084502089482201356666282532120522864428468458832938080290493631310213310984457940926660365304869915092887343733590869170285659991795412027968541464605048332733947007940660004940364133203928826464206848124518274915860165556919078230136836324344403518909444089776811642415057148374622215517144125553491927890617414471018855045173934625060128560624198498446680146464906970079883560304782099516987852586701618209770470024250589678990015605524850359873376057900033340181206382657092536539304385815950167394735080075497834991068567060717822468733765645049715821572633984451284259724722986282061457315180671879276762517591508253398219222226524629010177455382364389673655991301060912417386039712250122523235750145948050926688986750196076624129087966230909756395917971937236880510111434368076866829831756572859365031115235201046966092095070848504683038910806197814890941920588130570366874413950656101351054491087153596634222649757458765491818766451831256432481931678514055901513801413822741055759789858842005607457704577653303113473592425125207366126454895682389833234904391810241361703244630288106732772063797173034681833119623616841263010960112176246685508536871281922098449221747227199878325661133004227895111761535319208654618582573676922569016853263492291781256019736825559537129234970073325508281348448581245857223615605084641565835280171203997459397539682853609373912097832205191980147193537396436196873637095033697747904323232360288872346901882700252696763985899960628508045206300475341134398438714186310526471750946435950962579541897197521830357077507226354072281611841119377504087179649387795755140072893017980642440342395497131184060087585872174377922580262116289402607378260886429483201551296220553941782355904392417086803300950381921703813459053122351032889682764233458712031549451452078393474315406700646791374620778014832861924027600601799983400162031720049994518792451944298933690145966252669237852563674447222848997917558858935782370025517122303274376042181910389723565008052833049042598546815014055230721418962590397675056625391196018811352318377596791486777842290649738525927923914992089565337445430478429969663046458364734747971222214740791327212563794804594915677900252917810049244123694195881113591516236368205382029660954094014222164710523694209524460926354097137229220962727814751737882516373705603863206566500101037622508616853123514170589254133228725127341703355226628114485998003871786449570467195639280467195904221951379758979102673948043956570505036155409065606321751804759009402149911467646499165833932695392192266870201870384881604243444570753935150305784680266073725797390317563234307277889495647744758863196963410935083054816570231545518638499826391231429744092717475619824447198602367962139289506538506326861607249900311475518429449480435533856693521968472562119728376612998671955751801959967159028926625065170384070942573078181370955440010843823120639175681867981151126964722238561520572930167923336825310599858315866356497579610892596277463344356992358166696447463002839044850849471121406559644768444095044982873898059021259907072325677680645442550985056054895858397143501921309372217363206836946838546628475097638690576808577338382813434720379783283939561350162808747259018436818576658425049793316219068608688724922554048226496861243642917737436009515077767422936622997150903860114850310912260962832715910620040442369086831813236270187929752120128995150419398937550768486760855709697199649134633997653471027649747942770839809029003533514798759059252322608268381812279447985460311110264491671528734431737600596386478564099826664216456761068424382267962)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [9991414494102374362094068463009369012697045003,1263269723478252736305736093455941511682060,26936278010966315509361283783071758,370205900027974678770231356408006350863,30506011848043777960050192268564496,1796763348301050979183616621874892530358289,4287247368529148071766679807953698596374040384971774109882039054344334834820343036464819695961554439931923880603340085271,13470597561010530459162751004985725625084090392,159526183283815438914518523382678689818,330332467688374718072334730655377561627,10147000116508211006637108560235346019432111194086103634579436973891068416646714075860786719656996908721870878,103856217867581424522463737713902342651320371877544287969548320,271179956122053063819099328406688110625,135891329296598717114857745157447090279650050437483152084219620905363936672499338616202594004991318050,282478231539745929082918361568576804901,10348765465759652496771074175755798256985315366,8018633400869424643862266769395009338372898884137938751750954530940003987636600173971809502370800271599179815,271180037271498519054347108594079242280,30506011845625926320794541882087465,289791501119667565757524818067067639851,25962752021862662169265993107380268,28559851265248772635991076624144430,1677031139817756985902503183017230333515823,30831689114788491990253233103575088,233962301535236399153582388585734084661,1916619181235460047991614061899525712255030,233962301555014424824607952337401550903,40242836260739172444785331632642123,2015865205591647052364411136091317628068429446899275917414993097274631425255119054,2532121943394889262302038056139572705115734394244145205781074087812227445046729391411059949309504717360484110532828305617,25962742118342347886217193354467539,212690516020836410021160787351937489108,1676351158447707014733127633763733895507530537201899734,447606166437992490392351740450328299844841674001001433064397707481,36663600013810268202193022739620569511224959097976106096450075137488820444,8378019454101313134518525310517866584644296189579275789653440358143428151113604721800759094647005,212686783750385253642010752775200610529,128626952999618272787523561836642186912851334895845,3169243775968500065764688533735,289791906777763158809924318839562705130,15239587899784147645448563250831510451708229946793724936868796696664714564207640680734,3307908780684068553995091122465,3248459852176353591022632311075,233962301555014424234150003593870055716,2177945404801116462586411520497713007827238,28559851256786291736534893338335529,25962742157029450015573799938824490,3383868274427858768818970582331787033311288546339581888394803757193552,27098388731364037204315770187913553,27423036036831769076487460338374995,356243407552692432836389369606797597013,26611719850481367339888204340009303,200728275761249002707384825279825779033,25962742157029449979536206826608987,4745496987225780777079217940127560882214379240676041065312107825830238,233962301564951795799818077683256170848,233962301564917945434092967101806713185,233962301564917944548541147577282632034,28559851265248772581945682073786724,25962752060549764190503218990455142,281815158975264327168581900465689860455,233962301555014424086594065402703124840,37731428787163121369016323558535718620752232506656056539692075113255009574613032176216904768162353886154111162729,1017796326450663813898155357799849828476367701811501420,26936753373896624423361110571653486,58310428936445423040154049608007468084591563497910186502351066922830076273,180786690857339584946068513693184006514,233962301535207383605547890398465104243,44945903644966468406768773568964820125790593194356,21371373725824522494926580266962631133649178872356023410763487682337571782849751783803,244591987771101040273813874835413440898,33103358709663842742498945082857859,167492788663292395139384021668213463429,1053712734362524211881893230594688601866209169718581640,25962742157029449979516414812232073,4745496987225780777079217940143894435826584286922283046468832699980170,85175122085617723784204870471532909046140630392380675476167053,26936109630568790988305223232166286,22068687848796336359231651895089551,29856964820279729855037263354239376,233962301555033768375573552548135999889,28559851264042208053669874430384533,11240931419214543050377778482216664993595922838,11240838829844005601466082011698819913825393047,25963197756447100751516811624716757,2308629782487614741473922008990699723430358,281811183622982011441178835392545429975,1484751216127785373920747068845963134423286490103028186,29856964820279729837040461594139101,227993396227017413817590097030895822259691355623707358443134004941667581401566,244591987919674398055266631612733233632,43486684641930401233451228752943586,13070103765463135331502226614322835946057890073998031690212,43162166088271974506668072732367333,19263488862230407419927499096389137236172722570956451915587948517395274042669389126650600385315299867897527579913601094064621950607661549,25962603507745049944881226211432950,167501551258524934151941392132639824376,50624237565416534988738697657162154858991248486775203193428477,1292750860989731691245882184374728611518365680309811672788789648797920725852875932949603955486827033983801882064350581203113633200795443093674495]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1088967617092636435457581154801411296712533102259407154569655335644845874390035886459820342945988985349199482723039668380318660993855389942123740742119758462225792392812049553255500022787639353467887442413554431234953679066909566270989424469373427169864426548123760939097013140999212806633413752622038934525647541896362784274449848214240704376449306147823590917849748913829304960239540027125811013616978918596737846179630093439645905857694376217276230203223230137236801459832338460502657197474330759359009496114023003297252550065776621428837530021787782766671926096170521553374774770440443730804354449567979339917475365774167788072993468543738704706789823984633020518221589881406653566619481755892404506944478474571922071702128774712025370832538567498187264147897429061478348064582858332571268838270260979367801319940671238532546936153813928023876528018919966004322582141044587339389418775111293595213746682846547235608021441269380427183862354323285148980399980130285703585426833980494412026296397600145340871457638731621023517845197935744711606568964613983666786710046946482114166847505292021987655015997441156694240630809327612947822744794460821065755220549203378041164954750464311249991279147132810761181737433431176472099551703397034893182424045462256722918026202490712912467984882163067065915133184030918024838056776977423661401989368943825020311662639909503707760526230195093661431835986171699747144316743482912707047486510453744230824099505171628116812008694241338568631516979866651104442367859422762776977828235975665820540671268387732347314269891461934527340875600206321486173187326573238032287590666319436996708315522141623266323126300282843767840599735195489704284434461702880224032350972536325983939508377318892815156978954711786210921696950717322248080022681592359569424942373814632125598910597409999623463727271447544117516963414666341712881235142340045195233611164386370263268104810634135050545932832741083992213245137586217092115948940671226425597990607281595600260295329935831750316912314402863359151131947866918492342599514629843433012117852977322047486236584220167656730541148857713072166689376191479249274662409129391042901019555595993924250987994998667105907561884777947029795669680544907053644840194657371040088915944238509542111721023614373796776036923800017165490634540521131395907495753952014413374422921418312226143412952053797306193087103788257404271424330945646100335104251090634909703293563847970049723043874281026532944818004099813827634717351387652649007221808520039986285927302550776164436984932002085205124325388757893078678959923693038353770447373334976060086997111127706817566391005183029987247883376599258529549805346073575597526249579112590720285791524580654964633942959377375196553890545242208386745830259512570876032230981794923066080828567925788276459670662241493136396175517573054373127918932138640478795176127164675902647900470511235969268796753131223250588739801791838133070761105578339649145085801902018837172128544175122689426106568755157931762522986670587472591440631632316201437808862578748723613631629953931823327489022015997760055795736819916264968589757011101056509662383988060002036646353177956928073869883864766520580833376101108764348289372947949149121539857985981980)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [32453915510861569230414072198470161,28559851265248772509883690526349843,1256565433097116160080590954286186997465041632364300003962869013147509508812453992223813192999853843651093,233962301564954213651403263746077137434,4991675297235109457012913379868,30994037522091017821628415673834014,353584464723875827563219691251489118751,220665883688493256400344882080453663264,233962301564954213651349196348943276578,200727545634010967032489831789606672932,121319354978374359577964099074269142554329829448230,29856964820278106541585164924262953,5268819102129108300886286178858,180786691055414826935007816193742936620,1484759985806724294032754984299776886028665622594067017,180786690857339584946068480707029899880,46825518616197769787405677231235006635960620501555098592421988085984074422,1026790974290951742691819932676076787854531117909573610726217859114708198738877388147233233594,22068687892321207279888501615794876,29856964820278696837386727805328062,579284300198148260720368032480215871863141414602268146634802174658,1484759985806680731905747628988131621336072186959764163,2608810269265688781118967317744457423132746733817864549264316566679858344934611652,26936258217225494326579274665302726,13384316479394845461707298798158409562913912044482397061669155370589320384534925040281648569096904,44708025659278123943421507273668489249235942032181561344589888735785676366658571751289675486938853081981005566673059896728265,30830530399281401442425111318010570,13384316479394845461707298798158409562914083695957422331282711840028701974816176189859302440278732,30830530399283615249898735058950862,13560215024860265596188939523917749492646130808865761532627,43893491632933786918156010427718359,60127295983913889598934448265267547198032698643001375159965443050285991611487980452555211757728942224608252238552,29856905399157844463046439606852315,180786690887019920381739585985157634780,233962301564954213651421278145123621597,3268310416200443119517873314527,1023782637470007749238303405431001148991433017665886944,2177973983284185192088931905767614252423907,3248500954916242623680628398821,10073995641831812835977959593528621391888597034474632147412158309691912300685618831416749221332911376409139942,579284300198148260720368032480215871863141414602268146636144351975,75761562347989390625514042081636211564006074365962766936480245905622091361793726256222061645354015794403760773871,233962301555014422905876326294680804080,289791501119667565757524826864502840050,353595011656118440685056017081438378739,379785911385661892402445245499241748762092450569357684296130549273893081330538697392734687666105717953962998188931600458019085047,2351395859370852429713021154040013503992504388016412921678579125745728024995264462317899541450921225737549399111899862692873671645946,289791906470745565996116862691509181181,3248480405686282557185776163582,26936278010965872715395334322428671,271180036964472463021806510518880180992,26611551483382321892399853842045700,25962682697221200165817739172125447,1916619174420104952083103929555010114067208,281816538684260986054893112661829229321,281811264772426257750606972362654227211,1022707452043005213153306354456337348089602777841593011151796970677707236061682729467410652013,26936109651122743585088175274859374,233962301535236399153384214796618799986,40242806545342526425341584798554996,28559851305147899529860511980493685,25962603507745049890820435007544183,29856974740725743986936139547646840,418008982885233321823160208108103839690483060196945996820674780034,46606696295339828466060909933433149735123676151320691467623316,1227448751448804705342676338096537798022063598536511808185876979599798215901639530600095782871368242142101,65538338094624801356012170481538363920606709762759176479089891391480697181187788051478174043666802271320283388822,999812545012223927210835572253728060613262038123256727,8378056125722605512704756677835891795870301436024360393986397984280501222351860782926448375733144,233962301564954217783582022648610593689,3464734948784908637489505811162171591611739463220934148805759989193647,316485093510084754614832565541405441698391256334903764821021355338411087137786985658681064498156760892631020084501489,69429178588431396621236502971362391515955538172921,291111204159130153235627328184193870033088635578406767704975228981622745395018714025758736259017825832393056823104853458604334079]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 149385325561268679489840700994307868474865440823748524685662806283599305686896636933583434485472053740924328935915446063023710721856510234069225728371849488057035854176556719612113175092974406390425631915943637056365104630244302154337305037238642671335020315385446176671273439709011090772083454445039083623110643531707666767190803846717098585347340819523352801452809289049907942390775842473792784511443160693996687540075424589830318378019644697629850130394347589881117779304328078005158872842170781359420960601596048663008173348710351534281328528833103962497274765742385066951576032131325708355259566283082066555616122039366019639755782936285306943065247202628020329783934193320906846508283241391730410392335131373179443281010768303387836024059226711640351107151817423890844745141746123910808621481323198251749015071671610213206446609203669597055057274743239037437075387712633015548069586998106020012894145517863546743700667924090647913930031908397079444313836974880517374054423814306330152626394544009397014251242273107762351337822461889461094614436655863220100620732254685922775861262948296345349821643584706374475752626629651401920360157821930240701165511579104592853408258569479257755139197077868610629894313764656269578993062497833762985251632282452145299038473910774344680072446814953222606829909021371363999266488173421423371425575876928228190439607885927590039272027446067008892509068924483562091574163420128384448880168087055617451717161815947467813758519941875616916636847462844883419361274969459079534757072174044197255110795345034871594147611210971573183516265985944602934862880286871690842706603586494486907322762125708869053664431682495344656876931394134192229264460423555339180433688677367188799808047513069088180529309868151035774268728110401392663051124359926566987382683286834425337911530206812442436598470887168337818198886260693645053399754677002689308570363457538360389038551488705091929673675060952299346002633258179098170051213578444007782496748906547634391107255539188101417634078607915631956181335910879505343979000759820330673095438225138976303687513064642368301158454154987783532424130731671005193498925853267858991181875221378862827044187887603024867717194861225073402030585137743147710644532869719273175423759020668099510074742303657988503585485099669458295323361728070605437011686449056917631979688665415113556830606534111612797986994980054581354688173332974215135050275606462985194434122367342496973577870838784728238454368580976333074666343310636578935669123925074148451963953234233133160942119110721210771327335357102593253363556251325663535081775524662117246154907052367425775712524782168707498784471809190404900202941399013949139456217714471525879773545343117096343617493962127858318204752860299705213818816562385316155651236313909293591457070827055186486177015043616280080832551616598279827425853481204553850824370285757511515193316318735350336945787300156218195105501030239775062303078528698807681202952060873116449226519829399919091640131359919990435160178198800301840105063449050751418728954719160627109737342896556429430011707310478751080090087855488495220426110139912145207412)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [69453588531314729911961463331227398551027484305695457790976894454953917540433545453492719485320273128,2562385145275783349769131428347746132865946082657360375798863276109613193713960401165861690977296281116249153053105691900,38875111144898976246600842252504639410516859709134157397911123156399136003,947461099413453892907708882980683685305634,4660951428153752199479848120652298902247509990352013648029140437571193550508340911709295138195694875133975862,963794655054068276290012632823857540504893,69453588531314729911961463331227398551027484305695457790620082531777427570168973961130345701224586596,69453588531314729912213435964106670746711025611145203557978410424083221592740540044658995633399635332,9101164752265113491726490562224316981515027804866266163850017493248432398748483700511627808186645857104403845,38182514090475191917567722208488752234649827417386894493240593216754623631650081542606593530392685011571707059617,38182514090475191917433272860150386216425066533136399299818636393838552910791692691862164356486659199777764384218,38182514090475191917433273855039796399048769034128521297211040854962893603799886679586810351453283092527239503333,57424141975919647728965682765644998430980861935120943587257855157391977172639604178825113831527812990206876950003,20991079307322082523086393615443806372696205804391774780822493730192229097012643989164571403074750594678856275795217131609599]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 262237480193195890149458858770206917928249679798422461367839349694792809911403915173021720815920773360674207170643373749088789580338164327425557759783797566245290423568192380854038194962848126568148765304782097483896888888282916017613646586541574351420156830620574830920125801316927750839288718737871209399508508405283066736198606796708333806310231984913524147236313708441172847627282024148444278099086483453296609471503966642236614479514068859143635170109417656430282784782194385957416210079295766424852927959417900297548582973337450302608844576002915342803398664121024391253288867103109216066422624944793562200587208521850085506203484159861054990048235674390246517054117296979295075346256814146969258978820175272556626961898878044503084194211871959639698778498725351666301221502596031643193816982997164402036287358023662254229074440675318172124744708570508829528554874937532526975802454786221695901868620927862647842099061363455601602359985729084309920085336615727170181909474931736918098612206232952311648226721948782512778771527972794509744905093141750379803894346742744083016145698682660387207415500172336158823595235677794865713316318161812808779552398162994291531131592593645206243770527938214210141125564899264282608348299129453990929615856067946123272618287452506718029303881493229010843198419170406405270951545647484667847743207416446032209693146944889023855951963120388028968968486804768378745622832035768905569887492957124451713382770878302907382246654646521446554330456549620415020163112107974708457104989009697234065193613865850032551708826196589752486921612665423206352431057835086211213588042096169957202460538063075130562535462839173614361426594863761519130361886314451564823629493236539654380924826171274599347032922133855115560193369702449548689320200973905392550747500984684067149839344095493631500594569124076165499545468193085431528915082010823564351906389870733968062110211139095602011664271487291581797087218330579682330705543836056361746306233711557997758932233049973364677677127986021856918242089008708874075955592660783526347570084027311838449893309968060677740635638506194052536879755753014476776215115863764135970142658990478770958776173382331452718295554225906412547986959864115282294005445333566262774684947883884272908133702286793538266558038799132503105500939596065342689223795372670366433802126634194311165951568161046079171219759369070219542503248674253913607318392064576359879850431050834487232586073977019766862238393177428067315250384483890665411470069164512504574786000234522414257176747010818685239368367024496476508882400797217868238509199403899955336565373443232901779700142811490135195623765773601709326361624141980357761059724079099922124337148766030064807018227410184836190190219977192555845655483165255128505222091602111693515227924324)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [25962752060549764136460023461879315,29856974723795764439373782738968086,212690516020800142246590349681066221080,30505942512518736718875538816245274,25962603507745049926866827702443548,29856945022911246021895218158542365,3169263123504034410500541160990,1256612733028181115856030078061232570159331504481406740460324855174897426549482356558245675071099981897251,8478221256264005116206233316800219549685972205285090062255315171407020108046048987913911179255422,233962301555014424824607958922659929728,1400961865891750084465633453931906459156453945992715907,28559851264039846654222670534549125,454392566466264313608510114427641197076042168529087816642769962075601828537969950448752349596343493047246197182537358,281811183622982011441178769421579329167,68633302812891650095189443463723505275653877821329940752304736091575230797693039271169202948457733776,34400779243598298606864944455753363,366255254297534029429763102288162458977408898938949149921921873264042748027286479655964028208477616495220840477710097288712527508,26611551472500956390102677898501782,4745496987225780777079217940116668523240541618810548701288535402061463,1921983935365441812475122746504782826020505,1633827695238628596399816747822071479847877680515271653373747451829994227993215904626958769820,1633827695238628596399816747822071479847910607051034490618317392196511701312436488045202611869,60127351070437190593921574265310988156186879828960295892098952255366377988500829507581741576837906793410827755166,40888090232353948791050936782724715298998316511900565360174767784909910207289920506427628650826205828468155981471,7339764534965477367422067171058470233909531229121129648946660259600715538023146641541023938616414436570799776,4991221952191644139532585056484950598022255433581611982443214074222044499055197766595050689391514860050816673,4991221952191644139532585056484950598022255433581611982443208958074284032953759147849793889750789865718521506,4991221952191644139532585056484950598022255433581611982443208958074284032953759147849793889840881652159585955,3644649025912854795834472439460,74375002863878669433781281955315926641557446622574507928538455933109808992886827438587377323662745253,40888090232353948791050936782724715298998316511900565360174809696027880587851511346437813566485517938460553485990,3169272790188116745079097400999,334955235183443548496289274124080867729394208865489431430551697693981984418119030782902855011223592511051107160661672,492563259969021465345405536381427797130342482196970587471856865211713242380485294488897382648025026709914333852311209,334955235183443548496289274124080867729394208865489431430551697693981984418119030782902855011223592511055506280914602,334955235183443548496289274124080867729394208865489431430551697693982715347387225264173095085136857833284442368614059,492563259969021465345405434526147535596310099641470647742942410055585340523492118401510762487034343174313235485662892,4991221952191644139532585056484950598022255433581611982443208957985059268769862508416191117225485870649417389,7339764534965477367422067171058470233909531229121129820586160836580267674158013682375652503915196121134243502,492563259969021465345405536393363979777822543458117323933300325251725035598258384197789187112785939724305677959667376,334955235183443548496289274124080867729394208865489431430551697744866356352699941264433715859400836221529433120546481,7339764534965477367422067110350067351855497762887945232351195004005053953778653643256514699574437208471477938,492563259969041624415217029198101484854828578637939902104267752391090584720236577854150971006378542152257306359865011,40888090232353948791050936782724715298998316511900565360174767791121292165946258152231731707406457778733307764404,40888090232353948791050936782724715298998316511900565360174809699681723993052579284366653700861707969238189317813,40888090232353948791050936782724715298998316511900565360174767783813605529762713668945437632311180265556518477494,334955235183443548496289274124080867729394208865489431430551697690988829064865341606421708473820645012909740213247671,3307908781126934531351048036024,33184131783868959159153752777825977,25962742157029449907472015451135674,60127351070437190593921574266768063935912785222058192242325513708184496527038294940741846348066757963324149833403,4991221952191644139532585056484950598022255433581611982443208957985059268769862508416191117225485870380981948,29856964820279729855037263085739709,60127351070437190593921574265311010391887510033809886165998137524425767715352659500800917102342628520286981562046,28559851264039846546127481236922047,334955235183443548496289274124080867729394208865489431430551697693981984418119030782902855011223592511051106892226240,40888090232353948791050936782724715298998316511900565360174767791121292165946258152231731707406457778734918377153,4991221952191644139532585056484950598022255433581611982443208957985059268769862508416190379193584539588992706,28559851264043978941092154455793347,454392566466264313608510114427641197076042168529087816642769962075601828538002628854658162303138432741040785872494276,28559851264043388645290591843032773,45191318283739038639238790670098118,200727545178449032575217684648743706312,4605887303120498213991250434391567214447294007158757031944397546714700306190611443018839664731632409396747977,33103031852387927499872723498966730,492563259969021465345405536393364040545510975201724085383641523374958688039757939317396687075752689640375637078286029,291109219538546921698170392419555902896336155318145385337347042837574389757769899858433241454204868281027249055906027194497998544,291109219538546921698170392419556737327388114810347301637109732745375827529697572398945631222043705966264665554532580547767672529,249129521296490973768395864238007028142694847395561162150130566941111119652908408900960936174630133923171090165907642604048195282,9248237591307298660341069590043481951204304724801246992924986808890925036181626170869687018113298792737513172,204621648563708544540424405741253886809805369188053,128627042768862818833238919750180588479811298991830,4475537111060823755150515471145089051663203014889661388726815812591319,19536142123488637568841849446049169893148976182728241704708535741778302201327048509272578207770844295321635920868195910522336247720025816,94535325986354889956558649991918952336372107472837232456047713184394403783393731323979361111778620666304148820856176241511141024439864499929,12357666999156352748732169312444354875636216308964130270174437986518051661965007134911124229242679975330760072588093435508681530964811482,1073202298179179418379141661672408461756221823425086867263506040115102245011841517380795165100804788479969224828652247160852240862593600339418846,2351500105252735280752868542039689604024990548212457509227044496752352788411741613044046192052731934850027975930902210129614640094943,5308433183386240469683058155233,5516497791230301218431796682466,28559851264043978941089954895535843,202062949908675726800168962988468840943232236396261,22124517204281469781004442167215627727972867814,12677760970163748110652309704244770722722909933247838625511,357441889324419372432156007191579477268726563981204232089759368642686923431361282285915704181174398488224959596250486544229572328,2351428353329152771734952057773395174484394523415680322082462675614104188156556892861160674158060782412344534776265927049299844243177,1508504272357953216397969886772992538529811561152847933370903074660932377612080626408750559577366171363993422784948771244257606475498,1073202298179179418379141661672408461756221823425086867263506040115102245011841514089786050458392703724010511225468039349250730148752133814591211,1921986594145951935965295767297415696195313,2009098880077712182611919666799948358328052,492563259969041624415217029198101484840003571718855885860010735220214406812601622605805977787331372446363814818062070,81849756760440198737547447739416320406693246770938,4991683760158784831758849023739,3288119874385482509203531800316,10147000116508211006637108560235346019432084222620502652029687691700754822606902883086464982999698957404315390,2308641084901485804802017724974763561197311,1287211731689061386546633809990270787535718814485585664,6770976878199939632542582071239370064080389865176198134463583013586296650899861977657385086604972395233124099,2308641084900911383697794528023898035068676,68633302812891650095189470602715276154734478261977464351126004016206322294309688388805655578259070725,383165177276809993276484897764767451085621018440605451,4745496987225780777079216646635326077150572158192298490563147717517068,42269779647145509667787327188377364,70273807622374545590276755329695174797309076129064370003830036529952029646079976828539724692677828373,26043574681372147396584235627781911,36186334459216355144953926714760984,137805173750045562542585818879137329472872621630200019208566110501403964333825246120397891792288194329,46359081912425007186077281078125655284329419209494100532167302381730290310967190447925012925215829383917937330585548208840476,29856964820279730287382827313307422,1747844444235777494245787934871100272680735,83129545913780878765606019751383262698100997936539292574560953504193518864066553801284728437498038040632720727840,467936555139432163454690441374370359012767717196170227735911791099943218609838618272356878923410479272471403291582245,76360514098548875498486458786012793781178690874960535051413243781807287701593267377026695458178116332524442591014,13070103765463135331502226938910752933639117512372444569390,44707944967666227727967382267870223043182821911097284144744113072725412671258579132424854619160509581810725097299940909096752,153389335094862812509837762974719398970053559272397644404760855844957262523355512258604008884909743921,2285714021445709540016657593825757242476752611110395403998103119845796426432631127225114140468,30506011840787271275027462660726581,88066000864186343800356661137207883472475207933753,26936109651120529921753928060542847,528251960304277434628389127446159593490018089179678230567665082247,1307901939025110822596865437676570974079633756235428200934572438409298915841685119060947345288,24086198771178778775250646092651802204489129866,8386827364323367802919583376866888690263715789263031345035,13384316479394845461707299129496177139661179933806199490246512483290096737917552339018655348137870,1595471651815824086181754016966977393485680878293196687,75909502140154048890294709429859328708750966994436278448319156390639368418221231854041195424197723861273809100691,121319355060043456867103959883122723962839407632276,213359267600572623336594001627874500513,719027515827606466318850933525801840675599229485255782548936715282224486639586554580816109541817845915647]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 815890695560549340076558299547842096939761932161254166901456374496253494109030981369914258052677653587654885308396494671286074747081733474128464809137348725767763573614099770338141654845000724531271146962476486619078252051672757556654941473877715330129375188369061864109828886281867475521941195866255477857050825129037591158100981607302271335321878911562139945229192319100325804764901336683803829552923384593097058911007430832037447343195800121741917095272325564459079741501560963653597994484571894888750818139335434446543837853735404576763228156784671345015108125914571512451119385318059167161588936437978041166980060342843909951363523840053911663897363518311233827602758394866786535179430744610999781188237743886080979696166612391147721111465835200056899168705346483928329899809489871595862271544989513205886720664124029694722947245035725335734742923459777211962422339861955492740295803217874241933997304725773989935535497710596474839783336792379389367537091460126176078110344637928468395244859522720409196847651243042359063143317882009690177562235990935468941828632879692323341875274933741055679767600506347113165660092161133092566850421655789210979341998791604399920682163090360832803579349919537563642654474201750185376063876137834328099217742188682848128228722308541186343631838207572322457084932992719886782025505372661318490229752060327546887729673292288286658586584667650219576370590325527386196887986140089453443346806844512242220834513065730578298703063436932410916495182096615351781300226321654721610358457032013064125339069192210942663827124674574882160653848918871452357781897873593044888906015091429554091293341200555449400748184629067390919051370842316755510115306124024290256107956295166423841443548251249440739188563366730324263164837460732186434646889715893480735543613773777567592627127111355017970373906529874255168900942363118313012061229947125141419376732333008570523024876717445776108313247496093439581869858522739989336312018538085469529186505471256174545933372588386072101379184760519071634123137222813952039268151585204898667549529629998319772605186701995450689570439811142275190045462972093576365289913396529012090121475233619138743111756118110746616216090527316746909365086640702417962657113093192008034087272653527976750207964883055155047213196012967356726764947586293636576604244892090321432452203625296260112921801311319287508438302765512452395610461135162709878234882201935588684308646375996106361323939593317319357104623530839496428306459662780526332000897853766363824023156233093707382728707316406546488371171242870852909860029938907513248852441428524285268224640279977644767654979390026580751083611000318878629711587779899936442573653032653042056969217225140853593461092899247150767517557619306544580284271119194725932092770764356409086834711554568906976037270263445913546521621776825006979341641951317443347402660284595495238072037519636633776990919568417868028127705417987856728113229325007720934250339350596706378034404315203137606112077648336469727179335421152280776340528660838736341643993755012090852178133440522561899674649599884407525037691953823122554269262660391654913149461410128744045006177285343812640157741333885882031581515900733489143329847174624181066359914104311978597760684204297353733219292831873783352587045748429031665620457530632738715884002366397579839940505331080701736784481608416964174312352)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [9101164752265113467279572047784655267541790449899703673678100573135821027091899933440768434495162933286379582,28559851261621994870869425868546281,1307903432148316762902779252773692570691490308463936858140769760603368511319127608109429793149,180782877794034987967816578432097329534,281815159004974888111431009471082799488,28559851264043978941072362707919234,523346077309954652229998536471601238830729521506775215592976127597025658173740135107564082587381529984755815195713924,217345493839686473951555766282659510185985398432583616624038205767352010445013079887552908,1756049853818697761575923516093165667081564584194016072822709257237749852076164040827382899087,1287211732179710479923571814734013226645302157484761488,1256648002446118241923310584659644841803847824338479893510862220725925787041594446495007654221079478641041,7798457533734377778758570895958405356193107761787442124557895309649652253170822772485601837009257458600878486,13384316487849644044957253876489581234626607198550528747489506104621558102769796742789536206135706,568963797248530267438788307609414848929995759069444840856525680950595489268598588877068246491627400569330,1111003351284468850542098998493933831974873047114039252951368973654138374453580232482974068777571810648574,1256612733028217784990402628399127766370550727919823113188813092041670224221299302114848281992818157789695]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 389489079894845933791674580773821109704268106426065990764100522941607055854584974222370831143374185596631555640244384312963000851438597674824497632594283114958193167833276228742470338849563612521159531098294622975661073205312063845415415637489434338613302568841022277716457995973328139315311546270185462576995953432499652550353502345259717631200140174994957204363874029498301006822299511679183563595991226723349169791178070313216114785163269389635773838104449214047600530295710160426003727209612345823570802776056660094110816139821199442648981664297707502483944289658994629688918993692678535463156099061195004644872157200657764111750897429764193862469321767025468811893011671221321150350483500023777305437667072271384428890381197256136267304100643005654403087547216149816462483773790048366706100214969736448606397943462347390233771112018130617643229682918092824668824989127018881792505509325180818384259453236229733437866926471010680978782838974815848359059746963274947616097603072232492502572683821955086869350456682034991362541656985997709242283654385254987674073715186441746611962889511109034026245541692872296001074558109363570901844212777944832869235782974935992960826715241973102007156165978127088990543024905408389090820055740217420619146147864990486046827876352076483944332865622447331703835984276394086366666326416382950583892273338849876199066523336209645948689585326961225722440218905706018060845019958344195566488158776560106483882938521038817272810499287280676953859941691582048535459029469864533315192341593684220795323876482058382916995757004248759401112655873070579974017432641514000141026030469879856140654481046815200751695170972242834687742844586387739237686053407129289637418407943638007270773422870454827692292684548964887812996416393239429492315763609942243966327249611327682812710403444077480268646489863700023905677716933305715693995580402920568506436603510493465939760902480425351691194558919050319737453209727549581090280516766412406584645448885977097544512958558697291311813719757628127646309693962308512518497156734359032750116422243036997533571372034884457208561186347971208013871341803587440216322237438389727322853743954796128585951041459085250477338451720920829673946765586244390358386745877551304082541967936817031322527240051580429303155938126887199986395811837672949428937227753073288784794175228521391272380851414499881652819101168062397049900212275330827435606771026982863980334188568460732028617583334419190806161063176750533189818566002519553420341882219091635135212133729448425645941180975872494059536866853662873662166885243775902719454483072720477875880575468788373824974655970672311903681305675483687775593024469162386845127575937799664281009869330738959699099060024963681882278468323929783762399318069399224306612377539496579734943501453980620034576981447316975149504760226535013351806291960324767314907760096)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [233962301564954213651295157563810947591,522136709453297291401365879282424341162469905699789370603613714329195853133876531172383558099848936823633916154978827,4660951427059959950870988961036042332759380431648289414802111107413068761501513649909402815997944921583624719,289791906777763158809924283651164086814,111831571323985585946678696695950304511558507730522704394331679988409205078456230808370986828492284450,568963797248530267438788307609414848929995759069444840849217994314419920153257300989822478405183291367972,1340496007769668540283074383788242621268313802762591838150948007793038612115340995408364151333,233962301564917944548451068987665457716,4660951427059959950858553815936326442434525258296892675756048889407237098925158667826921557249174073258386056,402582038136814802204467853,568963797248530267440548925403551576589725553272187919108970108190089973958565131646215666559806773240478,195846616803424530073866037025320843347672884650675,44045416305795588688521118326420817251855607450508762136497427637900098432616015779819761838960205164669214434143811171099320,6969725488917879891946051526122237013166875979385220009308354517476026,8478221256264005116206233316800219549685653434238506953593946104282932099039069760867628614787836,45191338093197813866350240122249981,951960148160934787445628721771941651006658943510689834280157933836127041303468748766059218225652417274623,8378019454101313178990830092399249868849198908685277459948978597230908274872332516846060896887552,188911932360644897778795822586231234469331730768643,4287430837427688359761304968432012080770380127943750789198816594390424444196460406884745574016540453612373394966041436933,53062934981453500244430004196480638448913854845441295569921364187544352976904572219796884438119907096840967922443,4660951427059959950858553815936326442434525259943200751190125375056883403217388252943030091411806107631461182,7339764534965477367422067171058470233909463825960841334331009256861652828774028182954604761486758922523091839,568963797248530267438788307609414848929995759069444840856525680950595489025120539531830000917072840860545,184143587934320460986080308443968815738502387836041008396633049217717638185216337771855299374136610969994503569151287678172504971,1287211732179710479923003828034530021764528181844648958,1034939118196289687036893715429714300498736991484192623555314629493863827651169270435699336191]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 61408648483241813527515189346841125522775743694473243313249337185200202709697992457979180039487416626500842167862345240443207122978061725843575431928492453024241849601746592082036911008355357321613850714136894831668678533406984382144757129961153036899331709788209217615853735136658680323575645062211951536833780474276369409045912088652474928854258257014050657845939415945853825140257838266364387559240488382406269860275635962563315785984948560767585782465454637661723412773935595141833175596420684501558672643172339478995196455302300521479314894939706562617869796664451550213286096452915142686308228186983309456709697008141738689426552096209902021084263450301180531083463965636127554308399865111439582240740455283267717337969973166266564826441428428095389019646076853881385722019201238624127728005865748497058901301973404222843115844981182289029695673333601259837245958496157997878759830523316489627683709858925081667444142218677550129176730114188786261633519908621137938755176103627441164998260616394689067178061211503134357643878394870937197284804226458058244689716062058199446534223544731674050950672749160573047643739981487959240696073664848437578909191792932789121914964032595132334899442265361675208531620509378238854556214260513035523103329191739575510361757296956841257355100356811194077324991356271049349212520871473442259593689105168606568870907978093018992762337965920599752778984331525244558872289112032070556151128728497048002927415778860078575212857618696554943380488655662270270354440864064016056539668018497153487305554693607708460821589767048779832209069239358111689396975849369436896551194116359396602565910975773767595850393498519889556943847521306678301761069177102854957777805360932767718321962464725591991073842554916947060111751450077948909304035834225408620087132564773085253507158997782965191277473805239551606783135691767378457112842378099707065188702221467854779233223455246497176366061069987793509078656358248588387694047126767340884597747692255742086334418520663737412051230720950036247817113268827032758299704768710310452841257398391084808592679946270056452431628560381963168644100943709526718042291171743539901612857812959788415461340824808123677611086985456384492582681619940611010851112716332876545357913464337405000797412760691292358132399070203090788359866033334268677886438943362949526698752126849938820887101501557540566773981120179393181652798986526728785888090149937526519716143362104228004296370086429756069614112762894022302399205096797384788187070253707629154373315673398914515785894274039115940105987831616037679630487781214643321657883579007120085889116688730214739407644774966363484447686073336129353930995704529431309100498730821803728748146947160319408897596105351703600893994316193488966148770106871604195030728600258376663460762094024630173669352979957495410980286986051642338558195828288132185599539952416422567342834830947430197052827948314309839434209477867774165793533159914797162747243682544235363941440036524)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [29856974723799454148540271345181698,8018640125298538534858870156067887968385314465914940886092915209913466443078890579134696368236837594728604824,69453588531314729911961463331227398551027685172950990164761337200215460185773368576806287805272663349,20991059110099217201241528217163557176487510126804184502549514974869343174720725836874688294964680554232223626113134127850807,492563259969021465345405536393363979777822543458117323934304759609101519937359045439712151359150068194723743232271673,7405826668992391340346961985551715038307922560545332503867,27098388731364037204315770993222972,4660951427059959950858553815936326442434525259943200751124267918847847401644267967293024997689844276775724349,4660951427059959950858553815936326442434525259943200751124267918847847400314715452954450698059254060474803518,568963797248530267438788307609414848929995759270410247939974111187481372270989186892426735636492782249279,5070913132336810586925625681216,4660951427059959950858553815936326442434525258296892258902291977766672731391718673175839914492210209022387522,68633302812891650216628518398839576628582717280700588278701340434410152564329511994502818404510049603,1022712923752391492226145798241272856965707377473035359443206054504184290863374614467862177092,4660951427059959950858553815936326442434525258296892258902291977766672731391718702910580111837599312994477381,4660951427059959950858553815936326442434525258296892136269721076472672568720156550004928380230364303508743494,75759287197362328474574524147368780296643741684435065178736262775216957544426286920080353715973572031041666917703,4660951427059959950858553815936326442434525259943200751124267918847847400314634323316036091377558271469659464,1110982025422987486783018867459023068992149662755068203651758598353717531857230542142881637139410413790537,4660951427059959950858553815936326442434525258296892675741082381533299944813285889556280603571391745002415434,4660951427059959950858553815936326442434525259943200751190125375056883403217388262846550405694848306824455499,4660951427059959950858553815936326442434525258296892675741082381533299944812717982087378356889597612560328012,4660951427059959950858553815936326442434525259943200751190125375056883403218118479113510952718043427817760077,79967838809710533703131893913299283434529673950488771850517643947506655920669636228433898884443899320236626781518,77713237930247653804357992540381519888249018703536784774466966201777661769133280082559242146393824244437449024847,78314464831437755110697699573159590167257193436057314661368032690489907279562619844085949089980325032413624378704,80569065710900635009471600946077353713537848683009301737247032023160827943672643949811100128429702987324281955665,79967838809710533703131893913299283434529673950488771850345965534448582433243304188284393184843202199348106601810,78915691732627856417037406605937660446265368168577844548269099179202152789991959605612656033566825820389799732563,9706655106667231167404432817226041348299993029919235160498325186279772021556112783780757273815797475422872916,9633263150955548879032886548576374566194502950265850164538722343419390489521281269922516680116273453453124949,9780047062378913455775979085875708130405483109572620156457928029140153553590944297638997867515321497392620886,1022712923752391492226145798241272856965707377473035359443206054504184290863374614467862177111,655096535529148692096056474937747729895667089002404022290851437444235566161563813627336722467995896425613950166607192,4660951427059959950858553815936326442434525258296892675756048889407220762712441236027073882624404334915462489,568963797248530267438788307609414848929995759270410247939974111187481372027600275276122163271149748856154,568963797248530267438788307609414848929995759069444855823033644117954314251188501487536048826669703734619,4660951427059959950858553815936326442434525259943200800235968993471834249037698813646493996788098283411187036,1191613656427123154746471254725743583359266429401766834408815330722526610589931768118030546953927221421405,312791155429172772187613371270351963884942384463638005437183337429555051338758766443110713233995972795903557553464670,38182514090475191917433272860150386216423630915968140983217617669383449464852585352596904468589947529222919660895,75759195452936012136633668281493926060824574656135190506127143346751920908986939304902793240750415388899562071392,9247948663688644918009845906243462397911763754895615237053576618124417390282261446061518369889810818401412449,4660951427059959950858553815936326442434525258296892258902295266457578050397154205964119975786220800113223010,4660951427059959950858553815936326442434525258296892258902290881640444733214530020412215377279945467072980323,2562385145275783349760928737446723288145448013525901361119197921101753746926553316154989574008078289382864406081544758628,245260739499398512666779906751748646245,11539956785443712152900225829091668986373548275492826227544886863329394993089853809158893188853994605322158866111955743704403665404142950,568963797248530267438788307609414848929995759270410247939974111187481372108640778380384824865122035017063,568963797248530267438788307609414848929995759270410247939974111187481372108729912481803025352309579294056,69453588531314729911961463331227398551024872933281848963217065838674660989508946480617155867363616105,1022712923752391492226145798241272856965707377473035359443206054504184290863374614467862177130,4660951427059959950858553815936326442434525259943200800235968993471834249037698783929886506253394293121197419,568963797248530267438788307609414848929995759069444882761431377320909411544881593349299809272142244193644,568963797248530267438788307609414848929995759069444882761431377320909411544792459247881608784954699916653,30411136949496711335137865098244914555394760864371367056187453720754745744589838885440519276178226422756502191403862675531118,568963797248530267438788307609414848929995759069444906706674203350422823556313166983504513599124231267695,2562385145275783349760928737446723288145448013525901361119198322934368474090483599817306498774210174321699746749301761392,4660951427059959950858553815936326442434525258297294459292004436810628902803151530463146603392706197065934193,568963797248530267438788307609414848929995759069444906706674203350422823069446204813035876044597463459186,6752628889272019060449695504076953368554017323870489073166222975424473447946069564472209413779420471443432819,69453588531314729911961463331227398551024872933287836004674391882479082325002628258565739414466700660,69453588531314729911961463331227398551024872933281848963217065838674660910272319419345988035457164661,4660951427059959950858553815936326442434525258296892675741075073846663770573642012199134154759721107134195062,568963797248530267438788307609414848929995759069444840852141265263366963518072185145985716155732619011447,1110982025422987483798775884738433175475984429420879845105314146911429854772857402107556361374274993366392,9706655106667231167404432817226041348299993029919235160498325186279772021556112783780758306977589588668818809,1022708945166500213933008555183287682398986573823828980661466530792369145587398514200857912698,568963797248530267438788307609414848929995759069444906706675095402014153419521234420260115506444168701307,433471974654089476803455587643854147625361252912444377271244767104507790807500790605189492465714528696917707454522748,9247959862959268612618960467185870982421471692695440140677371616967128291363669274920159366479418476149712253,568963797248530267438788307609414848929995759069444840849217994314415267206205229860661232617308811273598,69453588531314729911961463331227398551024872933287836004674391882479082325002628258655815805060621695,453161253772626986133126394424511709144633425241268604826205388395656601123925534178601117962723769693433337359738240,568963797248530267438788307609414848929995759069444906706674203350422823312845023577170204174163671885185,2562385145275783349760928737446723288145448013525901361119197921101753746926464085947618089334526663394240893176426636674,5215247115260631285475743128705477926293798594309106408438491433035538760496883544031901741308605044742777594677769119107,27436385089940592639854246212097444876166939791031196501862798389699621025912830824008347825135923556582035909394473766987140,184143587934320460986080308443968815738502387836041007491565316731070846876474685475358031132235493381928851720430927050897991045,568963797248530267438788307609414848929995759069444840856525680950595489025179963072305352277662806156678,9835091029162675172054638787362958216984600669312658903436618032139319525987552696936476748976595877211776391,1508504272357953216397969886772992538529811561152847933370903074526129353267212782023963769969201433492591291186826899043909715993992,1110983392521440068053757057627169552307136278733108669686732312078903911237926268148153393258228197991817,38182514090475191917433272860150386216423630915968144799769032574466358331551038289753284506845177519741532743050,568963797248530267438788307609414848929995759069444840852872283701866492191348510423223634393740655830411,568963797248530267438788307609414848929995759069444840849217994314416596839849206849567544887920686114188,568963797248530267438788307609414848929995759270410247943628846535380753552228743114789074904780179088782,131006139914450612595110066122120173554226296804820174226502202162488067018047059825413336237230631945750700326664369197251775262431257929103,568963797248530267438788307609414848929995759069444840856525680950595489349639093190256727700228861437328,655096535529148692096056474937747729895667089002404018999440490178117948344500857967684811928094934505483226885236113,4660951427059959950858553815936326442434525258296892136296658378347278248752973647876921325994372791915357586,433472275267540071854108757497370536660500756999810635889879725400805678444168216992798614797643520650889720259257747,131006139914450612595110066122120173554226296804820174226502202162488067018047060227147847301978646851589711895152865957581970389869294364052,9761699073450992883683092518713291434879110589659273956579729490201248872026711735736489318694142273074079125,9633263150955548879032886548576374566194502950265850164538722343419390489521281269922516680242383040454698390,4660951427059959950858553815936326442434525258296892675741076170151341291799602718825193437893344160464872855,568963797248530267438788307609414848929995759270410247939974111187481372027521043486092426211532222866840,4660951427059959950858553815936326442434525258296892258902295266457578050397154205964119975786220799307916697,312791155429172772187613371270351963884942384463611005993384467552653398433613868746474375115737050377608224554722714,4660951427059959950858553815936326442434525259943200751124275226534483575883343937181269199729644391607936411,4660951427059959950858553815936326442434525259943200751124275226534483575883587316192992705563751551514813852,4660951427059959950858553815936326442434525258296892479581653150699526074944460815642233638469592547034506653,568963797248530267438788307609414848929995759069444882761432269372500741570348935196679121479038815806878,4660951427059959950858553815936326442434525259943200751124275226534483575883587326096513019810764953688843679,4660951427059959950858553815936326442434525258296892258902291977766672731391556413899010701128818630743664032,91052789640349135357121611437087789552375363214364206172194866629258944866796859136096296894338278817,660021786303698001997591354950265681621302056411212199832933953293862702003272808093454291995114735261106190571120034,5376637732641063072329238076955666168439405206360932877990408647204601859450197238746863284717261313285812534704125093283,102285092260,44217831929270890320183774146864550,2384667895700130712024748768968927864081114226809395735811374136003881357276077018413380970584464699501516128465148839296161936418216,13384316479394845461708204528229381017812216687530318028834009085322473928058876965260111764366764,285799435537612702230394084892914165165,4660951427059959950862533008941288995937768705194881161039801730797324592866668748818985764214954723649889710,4660951427059959950858553815936326442434525258296892675782987287229670258734913135453435981770682338398807474,371894615992563372757800874218463071845429301491721152965553021131327211054456040345906562768342303883246958173857204,976597340324890633762064128877127936719152645861884786189328955182170876076076794104563609483520302491062,379117583851672917248565528311957345047475002879966801977183284919342788007629105019621158170344676576775024350631816524185314750,13384328711060694937375470218448317727668336246474921008570741155029702228703954888100375926253025,99757478178645828038646971660450570450421823383020,109644420801004736714287881273317601682827370707371248821971706761559693570796634314374891245729326590,60277657795734715920506488590242470272626155360431631113696164415444635910210669619699981378544783255251972105727]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1103275337702156368074102069732896456464093336996349208093713608094450460773004897332038047629312518685841980857990373876817385889160438545449842528698255096149705631731156521972004331219361002136363338771415718680715896428616264671723798389741463284481862243512919861265550672131568024342009759032380120519831301429518040726038083564943169797190013002269468740388927041578303806360400940269870915871377534955063456455961204084069466366245428002830501600648527588228888195408250296067220555742643298981722368883586817538791547376049642429113013107197927648480094235790011243740536097944651420117885249965522033976054182163541169184676911165761993446310208379692230370938586852256958303331581235906034804458305158547431697352506772661278266762662545080671526180340960579395161547181173424634571704991009223528741568680024877933851171511895248455613758105636056886817365088917679286526136880640296027723675869704194837141384660021035900755434025648859030997043588588602802614371690031474666630819967238731501960816505186337106952681161200154538807578357508544707530420277444126680763944285156509137954314166613988042082917344227082123920285017110921670845503984380894571057227735765834395825476694470343530455987360019666290395283219335637838167785486075369760271832986878755157211265510677059793074938372758711893247282284476325632973368720880217495850902489644211953192570131584733744034259697875696658300464470692623172489122227242563684878483405257507127826754931865476438294780451253827211178009753426224275509357930212523258583778382543196999813831718829733327281857784076036446160227434552566664511447901992022157530355590839915423226892236867061045353535467063994943023666911823425626787506079662441284844673616275565996638076882844931649238202698657552512566635531634076185993141704442074824146674309562182038712147109318800944249357790833390438654622983398767925187918626846664938494047877578240605706160227497700390904468079182492093641896862133924342593466579889073510143919725477427445298670954693577256205433104327095264979653619671781746536312136421428742729303567155604177546565711440940555899064092732538368245592116594515889445190577940276998232196966100439806772498166682385138279375054073892202560947941072603043590505212053776281596288959693452887254692191665617184275553159389607394772347376866885095506964174362843743595087984521293888929997175736625226162307692056047871951185721734950483405439059338799195438911566906160064469145778778775048820995527351529590909220200820858543491512692797978529314132260605929107633840610095100929827716791191263899038226135025995267959755013096346131967363517176445104539889822547609963093725007423984382825503540107714871346765228921843657440951580410148558303821514784374939034394995375656200618585055251525281812526512493910844954543776960115361816353398032479388873139544168579595366317622470935915329322955279726408030783981461316253431554749314707843372381795670742786919069001419544651022335928266793324273153994509104430748217405398763143053954653242179388235529979992323257435167001447801842203489545708960404797594692579441449640767834182331101662562165431652510368199494565262693844315086119821360322678138453625987590783281232955494464121744340865306169614910631248348253843540485924537921777480426825010639432653267868934384577836825883817249674329464734)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [5040534709200931849083262166487803765226317342,1633829188361834536705730562919193076459725251450486658242552232500069519281261481098773374499,40242836246231324289216501672093220,568963797248530267438788307609414848929995759069444906706675095402014153419550944981203036710427263346214,44997404164303305083321460570770432514618328326669479685760551,115932766634755895996858824271434210058587658033304089527456180402001969470455079650756874980795983400,77465162623701252773719609223817031895139358484010,38182514090475191917433272860150386216423630915968141384927575881864672240321818818082785757858733334761803195948,23594858167529844208449983543747379276386772526,1731605422102683928540702140865721631578381089946999430648852133765522003701076649942005687870,74648409204476545924327844733705629312226592482665112899001695974200817299863449424437963438975723155,239279862505954899661201065496861222548,346274034869416018297620851700554671765,74648409204480524813783406609004521597160152815991053463248504285741620928155104417536133124835092247,1486507586440496754305916236363502286284627,611519768203071864212093889334905993903827367793464332180802435484528692338647393568840710154163243296685,611519768203071864212093918977680838656773396227636494404906845921644766742631787669982216179924431120320,5009569941119564711625471623647367293548627932102595443675523703225487881393877530199517076435624137146345456,1841237497405467428435618425398963070948662620710759765226169047782705587766011634303202809156961443308693154706826676828161028761599]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 163264282675451749670947108833328124841317649374765128430316090856727156578975743725688904768405417426716350741612184542531044419047700468219840984988997362403479840501739030771977999181818731710816750121962922930732259353724200773683864222902087166199942241214421236313513494501531740816989330004237161154996685462075557153563104141998809207189337482735251610231338924217524322380212311287214924892706784530809136050853005097341976263874942301121900601594560950468515014841615240030411232945997588762195340782992712460357589089833843735122977977506359669604568892973896965299270848848665928744306464894964947864732754780117500336078158591673626397642443268655339215352469031103768795008043936433489833589062664572771840098766554541215138911397717778064927811644693736704056286793769288245459112403384745987719586752163204118158367046509111141683899496046295641545155008635208563862590899497544037481093700571647224065438561661507201083539731287429672119687382456781897382187261197038535179765224224818560117354525101795173160243084694406324214982698701743387169779805798397875966024807855956910416796435571331468268158760155702648283856073573110659879678151923302271788904644160270983715589042846270394445294028018309833860400679598071068803703574162955660895715983894765133556010263218765257060707486564919193023557751185842761106349053132737276982684444815000728477228577010788329655133054223890319887987378359006404866519028094094289007751979645937364169784898009208329896634972754953074954449920615840346746564143250713341200861910179256469788567260486517449259452760973766923292309850935738369687908378162455820826353862175900627248763100933129682254596123708349004510498103498270843612258242436333570971282898174084559873438316596904542830747013910471987419643113498410079436501707009358049559187740494333617015890182898913293119277330094051443477673093386865025125719416511475206055322118215667663454773382780283033464618504548395044656997554101340295611901145016537987686257923764309481554598266827510077018999126500842422873729431985740451612345126470807727329584053957064059671033180019846196903292988988621711598930838146173561075483153382271341887744808186526004701798270345456001205885436018169322780168880938265561748556729283985307788686277555329968863234756403250199802241874128143993403416402511146885573679766067868656324042807334784461431556536626553819398123363854597518594137373882904857119503702716718590286290821808370637684300953941477011413686488384754235535457159739069150330476899390693224260676491518911056061190747726472569807817423513453076396896444406860284804300464865724639828602150808287250502576633375737880771788077547449106695375400237346499729790809737197894932669611205023231954391514743591785378727537458693000760197592765976347426444006049665097726006589624798392415758320652577150287100003949361171473631844)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [38182514090475191917433272860150386216423630915971436210520100346352671971767405995097112698629846728762116384819,233962301555014425119827921705714100280,69453588531314729911961463331227398551024872933281840923976805946583894892915866857690544130060560548,75759195452933551312682074015371117390907755161483373532993848372066997857819425105371164031953112177001315281061,238297292897617626212221210478013419321245299464474925880431478506850503960241087155820056098894630156739831927205010046961428671,33999951886831633572201980812603896105277552433298840002443284117222269499097474148643,287048352691984287201277898198204297366331853969102952554817365305716900128085636532703831189071888692993376386440956368589531558,8478221256264005116227040812168408220841410073111333091645461868204202984917061649790579576515008,568963797248530267439274048943028441886934656395859516728491422216470287215129907293544993268952553597377,38182514090475191917433272860150386216425066533134752991203757893349360392740585881591844701809564194769243056578,4660951427059959950870987503960255369406576907307201992303384141826945566853354911047218187827995793292372419,4660951427059959950858553815936326442434700504533050902246552477215498094816722611556486944152246088231922117,38182514090475191917433272860150386216425066533134752991203757893349360392740585881591844701809564199168363309510,38182514090475191917433272860150386216425066533134752991203757894080289660935067151831918615074886428104451008967,38182514090475191917433274352363032813358760652564393588742502513818379776985758832434300972897664230385606830536,568963797248530267438788307609414848930017151432257190215643479115090401319566055830745657852376706558409,35534320707622039909113668971281530492361832874194916502802735330310782314424232232772772928582989254065044092835903561640394,568963797248530267440306091792023360523263782630052986375973562562334539995255716964568664012239596005835,38182514090475191917535141568807214325802577299240583946657698653513454543251555110858926724494214222828080835020,2384782972571265371700979696971614084052658713005438466831903770604395605885581738058554530371947071884977352200884672291449981741517,312791155429172772188447781949963128363907598628648392994225879963007623779734371254047524154422793524483088780995022,568963797248530267438788307609414848930017151432257190220759716100320686654824234690317823881366107957711,35534320707622039909113668972115961544321325076111216265492643131748554242096772745162540767420674491481542719389256831314384,568963797248530267438788307609414848930017151432257190215643568339854585216205489433518183156371775662545,568963797248530267440245383389141306489797549445636390910717966900750295502257432455329622035011496683986,38182514110634261729027946306312291331837757121818754914084838019062576521445211472642820317096642174456481032659,4660951427059959950858553815936326442434700504533050902246558688597456751154368415659543524404196353383705044,568963797248530267438788307609414848930017151432257190215643568339854585216205489433518273248158216726997,4660951427059959950858553815936326442434700504533050902288467249029283857475500550581536979654386858265258454,4660951427059959950858553815936326442434700504533050902246551380910820567609885129365468429126683176594418135,30411136949496711335137865098244914555394760960713099289207905809529399241567567113137896736620286901769650638340727838452184,20991059110099217201241528217163557176488299365688046650657080881150655007358945359730726882474523898966617525221109130176985,4660951427059959950870988961036035095311970005203552218864836959945484104318788071151989416679165706614450650,43633043108258206919576392537952451305051194297796780911469919253405103141930354088875521291558698619194035741476366542023131,15991860620634387201478788351884377547404423112400720632319956352435153538599481490511268646875923955639445304684876248102891523953240540,568963797248530267438788307609414848930017151432257190215643479115090401319566055830745657852376438122973,610769278558225062052054149498532326270067796449336242108112853283185634722723813290365679415555730173110784769501662,8478221256264005116206233316800219549685972205285090062255315171407020108046048987929304878918111,15991860620634387201478788351884377547404423112400720632319956352435153538599883225022333394890829794651013793181636578298018961989675488,38182514090475191917433272860150386216425066533134752991203757893349360392740585881591844701809564194768974621153,38182514090475191917535141568867982014234320906002034287855821887165896042806674718358889691244130292787199453666,4660951427059959950858553815936326442434700504533050902288463595185878656407562621741402603464356080629426659,287039593730681952858940565344517113650965793738789178113356175034342383095651563241173863891772085794545934398605350273586145764,4660951427059959950858553815936326442434700504533050902246558688597456751154368415659543524404196354994317797,568963797248530267438788307609414848930017151432257190215643479115090401319566055830007625951045646133734,38182514110634261729027946306312276506830838037802510657067667142884668886489963127649601269926936280964939229671,20991059110099217201241528217163557176488299365688951718389567527941963749011241856998968783592111964618466245581736404691432,63734712477582446506636197718126666837409414517325432620233121872313134601066609713690464285323587673952335538665,38182514090475191917535141568807214325802577299240584951092056029997793643912797033823173088622684640893353437674,523346077309954652229998536465135975989713863415242856251606612711982427697874558663572880573260732956649798777285099,312791155429172772187613371270351963884942384463611005997401984338729546967639991691467079404915494513290005476125164,568963797248530267440306091792023360455860622341738370724970823499625290876797130545391534356725548296685,6073753298938957893012892519067535634078234087076677860497984464690886185831952847797847885815467974921923054,40080557159943335554609280177121776,312791155429172772188447781950460451600323717650683932743483647181288299690465084859480882952999507053761723547888113,6073753298938957893012892519067535634078234087076677860497984464690886185831952847797847885689358387920349682,5215247115260631285475743128705477926293798594309216890303224425472044752232253820402951675895670838684901788098521836020,299836184763583539072084470,16588297033276210585299831357412737734817968828017376216589717782322649973205885865316091699505655,408833996801683197019312474311850143613918718562008463880516754116740453407146276443539467868621407408573921406069241,38182514090475191917433272860150386216425066533134752991203757893349360392739921267593952243873112302233950726651,312791155429172772187613371270351963884954145039453383064114269338326521749883070415989150684162675591516837034174975]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 4616557397318940923714350452315577125384125064125181662741773942272892660158818931227579289642424634959660829291692657770935943319782479390654498705071477315608981163264150547056438630110854334132813977099136284193546977183035076653322491319485320167318374993314757176824513457401484759691196156356023196865850953505947981102268056294153709384772678731311987723230396422777489133787134213904196036417801121824772039211793033516856878252488353362316114601648283000470285799962355415236679793222028300363269098055508768146622295558520605061929073214182119371789232317649579619392040925209760545367829922056180748801520573615958493362354759722266746073167665559517330115665064548949108224781105209477185996482838427936835908628095984976971763847588576546711526911575227723834777166546974580481233898932391095231281066808951144715246404794092815715030889001503411537745025835612763606868595426444328185719054678981031906517069053818014097378195842994212114655121274441587352233962344503977568014022103753746245155377731567881707798320248894538965304431173166787756466754172017248964761395338252101379159665570038787430413609084405771881061570504874798938147975859741188275899715623228176466604914530413646701380954335626536855042567682858195964393057067054926365491996404136759977063359536587476357896887310318833059125159040216458517809560378275596340430289950741904454748246253813419531512842817825164753098427600822822525751386494146482933205599209479707355670537304910235786756765735676942257022782487272460319395586506416410577856020162542478297007858017971117820459867712942421592075437350300650253318700152016729451625777606538864569768196981953793701746228569670098684931608441041168186055299750286722849798879803965380906683295049159219652692950000568607539859929822436780342378682717222115987053837399435245511581687517944310039951871754392242820302158223506797474781427587494893871487761535423015067046971717078471069773009080088758010317921941569191496431823868219969653392746770239402707643626504189581176139461012682183811967900162840538078477798530432629173761431808234241539710558082599236329352924544216354675575481738758420471453744275692904362205618821209601042205859462331315299441537882834562960179164578037870349577256069102339606895463473324030670492785108641044651728178917793817229755376610990888143529652033105722606666660851934671358632550738075407823174761473572567747951957325835673297024230664125916937521192354473322251614603053544824323942926710713736835630376370217410463123175159999034115186965771538659993016871454694582390882103851634213363223154246318966080079263661555862666180508236570425165322144002553877633277736129580280916508723639765932224781962206908209452726607790912614918006074762135183936979374150479567087667455465055564430690519835143754564075719856452045344562716203369316115694573127142953942956626272730746621334200521080169330163580130444324019019465356013906431817114488782634207062389353594362348145961731403796086032006230655266781843010933656760502364214915611689638676139417715758981408869256718948001673283759520885366856618507866623424)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [20991059110099217201272887377751008641948596117449404911371738352095747092380353027555100228498078482734621108507016828135976,9119512739005482921040667547312017328683771122854578014421054205587341031705491798735630876059890326039538367,38182514090475191917535129632563858442859262119034597505903147516954957536234624627116099475576860632191776959263,16588309264941513648285877330688357854262126043417365903975723748165337183739224702007036923194185,5709606070470958778609252674142918364102765388,9119512736544658969445906408415997647449773813300225230990646024985722482080349557957039364103677320680811437,670513572756935440783799372440921282776309748688071634,1113222590450900007376960774905848033625008836998578632596263818408892142093499730730068719421802189794303]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 31821581848074957203477777897358463739013547188761946682636142994145966802957900029541191743064381871654811439441722176896864620902540808737460800699029853294672446826018114102849843956782148337932724067148065256947885506171992880280950897247231216134469157038281441831114393950907712080638135225546126186528739602456863180414427979990925608443629231554917269822560712502758880398363596767853299227434996209266369176552303143837480801285816709549509071543205123502362581020394379534696275149762521461605709869016779340073670934962721411934689194907569846317032415946738681894315443709604841613667935605078072464177030045771381935390847644600010134136653053443526929173408032067955044568818389222297482595738982928404724847341090601806996463318994347819890679609453105360787653711855083734406385385178926669019630507157691236946640561928307157164548460158538927940664040097955055563583786424226993259837256926627033118694478489728004457802192708669701442432267287464536471831102697763283295114255137637967731613512405928937364737047892726508187783191615431029938921403452084129398321792258111451475530463389469886380061796404864520355144305568368419022571786643900653269843455673678092707053440284940763401591735239244145212253881905100018321979101811264219679374864829693909522042484275678252537816931358422560590930254778236937806969265349071149867951994052966681182255743733927635494528436819926751121872819876857039218379481881694321812599595348448928768091683116866965238827000674822155166013497593667660270433735233949080280249016644407575435227485158188467933885164714178450772005191841116707893885304216690064362356722142987133873730991741048692787960874471365407480986972155076846821799274728717824054848473142004509960791402663949187426723800136635783591438832307658117920568557313307021814462262859840927750377813148771022474026221077104242759009096458923574529375920147036627629638895941580993738326316442740965891021489242680068285413217967021091551050957166155106209986577720085277384674196924369362386040024389288910635664882890588826891181946876584563494098043722082623578388989584542111416567124229554567856414149797763626843216405785529566536862551562480163722317782571219165685357234565762468086191377771720671640678234338354771414029478862324193008072889790788385771994819049500617470496217398979062652921502209769848461485352690052659342194955355186000974048118500566647986242941511665181342852997206012398381216641603430597676327684927215126258071311534292697625138011254048359719795064952367383132218893469218779774029832091417810870061312716649456019438131795246331056409495234942539397290179107426560977273317629711209700665532116860853811091600590160941249042933326848286675900922085927165022417184975312406397518961816780753143024461978004348642446151426981272668491584755375362421908411566256144583468186411790722861593934190440)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [568963797248530267438788307609414848929995759069493952555408855286498927822977713860239882302872289914051,2024940095818055865269272135093793683381607183034346418364691198776110728835822128685985672388,16855295412766324345599209070683943268077310451748808279828872411125769042914144614963027673984199,7780116269236138489579613979263509135425953920571952224134583771357407017182464767751552569715541497872493769,69453588600580916118637066997176472188787380260021320515077727019777682392067915064601340843640597707,4660951427059959950858553815936326442434525259943200751124275226534483575883911834746651132218457322019728588,128983095350493317943826121997978807315475684502735,2057531178316201702343653491457726968664147297619901018262950071362182885574315749644269890771,4660951427059959950858553815936326442434700504533050902246558688597456751154287286021128917722500564378561749,4660951427059959950858553815936326442434700504533050902246558688731283005735326281563130557187113080687013080,2351397213461392682884856313152578712715644823021085968472399073587338601887746867280966725426794273183598604709734805885097431117036,9266684129003307663890950638389699291580360786311410207594767731282452527425365832153714907656803311100734702,69453588600580916118637066994526066785301637592479415340125640379100505833287094687507111206094745000,1219687656184691652853629874915757802433961,568963797815958864843874852819157539105191015157910141512893336075781698532590627590763272776487377415619,2582562669242649709598496545012775584424245152350015335211664910832125512705795858536584833474292726939940018160423513599]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 26289494373233296201808186246691888827303665947762575917712156463997315804392139622154265701122971837288721066262796797597128724485622176607671527220828603788655733991076441935256018389571352321308424341966805525807168630039987780389826572596829846558310482042749167711279438364903865713501267229021951190549957500472694475661468081967906113500921751608145149652022947001887933865660777887644563641468433596215936244012658202481827377015919838955939963074736804145320699722221486613853279191198452495328449524776242104381248265356500008537133216103412146764770788951103935393365395083994270120946817828361269519528990580082232429200720038686667088325267099414812156453904595012670817372080626594582356668181064367075621300656541317085828466166687163100276299534875948388526318094208373225375802157080556778604153677280951170629740219937946688503970201386336667261691454426636731389781556641903688491940671897261580014582493290166893463743469823656396165438149990089952072925401209998433697805728723850474243446749603820811747167005010246372009405586161719444893545878242604625923929733447226629309105133177924235560476264652515295167620081781817551059879032210704799402643609908957585221096761503499102479392173967847270902600449931251349510600150409515744219394169300719237537890210248398637455378760860155294397150534386844842612000025922272496258204221384972471242192251181612746386291517261299029752502803201002164757614600574870606480474054844106896722372904076945883964306763483005608080847599093596406893043925841218642880706980171673471781337860050827250724314782398061388416261596355403353028687667066594473304184268261661585627887927448350926449100124960206885212393692200209303356445877097379035950698769125562220598082866568661273202292494125506338379406478242474448432920184606905763695144692994625835907097796189000604641619119406041321420713017082315897873368943400919063176963871818164072274179253727360480688943440738700307107986600793693264235174809107449864068693406420215012617535771355904633743644116422348564204675420179129647934428931425433850975388998842429676512636491047399184051836893457881180288653742892015703269876298698142586652302439094848742298831984700486410459886185047436403649627214593289378181128959924034511191229733439910336616160214386946795187730143591810471704382117139504238753055552297728459278985489875520002056060569669839417587469185168658327696062867202850064268401471079486022753764170697422114282757442498025093339447878849995904455150044401627764458735980449224694310787908898199286034092596395524370241330409628159090769675993047182164839458938368481579027679648995303707097948335112285508373964732404329518806407298880120723478610639532539915228730660824559553078707655376280975542935645918545924651753244129543604803491733157589450275440461370198767511850228783552539395838)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [148890899370231158118428102547416821280,8478221264719350112138313842105232761877641307675709880386430710339417215977428550721081031372414,641552095899138089866835554903323362650170928628181521707332822934749928444107717194509851030578901826506182721908354,951960969014134773351197562559541108089802906204587542212516441084120541491422475110204026855121217498815,951960969014134773351197562585776357640990774020824071007625806136181289485004187757676298875376658132672,116206072773551609795646028293901074485106587705554349064524694726602268080064015960489812800523317064,951960148160934787445932263783637602181993166483901227536587280552896567720630422879577284880272036310910,7798468738473829225338558033844239072733408207989327752478616838644415017682419229168652637873075998435684230,7798464258163792063293010432665626453239055238243048074491690839800406732951694813019170222175321324796358553,4287251065323148511068148177551561331552729540187852459143090345675497210156109241184734962032452804275297500871348301748,502199131250533535737009049264308542368906174230090496523935502675665818680329893888563532487019405389425196003657705946817806843361507707242039179538923030686992543743]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 40518430678702071177073016077225573873307542744308327148821595807242517164347921648081646349031280235944725556871344066292868602963001750953149276666200434598229031810109840900672783748947500868796991559530369456532566189358956074735619481536228854239074450027871393527392006403239475162520811951909619245044457835185096156704055793225612945244160721837673976202832588312577336575004523543733402837031894859257240429616816911767376863220558693655671542019118628039221299939199364799976221026206274692025672171426427882943154482308179755355575427567255646939272022603490130907292675924177357090351425211232779081980902688732334181777652727823088817661291330761216746427768682433996328075690907467703685174329094850716582316472943719613185774108935313780567264863146711815314776153544129692916564769437366138161048122182885408339966231856162390667052889320790574087024234963973389625837838358250843836760811893771848295272883267434866045167061165526702819069414347467176442965522243384489247388664384902607552569264612174737837654469881157659884276667837697007299764599294452579561755714711006911748116298728406706055426362849994395694631206383060880967563097230321768001445898018107578628764846358545696298973008027284975160502092031702340006155542052089536840671825295909770525387531667631687787765982329972684270898138295593536192977637427316722577442945280410635976446497777028791356258898970860890972912611968984557096476829370835664252172375074825062347114409330229014789141218558680886260353825858346986108090122297965216361443065843964087571537165579975962426498534361525418126435399098362002611308795738433655538991008167104292146106547909280778157742309956697916178697245832721129496954875203216301640256317237516007124769737909972411110297559256200273736892492008023813378300300575401559487323214798154498932678353142824708468972260627045607623328639623023940630892618075488375851998938202387501955990840795182370018268790563825695212510329811215708225351629697245059915969810870541831748989976368420177541434370459081270365915657863356005065740240028201524263041466840367085580658545969341402232186727773335343052106927708436102428668473690488044942533555575829253376879003106874358069667555077755210392008499960944786059925906909087602782261769832383491661401568417833347453918407068011157145175694509059243466187879322492249903994489522824392502920517087864784518390688227263860207879949813546451180536828113107649607966194903445779291825122842220697790993126463059500775584732832108518781863854542345941347515850087533565612832460511886163520345160211797674114137789239252693598849034743279642808091412542248104421228358674503678734913303811555330300100939642756881386246370884404681907048150599338829268751705277021191290859540532884583860989854052)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [14185323849531036218273603358261899770644350442358665797300881757963034625871695094358986708857016,4660951429520984187924476686548940441714462369755212787748853776179444401360501407096068928384719886200451257,529502640778161448676728629291986547815198367964968833064781713677679007918562515847064739890851457616212215692636346,38182514110634261729027946306312291331837757121818754914305517376947264517048813444552464839537740608050919747771,4697654129345215395893955434182213672000384937970389133183021072297363451847328151327311974826450918511325372,38483182627596004523163280927345497571441332489905114792755595778130553934862000786198550586338357284253366071485,568963797248530267438788322434422320113312736863318700910746780364554623922983269194402378388955419750590,568963797248530267438788307609414848929995759069444840856525680950595489349639093190256637623838267519167,568963797248530267438788307609415401096699652693430107132529752057192957861326675701493288900368858722496,281811183563557262187635827373723889857,19262901058287587892453432875403474319749714325196547854363096482573499649785198753190901541099300772520952779689514887226707944946118859,271179956122053063818973190203661627596,3551002416366300993973908173978453177346959383858744325119479771814607277632054186527034447356818071646270761881563148500,4660951427059959950870988961036036905005197424223704095036021366718774197624962985179343394809612121514553575,1952184223527710454478109271621700429487677260635342996481759338617167597924878530377378267370370609558542374785736103849018230157574,1287211732179710479923003828034530023187665664093729135,69453588531314729911961469664049179205871004589050290945901305096319885224518954820981178103180145008,4660951429520783902469231726844762125468476211159515980750185226678132875616310234930720805607634351568302490,568963797248530267438788359487890876054495269593499983431746494623714305595666647558910485166749802148303,568963797248530267438788359487890876054495272405739652572948038895075846394872811875281494360737328509405,433460250674429746526986874374439902242093557041653048100422970699903933038196477346973709621900669169621771294454251,267475835586095312698841541880048695191006809024055990553397694567426497193343002067571677539728349537245125676018052179761836781324506837710124075387642919665677800026993124815359]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 1879696480871558231197738640305225371513239516039268909817484906715953261383598846204728526194883951316727198681544716711286116023202163906838809353784275980075217342966222881708528047579407065715812222536928081272659465204667171613092868642746532315429717519554783285228945943392403465174564856114413816516295983565651681101226530759510772662649672531225139093358174225495869291928873844260998851855408098114935781908178696879132642986369537697042909845400339849376912095397881710540246507992098650508053864372156355190046000178618932870327987469823093281049146743608493310827322321974933873062330490018310664073421913545458178471840417157407235306965356770489465495390185628227984859736331688260618995983269410670567470858335462934396549237243889294473217826458618606301111575793148526706530978641830478813965348410153460056900117552523387688342666573354178529492200678870350647933781711214846187717587400232100709498349302691761204318813076756009781979145120059554735674254980607375788205536191607703915779934527136266855518693895597972497233341925404217613937591620510388661648618941320346299827532228009168512593328057691538369049698918290225614115862530928325192008994177487386125982306716945956389690959310066590316600683749634281057832485998756682795567186627499420868339779601537034162314696691275367498827346481992300954011975761963262184066875919111668980822981075873519620195713037801081473256909106028839560444583592531608554460565616226998534411634421895565132888834673478108593913524136721667145630777987225839579227542452502929087436119402580967358714657971573933536608145433437901276244912161867604740369728587349872271278432201987415187759114986627499951536947099135949888572486860736851376409894832135476105826259646607191772817538704441719655743164372234803712956278016457958863688620323619480037704775212578053890316086435788090997742005698806608443112812949960771999792100655834738415892308101515414553882306872073051536998371618660549173644773852910499571947541296105903374801320589032819643504131739126483934906744434249385627292647473615194422426847651783491867602865623034468992547040344209119131494476775575181600322473911353992334027879735630923376968091972764991480698353664436417921548503044518054352333682731194004355187527652152703178267605066239291979963155016691277237826502529049306467899672272247837566760337704937632577396706531234132105579347869622323652236637110612075320915300021029874035973335709200691799656108117381688865269167448415172585873367384812201502242306417877931668370839311171337065053844511058885153113628034098251969055839311375885520323682470474531034315562307159788809024119982020511514830388931502147118301511457536990782076984259811821097212703066027915049264746553010049968475643597029865675894594016847758794786610252589418998055402992240911283387345536133780549093938383415479059418128168271960544103510766257217519313)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [8478221256264005116206234089849753321029175364874303093905855035242769341892753869348535967789608,33103021987555305858137285286703761,233962301555014424234168026778808660629,309094361483786399490745605321986156263564352523688791244347297052239343957295163848681862808939219777095767605490379,3496051482825508956677266289487,15700944334010116699028695887540284235994641234,28559851264039846780327855999464279,8478221260740217808177895257847886731392807600279526369759895704426572682543510580953917968986968,568963797548923816219388653352241953110748085109683155975709588434526813229818403950378074589308909630298,100895417901880646492144711627553221039383360553430406349564086788257614750239437460244640249784939363,69453588531314729911961463331227398551027685172950990164359923786641908969219681018800544152291488613,3644632099623214617723770680166,34401264526974030852446775298765671,568963797248530267440306091792023360455860622341738370724970823608518307396724192454218554606764249166696,976598161178053950532957018121030967178838119385427409149631171868227845357272349541664174285062358020969,251163473915551965618121764093960811583557348961642764362581041928949445617649028440372074,3644650234838350151290476475243,65538393181148102350978940046990585229632325875850732047213096295727304236421658740200117420863590307356465017708,568963797248530267440609633806433630623191789269015823216369067746837802851078168936320007995798109401965,8000292136371018525524349741904260165273331321693855775851346622576103930726392711397121125798831933064590190,38182514090475191917433272860150386216423630915968140380542234416348821651321246925504163875011900181357493597039,28559851264042208053658880926200688,433471974654089476803455587643854147625361252912444375624936495582837802445319113901512087894068815937974347248022388,904031575804392245143645056591249485087679647024526197,568963797548923816219388468084899173404853510156022751335050350706231451093922130420085283069864418849654,171958756229932787312570599155003860389792148403716478162182671775361820952443090217693048549503007610472423823355968946163528572,4337685633254533444459864581259405615480263800265008270778072928937095047944201661061545201607875583869399385943459345278,4660951427059959950858553815936326442434525259943200751124267918847847400314066386130527092048852889060356994,18198758464010560716127966094166574208167719811,568963797248530267440731169192343816574062811024635077994707435672563637629276173557527542683501594784646,568963797248530267440366800194905414489326856530957134470602556795516636091969154979598250172207027303303,568963797548952337209855754575434972961069391418028035153481125575890657688085131852689643573611770000264,4595523601084369654546985956234,568963797482174221346860317050630853887948950533604500295159923912311336971073141059345938380370475070347,568963797482174221346860213291872640280972523246535449306990744581368359005124592639768043539588104434572,568963797482186446049516638611900397077763612811405107082686399025040518320045930371646519691744737604493,38182514090475191917535130130372762075702888708835792600928677597755721891774449266812723090889305737291500729230,2562385146628709027268997480468879027911940847072997257583784289113747202268289723193434766598100312057556703976624337808,38182514110634261729027934369947488992213857779825736171899715667157700397860319683877196647004267862850692821905,4660951427059959950870987503975080376325593520389965393245700458871979853526091797877182737591077454770975634,38483182627596004523163280927345319707555037485070653875673749084734276078942898435256151575068951785406906610579,7780116269236138489579613979085643439658631484891056403835635537276550329261997008424048775501294290652476308,4660951429520783902469230269783805596788939702258141047896586072746717033198500458024360217128090252831994773,529502640778161448676728629283531627778124461287292356974877031608938859179390708406274680370721939072270566728774550,35534320707622490829289561547261285272636416345380208326325360481394091062699563708856536947934575244244988045188419253547928,4337685633254698587559760931066246663042381753830277640100318976811849443651406558678495268218456706100156480357576848282,1219657082399335387941845049010620176151454,19311102254584505124714181668844452,148890736269138178853043160490936644520,1807739457644716096147189714841412342035369,2562385145275783349768037636078769896000346582916814229456186311059831353646066974013283035023068538713160512555326747562,575683031775457228851060787506864096178809392317029048739256801868778177077990283123519905018454948819883,2595513315210913150309233217101654731744354078239782460238416637006847785150995693544303054920498013059876754372932747582692143510451,1952185577370334536907239925144251280602766829208133707329696985744587757682734823014873451011747956238378087881303663296240116937654,69453588596502367953276123160048127741301174116210437533020713768509121075673744848689099332670043064,4660951431434628286654365703594920038045607676805287413149166248578560361126493166810578325305984421776700346,38182514090475191917433274352363032808835411162565633924933267970127628616283950228007362206429428833292287849404,2057531178316201702343764013759088952540340040122126762634210470955515273240590709787052848061,18418250380649432011517205115319232,15992304302617890953204657059897092306016626478670783725527239538043737701071252717387468083932741576959609191158921721079402151519826885,34401264517302033945717974477583303,18174296888574596785424564829467594,4337685633254533444459864581259405615480263799360051276306920871553329961948930540226340456358322287486202969167090529227,36602664190497865642957,38182514090475191917555499992205756847041362481526590144452353033987250590200139999448174799103357642544196465615,312791155429172772188714902556088338434739969796588119811973729216222375571288938356092859541085868947021356297466834,1128947556130456135440740316736933140349111874533287021380109281742974245862132384767869062022648974914515,11062432868255598317423540472862642655735329749,568963797248530267438788322434422320113312735055219150001453064450559825954867843768447336152386796368856,38182514126312474924272563843910323009991497787580082132101639860286696276880579004937337252236472943478474650587,14185323849530489805591477911247611725334083455766131493123921845726008539595013607026490358215644,7780109544806457206649270233547169205267491948363375057676919252491225845660296537210355025904552201670472677,19310735824332876508031026382451686,16719131883434610933633994961012974452716693479812047948198130070815151807960362336005335780975268236946584662627054307400421495812502503,38182514110634261729027934370068935448894441874209608185064723062893034102825689549407937441516725324296096953321,3551002416366300993973908173978453177346959383860179942286089569991268309550083355823277492401165663778211433943583011819,47489730980208213523190233397257764654875754570555030962535139938316891118,19536142111303806035942789005163435921556686415656064412707876842268649771788232764883690700258641894477493027961192398801044484057576432,3105681168618019096021921410957780830946529025177047325398269379743782645213420641447797623961531594997755262267364779917878650582001,10348711020580945146616920035638465188976669683,2308629782568823608051042810886903964120053,291121297052627109116717113934910174198,291121296498029971516866750780102521847,291121297052634362819298826292182234104,291121297082375147793082034157992653817,751371884492656922194650358681066602851423615590872058,33999951886831633801364819497644424054291312252625412831214020336162893517670870955003,10590214998895188163355958865274285411711573712838776397679497689983488274351471207766533340318184577262315206059131487892161487228053603928412107772,1292693544441246254296359964420350848651094750183977096476354283299172801705249384337536700860209756053796211482891438145249015742460512016905215]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 4127189787036798908085940869398775783284180162667422191614012703424351181546783285950493985363570230077465237312257038576021477966272303908870824109984806225718836502566071977374913769710053810969291629384222584327100980239269404843662110606568942293688759150785813103173681669749542321492605963361667420034700293801490217281476860046147436422671243005629242975143770766928580417374710481486892900428920491447337510990918732138921945529861197881468884023190262490725663656292853430377823245209352072868276326588192900155820635518656723411469781149737196915554632341849291165897205564358502172994386826343952849427291402010498023046644875059005434446297159861125283193944306109326896828286594977253301471286835091341618415582407890977361659539627510849264993684872566726374343566890021829257570874395804011810678520145829301777251452634128501205939522509537767229097830798512601710729559405448542905305236117466486712472898569773027650996422897742880102106561199614065233102282273808186807342788137529779684986082091590240669471610242137471703983289361197369828738621235894967795455263144988931677456938267831928974645003035657961324397785235959192588282530670555173403426098403468275346800964055853484711566128931021552459085038836381990098280088508039631931424094131852067736461993032670560515523487846050429138164988850126776627674128240093773921142666141137213578734374111520845935627378082725745394008978849358703278807959097577388658756767001387895385259214236594358828821389931211405779258493733629929864787826245591653227094699608491841290433148233119445402835632604595953480463146152112397478883824376010345262410532592257172428188806592626300816276318332503926423528054213519726042491072782200760904052578773896957886943647932226427387179002903109584284933817800669053747122975212561441793552954680796461771545358445309342624467230022874424964816259772348420399580775900726441915721491361521391712956558993887592176831145132195227602925145500482252386857448164137594349895969294691354623763004557053847779843584117196311906003843309480394515956491124733836871102732041440703742762099618903752217698700131994886627941052973072135402097345941848983106233443978528697848269324592553119608595458979802263141971388382919695856489744406740449845065942262749181320461413905931686532624344524082186213974429209449215408081669032730631090286860301418138810961881581667829151897555354624787501512819927717769814666793860491409985029023974111055609427691119601678127286643079521994426707464478862008886426574284644498735225701497764231977114103590822326975436968561843094568469781677852215651671809160655191457410673494912464390445716680407367693669499396793565273558134921017184215294088247539368443354032463696999858709807946453240297110821562613734417379705176611460972238833100580396269404035335118398675591556688165068339660668631433325739710486371884107626721631126422769769637871239538849303421693923006516795790800723724215227029088102206988879740463855604482844199082425761422659979833542156902883994763005825645506127102252387808885177187818066594756421481938054883409419045235456092259510998333858843323166883858974867514208116260570712950587837546974521063226404338640168983773535608385471780168577462153370699389195893073820325083555833390433372)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [568963797248530267438788315023728608925076226942241740095225083497864682317668578389150862253964837106701,276885774050063736934345222945875453507604740384380156543675784122614865371472517607441424952316107380485614598739523175782134812,312388295710432649036156140141184496677,2562385147680947844296314369423830767987929457609786435082044663718614352388133645819238059280101492974402987346431685689,2351395859370771722089099432300750561831292356037551756567443717247427771877946018245499011425780326962567707605290396506383129359450,568963797248530267438788307609414848929995759069444906706674203350422822826067193089530113999429641024603,568963797248530267438788307609414848929995759069444840856525680950595488781731624288009865737921800287332,233962301416365139686613460215491245166,75759195452933551312682057603097157728570862848234845560652906027950928437716610216343041302675212903377872729204,41650641803625779479345623239055285461654343190342817051558222715265900639445556220097655124735085926886317752475105764684918,249804955202318273822776221595069202197410767209013254219588771096078333570877590420662425546890427589380132085763760746647368830,238303903487589665149809561174835361401704935206071009195519651580149872764005715700057794312957514189255137680823201085966628005,20991059110099217201241528490703454002112377006457346251819087716839830133287131270097091008883929073002987964481203702183191,69453588531314729911961463331227398551027685172950990164359923786641908969211217799959285021993448864,69453588531314729911961463331227398551027685172950990164359923787971461562802133868350462141407540687,38182514108394516986850130159390046707122064052140313694367212814968904732992704510464396598856383873518214952427,4660951427059959950858553937382787646368257917344028923071099723794167378285245216345509200203846327925323248,15991860620635048307885846632708403128318933135927257435398789374755044828915020447728755236168292847399554342530146601301957342566397439]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 116958416125267784741604867822291456495199492204437767169736234955251134453995612093973814867353878133957908544527949123679300031864213461083661017461752789748969626616714121781232551841123607613935279229443018044765179833124250290749966741959550132318557381588074903786983246471166073304403719529497821933509660051666800316566060310552627572546133842717642895611723542954215227056230122985126691546245308617818580465940827541590885478852489738931145330355044139664416169803900684269678248215189228940223990584211403565240719139464425709629544391361866485301722342136917893305042255667754466467366942996672642372318267394172176466934764542200952879378374346925909245210186946046049844144691842046046783144924669850768857751064870422396420962308229752525307937952521209756828800961187129268861664601208547778686572070502324013384820686501980792398518470697815303770538100824865858732951008994575147816643792660869685862980508599728609057939692376926537231390772010553604182778272013324936096616173387898874080651438953652314156958969569011601057192207658979658194820991149419212344587243863581043620775052377026024765084020597679588398522811539445971045017686879305419977241903205594660759285455403254591035166346311777991662470516341296335018571934678464695346549158316976646783069610399004230216393176108453168344665308612532396466038711714852235666686002418752182183565305626971873762005504499058643000969713855233864434638939037608466646897145421889000041896626272378180517125412393705826635285220346942320258695166106628731197056019248239648018297928687908829838188380396146385579876740900669928271433256127970799738859945966601266716552992883079576140927678777511841981711272176314228196127046116791754034101609658041593175695831037459033980967297734881668584207781628513368499357020626587256929494553566855064763809432311735205219646032956620100449270046817700257862450956058062170467947260823323736281852079433244847257786890997408581693113363629109088071161462021775937618036466056900964871416790847465444009192921774541692013577482410708544532108486095948301110836311400043859432427125032504429118848475443349370779151757264800201891104114526609411082162159651137067331921834462253969041014611658728875465833617923228327402141054340773465360893144157704173145936144664738261978502363841621505358554302169384050796979345318355824700864246332002061633296812870952890250627531835222977601690691571075964687971804907889946017602219949038985263780524889212636376488671086309398961607144338893202777751862088853884800120919884287268618507400701143739705296932068328118366173382968874114907524140736086028741401223610963172988242944149506097077817379700790044851896334949019559113697336587705226278724094392210156535191676849162543607079072836113394226450527577039674738804334169132682273168030248743267406736984414951582755783737677536258136793326933814317223044300415710800270171098524)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [11107034379256504834390378075867420017388959678,1034939118196289687036893715429714300498778897120818349179327258906183412230589219694807463874,4660951429247377561871353779222417810927986332844279829198229115922224356450437191505163940108847746151200752,8478221264718803699456188395090944716567374321083175576138678773502878080141636106972174089304062,69453588600576439905945095332585019118119930438313374320307984782707410717561725693929993672725739519]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 30552703847029860880269418733582820204752483797239944306680229830682894625372116928351782907517199106814910217938474300208141667335158650001356368086606341394983836242241501947535629368737905732604764934937792140591975065650864392889271706850091583650845073549329144820552593329441559918181253635281423455191235196494325039090063100944407608077452397262035151193278836138208760201989930735915650427470837698959903561161887591608179509075120390769392871466545074852670500193292098324353283569101530213339917620009909720362196299143652017300496822351139024845109490571279855057969942009078791695474586681967077238122036057891994738217154175552078763002121294708434826087130372516004104354815234623818322830418177369149948866427164860532665448025728489551800926359723859550425541548693050125470132820090788502547040093392035851994723686787595937639562676036648395890269437792233692064506115671111742653989919495787124595272997109297784698345593034840947412458907160400681693584388219937942665250886565106675255986583519391904836731580651996337832989790067784980576151275755661060620946715905831671253880540777591089765131842251356853750679026177461307922718007504854119347517141911652352068776448075653693653350901746168956328546645890006662068384862937458879960627642892985821920913474474197296061618509632417633037641559789223619834237855814973650069188748264567821722387456913156845465168973873054601901706086408080961319533941023421193331856777920992342394931821327813152605090880210761239414180786177100698913590488450747461089083465222606651448511340619839288810171290014015395230166607032273719934321881816910185487031013729614369057234342694217012650639918016285250708697484176195789262305971863910384228172523865337507109382767037641173968344181464530085703943445705352837513280565803428213158621770965511242140532263750654416655750869245064584025537781827926690436915470143393977861179138956964841703764254856201518117913681442794206621761794870295912211023984295310381018641962273932408319555287670550399311750260443201946471402885774991804136303732728522909541639706817491835295738328952696109850310421517360704920798165716995666406587368031711438938821414625169052947472127007257981954142488361259647414990628619026512368564464157426683665215818562175489247826310618216142888591302114417932499564445633282152596830186249261011737720733541332379122186116420453968420548369651519106213810732087348234017801429599859039979816201607255219852986779479038713979150947699074170466465446102958294160109813880503815133177429658973966413274352285966095468027823897169250430309373717174852057629950558225760883669674541414569908179283876354838347795520675375947095367296559837671084317662455641751724753941367351343052577183515722395195431820799889201740173982536620541715032341504765467650581329662199528317228068904060)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [126335341576695518437120814871791296447599730405785232367592117855716871065442739688683742]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 223 s20 14336 (Replay.Compact.unpack 223 14336 11565751586121430767306432565871602921977794114802759519139646643692953902691188729312139645968463710663603547187268443512821671067383457867103504443604505798505645549533121836115369227323005377564442497276191602718777624346443101776111356067872826469437043235744607805785403342619062982473568809132628556868039955053336604696267294599623550350549003292872990231050336881432106792879680813835104676094115489355674660053032121952857906483305654075087840997928114881782054404618035751425769991663367334292698595048896889991923864694750553653650218135240131298097020455446256659550678884602245701332588127509822363307899008738329482809956752684396182236859896357438109928119055340297176930756951840738417938649389205243768150497118824156577661129254399739193964652875134312146374039647485667350641537845641350326311449583700390341947142693884073213376957912578103646333939788436188385892898926049362189211004318751248984869809947377177184423924817457871176302798788043048515577174247557697156953192926655060857715559496510839841152166197445418352168849736965231069200783582590706970983922267911826045948081503330009555226505921274766426809379880658147863383302593021716374351699400024260522768649559513030592)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566532242381046757811157805746740493591450860815080211256869060751915221000 := by
  have h := step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))))))) 14558
  rw [show get s21 14558 = 32566532242381046757811157805746740493591450860815080211256869060751915221000 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566532242381046757811157805746740493591450860815080211256869060751915221000)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b32 : f 32 = true)
    (b36 : f 36 = true)
    (b38 : f 38 = true)
    (b49 : f 49 = true)
    (b61 : f 61 = true)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b84 : f 84 = true)
    (b86 : f 86 = true)
    (b91 : f 91 = true)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b116 : f 116 = false)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566532242381046757811157805746740493591450860815080211256869060751915221000 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566532242381046757811157805746740493591450860815080211256869060751915221000 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=65 ∨ z.val=73 ∨ z.val=77 ∨ z.val=99 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=169 ∨ z.val=173 ∨ z.val=183 ∨ z.val=224 ∨ z.val=227 ∨ z.val=232 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b32,b36,b38,b49,b61,b63,b65,b76,b77,b84,b86,b91,b112,b113,b116,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1.H4 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11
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
    exact Bool.eq_false_iff.mpr (fun z => j4.mp (eq.mp z))
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b32 : total t p u 32 = true := by
    have eq : total t p u 32 = true ↔ (∃ i, q i = (fun h : Fin 6 => (31 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 31 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 31 (by decide)]
    exact eq.mpr (j6.mpr trivial)
  have b36 : total t p u 36 = true := by
    have eq : total t p u 36 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact eq.mpr (j8.mpr trivial)
  have b38 : total t p u 38 = true := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact eq.mpr (j10.mpr trivial)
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
  have b84 : total t p u 84 = true := by
    have eq : total t p u 84 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact eq.mpr (j7.mpr trivial)
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
  have b91 : total t p u 91 = true := by
    have eq : total t p u 91 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact eq.mpr (j11.mpr trivial)
  have b112 : total t p u 112 = false := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j5.mp (eq.mp z))
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b116 : total t p u 116 = false := by
    have eq : total t p u 116 = true ↔ (∃ i, q i = (fun h : Fin 6 => (51 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 51 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 51 (by decide)]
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
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b32 b36 b38 b49 b61 b63 b65 b76 b77 b84 b86 b91 b112 b113 b116 b125 b127
