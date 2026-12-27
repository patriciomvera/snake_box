import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72018749857795)) (.fork (leaf 72020360470531) (.fork (leaf 72022507954179) (leaf 72020360486915)))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483))))) (.fork (.fork (.fork (leaf 4301323) (leaf 4309251)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867)))) (.fork (.fork (leaf 4374787) (leaf 4399639)) (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 37933755179011)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 17, 65] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 8246941245443)) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731)))) (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 39035280089091) (.fork (leaf 648721082183211673325238550535) (leaf 4276487))))) (.fork (.fork (.fork (leaf 22541129293831) (leaf 40133315338247)) (.fork (leaf 40134925950983) (.fork (leaf 22541129293829) (leaf 40133315338245)))) (.fork (.fork (leaf 40134925950981) (leaf 40134926016521)) (.fork (leaf 653673446877058986332691415044) (.fork (leaf 653673446876986924340606976004) (leaf 57729259741193)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 12, 20, 36, 68] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 8, 12, 36, 68] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4227337) (leaf 4260105)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))) (.fork (.fork (leaf 41233498071043) (leaf 24740152582149)) (.fork (leaf 24740957921293) (.fork (leaf 42334217707533) (leaf 24740957888517))))) (.fork (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799)))) (.fork (.fork (leaf 43432789811215) (leaf 43433863553039)) (.fork (leaf 43433863536647) (.fork (leaf 668530540958528860065840054278) (leaf 668530539777937239348428750854)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 61028197326863) (leaf 4210959)) (.fork (leaf 79716807745545) (.fork (leaf 79720028971017) (leaf 673482905652448238364382035976)))) (.fork (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)) (.fork (leaf 673482905652448230117843501064) (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 673463561658670717739598970888) (leaf 53331750035473)) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881)))) (.fork (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4374801))) (.fork (leaf 683387635040034771392100712452) (.fork (leaf 683387633859443150674689409028) (leaf 64327134912533))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 26, 74] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4243733) (leaf 4325653)) (.fork (leaf 4342037) (.fork (leaf 688339999733990172990170652690) (leaf 688339998553290462583100424198)))) (.fork (.fork (leaf 4210967) (leaf 4325655)) (.fork (leaf 85216110813211) (.fork (leaf 85216110829595) (leaf 85216110796811))))) (.fork (.fork (.fork (leaf 85218258542619) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891)))) (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4374811) (.fork (leaf 18143888236565) (leaf 703197093815532109814848192524)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 27, 43, 75] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [5, 29, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [29, 45, 77] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4325661) (leaf 4374813)) (.fork (leaf 18144022454287) (.fork (leaf 34636831121435) (leaf 52229017165851)))) (.fork (.fork (leaf 34636696870935) (leaf 34636696870927)) (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 53328528793617))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53330676293663) (leaf 53328528777233)) (.fork (leaf 53330676293661) (.fork (leaf 53330676293649) (leaf 70925010083873)))) (.fork (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))) (.fork (leaf 54429248413699) (.fork (leaf 29140078370853) (leaf 24741763391493))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 55528357437477) (leaf 29140078338053)) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983)))) (.fork (.fork (leaf 30239321546759) (leaf 56627600613383)) (.fork (leaf 56628003266567) (.fork (leaf 727958917284696619459446849542) (leaf 31339772715047))))) (.fork (.fork (.fork (leaf 4210983) (leaf 4260135)) (.fork (leaf 22542605918217) (.fork (leaf 57728185999399) (leaf 57728185999397)))) (.fork (.fork (leaf 57728185999369) (leaf 732911281978543932467369508872)) (.fork (leaf 732911281978543932467369525256) (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 3, 51] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 4] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 28, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [18, 28, 52] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [28, 4, 52] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960)) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521)))) (.fork (.fork (leaf 4358441) (leaf 4374825)) (.fork (leaf 32438747504683) (.fork (leaf 58827026571307) (leaf 737863646672391243276268879882))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4243755) (leaf 4292907)) (.fork (leaf 4309291) (.fork (leaf 4358443) (leaf 95111044505643)))) (.fork (.fork (leaf 95110776053797) (.fork (leaf 95111849812011) (leaf 95110776053773))) (.fork (leaf 95115071037483) (.fork (leaf 95111044505637) (leaf 95111849844781))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95111044505613) (leaf 95115071070253)) (.fork (leaf 95111849812005) (.fork (leaf 95110776004621) (leaf 95115071037477)))) (.fork (.fork (leaf 95111849811981) (leaf 95115071168557)) (.fork (leaf 95115071037453) (.fork (leaf 742796666782183246296282071052) (leaf 4227373))))) (.fork (.fork (.fork (leaf 4243757) (leaf 4309293)) (.fork (leaf 4358445) (.fork (leaf 4374829) (leaf 34637770743847)))) (.fork (.fork (leaf 25841409253391) (leaf 61027123585067)) (.fork (leaf 96211495673899) (.fork (leaf 61027123585063) (leaf 61026049777679)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 61027123585039) (leaf 96214717030447)) (.fork (leaf 747768376060085867642511212558) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)))) (.fork (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)) (.fork (leaf 747768374289135386171611070478) (.fork (leaf 69826437963823) (leaf 4210991))))) (.fork (.fork (.fork (leaf 26941189365801) (leaf 35737416622125)) (.fork (leaf 26941189365777) (.fork (leaf 62125695688749) (leaf 35737416605737)))) (.fork (.fork (leaf 26941055115281) (leaf 62125695672361)) (.fork (leaf 35737416605713) (.fork (leaf 62126769446957) (leaf 62125695672337)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [23, 31, 55, 63] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 98414008639539) (leaf 64325255864357)) (.fork (leaf 64325255864341) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)))) (.fork (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716)) (.fork (leaf 762625470141591779518863261732) (.fork (leaf 762625468075538427215415115796) (leaf 4227381))))) (.fork (.fork (.fork (leaf 4243765) (leaf 4276533)) (.fork (leaf 4374837) (.fork (leaf 34638307680295) (leaf 35738356228151)))) (.fork (.fork (leaf 35737953558581) (leaf 31339772813353)) (.fork (leaf 35737953558569) (.fork (leaf 35737953542185) (leaf 772530199529254877038446444568)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 57, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 58] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 58] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20, 12, 60, 92] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 772530199529286403885239795736) (leaf 4325689)) (.fork (leaf 4358457) (.fork (leaf 4374841) (leaf 34638576115739)))) (.fork (.fork (leaf 34638576050203) (leaf 67624193450011)) (.fork (leaf 32439015923739) (.fork (leaf 67623924883483) (leaf 35738222026797))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32, 12, 60, 92] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 25, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 21, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 21, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 33539064504365) (leaf 68723570860077)) (.fork (leaf 35738221977645) (.fork (leaf 35738221912093) (leaf 68723839311917)))) (.fork (.fork (leaf 33538661785629) (.fork (leaf 68723570810925) (leaf 68723570745373))) (.fork (leaf 35738356244535) (.fork (leaf 35738356244527) (leaf 69823350956091))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 22, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063)))) (.fork (.fork (leaf 34638576148527) (leaf 34638307647519)) (.fork (leaf 787387293610796814962434359326) (.fork (leaf 787387293610801321311109300254) (leaf 70927023349823))))) (.fork (.fork (.fork (leaf 4211007) (leaf 4292927)) (.fork (leaf 4358463) (.fork (leaf 35738356228129) (leaf 35738356162593)))) (.fork (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)) (.fork (leaf 792339658304644129070137081888) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27, 15, 63, 95] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 24, 16] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697)))) (.fork (.fork (leaf 4358465) (leaf 4374849)) (.fork (leaf 4399639) (.fork (leaf 54430456635395) (leaf 54430859288579))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 54431396159491) (leaf 46734412161093)) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 46734143692805)))) (.fork (.fork (leaf 55531042086981) (.fork (leaf 46734412128261) (leaf 802244386511814691661852196868))) (.fork (leaf 51132995575877) (.fork (leaf 4227397) (leaf 4243781))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4309317) (leaf 4342085)) (.fork (leaf 4391237) (.fork (leaf 47834058006599) (leaf 56630151028807)))) (.fork (.fork (leaf 43435608825863) (leaf 56630687899719)) (.fork (leaf 47833655336967) (.fork (leaf 56630687948871) (leaf 56630151012359))))) (.fork (.fork (.fork (leaf 44535523123271) (leaf 48934106505287)) (.fork (leaf 44535120453641) (.fork (leaf 44535120437257) (leaf 57730333745221)))) (.fork (.fork (leaf 48933166948361) (leaf 57730333745161)) (.fork (leaf 812149115899509319876720754696) (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [39, 51, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 4] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [44, 52, 4] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 812149115899473287231209766920) (leaf 812149115899509319876720771140)) (.fork (leaf 62129454063689) (.fork (leaf 4227401) (leaf 4260169)))) (.fork (.fork (leaf 4276553) (leaf 4342089)) (.fork (leaf 4391241) (.fork (leaf 50033081294923) (leaf 58829174317131))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 817101480593356630685620125706) (leaf 44535523156043)) (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4309323)))) (.fork (.fork (leaf 4342091) (.fork (leaf 4391243) (leaf 51132458688581))) (.fork (leaf 822053845287203943693542785036) (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 822053845287149898848545570828) (leaf 822053844696854088489839919116)) (.fork (leaf 822053845287203943693542834244) (.fork (leaf 4227405) (leaf 4243789)))) (.fork (.fork (leaf 4292941) (leaf 4309325)) (.fork (leaf 4342093) (.fork (leaf 52232104534087) (leaf 61029271330891))))) (.fork (.fork (.fork (leaf 52232104534031) (leaf 61028197556239)) (.fork (leaf 61029271330887) (.fork (leaf 61029271330831) (leaf 827006209981051255051862458382)))) (.fork (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358)) (.fork (leaf 53332689952847) (.fork (leaf 62129856716879) (leaf 4211023)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 55, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [35, 47, 55] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [47, 55, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 44535523156041) (leaf 53331750412365)) (.fork (leaf 62127843434573) (.fork (leaf 44535523155985) (leaf 53331750412361)))) (.fork (.fork (leaf 62128917192783) (leaf 53331750412305)) (.fork (leaf 62127843434513) (.fork (leaf 53331750395977) (leaf 62127843418185))))) (.fork (.fork (.fork (leaf 44535388905489) (leaf 62128917192781)) (.fork (leaf 53331750395921) (.fork (leaf 62127843418129) (leaf 62128917192777)))) (.fork (.fork (leaf 53331750363153) (leaf 62127843385361)) (.fork (leaf 62128917192721) (.fork (leaf 836910939368709852820780105746) (leaf 4211027)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 64327403610181) (leaf 48933972254741)) (.fork (leaf 64327403610133) (.fork (leaf 117105840791621) (leaf 841863304062557166928214392852)))) (.fork (.fork (leaf 841863303177095435342177665044) (leaf 53332555800661)) (.fork (leaf 4243797) (.fork (leaf 118203876040787) (leaf 846815668756404478286534066198))))) (.fork (.fork (.fork (leaf 846815668756404478836625424406) (leaf 846815668756377456688769843222)) (.fork (leaf 846815668756404478836625522710) (.fork (leaf 53332690018391) (leaf 4211031)))) (.fork (.fork (leaf 53332287348821) (leaf 48934106603593)) (.fork (leaf 53332287348809) (.fork (leaf 53332287332425) (leaf 851768033450220264447797690392)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [44, 34, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [44, 34, 10] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [44, 58, 10] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [34, 58, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4227417) (leaf 4260185)) (.fork (leaf 4276569) (.fork (leaf 4325721) (leaf 52233044189211)))) (.fork (.fork (leaf 51133398278171) (leaf 51133398212635)) (.fork (leaf 67626206978075) (.fork (leaf 52232909905947) (leaf 52232909840411))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 41, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 41, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 67626341195803) (leaf 50033349713947)) (.fork (leaf 67626072694811) (.fork (leaf 67626072629275) (leaf 53332555817045)))) (.fork (.fork (leaf 53332555817037) (.fork (leaf 68725987057755) (leaf 68725718605901))) (.fork (leaf 53332555767885) (.fork (leaf 68725987057749) (leaf 53332555767837))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 37, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 38, 62] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68725987057741) (leaf 53332555702301)) (.fork (leaf 68725987057693) (.fork (leaf 68725718556749) (leaf 68725718556701)))) (.fork (.fork (leaf 70926889394269) (leaf 53332690034775)) (.fork (leaf 53332690034767) (.fork (leaf 53332690001999) (leaf 69825498701911))))) (.fork (.fork (.fork (leaf 53332690001951) (leaf 53332689936415)) (.fork (leaf 866625127531762202371785605150) (.fork (leaf 4211039) (leaf 4325727)))) (.fork (.fork (leaf 53332690051105) (leaf 53332555735073)) (.fork (leaf 871577492225609515379708264480) (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488327712)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [46, 48, 62, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39, 63, 15, 111] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 3 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 16] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800)) (.fork (leaf 871577492225609516479488393296) (.fork (leaf 4227425) (leaf 4260193)))) (.fork (.fork (leaf 4292961) (leaf 4325729)) (.fork (leaf 4342113) (.fork (leaf 4366867) (leaf 4391265))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 124801482793059) (leaf 124801751228515)) (.fork (leaf 124801751244899) (.fork (leaf 876496006111077417330701516834) (leaf 4211043)))) (.fork (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347))) (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 59930430972003))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 64328477483107) (leaf 57731139264581)) (.fork (leaf 64328209031237) (.fork (leaf 55531981545509) (leaf 61029942616163)))) (.fork (.fork (leaf 65427989127267) (leaf 57731273482311)) (.fork (leaf 57731273482279) (.fork (leaf 61029808365607) (leaf 65427854876711))))) (.fork (.fork (.fork (leaf 56631493189671) (leaf 886434585716887172541300916262)) (.fork (leaf 4211047) (.fork (leaf 4276583) (leaf 62129454243913)))) (.fork (.fork (leaf 62129454243881) (leaf 57731273269289)) (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 62129453998121)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 34, 18] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 50 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 50 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 891386950410734484999132217384) (leaf 891386950410734484999266435112)) (.fork (leaf 891386950410702958152473182248) (.fork (leaf 4260201) (leaf 4276585)))) (.fork (.fork (leaf 4358505) (leaf 4391273)) (.fork (leaf 67627415068771) (.fork (leaf 61030076801099) (leaf 67627146567755))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60, 36, 20, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60, 36, 20, 116] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 60, 36, 20, 116] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 67627146567723) (leaf 58830516477995)) (.fork (leaf 62129722712109) (.fork (leaf 59930564993069) (leaf 68727060930605)))) (.fork (.fork (leaf 62129722466349) (.fork (leaf 68726792429613) (leaf 68726792233005))) (.fork (leaf 62129856929871) (.fork (leaf 62129856929839) (leaf 62129856897103))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 37, 21] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62129856897071) (leaf 69826572574799)) (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 906244044492244896076461097006)))) (.fork (.fork (leaf 4211055) (leaf 4260207)) (.fork (leaf 62129856716849) (.fork (leaf 70926084186193) (leaf 911196409186092209084383756336))))) (.fork (.fork (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568)) (.fork (leaf 911196408632676376074215096368) (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208)))) (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4334095)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 55 [53, 51, 63, 39, 23, 119] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 40, 24] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4358513) (leaf 4391281)) (.fork (leaf 67627817787491) (.fork (leaf 64329148555315) (leaf 67627683438675)))) (.fork (.fork (leaf 68727329415221) (leaf 64329148440629)) (.fork (leaf 68727329300565) (.fork (leaf 68727329300533) (leaf 68727329169461))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 42, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 921101138131064978430174593076) (leaf 4243829)) (.fork (leaf 926053502972490749277473783862) (.fork (leaf 926053502972490749277473914934) (leaf 4211063)))) (.fork (.fork (leaf 4358519) (.fork (leaf 4301323) (leaf 69827377979507))) (.fork (leaf 69827377979499) (.fork (leaf 69827377979483) (leaf 69827377979451))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 50, 42, 26, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 43, 27, 123] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 51, 27, 123] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 137997233135739) (leaf 68727732068443)) (.fork (leaf 68727732068411) (.fork (leaf 137997098901619) (leaf 68727732002907)))) (.fork (.fork (leaf 68727732002875) (leaf 137997098901611)) (.fork (leaf 137997098901595) (.fork (leaf 137997098901563) (leaf 940910596906454227163330347068))))) (.fork (.fork (.fork (leaf 4227453) (leaf 4243837)) (.fork (leaf 4268551) (.fork (leaf 4292989) (leaf 4325757)))) (.fork (.fork (leaf 4358525) (leaf 4391293)) (.fork (leaf 70927023824959) (.fork (leaf 69827243663455) (leaf 69827243663423)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69827243532351) (leaf 4235779)) (.fork (leaf 70927023841393) (.fork (leaf 70927023841345) (leaf 70927023743073)))) (.fork (.fork (leaf 70927023743041) (leaf 70927023611969)) (.fork (leaf 70926889525345) (.fork (leaf 70926889525313) (leaf 70926889394241))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 70926084087873) (leaf 74225961426947)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4407683) (leaf 4432411)))) (.fork (.fork (leaf 4440451) (.fork (leaf 4473219) (leaf 4497955))) (.fork (leaf 4505987) (.fork (leaf 4538755) (leaf 4571523))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 108311895646339) (leaf 960700713901814876047806603268)) (.fork (leaf 4440453) (.fork (leaf 4473221) (leaf 4505989)))) (.fork (.fork (leaf 4538757) (leaf 83022322917507)) (.fork (leaf 91818415939715) (.fork (leaf 83022725570691) (leaf 91818818592899))))) (.fork (.fork (.fork (leaf 91819355463811) (leaf 109411541508227)) (.fork (leaf 109412615250051) (.fork (leaf 965653078595662189055595044870) (leaf 4407687)))) (.fork (.fork (leaf 84122371432583) (leaf 92918464454791)) (.fork (leaf 110510650499207) (.fork (leaf 92919001325703) (leaf 110511187370119)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 110512261111943) (leaf 84122371432581)) (.fork (leaf 92918464454789) (.fork (leaf 110510650499205) (leaf 92919001325701)))) (.fork (.fork (leaf 110511187370117) (leaf 110512261111941)) (.fork (leaf 92919001391241) (.fork (leaf 110511187435657) (leaf 110512261177481))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 84] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 110512261243017) (leaf 88520954880137)) (.fork (leaf 128106594902153) (.fork (leaf 85221614641283) (leaf 85221748859011)))) (.fork (.fork (leaf 95117487743109) (.fork (leaf 95118293082253) (leaf 96216999387271))) (.fork (leaf 113809185431687) (.fork (leaf 113810124972175) (leaf 113811198713999))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 985462537371051437238592258062) (leaf 985462536780692576485103419406)) (.fork (leaf 114912857825423) (.fork (leaf 131405532487823) (leaf 4456847)))) (.fork (.fork (leaf 114908697059469) (leaf 114909770817679)) (.fork (leaf 88520417943569) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120))))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)) (.fork (leaf 990405230067978467210733617168) (.fork (leaf 4424081) (leaf 4456849)))) (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4571537) (.fork (leaf 85222151577731) (leaf 85222285795459)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 104] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 99516071190661)))) (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 117110136283269) (.fork (leaf 1000319631452557347465475424276) (leaf 101716973527189))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 78, 66, 90, 106, 10] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 90, 92] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 119311307055253) (leaf 4473237)) (.fork (leaf 4522389) (.fork (leaf 100615985504407) (leaf 118208171548823)))) (.fork (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559))) (.fork (leaf 101717107744919) (.fork (leaf 101715631349897) (leaf 119307817394313))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 106, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 91, 92] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [80, 68, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [80, 68, 108] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936)) (.fork (leaf 1010224360840220446634527490072) (.fork (leaf 1010224360840251973481320841240) (leaf 1010224359954776731096469012504)))) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 106115288539289)) (.fork (leaf 136903761797273) (.fork (leaf 4424089) (leaf 4456857))))) (.fork (.fork (.fork (leaf 4473241) (leaf 4522393)) (.fork (leaf 4538777) (.fork (leaf 4571545) (leaf 87421711769627)))) (.fork (.fork (leaf 120407194820635) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 92, 96] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [76, 92, 108, 124] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4522395) (leaf 4571547)) (.fork (leaf 88521223397517) (.fork (leaf 121506840682651) (leaf 88521357615255)))) (.fork (.fork (leaf 122606352326811) (leaf 105014032031887)) (.fork (leaf 88521357598865) (.fork (leaf 106113677910169) (leaf 88521223381137))))) (.fork (.fork (.fork (leaf 106113677893785) (leaf 106113677893777)) (.fork (leaf 106113677861009) (.fork (leaf 1030033819615609698666218127392) (leaf 4424097)))) (.fork (.fork (leaf 4522401) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806583574659) (leaf 99517413531813)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 100617059377319)))) (.fork (.fork (leaf 96218610196615) (leaf 100616656707719)) (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 100617059360903))))) (.fork (.fork (.fork (leaf 127005875364007) (leaf 101717107876007)) (.fork (leaf 105015642808487) (.fork (leaf 97318121824393) (leaf 1049843277800734667185862017064)))) (.fork (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928)) (.fork (leaf 1049843277505555235159850156072) (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 68] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136904835539113) (leaf 4424105)) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))) (.fork (.fork (leaf 4555177) (leaf 4571561)) (.fork (leaf 129204361732267) (.fork (leaf 97318390292525) (leaf 95119232770093))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [84, 92, 116, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 103915460059181) (leaf 95119232573485)) (.fork (leaf 97318390243373) (.fork (leaf 103915728511021) (leaf 97318390046765)))) (.fork (.fork (leaf 103915460010029) (.fork (leaf 95118829920301) (leaf 103915459813421))) (.fork (leaf 105015105872015) (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)) (.fork (leaf 1064700371882249584611865968686) (.fork (leaf 1064685864255900868649226977326) (leaf 140203773124783)))) (.fork (.fork (leaf 4407727) (leaf 4489647)) (.fork (leaf 97318524526761) (.fork (leaf 106114751783085) (leaf 97318524526737))))) (.fork (.fork (.fork (leaf 106114751766697) (leaf 97318390276241)) (.fork (leaf 106114751766673) (.fork (leaf 102816619602099) (leaf 133602945179827)))) (.fork (.fork (leaf 101717107974323) (leaf 134702322573461)) (.fork (leaf 134702322327605) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [87, 95, 119, 127] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 122] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)) (.fork (leaf 1079540540559590555808458506292) (.fork (leaf 136905640845493) (leaf 4424117)))) (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4555189) (.fork (leaf 135801968418967) (leaf 135802505322647))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 75, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 75, 123] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1084509830362486425114991837238) (leaf 1084509830362490931463398277174)) (.fork (leaf 1084509830141125496230477217846) (.fork (leaf 1084509830362490931464203583542) (leaf 1084509830362490931464203714614)))) (.fork (.fork (leaf 1084509830362490931464203714710) (.fork (leaf 4407735) (leaf 106115288719541))) (.fork (leaf 101717107974297) (.fork (leaf 136901614297269) (leaf 106115288719529))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 123] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106115288719513) (leaf 136902151184567)) (.fork (leaf 101717107875993) (.fork (leaf 136901614297257) (leaf 136901614297241)))) (.fork (.fork (leaf 106115288703145) (leaf 106115288703129)) (.fork (leaf 136902151184565) (.fork (leaf 101716973658265) (leaf 136901614280873))))) (.fork (.fork (.fork (leaf 136901614280857) (leaf 106115288604825)) (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 136901614182553)))) (.fork (.fork (leaf 106115557187757) (leaf 103916399665325)) (.fork (leaf 106115557138605) (.fork (leaf 106115557073053) (leaf 139101174472877)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [84, 76, 124] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140200686117051) (leaf 106115691372719)) (.fork (leaf 140200686117047) (.fork (leaf 140200686117039) (leaf 140200551866551)))) (.fork (.fork (leaf 140200551833775) (leaf 140200551833759)) (.fork (leaf 140200551768223) (.fork (leaf 141304358510783) (leaf 106115557171361))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 80] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)) (.fork (leaf 1109271653573455062324326170688) (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264)))) (.fork (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4571585))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 124808731320451) (leaf 117111478853765)))) (.fork (.fork (leaf 1119166712108040132263515553860) (leaf 1119166711812874212685653246020)) (.fork (leaf 4473285) (.fork (leaf 4587973) (leaf 118211393167559))))) (.fork (.fork (.fork (leaf 127007486189767) (leaf 113812943986823)) (.fork (leaf 118210990497927) (.fork (leaf 118211393151111) (leaf 1124119076801887445271303995462)))) (.fork (.fork (leaf 1124119076506712518494186946630) (leaf 114912858284231)) (.fork (leaf 4407751) (.fork (leaf 114912455614661) (leaf 128107132035269)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 116] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)) (.fork (leaf 1129071441495703231432567619656) (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096)))) (.fork (.fork (leaf 1129071441495734758279361364040) (leaf 136904835801289)) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289))))) (.fork (.fork (.fork (leaf 4506057) (leaf 4587977)) (.fork (leaf 1143928535577245169356555534414) (.fork (leaf 114912858284177) (leaf 1148880900271092483464258256976)))) (.fork (.fork (leaf 1148880900271092483464258715728) (leaf 4506065)) (.fork (leaf 4538833) (.fork (leaf 120410953392339) (leaf 1153833264669805403740172337234)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112, 120, 72, 40] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 120, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1153833264669796396540917596242) (leaf 119311441764563)) (.fork (leaf 4407763) (.fork (leaf 4522451) (leaf 134704470204565)))) (.fork (.fork (leaf 134704470204501) (leaf 117111210025045)) (.fork (leaf 1158785629363639204299945443412) (.fork (leaf 1158785629216065251710269030484) (leaf 1158785629363652716749034520660))))) (.fork (.fork (.fork (leaf 1158778375661147563935220793428) (leaf 136905641107669)) (.fork (leaf 4473301) (.fork (leaf 1163737994057486516208356474966) (leaf 1163737994057491022556762914902)))) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 1163737994057491022557568221270)) (.fork (leaf 1163737994057491022557568614486) (.fork (leaf 4407767) (leaf 136903762043093)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [98, 122, 74] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [98, 122, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [98, 74, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 119311441764505) (leaf 136903762043081)) (.fork (leaf 119311441666201) (.fork (leaf 136903762043033) (leaf 136903762026697)))) (.fork (.fork (leaf 119311307448473) (leaf 136903762026649)) (.fork (leaf 136903761928345) (.fork (leaf 122610245066907) (leaf 140202699612375))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 105, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 127] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140202699579599) (leaf 140202699579551)) (.fork (leaf 4563499) (.fork (leaf 127008828317795) (leaf 127008828055651)))) (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4407779) (leaf 4440547))) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4588003) (leaf 128108474425541)) (.fork (leaf 134705544192197) (.fork (leaf 128108608643239) (leaf 127008828350631)))) (.fork (.fork (leaf 136904835915977) (leaf 136904835915945)) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 136904835670185))))) (.fork (.fork (.fork (leaf 140203773485231) (leaf 140203773255855)) (.fork (leaf 4530727) (.fork (leaf 134706483716307) (leaf 134706483716275)))) (.fork (.fork (leaf 138005018599603) (leaf 136905641320661)) (.fork (leaf 136905641320629) (.fork (leaf 134706483601589) (leaf 136905641205973)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 127, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 89] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136905641205941) (leaf 136905641074869)) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183)))) (.fork (.fork (leaf 136905775308983) (leaf 135805995245751)) (.fork (leaf 140204310192311) (.fork (leaf 141304358969591) (leaf 136905641107641))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 107, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [123, 124, 127, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 108, 92] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928)) (.fork (leaf 1247918824308831417896466317432) (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)))) (.fork (.fork (leaf 1247920940039705221737177874552) (.fork (leaf 4424185) (leaf 4456953))) (.fork (leaf 4473337) (.fork (leaf 4497955) (leaf 4522489))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4555257) (leaf 4588025)) (.fork (leaf 140204578857179) (.fork (leaf 140204578857147) (leaf 140204578857083)))) (.fork (.fork (leaf 140204578791643) (leaf 140204578791611)) (.fork (leaf 140204578791547) (.fork (leaf 140204578660475) (leaf 140204578398331))))) (.fork (.fork (.fork (leaf 4465183) (leaf 140204578889919)) (.fork (leaf 1262776220732490710621275799678) (.fork (leaf 4432411) (leaf 141304358969537)))) (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (.fork (leaf 1155085) (leaf 1171471)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 109] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 3 (by decide)),⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (.fork (leaf 1318945) (leaf 1351717)))) (.fork (.fork (leaf 1368103) (leaf 1384489)) (.fork (leaf 1400875) (.fork (leaf 1450033) (leaf 1515577))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 13 (by decide)),⟨(Wedge.Fifth.gone h fit 15 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 19 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 20 (by decide)),⟨(Wedge.Fifth.gone h fit 23 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1548349) (leaf 1564735)) (.fork (leaf 1581121) (.fork (leaf 1613893) (leaf 1630279)))) (.fork (.fork (leaf 1646665) (.fork (leaf 1663051) (leaf 1679437))) (.fork (leaf 1695823) (.fork (leaf 1712209) (leaf 1728595))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 29 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 31 (by decide)),⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 35 (by decide)),⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 37 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 38 (by decide)),⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1777753) (leaf 1810525)) (.fork (leaf 1826911) (.fork (leaf 1876069) (leaf 1892455)))) (.fork (.fork (leaf 1908841) (leaf 1957999)) (.fork (leaf 2007157) (.fork (leaf 2023543) (leaf 2072701))))) (.fork (.fork (.fork (leaf 2089087) (leaf 2105473)) (.fork (leaf 137998441078801) (.fork (leaf 138000991215671) (leaf 138003004481621)))) (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12885426187)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 46 (by decide)),⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 50 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 57 (by decide)),⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 62 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 26 60 (by decide)),(uniqueC h sub rfl (by decide) 41 60 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 7 0 (by decide)),(jointC h 4 1 7 0 (by decide))⟩,⟨(jointC h 4 0 22 0 (by decide)),⟨(jointC h 4 1 22 0 (by decide)),(jointC h 4 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12886040640) (leaf 13422362635)) (.fork (leaf 13825064971) (.fork (leaf 14227767307) (leaf 16107044875)))) (.fork (.fork (leaf 16107266160) (leaf 9866182672)) (.fork (leaf 9663963152) (.fork (leaf 92368640737296) (leaf 95667175669776))))) (.fork (.fork (.fork (leaf 98965710602256) (leaf 105562780467216)) (.fork (leaf 9664225296) (.fork (leaf 109960827043856) (leaf 113259361976336)))) (.fork (.fork (leaf 116557896908816) (leaf 117657408552976)) (.fork (leaf 131951059927056) (.fork (leaf 11275493416) (leaf 11678146606)))))) :=
  ⟨⟨⟨⟨(jointC h 4 1 31 0 (by decide)),(jointC h 4 0 35 0 (by decide))⟩,⟨(jointC h 4 0 38 0 (by decide)),⟨(jointC h 4 0 41 0 (by decide)),(jointC h 4 0 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 55 0 (by decide)),(jointC h 7 0 8 1 (by decide))⟩,⟨(jointC h 7 0 16 0 (by decide)),⟨(jointC h 7 0 19 0 (by decide)),(jointC h 7 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 7 0 25 0 (by decide)),(jointC h 7 0 31 0 (by decide))⟩,⟨(jointC h 7 0 32 0 (by decide)),⟨(jointC h 7 0 35 0 (by decide)),(jointC h 7 0 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 41 0 (by decide)),(jointC h 7 0 42 0 (by decide))⟩,⟨(jointC h 7 0 55 0 (by decide)),⟨(jointC h 8 1 19 0 (by decide)),(jointC h 8 1 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12080799796) (leaf 12886106176)) (.fork (leaf 13422977096) (.fork (leaf 13825630286) (leaf 14228283476)))) (.fork (.fork (leaf 16107331696) (leaf 11274616867)) (.fork (leaf 11275624488) (.fork (leaf 11677319203) (leaf 11678277678))))) (.fork (.fork (.fork (leaf 12080930868) (leaf 12885426211)) (.fork (leaf 12886237248) (.fork (leaf 13422362659) (leaf 13825064995)))) (.fork (.fork (leaf 14227767331) (leaf 16107044899)) (.fork (leaf 16107462768) (.fork (leaf 95668786282536) (leaf 98967321215016)))))) :=
  ⟨⟨⟨⟨(jointC h 8 1 25 0 (by decide)),(jointC h 8 1 31 0 (by decide))⟩,⟨(jointC h 8 1 35 0 (by decide)),⟨(jointC h 8 1 38 0 (by decide)),(jointC h 8 1 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 55 0 (by decide)),(jointC h 16 0 19 0 (by decide))⟩,⟨(jointC h 16 1 19 0 (by decide)),⟨(jointC h 16 0 22 0 (by decide)),(jointC h 16 1 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 16 1 25 0 (by decide)),(jointC h 16 0 31 0 (by decide))⟩,⟨(jointC h 16 1 31 0 (by decide)),⟨(jointC h 16 0 35 0 (by decide)),(jointC h 16 0 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 0 41 0 (by decide)),(jointC h 16 0 55 0 (by decide))⟩,⟨(jointC h 16 1 55 0 (by decide)),⟨(jointC h 19 0 22 0 (by decide)),(jointC h 19 0 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 105564391079976) (leaf 109962437656616)) (.fork (leaf 113260972589096) (.fork (leaf 116559507521576) (leaf 131952670539816)))) (.fork (.fork (leaf 98967723868206) (leaf 105564793733166)) (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 113261375242286))))) :=
  ⟨⟨⟨(jointC h 19 0 31 0 (by decide)),(jointC h 19 0 35 0 (by decide))⟩,⟨(jointC h 19 0 38 0 (by decide)),⟨(jointC h 19 0 41 0 (by decide)),(jointC h 19 0 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 25 0 (by decide)),(jointC h 22 0 31 0 (by decide))⟩,⟨(jointC h 22 0 32 1 (by decide)),⟨(jointC h 22 0 35 0 (by decide)),(jointC h 22 0 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 116559910174766) (leaf 117659421818926)) (.fork (leaf 131953073193006) (.fork (leaf 105565196386356) (leaf 13087703092)))) (.fork (.fork (leaf 109963242962996) (.fork (leaf 113261777895476) (leaf 116560312827956))) (.fork (leaf 117659824472116) (.fork (leaf 131953475846196) (leaf 13087801408))))) :=
  ⟨⟨⟨(jointC h 22 0 41 0 (by decide)),(jointC h 22 0 42 0 (by decide))⟩,⟨(jointC h 22 0 55 0 (by decide)),⟨(jointC h 25 0 31 0 (by decide)),(jointC h 25 0 32 1 (by decide))⟩⟩⟩,⟨⟨(jointC h 25 0 35 0 (by decide)),⟨(jointC h 25 0 38 0 (by decide)),(jointC h 25 0 41 0 (by decide))⟩⟩,⟨(jointC h 25 0 42 0 (by decide)),⟨(jointC h 25 0 55 0 (by decide)),(jointC h 31 0 32 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 109964048269376) (leaf 113262583201856)) (.fork (leaf 116561118134336) (.fork (leaf 117660629778496) (leaf 131954281152576)))) (.fork (.fork (leaf 13423370312) (leaf 16107044931)) (.fork (leaf 16107724912) (.fork (leaf 113263120072776) (leaf 116561655005256))))) (.fork (.fork (.fork (leaf 117661166649416) (leaf 131954818023496)) (.fork (leaf 116562057658446) (.fork (leaf 117661569302606) (leaf 131955220676686)))) (.fork (.fork (leaf 117661971955796) (leaf 131955623329876)) (.fork (leaf 131955757547606) (.fork (leaf 2236427) (leaf 2236555)))))) :=
  ⟨⟨⟨⟨(jointC h 31 0 35 0 (by decide)),(jointC h 31 0 38 0 (by decide))⟩,⟨(jointC h 31 0 41 0 (by decide)),⟨(jointC h 31 0 42 0 (by decide)),(jointC h 31 0 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 1 35 0 (by decide)),(jointC h 32 0 55 0 (by decide))⟩,⟨(jointC h 32 1 55 0 (by decide)),⟨(jointC h 35 0 38 0 (by decide)),(jointC h 35 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 35 0 42 0 (by decide)),(jointC h 35 0 55 0 (by decide))⟩,⟨(jointC h 38 0 41 0 (by decide)),⟨(jointC h 38 0 42 0 (by decide)),(jointC h 38 0 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 41 0 42 0 (by decide)),(jointC h 41 0 55 0 (by decide))⟩,⟨(jointC h 42 0 55 0 (by decide)),⟨(endpointC h 4 0 7 0 (by decide)),(endpointC h 4 1 7 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2433035) (leaf 2433163)) (.fork (leaf 2465803) (.fork (leaf 2531339) (leaf 2629643)))) (.fork (.fork (leaf 2629771) (leaf 2695179)) (.fork (leaf 2727947) (.fork (leaf 2891787) (leaf 3022859))))) :=
  ⟨⟨⟨(endpointC h 4 0 19 0 (by decide)),(endpointC h 4 1 19 0 (by decide))⟩,⟨(endpointC h 4 0 21 0 (by decide)),⟨(endpointC h 4 0 25 0 (by decide)),(endpointC h 4 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 31 0 (by decide)),(endpointC h 4 0 35 0 (by decide))⟩,⟨(endpointC h 4 0 37 0 (by decide)),⟨(endpointC h 4 0 47 0 (by decide)),(endpointC h 4 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3022987) (leaf 3285003)) (.fork (leaf 3285131) (.fork (leaf 3350667) (leaf 3481611)))) (.fork (.fork (leaf 3481739) (.fork (leaf 3530891) (leaf 3580043))) (.fork (leaf 3678219) (.fork (leaf 3678347) (leaf 3743883))))) :=
  ⟨⟨⟨(endpointC h 4 1 55 0 (by decide)),(endpointC h 4 0 7 1 (by decide))⟩,⟨(endpointC h 4 1 7 1 (by decide)),⟨(endpointC h 4 1 11 1 (by decide)),(endpointC h 4 0 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 19 1 (by decide)),⟨(endpointC h 4 1 22 1 (by decide)),(endpointC h 4 1 25 1 (by decide))⟩⟩,⟨(endpointC h 4 0 31 1 (by decide)),⟨(endpointC h 4 1 31 1 (by decide)),(endpointC h 4 1 35 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4137099) (leaf 19932512272)) (.fork (leaf 20737818640) (.fork (leaf 21543125008) (leaf 23690608656)))) (.fork (.fork (leaf 24764350480) (leaf 25569656848)) (.fork (leaf 27448705040) (.fork (leaf 28522446864) (leaf 28925100048))))) (.fork (.fork (.fork (leaf 29327753232) (leaf 30133059600)) (.fork (leaf 33891155984) (.fork (leaf 34293809168) (leaf 2236563)))) (.fork (.fork (leaf 2433171) (leaf 2629779)) (.fork (leaf 2695315) (.fork (leaf 2891923) (leaf 3022995)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 59 1 (by decide)),(endpointC h 7 0 19 0 (by decide))⟩,⟨(endpointC h 7 0 25 0 (by decide)),⟨(endpointC h 7 0 31 0 (by decide)),(endpointC h 7 0 47 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 55 0 (by decide)),(endpointC h 7 0 61 0 (by decide))⟩,⟨(endpointC h 7 0 11 1 (by decide)),⟨(endpointC h 7 0 19 1 (by decide)),(endpointC h 7 0 22 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 25 1 (by decide)),(endpointC h 7 0 31 1 (by decide))⟩,⟨(endpointC h 7 0 59 1 (by decide)),⟨(endpointC h 7 0 62 1 (by decide)),(endpointC h 8 1 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 19 0 (by decide)),(endpointC h 8 1 31 0 (by decide))⟩,⟨(endpointC h 8 1 35 0 (by decide)),⟨(endpointC h 8 1 47 0 (by decide)),(endpointC h 8 1 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3121299) (leaf 3350675)) (.fork (leaf 3481747) (.fork (leaf 3530899) (leaf 3580051)))) (.fork (.fork (leaf 3596435) (leaf 3678355)) (.fork (leaf 3842195) (.fork (leaf 4137107) (leaf 2236451))))) :=
  ⟨⟨⟨(endpointC h 8 1 61 0 (by decide)),(endpointC h 8 1 11 1 (by decide))⟩,⟨(endpointC h 8 1 19 1 (by decide)),⟨(endpointC h 8 1 22 1 (by decide)),(endpointC h 8 1 25 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 26 1 (by decide)),(endpointC h 8 1 31 1 (by decide))⟩,⟨(endpointC h 8 1 41 1 (by decide)),⟨(endpointC h 8 1 59 1 (by decide)),(endpointC h 16 0 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2236579) (leaf 2433059)) (.fork (leaf 2433187) (.fork (leaf 2465827) (leaf 2531363)))) (.fork (.fork (leaf 2629667) (.fork (leaf 2629795) (leaf 2695203))) (.fork (leaf 2727971) (.fork (leaf 2891811) (leaf 3022883))))) :=
  ⟨⟨⟨(endpointC h 16 1 7 0 (by decide)),(endpointC h 16 0 19 0 (by decide))⟩,⟨(endpointC h 16 1 19 0 (by decide)),⟨(endpointC h 16 0 21 0 (by decide)),(endpointC h 16 0 25 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 31 0 (by decide)),⟨(endpointC h 16 1 31 0 (by decide)),(endpointC h 16 0 35 0 (by decide))⟩⟩,⟨(endpointC h 16 0 37 0 (by decide)),⟨(endpointC h 16 0 47 0 (by decide)),(endpointC h 16 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3121187) (leaf 3285027)) (.fork (leaf 3285155) (.fork (leaf 3350691) (leaf 3481635)))) (.fork (.fork (leaf 3481763) (leaf 3530915)) (.fork (leaf 3580067) (.fork (leaf 3596451) (leaf 3678243))))) (.fork (.fork (.fork (leaf 3678371) (leaf 3743907)) (.fork (leaf 4136995) (.fork (leaf 4137123) (leaf 18322096168)))) (.fork (.fork (leaf 19932708904) (leaf 21543321640)) (.fork (leaf 22080192552) (.fork (leaf 22348628008) (leaf 23690805288)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 61 0 (by decide)),(endpointC h 16 0 7 1 (by decide))⟩,⟨(endpointC h 16 1 7 1 (by decide)),⟨(endpointC h 16 1 11 1 (by decide)),(endpointC h 16 0 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 19 1 (by decide)),(endpointC h 16 1 22 1 (by decide))⟩,⟨(endpointC h 16 1 25 1 (by decide)),⟨(endpointC h 16 1 26 1 (by decide)),(endpointC h 16 0 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 31 1 (by decide)),(endpointC h 16 1 35 1 (by decide))⟩,⟨(endpointC h 16 0 59 1 (by decide)),⟨(endpointC h 16 1 59 1 (by decide)),(endpointC h 19 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 19 0 19 0 (by decide)),(endpointC h 19 0 31 0 (by decide))⟩,⟨(endpointC h 19 0 35 0 (by decide)),⟨(endpointC h 19 0 37 0 (by decide)),(endpointC h 19 0 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 24764547112) (leaf 25569853480)) (.fork (leaf 26912030760) (.fork (leaf 27448901672) (leaf 30133256232)))) (.fork (.fork (leaf 33891352616) (leaf 18322145326)) (.fork (leaf 19932758062) (.fork (leaf 20738064430) (leaf 21543370798))))) :=
  ⟨⟨⟨(endpointC h 19 0 55 0 (by decide)),(endpointC h 19 0 61 0 (by decide))⟩,⟨(endpointC h 19 0 7 1 (by decide)),⟨(endpointC h 19 0 11 1 (by decide)),(endpointC h 19 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 19 0 59 1 (by decide)),(endpointC h 22 0 7 0 (by decide))⟩,⟨(endpointC h 22 0 19 0 (by decide)),⟨(endpointC h 22 0 25 0 (by decide)),(endpointC h 22 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22080241710) (leaf 23690854446)) (.fork (leaf 24764596270) (.fork (leaf 25569902638) (leaf 26912079918)))) (.fork (.fork (leaf 27448950830) (.fork (leaf 28522692654) (leaf 30133305390))) (.fork (leaf 33891401774) (.fork (leaf 34294054958) (leaf 18322194484))))) :=
  ⟨⟨⟨(endpointC h 22 0 35 0 (by decide)),(endpointC h 22 0 47 0 (by decide))⟩,⟨(endpointC h 22 0 55 0 (by decide)),⟨(endpointC h 22 0 61 0 (by decide)),(endpointC h 22 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 11 1 (by decide)),⟨(endpointC h 22 0 19 1 (by decide)),(endpointC h 22 0 31 1 (by decide))⟩⟩,⟨(endpointC h 22 0 59 1 (by decide)),⟨(endpointC h 22 0 62 1 (by decide)),(endpointC h 25 0 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 19932807220) (leaf 21543419956)) (.fork (leaf 23690903604) (.fork (leaf 24764645428) (leaf 25569951796)))) (.fork (.fork (leaf 26912129076) (leaf 27448999988)) (.fork (leaf 28522741812) (.fork (leaf 28925394996) (leaf 30133354548))))) (.fork (.fork (.fork (leaf 30670225460) (leaf 33891450932)) (.fork (leaf 34294104116) (.fork (leaf 18322292800) (leaf 19932905536)))) (.fork (.fork (leaf 21543518272) (leaf 22080389184)) (.fork (leaf 22348824640) (.fork (leaf 22885695552) (leaf 23691001920)))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 19 0 (by decide)),(endpointC h 25 0 31 0 (by decide))⟩,⟨(endpointC h 25 0 47 0 (by decide)),⟨(endpointC h 25 0 55 0 (by decide)),(endpointC h 25 0 61 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 7 1 (by decide)),(endpointC h 25 0 11 1 (by decide))⟩,⟨(endpointC h 25 0 19 1 (by decide)),⟨(endpointC h 25 0 22 1 (by decide)),(endpointC h 25 0 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 35 1 (by decide)),(endpointC h 25 0 59 1 (by decide))⟩,⟨(endpointC h 25 0 62 1 (by decide)),⟨(endpointC h 31 0 7 0 (by decide)),(endpointC h 31 0 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 31 0 (by decide)),(endpointC h 31 0 35 0 (by decide))⟩,⟨(endpointC h 31 0 37 0 (by decide)),⟨(endpointC h 31 0 41 0 (by decide)),(endpointC h 31 0 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 24764743744) (leaf 25570050112)) (.fork (leaf 26106921024) (.fork (leaf 26912227392) (leaf 27449098304)))) (.fork (.fork (leaf 28522840128) (leaf 28925493312)) (.fork (leaf 29328146496) (.fork (leaf 30133452864) (leaf 30670323776))))) :=
  ⟨⟨⟨(endpointC h 31 0 55 0 (by decide)),(endpointC h 31 0 61 0 (by decide))⟩,⟨(endpointC h 31 0 1 1 (by decide)),⟨(endpointC h 31 0 7 1 (by decide)),(endpointC h 31 0 11 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 19 1 (by decide)),(endpointC h 31 0 22 1 (by decide))⟩,⟨(endpointC h 31 0 25 1 (by decide)),⟨(endpointC h 31 0 31 1 (by decide)),(endpointC h 31 0 35 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 31072976960) (leaf 31475630144)) (.fork (leaf 33891549248) (.fork (leaf 2236483) (leaf 2236611)))) (.fork (.fork (leaf 2433091) (.fork (leaf 2433219) (leaf 2531395))) (.fork (leaf 2629699) (.fork (leaf 2629827) (leaf 2695235))))) :=
  ⟨⟨⟨(endpointC h 31 0 38 1 (by decide)),(endpointC h 31 0 41 1 (by decide))⟩,⟨(endpointC h 31 0 59 1 (by decide)),⟨(endpointC h 32 0 7 0 (by decide)),(endpointC h 32 1 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 19 0 (by decide)),⟨(endpointC h 32 1 19 0 (by decide)),(endpointC h 32 0 25 0 (by decide))⟩⟩,⟨(endpointC h 32 0 31 0 (by decide)),⟨(endpointC h 32 1 31 0 (by decide)),(endpointC h 32 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2728003) (leaf 2891843)) (.fork (leaf 3022915) (.fork (leaf 3023043) (leaf 3285187)))) (.fork (.fork (leaf 3350723) (leaf 3481795)) (.fork (leaf 3530947) (.fork (leaf 3580099) (leaf 3678275))))) (.fork (.fork (.fork (leaf 3678403) (leaf 3743939)) (.fork (leaf 4137155) (.fork (leaf 18322358344) (leaf 19932971080)))) (.fork (.fork (leaf 21543583816) (leaf 23691067464)) (.fork (leaf 24764809288) (.fork (leaf 25570115656) (leaf 26912292936)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 37 0 (by decide)),(endpointC h 32 0 47 0 (by decide))⟩,⟨(endpointC h 32 0 55 0 (by decide)),⟨(endpointC h 32 1 55 0 (by decide)),(endpointC h 32 1 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 11 1 (by decide)),(endpointC h 32 1 19 1 (by decide))⟩,⟨(endpointC h 32 1 22 1 (by decide)),⟨(endpointC h 32 1 25 1 (by decide)),(endpointC h 32 0 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 31 1 (by decide)),(endpointC h 32 1 35 1 (by decide))⟩,⟨(endpointC h 32 1 59 1 (by decide)),⟨(endpointC h 35 0 7 0 (by decide)),(endpointC h 35 0 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 31 0 (by decide)),(endpointC h 35 0 47 0 (by decide))⟩,⟨(endpointC h 35 0 55 0 (by decide)),⟨(endpointC h 35 0 61 0 (by decide)),(endpointC h 35 0 7 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 28522905672) (leaf 30133518408)) (.fork (leaf 33891614792) (.fork (leaf 18322407502) (leaf 19933020238)))) (.fork (.fork (leaf 20738326606) (leaf 21543632974)) (.fork (leaf 22348939342) (.fork (leaf 23691116622) (leaf 24764858446))))) :=
  ⟨⟨⟨(endpointC h 35 0 19 1 (by decide)),(endpointC h 35 0 31 1 (by decide))⟩,⟨(endpointC h 35 0 59 1 (by decide)),⟨(endpointC h 38 0 7 0 (by decide)),(endpointC h 38 0 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 25 0 (by decide)),(endpointC h 38 0 31 0 (by decide))⟩,⟨(endpointC h 38 0 37 0 (by decide)),⟨(endpointC h 38 0 47 0 (by decide)),(endpointC h 38 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25570164814) (leaf 26912342094)) (.fork (leaf 27449213006) (.fork (leaf 28522954830) (leaf 30133567566)))) (.fork (.fork (leaf 33891663950) (.fork (leaf 18322456660) (leaf 19933069396))) (.fork (leaf 20738375764) (.fork (leaf 21543682132) (leaf 22348988500))))) :=
  ⟨⟨⟨(endpointC h 38 0 61 0 (by decide)),(endpointC h 38 0 7 1 (by decide))⟩,⟨(endpointC h 38 0 11 1 (by decide)),⟨(endpointC h 38 0 19 1 (by decide)),(endpointC h 38 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 59 1 (by decide)),⟨(endpointC h 41 0 7 0 (by decide)),(endpointC h 41 0 19 0 (by decide))⟩⟩,⟨(endpointC h 41 0 25 0 (by decide)),⟨(endpointC h 41 0 31 0 (by decide)),(endpointC h 41 0 37 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 23691165780) (leaf 24764907604)) (.fork (leaf 25570213972) (.fork (leaf 26912391252) (leaf 27449262164)))) (.fork (.fork (leaf 28523003988) (leaf 28925657172)) (.fork (leaf 30133616724) (.fork (leaf 30670487636) (leaf 33891713108))))) (.fork (.fork (.fork (leaf 18322473046) (leaf 21543698518)) (.fork (leaf 24764923990) (.fork (leaf 25570230358) (leaf 26912407638)))) (.fork (.fork (leaf 28523020374) (leaf 30133633110)) (.fork (leaf 18322686064) (.fork (leaf 19933298800) (leaf 20201734256)))))) :=
  ⟨⟨⟨⟨(endpointC h 41 0 47 0 (by decide)),(endpointC h 41 0 55 0 (by decide))⟩,⟨(endpointC h 41 0 61 0 (by decide)),⟨(endpointC h 41 0 7 1 (by decide)),(endpointC h 41 0 11 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 19 1 (by decide)),(endpointC h 41 0 22 1 (by decide))⟩,⟨(endpointC h 41 0 31 1 (by decide)),⟨(endpointC h 41 0 35 1 (by decide)),(endpointC h 41 0 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 42 0 7 0 (by decide)),(endpointC h 42 0 31 0 (by decide))⟩,⟨(endpointC h 42 0 55 0 (by decide)),⟨(endpointC h 42 0 61 0 (by decide)),(endpointC h 42 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 19 1 (by decide)),(endpointC h 42 0 31 1 (by decide))⟩,⟨(endpointC h 55 0 7 0 (by decide)),⟨(endpointC h 55 0 19 0 (by decide)),(endpointC h 55 0 21 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 20335951984) (leaf 20738605168)) (.fork (leaf 21543911536) (.fork (leaf 22080782448) (leaf 22349217904)))) (.fork (.fork (leaf 22886088816) (leaf 23020306544)) (.fork (leaf 23691395184) (.fork (leaf 25570443376) (leaf 26107314288))))) :=
  ⟨⟨⟨(endpointC h 55 0 22 0 (by decide)),(endpointC h 55 0 25 0 (by decide))⟩,⟨(endpointC h 55 0 31 0 (by decide)),⟨(endpointC h 55 0 35 0 (by decide)),(endpointC h 55 0 37 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 41 0 (by decide)),(endpointC h 55 0 42 0 (by decide))⟩,⟨(endpointC h 55 0 47 0 (by decide)),⟨(endpointC h 55 0 61 0 (by decide)),(endpointC h 55 0 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 26912620656) (leaf 27449491568)) (.fork (leaf 28523233392) (.fork (leaf 28925886576) (leaf 29328539760)))) (.fork (.fork (leaf 29462757488) (.fork (leaf 30133846128) (leaf 30670717040))) (.fork (leaf 31476023408) (.fork (leaf 31610241136) (leaf 33891942512))))) :=
  ⟨⟨⟨(endpointC h 55 0 7 1 (by decide)),(endpointC h 55 0 11 1 (by decide))⟩,⟨(endpointC h 55 0 19 1 (by decide)),⟨(endpointC h 55 0 22 1 (by decide)),(endpointC h 55 0 25 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 26 1 (by decide)),⟨(endpointC h 55 0 31 1 (by decide)),(endpointC h 55 0 35 1 (by decide))⟩⟩,⟨(endpointC h 55 0 41 1 (by decide)),⟨(endpointC h 55 0 42 1 (by decide)),(endpointC h 55 0 59 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72018749857795)) (.fork (leaf 72020360470531) (.fork (leaf 72022507954179) (leaf 72020360486915)))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483))))) (.fork (.fork (.fork (leaf 4301323) (leaf 4309251)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867)))) (.fork (.fork (leaf 4374787) (leaf 4399639)) (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 37933755179011)))))) (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 8246941245443)) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731)))) (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 39035280089091) (.fork (leaf 648721082183211673325238550535) (leaf 4276487))))) (.fork (.fork (.fork (leaf 22541129293831) (leaf 40133315338247)) (.fork (leaf 40134925950983) (.fork (leaf 22541129293829) (leaf 40133315338245)))) (.fork (.fork (leaf 40134925950981) (leaf 40134926016521)) (.fork (leaf 653673446877058986332691415044) (.fork (leaf 653673446876986924340606976004) (leaf 57729259741193))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227337) (leaf 4260105)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))) (.fork (.fork (leaf 41233498071043) (leaf 24740152582149)) (.fork (leaf 24740957921293) (.fork (leaf 42334217707533) (leaf 24740957888517))))) (.fork (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799)))) (.fork (.fork (leaf 43432789811215) (leaf 43433863553039)) (.fork (leaf 43433863536647) (.fork (leaf 668530540958528860065840054278) (leaf 668530539777937239348428750854)))))) (.fork (.fork (.fork (.fork (leaf 61028197326863) (leaf 4210959)) (.fork (leaf 79716807745545) (.fork (leaf 79720028971017) (leaf 673482905652448238364382035976)))) (.fork (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)) (.fork (leaf 673482905652448230117843501064) (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704))))) (.fork (.fork (.fork (leaf 673463561658670717739598970888) (leaf 53331750035473)) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881)))) (.fork (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4374801))) (.fork (leaf 683387635040034771392100712452) (.fork (leaf 683387633859443150674689409028) (leaf 64327134912533)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243733) (leaf 4325653)) (.fork (leaf 4342037) (.fork (leaf 688339999733990172990170652690) (leaf 688339998553290462583100424198)))) (.fork (.fork (leaf 4210967) (leaf 4325655)) (.fork (leaf 85216110813211) (.fork (leaf 85216110829595) (leaf 85216110796811))))) (.fork (.fork (.fork (leaf 85218258542619) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891)))) (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4374811) (.fork (leaf 18143888236565) (leaf 703197093815532109814848192524)))))) (.fork (.fork (.fork (.fork (leaf 4325661) (leaf 4374813)) (.fork (leaf 18144022454287) (.fork (leaf 34636831121435) (leaf 52229017165851)))) (.fork (.fork (leaf 34636696870935) (leaf 34636696870927)) (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 53328528793617))))) (.fork (.fork (.fork (leaf 53330676293663) (leaf 53328528777233)) (.fork (leaf 53330676293661) (.fork (leaf 53330676293649) (leaf 70925010083873)))) (.fork (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))) (.fork (leaf 54429248413699) (.fork (leaf 29140078370853) (leaf 24741763391493))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55528357437477) (leaf 29140078338053)) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983)))) (.fork (.fork (leaf 30239321546759) (leaf 56627600613383)) (.fork (leaf 56628003266567) (.fork (leaf 727958917284696619459446849542) (leaf 31339772715047))))) (.fork (.fork (.fork (leaf 4210983) (leaf 4260135)) (.fork (leaf 22542605918217) (.fork (leaf 57728185999399) (leaf 57728185999397)))) (.fork (.fork (leaf 57728185999369) (leaf 732911281978543932467369508872)) (.fork (leaf 732911281978543932467369525256) (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)))))) (.fork (.fork (.fork (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960)) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521)))) (.fork (.fork (leaf 4358441) (leaf 4374825)) (.fork (leaf 32438747504683) (.fork (leaf 58827026571307) (leaf 737863646672391243276268879882))))) (.fork (.fork (.fork (leaf 4243755) (leaf 4292907)) (.fork (leaf 4309291) (.fork (leaf 4358443) (leaf 95111044505643)))) (.fork (.fork (leaf 95110776053797) (.fork (leaf 95111849812011) (leaf 95110776053773))) (.fork (leaf 95115071037483) (.fork (leaf 95111044505637) (leaf 95111849844781))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505613) (leaf 95115071070253)) (.fork (leaf 95111849812005) (.fork (leaf 95110776004621) (leaf 95115071037477)))) (.fork (.fork (leaf 95111849811981) (leaf 95115071168557)) (.fork (leaf 95115071037453) (.fork (leaf 742796666782183246296282071052) (leaf 4227373))))) (.fork (.fork (.fork (leaf 4243757) (leaf 4309293)) (.fork (leaf 4358445) (.fork (leaf 4374829) (leaf 34637770743847)))) (.fork (.fork (leaf 25841409253391) (leaf 61027123585067)) (.fork (leaf 96211495673899) (.fork (leaf 61027123585063) (leaf 61026049777679)))))) (.fork (.fork (.fork (.fork (leaf 61027123585039) (leaf 96214717030447)) (.fork (leaf 747768376060085867642511212558) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)))) (.fork (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)) (.fork (leaf 747768374289135386171611070478) (.fork (leaf 69826437963823) (leaf 4210991))))) (.fork (.fork (.fork (leaf 26941189365801) (leaf 35737416622125)) (.fork (leaf 26941189365777) (.fork (leaf 62125695688749) (leaf 35737416605737)))) (.fork (.fork (leaf 26941055115281) (leaf 62125695672361)) (.fork (leaf 35737416605713) (.fork (leaf 62126769446957) (leaf 62125695672337))))))) (.fork (.fork (.fork (.fork (.fork (leaf 98414008639539) (leaf 64325255864357)) (.fork (leaf 64325255864341) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)))) (.fork (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716)) (.fork (leaf 762625470141591779518863261732) (.fork (leaf 762625468075538427215415115796) (leaf 4227381))))) (.fork (.fork (.fork (leaf 4243765) (leaf 4276533)) (.fork (leaf 4374837) (.fork (leaf 34638307680295) (leaf 35738356228151)))) (.fork (.fork (leaf 35737953558581) (leaf 31339772813353)) (.fork (leaf 35737953558569) (.fork (leaf 35737953542185) (leaf 772530199529254877038446444568)))))) (.fork (.fork (.fork (.fork (leaf 772530199529286403885239795736) (leaf 4325689)) (.fork (leaf 4358457) (.fork (leaf 4374841) (leaf 34638576115739)))) (.fork (.fork (leaf 34638576050203) (leaf 67624193450011)) (.fork (leaf 32439015923739) (.fork (leaf 67623924883483) (leaf 35738222026797))))) (.fork (.fork (.fork (leaf 33539064504365) (leaf 68723570860077)) (.fork (leaf 35738221977645) (.fork (leaf 35738221912093) (leaf 68723839311917)))) (.fork (.fork (leaf 33538661785629) (.fork (leaf 68723570810925) (leaf 68723570745373))) (.fork (leaf 35738356244535) (.fork (leaf 35738356244527) (leaf 69823350956091)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063)))) (.fork (.fork (leaf 34638576148527) (leaf 34638307647519)) (.fork (leaf 787387293610796814962434359326) (.fork (leaf 787387293610801321311109300254) (leaf 70927023349823))))) (.fork (.fork (.fork (leaf 4211007) (leaf 4292927)) (.fork (leaf 4358463) (.fork (leaf 35738356228129) (leaf 35738356162593)))) (.fork (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)) (.fork (leaf 792339658304644129070137081888) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)))))) (.fork (.fork (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697)))) (.fork (.fork (leaf 4358465) (leaf 4374849)) (.fork (leaf 4399639) (.fork (leaf 54430456635395) (leaf 54430859288579))))) (.fork (.fork (.fork (leaf 54431396159491) (leaf 46734412161093)) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 46734143692805)))) (.fork (.fork (leaf 55531042086981) (.fork (leaf 46734412128261) (leaf 802244386511814691661852196868))) (.fork (leaf 51132995575877) (.fork (leaf 4227397) (leaf 4243781))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309317) (leaf 4342085)) (.fork (leaf 4391237) (.fork (leaf 47834058006599) (leaf 56630151028807)))) (.fork (.fork (leaf 43435608825863) (leaf 56630687899719)) (.fork (leaf 47833655336967) (.fork (leaf 56630687948871) (leaf 56630151012359))))) (.fork (.fork (.fork (leaf 44535523123271) (leaf 48934106505287)) (.fork (leaf 44535120453641) (.fork (leaf 44535120437257) (leaf 57730333745221)))) (.fork (.fork (leaf 48933166948361) (leaf 57730333745161)) (.fork (leaf 812149115899509319876720754696) (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)))))) (.fork (.fork (.fork (.fork (leaf 812149115899473287231209766920) (leaf 812149115899509319876720771140)) (.fork (leaf 62129454063689) (.fork (leaf 4227401) (leaf 4260169)))) (.fork (.fork (leaf 4276553) (leaf 4342089)) (.fork (leaf 4391241) (.fork (leaf 50033081294923) (leaf 58829174317131))))) (.fork (.fork (.fork (leaf 817101480593356630685620125706) (leaf 44535523156043)) (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4309323)))) (.fork (.fork (leaf 4342091) (.fork (leaf 4391243) (leaf 51132458688581))) (.fork (leaf 822053845287203943693542785036) (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 822053845287149898848545570828) (leaf 822053844696854088489839919116)) (.fork (leaf 822053845287203943693542834244) (.fork (leaf 4227405) (leaf 4243789)))) (.fork (.fork (leaf 4292941) (leaf 4309325)) (.fork (leaf 4342093) (.fork (leaf 52232104534087) (leaf 61029271330891))))) (.fork (.fork (.fork (leaf 52232104534031) (leaf 61028197556239)) (.fork (leaf 61029271330887) (.fork (leaf 61029271330831) (leaf 827006209981051255051862458382)))) (.fork (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358)) (.fork (leaf 53332689952847) (.fork (leaf 62129856716879) (leaf 4211023)))))) (.fork (.fork (.fork (.fork (leaf 44535523156041) (leaf 53331750412365)) (.fork (leaf 62127843434573) (.fork (leaf 44535523155985) (leaf 53331750412361)))) (.fork (.fork (leaf 62128917192783) (leaf 53331750412305)) (.fork (leaf 62127843434513) (.fork (leaf 53331750395977) (leaf 62127843418185))))) (.fork (.fork (.fork (leaf 44535388905489) (leaf 62128917192781)) (.fork (leaf 53331750395921) (.fork (leaf 62127843418129) (leaf 62128917192777)))) (.fork (.fork (leaf 53331750363153) (leaf 62127843385361)) (.fork (leaf 62128917192721) (.fork (leaf 836910939368709852820780105746) (leaf 4211027))))))) (.fork (.fork (.fork (.fork (.fork (leaf 64327403610181) (leaf 48933972254741)) (.fork (leaf 64327403610133) (.fork (leaf 117105840791621) (leaf 841863304062557166928214392852)))) (.fork (.fork (leaf 841863303177095435342177665044) (leaf 53332555800661)) (.fork (leaf 4243797) (.fork (leaf 118203876040787) (leaf 846815668756404478286534066198))))) (.fork (.fork (.fork (leaf 846815668756404478836625424406) (leaf 846815668756377456688769843222)) (.fork (leaf 846815668756404478836625522710) (.fork (leaf 53332690018391) (leaf 4211031)))) (.fork (.fork (leaf 53332287348821) (leaf 48934106603593)) (.fork (leaf 53332287348809) (.fork (leaf 53332287332425) (leaf 851768033450220264447797690392)))))) (.fork (.fork (.fork (.fork (leaf 4227417) (leaf 4260185)) (.fork (leaf 4276569) (.fork (leaf 4325721) (leaf 52233044189211)))) (.fork (.fork (leaf 51133398278171) (leaf 51133398212635)) (.fork (leaf 67626206978075) (.fork (leaf 52232909905947) (leaf 52232909840411))))) (.fork (.fork (.fork (leaf 67626341195803) (leaf 50033349713947)) (.fork (leaf 67626072694811) (.fork (leaf 67626072629275) (leaf 53332555817045)))) (.fork (.fork (leaf 53332555817037) (.fork (leaf 68725987057755) (leaf 68725718605901))) (.fork (leaf 53332555767885) (.fork (leaf 68725987057749) (leaf 53332555767837)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68725987057741) (leaf 53332555702301)) (.fork (leaf 68725987057693) (.fork (leaf 68725718556749) (leaf 68725718556701)))) (.fork (.fork (leaf 70926889394269) (leaf 53332690034775)) (.fork (leaf 53332690034767) (.fork (leaf 53332690001999) (leaf 69825498701911))))) (.fork (.fork (.fork (leaf 53332690001951) (leaf 53332689936415)) (.fork (leaf 866625127531762202371785605150) (.fork (leaf 4211039) (leaf 4325727)))) (.fork (.fork (leaf 53332690051105) (leaf 53332555735073)) (.fork (leaf 871577492225609515379708264480) (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488327712)))))) (.fork (.fork (.fork (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800)) (.fork (leaf 871577492225609516479488393296) (.fork (leaf 4227425) (leaf 4260193)))) (.fork (.fork (leaf 4292961) (leaf 4325729)) (.fork (leaf 4342113) (.fork (leaf 4366867) (leaf 4391265))))) (.fork (.fork (.fork (leaf 124801482793059) (leaf 124801751228515)) (.fork (leaf 124801751244899) (.fork (leaf 876496006111077417330701516834) (leaf 4211043)))) (.fork (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347))) (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 59930430972003))))))) (.fork (.fork (.fork (.fork (.fork (leaf 64328477483107) (leaf 57731139264581)) (.fork (leaf 64328209031237) (.fork (leaf 55531981545509) (leaf 61029942616163)))) (.fork (.fork (leaf 65427989127267) (leaf 57731273482311)) (.fork (leaf 57731273482279) (.fork (leaf 61029808365607) (leaf 65427854876711))))) (.fork (.fork (.fork (leaf 56631493189671) (leaf 886434585716887172541300916262)) (.fork (leaf 4211047) (.fork (leaf 4276583) (leaf 62129454243913)))) (.fork (.fork (leaf 62129454243881) (leaf 57731273269289)) (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 62129453998121)))))) (.fork (.fork (.fork (.fork (leaf 891386950410734484999132217384) (leaf 891386950410734484999266435112)) (.fork (leaf 891386950410702958152473182248) (.fork (leaf 4260201) (leaf 4276585)))) (.fork (.fork (leaf 4358505) (leaf 4391273)) (.fork (leaf 67627415068771) (.fork (leaf 61030076801099) (leaf 67627146567755))))) (.fork (.fork (.fork (leaf 67627146567723) (leaf 58830516477995)) (.fork (leaf 62129722712109) (.fork (leaf 59930564993069) (leaf 68727060930605)))) (.fork (.fork (leaf 62129722466349) (.fork (leaf 68726792429613) (leaf 68726792233005))) (.fork (leaf 62129856929871) (.fork (leaf 62129856929839) (leaf 62129856897103))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129856897071) (leaf 69826572574799)) (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 906244044492244896076461097006)))) (.fork (.fork (leaf 4211055) (leaf 4260207)) (.fork (leaf 62129856716849) (.fork (leaf 70926084186193) (leaf 911196409186092209084383756336))))) (.fork (.fork (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568)) (.fork (leaf 911196408632676376074215096368) (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208)))) (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4334095)))))) (.fork (.fork (.fork (.fork (leaf 4358513) (leaf 4391281)) (.fork (leaf 67627817787491) (.fork (leaf 64329148555315) (leaf 67627683438675)))) (.fork (.fork (leaf 68727329415221) (leaf 64329148440629)) (.fork (leaf 68727329300565) (.fork (leaf 68727329300533) (leaf 68727329169461))))) (.fork (.fork (.fork (leaf 921101138131064978430174593076) (leaf 4243829)) (.fork (leaf 926053502972490749277473783862) (.fork (leaf 926053502972490749277473914934) (leaf 4211063)))) (.fork (.fork (leaf 4358519) (.fork (leaf 4301323) (leaf 69827377979507))) (.fork (leaf 69827377979499) (.fork (leaf 69827377979483) (leaf 69827377979451))))))) (.fork (.fork (.fork (.fork (.fork (leaf 137997233135739) (leaf 68727732068443)) (.fork (leaf 68727732068411) (.fork (leaf 137997098901619) (leaf 68727732002907)))) (.fork (.fork (leaf 68727732002875) (leaf 137997098901611)) (.fork (leaf 137997098901595) (.fork (leaf 137997098901563) (leaf 940910596906454227163330347068))))) (.fork (.fork (.fork (leaf 4227453) (leaf 4243837)) (.fork (leaf 4268551) (.fork (leaf 4292989) (leaf 4325757)))) (.fork (.fork (leaf 4358525) (leaf 4391293)) (.fork (leaf 70927023824959) (.fork (leaf 69827243663455) (leaf 69827243663423)))))) (.fork (.fork (.fork (.fork (leaf 69827243532351) (leaf 4235779)) (.fork (leaf 70927023841393) (.fork (leaf 70927023841345) (leaf 70927023743073)))) (.fork (.fork (leaf 70927023743041) (leaf 70927023611969)) (.fork (leaf 70926889525345) (.fork (leaf 70926889525313) (leaf 70926889394241))))) (.fork (.fork (.fork (leaf 70926084087873) (leaf 74225961426947)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4407683) (leaf 4432411)))) (.fork (.fork (leaf 4440451) (.fork (leaf 4473219) (leaf 4497955))) (.fork (leaf 4505987) (.fork (leaf 4538755) (leaf 4571523)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 108311895646339) (leaf 960700713901814876047806603268)) (.fork (leaf 4440453) (.fork (leaf 4473221) (leaf 4505989)))) (.fork (.fork (leaf 4538757) (leaf 83022322917507)) (.fork (leaf 91818415939715) (.fork (leaf 83022725570691) (leaf 91818818592899))))) (.fork (.fork (.fork (leaf 91819355463811) (leaf 109411541508227)) (.fork (leaf 109412615250051) (.fork (leaf 965653078595662189055595044870) (leaf 4407687)))) (.fork (.fork (leaf 84122371432583) (leaf 92918464454791)) (.fork (leaf 110510650499207) (.fork (leaf 92919001325703) (leaf 110511187370119)))))) (.fork (.fork (.fork (.fork (leaf 110512261111943) (leaf 84122371432581)) (.fork (leaf 92918464454789) (.fork (leaf 110510650499205) (leaf 92919001325701)))) (.fork (.fork (leaf 110511187370117) (leaf 110512261111941)) (.fork (leaf 92919001391241) (.fork (leaf 110511187435657) (leaf 110512261177481))))) (.fork (.fork (.fork (leaf 110512261243017) (leaf 88520954880137)) (.fork (leaf 128106594902153) (.fork (leaf 85221614641283) (leaf 85221748859011)))) (.fork (.fork (leaf 95117487743109) (.fork (leaf 95118293082253) (leaf 96216999387271))) (.fork (leaf 113809185431687) (.fork (leaf 113810124972175) (leaf 113811198713999))))))) (.fork (.fork (.fork (.fork (.fork (leaf 985462537371051437238592258062) (leaf 985462536780692576485103419406)) (.fork (leaf 114912857825423) (.fork (leaf 131405532487823) (leaf 4456847)))) (.fork (.fork (leaf 114908697059469) (leaf 114909770817679)) (.fork (leaf 88520417943569) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120))))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)) (.fork (leaf 990405230067978467210733617168) (.fork (leaf 4424081) (leaf 4456849)))) (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4571537) (.fork (leaf 85222151577731) (leaf 85222285795459)))))) (.fork (.fork (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 99516071190661)))) (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 117110136283269) (.fork (leaf 1000319631452557347465475424276) (leaf 101716973527189))))) (.fork (.fork (.fork (leaf 119311307055253) (leaf 4473237)) (.fork (leaf 4522389) (.fork (leaf 100615985504407) (leaf 118208171548823)))) (.fork (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559))) (.fork (leaf 101717107744919) (.fork (leaf 101715631349897) (leaf 119307817394313))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936)) (.fork (leaf 1010224360840220446634527490072) (.fork (leaf 1010224360840251973481320841240) (leaf 1010224359954776731096469012504)))) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 106115288539289)) (.fork (leaf 136903761797273) (.fork (leaf 4424089) (leaf 4456857))))) (.fork (.fork (.fork (leaf 4473241) (leaf 4522393)) (.fork (leaf 4538777) (.fork (leaf 4571545) (leaf 87421711769627)))) (.fork (.fork (leaf 120407194820635) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))))) (.fork (.fork (.fork (.fork (leaf 4522395) (leaf 4571547)) (.fork (leaf 88521223397517) (.fork (leaf 121506840682651) (leaf 88521357615255)))) (.fork (.fork (leaf 122606352326811) (leaf 105014032031887)) (.fork (leaf 88521357598865) (.fork (leaf 106113677910169) (leaf 88521223381137))))) (.fork (.fork (.fork (leaf 106113677893785) (leaf 106113677893777)) (.fork (leaf 106113677861009) (.fork (leaf 1030033819615609698666218127392) (leaf 4424097)))) (.fork (.fork (leaf 4522401) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806583574659) (leaf 99517413531813))))))) (.fork (.fork (.fork (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 100617059377319)))) (.fork (.fork (leaf 96218610196615) (leaf 100616656707719)) (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 100617059360903))))) (.fork (.fork (.fork (leaf 127005875364007) (leaf 101717107876007)) (.fork (leaf 105015642808487) (.fork (leaf 97318121824393) (leaf 1049843277800734667185862017064)))) (.fork (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928)) (.fork (leaf 1049843277505555235159850156072) (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)))))) (.fork (.fork (.fork (.fork (leaf 136904835539113) (leaf 4424105)) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))) (.fork (.fork (leaf 4555177) (leaf 4571561)) (.fork (leaf 129204361732267) (.fork (leaf 97318390292525) (leaf 95119232770093))))) (.fork (.fork (.fork (leaf 103915460059181) (leaf 95119232573485)) (.fork (leaf 97318390243373) (.fork (leaf 103915728511021) (leaf 97318390046765)))) (.fork (.fork (leaf 103915460010029) (.fork (leaf 95118829920301) (leaf 103915459813421))) (.fork (leaf 105015105872015) (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)) (.fork (leaf 1064700371882249584611865968686) (.fork (leaf 1064685864255900868649226977326) (leaf 140203773124783)))) (.fork (.fork (leaf 4407727) (leaf 4489647)) (.fork (leaf 97318524526761) (.fork (leaf 106114751783085) (leaf 97318524526737))))) (.fork (.fork (.fork (leaf 106114751766697) (leaf 97318390276241)) (.fork (leaf 106114751766673) (.fork (leaf 102816619602099) (leaf 133602945179827)))) (.fork (.fork (leaf 101717107974323) (leaf 134702322573461)) (.fork (leaf 134702322327605) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)))))) (.fork (.fork (.fork (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)) (.fork (leaf 1079540540559590555808458506292) (.fork (leaf 136905640845493) (leaf 4424117)))) (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4555189) (.fork (leaf 135801968418967) (leaf 135802505322647))))) (.fork (.fork (.fork (leaf 1084509830362486425114991837238) (leaf 1084509830362490931463398277174)) (.fork (leaf 1084509830141125496230477217846) (.fork (leaf 1084509830362490931464203583542) (leaf 1084509830362490931464203714614)))) (.fork (.fork (leaf 1084509830362490931464203714710) (.fork (leaf 4407735) (leaf 106115288719541))) (.fork (leaf 101717107974297) (.fork (leaf 136901614297269) (leaf 106115288719529))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115288719513) (leaf 136902151184567)) (.fork (leaf 101717107875993) (.fork (leaf 136901614297257) (leaf 136901614297241)))) (.fork (.fork (leaf 106115288703145) (leaf 106115288703129)) (.fork (leaf 136902151184565) (.fork (leaf 101716973658265) (leaf 136901614280873))))) (.fork (.fork (.fork (leaf 136901614280857) (leaf 106115288604825)) (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 136901614182553)))) (.fork (.fork (leaf 106115557187757) (leaf 103916399665325)) (.fork (leaf 106115557138605) (.fork (leaf 106115557073053) (leaf 139101174472877)))))) (.fork (.fork (.fork (.fork (leaf 140200686117051) (leaf 106115691372719)) (.fork (leaf 140200686117047) (.fork (leaf 140200686117039) (leaf 140200551866551)))) (.fork (.fork (leaf 140200551833775) (leaf 140200551833759)) (.fork (leaf 140200551768223) (.fork (leaf 141304358510783) (leaf 106115557171361))))) (.fork (.fork (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)) (.fork (leaf 1109271653573455062324326170688) (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264)))) (.fork (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4571585))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 124808731320451) (leaf 117111478853765)))) (.fork (.fork (leaf 1119166712108040132263515553860) (leaf 1119166711812874212685653246020)) (.fork (leaf 4473285) (.fork (leaf 4587973) (leaf 118211393167559))))) (.fork (.fork (.fork (leaf 127007486189767) (leaf 113812943986823)) (.fork (leaf 118210990497927) (.fork (leaf 118211393151111) (leaf 1124119076801887445271303995462)))) (.fork (.fork (leaf 1124119076506712518494186946630) (leaf 114912858284231)) (.fork (leaf 4407751) (.fork (leaf 114912455614661) (leaf 128107132035269)))))) (.fork (.fork (.fork (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)) (.fork (leaf 1129071441495703231432567619656) (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096)))) (.fork (.fork (leaf 1129071441495734758279361364040) (leaf 136904835801289)) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289))))) (.fork (.fork (.fork (leaf 4506057) (leaf 4587977)) (.fork (leaf 1143928535577245169356555534414) (.fork (leaf 114912858284177) (leaf 1148880900271092483464258256976)))) (.fork (.fork (leaf 1148880900271092483464258715728) (leaf 4506065)) (.fork (leaf 4538833) (.fork (leaf 120410953392339) (leaf 1153833264669805403740172337234))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1153833264669796396540917596242) (leaf 119311441764563)) (.fork (leaf 4407763) (.fork (leaf 4522451) (leaf 134704470204565)))) (.fork (.fork (leaf 134704470204501) (leaf 117111210025045)) (.fork (leaf 1158785629363639204299945443412) (.fork (leaf 1158785629216065251710269030484) (leaf 1158785629363652716749034520660))))) (.fork (.fork (.fork (leaf 1158778375661147563935220793428) (leaf 136905641107669)) (.fork (leaf 4473301) (.fork (leaf 1163737994057486516208356474966) (leaf 1163737994057491022556762914902)))) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 1163737994057491022557568221270)) (.fork (leaf 1163737994057491022557568614486) (.fork (leaf 4407767) (leaf 136903762043093)))))) (.fork (.fork (.fork (.fork (leaf 119311441764505) (leaf 136903762043081)) (.fork (leaf 119311441666201) (.fork (leaf 136903762043033) (leaf 136903762026697)))) (.fork (.fork (leaf 119311307448473) (leaf 136903762026649)) (.fork (leaf 136903761928345) (.fork (leaf 122610245066907) (leaf 140202699612375))))) (.fork (.fork (.fork (leaf 140202699579599) (leaf 140202699579551)) (.fork (leaf 4563499) (.fork (leaf 127008828317795) (leaf 127008828055651)))) (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4407779) (leaf 4440547))) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588003) (leaf 128108474425541)) (.fork (leaf 134705544192197) (.fork (leaf 128108608643239) (leaf 127008828350631)))) (.fork (.fork (leaf 136904835915977) (leaf 136904835915945)) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 136904835670185))))) (.fork (.fork (.fork (leaf 140203773485231) (leaf 140203773255855)) (.fork (leaf 4530727) (.fork (leaf 134706483716307) (leaf 134706483716275)))) (.fork (.fork (leaf 138005018599603) (leaf 136905641320661)) (.fork (leaf 136905641320629) (.fork (leaf 134706483601589) (leaf 136905641205973)))))) (.fork (.fork (.fork (.fork (leaf 136905641205941) (leaf 136905641074869)) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183)))) (.fork (.fork (leaf 136905775308983) (leaf 135805995245751)) (.fork (leaf 140204310192311) (.fork (leaf 141304358969591) (leaf 136905641107641))))) (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928)) (.fork (leaf 1247918824308831417896466317432) (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)))) (.fork (.fork (leaf 1247920940039705221737177874552) (.fork (leaf 4424185) (leaf 4456953))) (.fork (leaf 4473337) (.fork (leaf 4497955) (leaf 4522489))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4555257) (leaf 4588025)) (.fork (leaf 140204578857179) (.fork (leaf 140204578857147) (leaf 140204578857083)))) (.fork (.fork (leaf 140204578791643) (leaf 140204578791611)) (.fork (leaf 140204578791547) (.fork (leaf 140204578660475) (leaf 140204578398331))))) (.fork (.fork (.fork (leaf 4465183) (leaf 140204578889919)) (.fork (leaf 1262776220732490710621275799678) (.fork (leaf 4432411) (leaf 141304358969537)))) (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (.fork (leaf 1155085) (leaf 1171471)))))) (.fork (.fork (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (.fork (leaf 1318945) (leaf 1351717)))) (.fork (.fork (leaf 1368103) (leaf 1384489)) (.fork (leaf 1400875) (.fork (leaf 1450033) (leaf 1515577))))) (.fork (.fork (.fork (leaf 1548349) (leaf 1564735)) (.fork (leaf 1581121) (.fork (leaf 1613893) (leaf 1630279)))) (.fork (.fork (leaf 1646665) (.fork (leaf 1663051) (leaf 1679437))) (.fork (leaf 1695823) (.fork (leaf 1712209) (leaf 1728595)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1777753) (leaf 1810525)) (.fork (leaf 1826911) (.fork (leaf 1876069) (leaf 1892455)))) (.fork (.fork (leaf 1908841) (leaf 1957999)) (.fork (leaf 2007157) (.fork (leaf 2023543) (leaf 2072701))))) (.fork (.fork (.fork (leaf 2089087) (leaf 2105473)) (.fork (leaf 137998441078801) (.fork (leaf 138000991215671) (leaf 138003004481621)))) (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12885426187)))))) (.fork (.fork (.fork (.fork (leaf 12886040640) (leaf 13422362635)) (.fork (leaf 13825064971) (.fork (leaf 14227767307) (leaf 16107044875)))) (.fork (.fork (leaf 16107266160) (leaf 9866182672)) (.fork (leaf 9663963152) (.fork (leaf 92368640737296) (leaf 95667175669776))))) (.fork (.fork (.fork (leaf 98965710602256) (leaf 105562780467216)) (.fork (leaf 9664225296) (.fork (leaf 109960827043856) (leaf 113259361976336)))) (.fork (.fork (leaf 116557896908816) (leaf 117657408552976)) (.fork (leaf 131951059927056) (.fork (leaf 11275493416) (leaf 11678146606))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12080799796) (leaf 12886106176)) (.fork (leaf 13422977096) (.fork (leaf 13825630286) (leaf 14228283476)))) (.fork (.fork (leaf 16107331696) (leaf 11274616867)) (.fork (leaf 11275624488) (.fork (leaf 11677319203) (leaf 11678277678))))) (.fork (.fork (.fork (leaf 12080930868) (leaf 12885426211)) (.fork (leaf 12886237248) (.fork (leaf 13422362659) (leaf 13825064995)))) (.fork (.fork (leaf 14227767331) (leaf 16107044899)) (.fork (leaf 16107462768) (.fork (leaf 95668786282536) (leaf 98967321215016)))))) (.fork (.fork (.fork (.fork (leaf 105564391079976) (leaf 109962437656616)) (.fork (leaf 113260972589096) (.fork (leaf 116559507521576) (leaf 131952670539816)))) (.fork (.fork (leaf 98967723868206) (leaf 105564793733166)) (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 113261375242286))))) (.fork (.fork (.fork (leaf 116559910174766) (leaf 117659421818926)) (.fork (leaf 131953073193006) (.fork (leaf 105565196386356) (leaf 13087703092)))) (.fork (.fork (leaf 109963242962996) (.fork (leaf 113261777895476) (leaf 116560312827956))) (.fork (leaf 117659824472116) (.fork (leaf 131953475846196) (leaf 13087801408)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 109964048269376) (leaf 113262583201856)) (.fork (leaf 116561118134336) (.fork (leaf 117660629778496) (leaf 131954281152576)))) (.fork (.fork (leaf 13423370312) (leaf 16107044931)) (.fork (leaf 16107724912) (.fork (leaf 113263120072776) (leaf 116561655005256))))) (.fork (.fork (.fork (leaf 117661166649416) (leaf 131954818023496)) (.fork (leaf 116562057658446) (.fork (leaf 117661569302606) (leaf 131955220676686)))) (.fork (.fork (leaf 117661971955796) (leaf 131955623329876)) (.fork (leaf 131955757547606) (.fork (leaf 2236427) (leaf 2236555)))))) (.fork (.fork (.fork (.fork (leaf 2433035) (leaf 2433163)) (.fork (leaf 2465803) (.fork (leaf 2531339) (leaf 2629643)))) (.fork (.fork (leaf 2629771) (leaf 2695179)) (.fork (leaf 2727947) (.fork (leaf 2891787) (leaf 3022859))))) (.fork (.fork (.fork (leaf 3022987) (leaf 3285003)) (.fork (leaf 3285131) (.fork (leaf 3350667) (leaf 3481611)))) (.fork (.fork (leaf 3481739) (.fork (leaf 3530891) (leaf 3580043))) (.fork (leaf 3678219) (.fork (leaf 3678347) (leaf 3743883))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4137099) (leaf 19932512272)) (.fork (leaf 20737818640) (.fork (leaf 21543125008) (leaf 23690608656)))) (.fork (.fork (leaf 24764350480) (leaf 25569656848)) (.fork (leaf 27448705040) (.fork (leaf 28522446864) (leaf 28925100048))))) (.fork (.fork (.fork (leaf 29327753232) (leaf 30133059600)) (.fork (leaf 33891155984) (.fork (leaf 34293809168) (leaf 2236563)))) (.fork (.fork (leaf 2433171) (leaf 2629779)) (.fork (leaf 2695315) (.fork (leaf 2891923) (leaf 3022995)))))) (.fork (.fork (.fork (.fork (leaf 3121299) (leaf 3350675)) (.fork (leaf 3481747) (.fork (leaf 3530899) (leaf 3580051)))) (.fork (.fork (leaf 3596435) (leaf 3678355)) (.fork (leaf 3842195) (.fork (leaf 4137107) (leaf 2236451))))) (.fork (.fork (.fork (leaf 2236579) (leaf 2433059)) (.fork (leaf 2433187) (.fork (leaf 2465827) (leaf 2531363)))) (.fork (.fork (leaf 2629667) (.fork (leaf 2629795) (leaf 2695203))) (.fork (leaf 2727971) (.fork (leaf 2891811) (leaf 3022883))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3121187) (leaf 3285027)) (.fork (leaf 3285155) (.fork (leaf 3350691) (leaf 3481635)))) (.fork (.fork (leaf 3481763) (leaf 3530915)) (.fork (leaf 3580067) (.fork (leaf 3596451) (leaf 3678243))))) (.fork (.fork (.fork (leaf 3678371) (leaf 3743907)) (.fork (leaf 4136995) (.fork (leaf 4137123) (leaf 18322096168)))) (.fork (.fork (leaf 19932708904) (leaf 21543321640)) (.fork (leaf 22080192552) (.fork (leaf 22348628008) (leaf 23690805288)))))) (.fork (.fork (.fork (.fork (leaf 24764547112) (leaf 25569853480)) (.fork (leaf 26912030760) (.fork (leaf 27448901672) (leaf 30133256232)))) (.fork (.fork (leaf 33891352616) (leaf 18322145326)) (.fork (leaf 19932758062) (.fork (leaf 20738064430) (leaf 21543370798))))) (.fork (.fork (.fork (leaf 22080241710) (leaf 23690854446)) (.fork (leaf 24764596270) (.fork (leaf 25569902638) (leaf 26912079918)))) (.fork (.fork (leaf 27448950830) (.fork (leaf 28522692654) (leaf 30133305390))) (.fork (leaf 33891401774) (.fork (leaf 34294054958) (leaf 18322194484))))))) (.fork (.fork (.fork (.fork (.fork (leaf 19932807220) (leaf 21543419956)) (.fork (leaf 23690903604) (.fork (leaf 24764645428) (leaf 25569951796)))) (.fork (.fork (leaf 26912129076) (leaf 27448999988)) (.fork (leaf 28522741812) (.fork (leaf 28925394996) (leaf 30133354548))))) (.fork (.fork (.fork (leaf 30670225460) (leaf 33891450932)) (.fork (leaf 34294104116) (.fork (leaf 18322292800) (leaf 19932905536)))) (.fork (.fork (leaf 21543518272) (leaf 22080389184)) (.fork (leaf 22348824640) (.fork (leaf 22885695552) (leaf 23691001920)))))) (.fork (.fork (.fork (.fork (leaf 24764743744) (leaf 25570050112)) (.fork (leaf 26106921024) (.fork (leaf 26912227392) (leaf 27449098304)))) (.fork (.fork (leaf 28522840128) (leaf 28925493312)) (.fork (leaf 29328146496) (.fork (leaf 30133452864) (leaf 30670323776))))) (.fork (.fork (.fork (leaf 31072976960) (leaf 31475630144)) (.fork (leaf 33891549248) (.fork (leaf 2236483) (leaf 2236611)))) (.fork (.fork (leaf 2433091) (.fork (leaf 2433219) (leaf 2531395))) (.fork (leaf 2629699) (.fork (leaf 2629827) (leaf 2695235)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2728003) (leaf 2891843)) (.fork (leaf 3022915) (.fork (leaf 3023043) (leaf 3285187)))) (.fork (.fork (leaf 3350723) (leaf 3481795)) (.fork (leaf 3530947) (.fork (leaf 3580099) (leaf 3678275))))) (.fork (.fork (.fork (leaf 3678403) (leaf 3743939)) (.fork (leaf 4137155) (.fork (leaf 18322358344) (leaf 19932971080)))) (.fork (.fork (leaf 21543583816) (leaf 23691067464)) (.fork (leaf 24764809288) (.fork (leaf 25570115656) (leaf 26912292936)))))) (.fork (.fork (.fork (.fork (leaf 28522905672) (leaf 30133518408)) (.fork (leaf 33891614792) (.fork (leaf 18322407502) (leaf 19933020238)))) (.fork (.fork (leaf 20738326606) (leaf 21543632974)) (.fork (leaf 22348939342) (.fork (leaf 23691116622) (leaf 24764858446))))) (.fork (.fork (.fork (leaf 25570164814) (leaf 26912342094)) (.fork (leaf 27449213006) (.fork (leaf 28522954830) (leaf 30133567566)))) (.fork (.fork (leaf 33891663950) (.fork (leaf 18322456660) (leaf 19933069396))) (.fork (leaf 20738375764) (.fork (leaf 21543682132) (leaf 22348988500))))))) (.fork (.fork (.fork (.fork (.fork (leaf 23691165780) (leaf 24764907604)) (.fork (leaf 25570213972) (.fork (leaf 26912391252) (leaf 27449262164)))) (.fork (.fork (leaf 28523003988) (leaf 28925657172)) (.fork (leaf 30133616724) (.fork (leaf 30670487636) (leaf 33891713108))))) (.fork (.fork (.fork (leaf 18322473046) (leaf 21543698518)) (.fork (leaf 24764923990) (.fork (leaf 25570230358) (leaf 26912407638)))) (.fork (.fork (leaf 28523020374) (leaf 30133633110)) (.fork (leaf 18322686064) (.fork (leaf 19933298800) (leaf 20201734256)))))) (.fork (.fork (.fork (.fork (leaf 20335951984) (leaf 20738605168)) (.fork (leaf 21543911536) (.fork (leaf 22080782448) (leaf 22349217904)))) (.fork (.fork (leaf 22886088816) (leaf 23020306544)) (.fork (leaf 23691395184) (.fork (leaf 25570443376) (leaf 26107314288))))) (.fork (.fork (.fork (leaf 26912620656) (leaf 27449491568)) (.fork (leaf 28523233392) (.fork (leaf 28925886576) (leaf 29328539760)))) (.fork (.fork (leaf 29462757488) (.fork (leaf 30133846128) (leaf 30670717040))) (.fork (leaf 31476023408) (.fork (leaf 31610241136) (leaf 33891942512))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,⟨bLLLLRRL h sub fit,bLLLLRRR h sub fit⟩⟩⟩,⟨⟨bLLLRLL h sub fit,⟨bLLLRLRL h sub fit,bLLLRLRR h sub fit⟩⟩,⟨bLLLRRL h sub fit,⟨bLLLRRRL h sub fit,bLLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,⟨bLLRLRRL h sub fit,bLLRLRRR h sub fit⟩⟩⟩,⟨⟨bLLRRLL h sub fit,⟨bLLRRLRL h sub fit,bLLRRLRR h sub fit⟩⟩,⟨bLLRRRL h sub fit,⟨bLLRRRRL h sub fit,bLLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,⟨bLRLLRRL h sub fit,bLRLLRRR h sub fit⟩⟩⟩,⟨⟨bLRLRLL h sub fit,⟨bLRLRLRL h sub fit,bLRLRLRR h sub fit⟩⟩,⟨bLRLRRL h sub fit,⟨bLRLRRRL h sub fit,bLRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,⟨bLRRLLRL h sub fit,bLRRLLRR h sub fit⟩⟩,⟨bLRRLRL h sub fit,⟨bLRRLRRL h sub fit,bLRRLRRR h sub fit⟩⟩⟩,⟨⟨bLRRRLL h sub fit,⟨bLRRRLRL h sub fit,bLRRRLRR h sub fit⟩⟩,⟨bLRRRRL h sub fit,⟨bLRRRRRL h sub fit,bLRRRRRR h sub fit⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,⟨bRLLLRRL h sub fit,bRLLLRRR h sub fit⟩⟩⟩,⟨⟨bRLLRLL h sub fit,⟨bRLLRLRL h sub fit,bRLLRLRR h sub fit⟩⟩,⟨bRLLRRL h sub fit,⟨bRLLRRRL h sub fit,bRLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,⟨bRLRLRRL h sub fit,bRLRLRRR h sub fit⟩⟩⟩,⟨⟨bRLRRLL h sub fit,⟨bRLRRLRL h sub fit,bRLRRLRR h sub fit⟩⟩,⟨bRLRRRL h sub fit,⟨bRLRRRRL h sub fit,bRLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,⟨bRRLLRRL h sub fit,bRRLLRRR h sub fit⟩⟩⟩,⟨⟨bRRLRLL h sub fit,⟨bRRLRLRL h sub fit,bRRLRLRR h sub fit⟩⟩,⟨bRRLRRL h sub fit,⟨bRRLRRRL h sub fit,bRRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,⟨bRRRLLRL h sub fit,bRRRLLRR h sub fit⟩⟩,⟨bRRRLRL h sub fit,⟨bRRRLRRL h sub fit,bRRRLRRR h sub fit⟩⟩⟩,⟨⟨bRRRRLL h sub fit,⟨bRRRRLRL h sub fit,bRRRRLRR h sub fit⟩⟩,⟨bRRRRRL h sub fit,⟨bRRRRRRL h sub fit,bRRRRRRR h sub fit⟩⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [35420883269812655394817,35421459800942293848067,35421459800942293979141,43893531317140859200334999466348551,62721974620447916003344,244597423605445758851319034609527066641,244597423575720689470342858365197520918,15659842670925289361162544214577192,26611551472501694385986224773140522,43974660955555465882030788471492664,4476666847251496850742612987961,252573765106094788093570493781053444155,180786690887054981592196098807461843021,2795589178279578608743152335584827031729545696354209435735,43567507215594198805125342282715225,42512821916204311943080085215842394,180786690887057399296261342489443831900,3763488851832612090560235606120,32886730854116157514563312765433374896712696565870,4496476306026850073976747790447,244597423605445758850886686846007808114,244597423605431251298329449129104019578,22068687851214777970012097658523774,281815159094122286975633414628268478604,334986226591506927531424742891830644877,3437802978910113923658567217696643885847550259602697058722177889341625,36348613619248819020206102291976381,204715716399240931661029344854877540543,43567269502090665129625028923592898,1388517561582637863395403227187128130638030,252573765581478272060221599536183152849,230707052570473705134492443325806319725296870700017801800761743897180527923427,17525824332698954829484502415053043,233962301535226727747133575536386150646,180786691055414826934773596026428461303,143572283387420077274761663656783253755,19878217380197241678708862342304000,3169205089899514502266808701185,139864740098,145237709060,110339657990,120540926216,281815159004971260743622292214492958986,271179793743935201530920368754601496843,147387617548,111951057166,42269670743487100654289191162679568,244597423605445758851427121000583958801,2308629782568823610469485178274284269998354,2951377208353343733151826252051,149531234580,129667010837,139865002262,140938744087,129667797273,146311647514,281811264772426257750606996552715342108,142013272349,1287211731688800043706501192404475069912759643485245729,42918648374063510722972253082226979,159516447083345077272912675471578501412,3288099320137791868688260272421,3288099321908733349556975440166,3268289863133344097525284802855,26854801702185222375792807223038249,28337441763843861025067,233962301564917945434128989302559871276,212692057929625910616795628322530791738,233962301564951795799709967101868380476,2206991148294064896001969964121238533673771585601999573309,162180745131974368052331511499049046338,230707052570473703527309193793966795458619089872218075003284431271145781891395,3169281252668872079474821173580,220668398984603230484223859161219600719,196739374274607258476056057037340283217,212692057335377215059369014069516308819,59462960964755581955645644758873348912029441834539854537691484,3624840776063483376198047175013,265862476112590165051119559366939251047,1644360053834124851057981014944967000494440,419653683948988524840612267542597600279522077938819507352616309166,169496772565011004988657949508204433843,111667078940856538002387589058337444287,419653683948988512417580741287540428070502571231142059939117928938,334986226650931676194581820187061522923,169496772555090559712900302500565553644,34401264525765547754731697400451566,209004190203027195483829063202642501465242642108880671530757198319,26936109646286007343011323707789808,220668399459944399538034935507264639475,28162482003231653017381757977825117080903982082193995755459726821131293182,196739374185465903798283945637704897023]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 51423251927051893341089520263206226526371787220283478395084262482932516675955217888944559919604640440457889033183563406266306363647518432725302455916614845853657324365696024545271758716760968501788829156095588987083542068220080996453436083403819891474794496245757287894724163442666287753811781136126548428831628361328961868587913903381186393753803578703898075617345586964292889444434368282927946488465318086119220853216666785753327444235681151590820155476436688871714616807149171778684964106060678089789810417505006057551550479051667113632810277567403077606095678120049563756213427921271593162139106564927958342307896576639254340689282985759695598061678061278278491207686983885246203143547112846721069953551702735088971436533042915468467534041532210751695220142355737786478440079943296752784797792462622775924102039866006244523432899360300480881686374439417117792895907301737792567240031656767769552178200457073483731051879094097369258830148787730627141174468609154188132679637182484494861417836167712258711667749688422745564051505473677547358539666556667972604734707783882547157781790939716474861649713432630701602237461355886487987511417773820218877293418786822363152170904863847418573846764978122748140073097597704835308492770645724049805540896860066890946241640406014805600663406745861214747123592345643085553628009138951419615201873946544367375603234145392101823194706614948875021263995440836008917287640006046793208412026289744340154699621021805347031413532629984097200048997750308185007155117430408017027725259307602610071612887039328349598563624846807764191194138077909260483882598842324415765052053700739971442837155914177977151687186457245855639842187198077715113979936515569992473218798857692020364612358336830137725613894329510834945054667627967131799106641797049904374787317668775006023272256051902777051542433085802180491785755285014426196536033922203098695728035146230053293186405611026568361029135725401100373182964358267716219062974499198120795480624132301951896757291175821159606570981975153875180395137840870500146046971406886971942687117149693479071639899094098330389488314069564294285748640887253620074296102391887524621264236818691497742649337260505838673669501245555232129227030952651363360147211855793771798486218378342879504128873591068695809020327926413627256362297462017614223166977792195191581638625742679289200589794531949728202714170340689335122494476305680470325884716208280295903162851742004757205490035021191970964492597428240410307862285482002387204749301402761975880464329737482078750817905540501008891039687177272266614505069284246747833288983716296734475823290707956853782536962352676939609263862821029872728437978655852038751128783504955163280073056854503267690839933891089852786265888991418031810341728892707204598220246238099157831908556222086746156877127516501372458493692382284139836231210305541746617864300098775122448163949815339907268452692625377147967666272121338424218279428205967553235916842585446075397138812511496807465259322468118348340300848753168405198842145905146019009859462567699345254667743928060374765108440528232352685495814161108114916327438136395186784654385313507500379438285736863511954822130639606734114786378121478145512392749243281247477821467582140116370894)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [43162096766047774152942870219264532,271180036964453118732863071963556090389,24989711368122979023220606944547374,244597423605431251298635693903765213745,2341300877964058310528334680080217579885106,43242750948432238402841872903017014,180786690857339584946068513693184037431,285803329997958015855437189731939979940,271179793743935201531046476141237637798,3149471794041146863022618120871,4199373111202938668743448072872,265862476172014914599720371986606068400,244597423575720690355786573903255999153,25962722349988821341376621411570357,4679294939232893486452552666733319145876179052812515863521756497767462658164313403977599045605742660662596279,244597423605431250413191978365706736314,265862475835286759219624245176182510268,2911758290802637286683556647613,2341300877963929563555027474510490168103614,289791500535351403257753963260164870849,69726928163064919210263381402690993893530371107794227327412660487553330676863017823169443989004489411,271179956122054270383555546618413191876,271179956122054274810828167504234025669,244597423575720689470342842972034732742,8511587909534767719914747483610426647475254861999798029029150940622697322904575982564599053161160,180786691213871151963536491380830638793,40891863459700451058728490971697867,25962603507745050016945417319125709,289791500822561956476607493682885169870,34887794776707811614253449079100114,22068687848796335998934887491474134,285803329997958016003047179914728379095,42594189297145527381072347183256281,244597423605431251298329449129104020189,334986145461851585601670849906387718879,33816470357478753961272825036923564996835226405568617964072598508664503525715928158944,69726928163064919210263381402690993933028708300277755975617811714209101668091881185687738067186356963,44542568424457712653901311507501797,41945152189828673927506035142103782,38133366589275718217158620500136684,2177924134394756379912643275982019737686765,10544766670265815057580245487241964792448763014180277588718,2733473160643470340087429075699,30830530399281991810323858977592054,30830976061325863755319076650914553,180789044280418483373714350468254405373,33330803134422321693542959560217685270174624695805583083759645406229777454414626034433,244597423605431250412831681599424074498,2674044785497858175912212894467,904031575804392245143645056591249485087655456158094085,24502874109260193320881697697501959,265862475864968302991017218532130722569,1644360053834124834132871930343378427253514,22392612138036380899976930207601423,110356576607101797108096338200095887757124739273490,26936099741556029352577140663915286,25317293953991189276039671906793377534751457206289745743232103813778408649767158289175,265862475865002157194043504385235358491,380176407275923842260080016913644009504578146004177692,69726928154908816433040774086217270527782901320821270859298685445516780470169542834493674023348015904,180786690887057403723516010550748517153,33087969522894105559717519534087453161321084562498303828239353452734025790587992281893,4199373112531194322840518398760,42837340469862738669863241236419375,5268800961895575607762986799922,5189572799381311270169442849587,43486615319706200879726026239841078,33270094731540267660116219087852158058818810203659441908356710866147048067325980578618,33512928343068483793981151826205097922149111058540959348513187417364411102976631640891,45434994447018386152554990564086589,138791064382,138792375103,138790015808,138790277953,138790802242,138791588675,138791981892,138792112965,138792244038,138792637255,138793161545,138793423690,41944676733798531495709248820712267,41944914447302065171209562179834700,139867362125,139863954254,139865527119,139865789264,139866051409,139867099986,42269195287456958222492404841288531,42269433000960491897992718200410964,5159862238438462143571863868245,145238496086,145239020375,145237971801,145238889306,32845135911365889425813094083511805543514022986042548203446692303795051383113323909979,32845135911365889425852586795734513297990783707616786388082876901516662754937341219676,44218049870799285927118155486925662,140938351456,140939400033,140939924322,140940448612,42593713841115384949275560861864805,142011306854,142013010791,142013207400,142014452585,42918232394773811676058716882441066,5239090400952726481165407818603,42918707850803954107855503203832684,143087670125,143086883694,143085048687,143085179760,143086752625,143086949234,143087014771,43242988661935772078342186262139764,144159970165,144158790518,144159576952,144160101242,144160363387,147384472444,147385389949,147386438526,147384996735,147386045312,147385914241,147384341379,148457952132,148458738565,148459787142,148460049288,33573636745950537827407892298570625133504925550687100523916121957447140490065277096841,149531956106,149533791116,150607008653,150605697934,150605435791,150606222224,34059303969006970095137757775276504860165527260450135404229075059881866561366579221393,34059303969006970095177250487499212614642287982024373588865259657603477933190596531090,42594387324021037397513925176824723,42837994143311386508185462827783060,43568160889042846643447563874079637,41863963074673623860926996015354774,43162037289307330768059620097659799,8762595218031459531729805416698776,8762595218031459531729811590747033,42269611266746657269405941041075098,43567685481380364176538565123380123,41946301012693421259463800241984412,42595338120010274713030112283136925,44217594224227918884573400583508894,44542112777886345611356556604085151,44866631331544772338139712624661408,45191149885203199064922868645237665,159523262527675440884594720916302336930,130279922101853633253984182421229278115,43893095480028267547037878207058852,34401264526974030852492955592594341,25963197756440607443559670334100390,24528084716524486840968766877127069358861338188344941469866911182479783125088171987879,26936753373896771997326899487871912,231768110655177179033293502559790108313805143911117287301379893170355823969117034911634345,231768110655177179033293502559790059273947836202673819834275024360461948169465125036364714,36672854840490146402280107889759147,30830976061325863755319075576124332,26936753365434291260024493385880493,29858083932583091976360202806530990,2931520601028285667213412930479,26936753373896771997313700248064944,3169281252668908119266956415921,3169281252668872081673844429746,2614616411533125862831633339315,2614616409171798506208734876596,2733434475017242671953838478261,4437086614293784211702045217718,4437010451524426632295009489847,4437086614293820249297304687544,30830500677841897104213320446415801,3763492480381300689683561190330,4516285764802221305012859179963,4516285765982939033117443494844,4516285765982939033116906623933,3941850147122770305940413682622,3307908780684068547398021354431,3307908780684086572792720856000,3466384448673483194015612343233,2931567749578026538715247285186,2931509719957967308410813944771,3248480404358026903089242706884,3248480404358026903088705835973,2753243933792595895187973280710,3347527697054273456135469601735,3684254645279851767947855533000,3704068939906147500669728920521,5051104882929962842485103203274,3565412399737351657696087249867,4516285765982812925730270483404,4516285765982939033117445460941,4516266421989107470946063881166,215350837716757361801984392577199215567,3704068939906147500674023887824,3288099321908733349558586053585,3288099321908679299764377228242,3565412400770423369019350586323,4575714142308980677426222142420,4199315081582879438439014732757,4199373110022220940639400629206,4199373111202938668743985861591,4120135278462438794664872514520,3565412400770423373417397097433,4595523601084369933857033032666,3406956072347351475513652417499,3090043418600422826864724939740,3090043417567351111140193866717,2753282622960706514065220506590,4437086614293820240499064181727,4437086614293820249297305211872,3169281252668908119269104423905,3307908780684086572791647114210,4595523601084369933857034867683,3149471793893482829642153792484,2674006099871630507778622297061,2931567749577900431328611144678,2931567749578026538715785073639,2931567749578026538715784156136,2931567748397308810611199841257,3248480404358026903089244673002,3248480403177309174984658392043,3248480404357900795702069695468,4496476307207549781085215986669,4476666848432160529054062220270,28559851265248772635984480359683055,25962603507745050016945417319617520,281816538684205374286563181400411247601,220665883688486002845391156710414390258,24015492156778941549673108507726835,26936159182022499016046890506032116,34400789156790314666822143133881333,244597423605448176702507897308069663734,4437085405367964597072870511607,4199373111055364716153771660280,220668399459958907385740074008964404217,2931530272877618485211369182202,26936277996459205673996728802874363,220665883688486002845391156707193164796,26936278003712760627722096963097597,28559851261624356414445016544875518,244597423605431251003163463579737822207]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 9789073436769900679435071706898396213262526016506916112094573463842377680659475782944499689479322183598842397497436520218278804057799964027297528744587390987744564208674449920452244734095423957145372329851862618017275792052390316839900649672160093251783990540071007603065008893147463086434767124542072590636548996074338907262119844096053353881836866725785703934498442107934260523107501435474475235423782029593289826725663400347074559614158234696612854477832690494398117547149186091949566929611069307911271605428834503386161210547036018997228576612920322846743916223209436017368467435206917871624174907489951836561361053194989688863138728550039285065226821314014601479000222422910360573615866305808176555474286412646282368394566292012537539322217186877003007031194300295982858623372312907442951717832905213761674391110058890777436890320650168375902825676200971554602030001585146806831591640664894747010454718198813926464860734361702210641633374707876604684623389584034650562968267990838986570764245660266342071257057724180697139911965315670693950047312034111970843037128892255569452442933628702913710989365372038472113776230306750602109670595071777164704757313663855123308846479611039331765110893842785697308108156950249824789538547816796752332950812905756246161779235186929129791549174839156808238475890735376863840787993742830017799505164516017272469616734226569517910926237659286120910790766125885590429072462288537919329543992592608444522439668888229459184372564662599714111518000481121355027587950764702871791686945398273024173913115834997033052843615765359237002039865399726725432577835959999740280194651810165373277092000738358686997538211613631785975040493762143742717940833194569620198049740981194283548289459778668647075121293671793041782118729110049070027318533830105857435625829249447116328844124300841200410714071029261332165387175332773052835618421569545950472191548590166493192692516952833112283730918348756345363454433178150110223826524016414428492439141435321762692589663411888572892277843819297328771976189575009404040233978439604050248511565816490992347447886975109529375485481056853489426784683020299971380836411863434486735179061406244005883636270482344358221757677582578038120459237448250816104682891721508709688773534291546854893502993955553087900339192506866706689351496554388910526899671880577084353508160652182593272582776876406435626620672883096441326721755674026626479360776120658474260162479857942467300603058640236241899713467464064289832863375034824855134524425364564810251837211026301440567534378279193264391303318067185146309222964549587298337677421522969968566273965255975110976031723071461436913119092947853375714387910248671296891825711637302729372007226558178973295766342563397066484362597872312167776872681659870692568906017436946882085753439004951476230222209886032178739471851708923863303471476912874563690123333462316874429455246172369358920665752519040942394335140918182722351646161117248993290770157028920093549025476410293472243502474351038735589527506845626788862798220639649588857893252743953121754606834527305115987345358837989781570300684851872512424587543396791399786936128703932606731259078388741534926700992349642658122193435792756918351275666544853610130663987312829479496746075922620527170497261822792112082968461618074951608895316736992988826447495073480639228968639421057832840053843523982354729151679365458572530021869495002592423957641144731926163982750426719973073820098075890145698409233680238313529870203383765219517619741151802927896519248261078317023019507211358455587967554458428762149654847625633166713360240801586758790986606483896760012321151428127116691574991253907397364251821071075661401883233711639921533604275393032411277805556017711926601951860536037902414611842370817080348622903728834481325074776974987628780624496449321373230352335859462789163743461207576382956198994267942556217568625930220992761424041396893654618733127440951212710716005335259220639910227967150407751264399021223851902983485406311244727269854921330900036270446206613680295840)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [8511587910530385645784104175133177970340418493682229933164950353843595188658382097399948132488192,40891863459698679883016460899718145,157130338340917974085266258838436898182709917422595,1287202962678927056298359362745851655836206944544625668,4549711394572603867728902718383357571207631878,26936753373896771997313703469290505,3211666669366701461346791100682493295813825547,354244615838900883189965544579389297677,4516285765982939033100798301198,265862394982955378107340423002442961936,69726994941178295164537827634281655583337001117148246784745024477530390773928945936008758754015974421,69726994941178295164537827634281655583337001117148246784745024477530390773928945936008758754015974423,3288206918668078472369946367006,36347989610424589072672802137445407,269067353385909366176355244648022811101461068882557084985409806407858879230103539751326753,1211817838318193487078821448007531550547871329414274649172823108430506409209134003151412176936333996725285,354247131342993247830427383323773178919,33270094733350513121612668244232880116291787384818706461344866921372850640306207200297,2814898823222011153470953464510555282019370,30830530399283615249872336041448492,3114405128403832712753000328021233302698056496500839650350,25962752094399687247816819930993715,273045939277187659313598302633197377801310072899048176472370263323260083300787247582549045,26936109645077966967116631443379254,279013818114105099019462889610959227882515546708616349081655831045977997264937648088945720,1807694918770468763362739971478662633133114,904041075565377921909525143115272847847696676619228219,25962752094399687139712835882325052,1807694919825183778149272961109041494791231,29858083936209869435160109865538626,26773880095735248403402004212552772,55660805509654696436816868863805648613869297501200990381335310990289409096,30830530399283615249887734573470793,1287211731689061390534399006215223190654449637381280843,8511587909535010598006723217314410275013014903133963784472665640826831858650381628343090661823566,26936159168723281982628836965651537,233962301564917944105729211220783797333,233962301564917945138872997732151694423,26936109651121710621469840138179675,8141604095638547892120304075643675190909192072249525736546,3211666673355196804509224523548354820213675108,5620408538847735341439116704470729969573631078,2068999877609126981555367684919829447742567,61873882743110768079272927116355900239228074247995471080002665,29858083936209868948762554017289323,200727544564406592507241439458740343917,28559851265248772599960081387230319,26286993318060046824709804441834608,1916619174419807806578237947275339799303281,24015403003335005581424214561461365,1677031141602648649941253492991042658636918,8141586134879372922817173994998779313848241154857617167484,4516285765982921018718397142143,3288099320875715681430851163264,43486476661956663344217073532376193,233962301564917945138945061923259389058,233962301564917944991317059540984763523,34401432944849288871359028661458053,275035232222826805882125453709890732754125745983457602954282643542318801974242710819443847,233962301564951795799655930503409702025,281815159470450015765102546134716814474,34401264526974473646414915732411531,334986226650931676194581820187061523597,233962301564937288689946671139265156238,233962301564917945138891016524679582868,265862476172013705378482625205320029333,751327671079381300143742187551609514912241527158019222,36348613619248819002193903611188377,244597423605431250855607527588131935387,34401264547527393225536329593558172,180786690887019922300633359198328099998,3666789717468756055520180534594975302442822852179804280407148453794981,5268825141150053860269454464166,41378651200962255191273814338540712,40891873363221060705815666282468525,2931567749430452586125570872495,334986226650931676047007904981048890545,285803329839493228493781202322612229299,36348603708474949747400941826479285,334986226591506925169971285479365809334,41378651200962255605637966211028151,2236792334558721305097659862820444813071925853751781283328346552467510079031804522630447109304,45191318289781158529746954191279290,19179936804909312769443233098106911814829118652,10544766676478624438165159962418319496776630366195948197053,14808299225092788278620647887978696838375118015,244597423605431250855607595758121292993,2931567749430542671314674816197,34401432944848255727565917808497862,297767842768954025997386648549674226887,3049099504547007381474554782094345973372107,27098388734991847698855393933857997,2931567750906282192812317611214,3248480404210543035688134415567,22068687851214777970012093631698128,200727545010072261828227523482348885202,233962301564917945138872986736766784723,348928272010818129802198241841128772821,30830530399283615249898732911465687,30830530399283615051696364278158552,40891873363218994166038851971880153,334985658654310537019091836544430642394,334985658634503496390561780943600489691,862311080207371770828475226045567417779263266879826537581291836638,3248480404358008888690196354272,4437086614293658086717048526053,159521477289350709563507209665319048424,397739251164516792961963243,1306799943495942995746915723315762636002541,33330803134422321693542959560217706224819814621610119603799414962978854996397425169647,233962301535226727747097546739365713136,245260739499398512666779906751748642034,2814859607507293618933214021940750292456694,271182714529760371142857923549102609656,446096283949101959950210299,271182714529760371142984030935738750205,353583896776798888393265819896591226111,26611551472501694385977413647635713,24015403025094932410672598896252163,1039012195988130825184684842799816111049913856180012633796248547505964838930163307401020445956,233962301535207383458027994200604153094,52093929536524157818122,32846217878076471158545204906385761789052187284700213344017608426767126221985174787339,33330803134422321693542959560217685270174624733919867040544515218906949579838252127501,14274088589428934525289160130143254015496197390,233962301257902770029004739477327877392,28559851247114885305742838762870035,271182714559505990934475874395163989271,354245183993966258135752028319805183258,2814898825899734948486219871193763530478875,244597423605431251003613933501154858268,7405832655303098032851550218666524904986062293192180733214,289791500574969112473386972039515608353,289791500574969112473386983034631886114,446104400660633770826765603,29938074632308680851132003371259175,343615741612568149783125404800753407273,289791500535351403996074101564446774571,7258713083013303670230472422430194903333420135508447860014,26611551483382321910427464744834351,36348603640774365979214356245157169,362234832558000212017263669949102101811,36348613544294975266037752501409076,281815158995070158871328370235706610998,312389269503781738784198393634795230520,285803329829580036330057194135986017594,36347989618887069809970807240135996,121319087369427989526499044688662689905019254314302,4437085413632196007489959269695,1229735796255615920763281038154074958298403005010902392388557309000885397551991811527658625205763729790275,34059303969006970095149278516962796372377386072824491795832501316888990894681735566661,244597423575720690355480296143245972806,271179793743946081863423007803809994056,200727545634048443732645679314963469642,29858083936209869543314678160561484,36348613544293647100473241506714957,265862394982954168886535065768265520462,25962752096817538850997489246410066,34401264547528721391100839246730580,3169205089899388377286107469142,244597423575720689470036580605187495255,271180037132861326126063841157587932506,36348613544293647100473243922863452,19983776342956023431633318785236459290443027808,24016086405474498940258565040117090,1101598100833398757870815965617958307343295824754349411,24015403015424706445376282910922084,289786957275600183955413390601866614117,8511587909534767675450584885156743038876159819252165510523941982062932028941570470399159376287079,291120891097433160043116065561255810411,291121621264178891503251327662302106988,30830530399283615249872344632399213,244597423595539820685468820750049219951,1287202962679106736687261877917840783126101621098419568,25962752021862366931282223063635314,26936109645077081469344695127151987,34401432907372293315395946845312374,33512928343068483793981153232349476371761551507293626865294286974450760501608462423416,29858083936209869507277086659188090,13046170502201543743410023302569245081415803335084165371261,244597423605445758851427173776336655744,24015095995414188626730668753360257,4152127990820226573958276153550868164364326363594021326639509989856643,334986226650931677965451300636611843461,28292005695212057987462585761693122469964335473959206522738650434626702646401703875978,3288119872614595078127415235983,34401264547527393225527532158752144,22554663466326436531393935880426897,4437086614293820233901189404050,180789044280397931634582743388680099220,24502874167286566609022247913330070,334985658654325046490110490913550374295,4437085413632196022885269640600,41378651200962255605622568215614873,334986226591504509679515244874985903515,25962752079892577412450068075025820,180786690887050145888953636101090940318,271182714549567412066571908728794912160,34059303969006970095137757775276525814810717186254671924268844616630944103349378356642,163707095806951563424863613256766459896982276576677,36997412994933269685059215350306214,348267877318712142683245419468543038888,3307908780684068547398826661290,244597423456874818921181256715626517931,244597423456874818921181256714820294060,351586159847331051444157930458828608941,153395109028533883214107701857775932142370922052316614615572822239058638456922483796671192203258500528,334986226650931677965451300632585311668,69726994941178295164537827634281655583337001117148246784745024477530390773928945936008758754015974837,34401432944848993723449451261203894,212686864563100137711684613937781183927,4199393661761154389335370634681,354245183993957793293813470082250151355,244597423456867564333191831229035877820,35421351714551235122623,233962301564917944991317048532981880257,2703702151933648721566110946754,220660610242190476886619678899851105731,395349592143778055091302697766759102623361113311573069920608257740711591155142,47597880610446637992043799785390519991574956017806641905258456281267312074,3149775534307570989224858968661688172233312765222063189304682636284986007875229132,233962301555033768375573541551139198413,281815159173344404860799690075618579918,312388539099347892855931011531362997711,271180037271499730046202059476307809744,271180037271510610378578591138880165329,281815159004974888111431000675795244498,36347989616469661018706706166715859,36347989616469513300632327317919189,244597424051107799771622916636940867030,334985658654325046490164494525854914007,36997412994932974555168432090944984,41378651200962697913131583367779801,285803330275256584802972368088396666330,180786690887019922300471196623978010075,233962301564951795799655915099240568284,24015403025095965428340726094665182,334986226591506927531406708697816896991,271179956122054274515806374113321948641,36348613544294975410161736666748387,36348613619248819020206103096759780,28559851261621995177147189905331686,289791500822568000662839593871653606887,1039012195988130814329397292229790546414001305711586339162592121872718530740411145485357422056,334986226650931676194563869560494888426,271179793743935201530920368754333062635,40891873363221060489669272447751661,291121621264178891503251301274023040495,30831689114788491990253233103574513,9926833213547587642998737987877673701595065294610221232129758154232336373950723501205577077853145723709429236,227315350190566762419493051415436924406,271179956122054274515680266722927711735,157130338079581116289985518898565199675111931024889,157130338433510667692704632822671412320158199748090,34400759437766595860423767918941693,34400759437766595860423767918646782,34401264523347696187571032772089343]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 336050041745652446299706961173086210728117981707325149264250670348324001677665286045471090845284655903490837220524572291869155609647027038549789673849037067986975072883138704837884415717027020978352382575234480881056925604235210146823574401634362107403425785601993595048882786791408702760583090978258740860082810935627478263221945364243023311488967350177588483629634474796422401711594509882567852444901467735930369323004550618771723631606895886912256268158883261046630243837377946562472473301793921997252012069417318703387553547150928029060143133569797415796209967431457194828716563882101677489130595946191331987637188944193644812290388258712267215598111842865211544435827659278370559657326787254169088391786964543120596711239359673886158488178803815265362789856802709621773161939947365204151616563431237695956820668248808150147744776164805598318950723342062292546634284031821411212754843824835046318138731113405735162936073378628431878910906534483653474157443817309130000254255194257419011433916493467696355522899482373003831030709985879041730597572219204339527891647836552535877335851407233041278819468547935306527954725924046160601643548650055250872195635990554265844593332667127542902689514777275137780699044484985379576849226733509716806998656181312010549695533773966897846339078402048933508115031343049559410893986957300201278579574952384571489236349682327175907014280254995705288456069172919215715214696803322205870214121888842361025939627966536352235363222587670297711545905979104012711698808394981188145097154336029311992830206420009406246466336342404187415053540617842376067883912327984053184752038370758747294298402525436244724378172927259404558520250649077520942202827701308814389799922918340490529069971070720110149180725011137581489346034822647825869649414384605403373792948458668751563271056114617823599056970766013334387372801941122110832751912272974430370243385044715012714623871987806242289811306889398517915846226823960821083312721335620307701164370690121934970899107248501088242421619758382496176552649768072680706126120869372268980590912842837636565915274754736283362792840544821417619403347994124648372726668813644704257561249055303906071627473111868026810702738227954001274871011064871922869315491370239252504318847097459935070047917917619343243088712965383449467112076516158244675180354804174909060743439314829061527398183205945840257717705979902661902722331345522136961252652931128550896151944464254950153324882616617666953390427021361491521562801072079289534517580018813912440564448973625366624167474208165805151757491690553771539607067356265773662279730502057401747632018651493514056562277542310068896739406482077492494041733590166870242548823691056497661492816296829623119589035859362014924808624472278376191259470421362601959830909453460182623872168658952722926591237672816257106644428930896499618397396863246685614408094826372709551987953140633108526393551800966180113768524435316396805292356266568270917607939630497210286706738281362593063731133648397919236492974747953554241978157836029745743043054963587840758313942773137896888718010680770659158396297624580854499684017414566921395912808754033635335534251894393689366462873856925347106166869738716801336594547424835393872134180878437988714892693026902585981346589357402144199856648309352098530558854319344527086961771116189278923537986817683719640009540992003782861057874584550355150379740011518598189255929414230771721547208519437843546820829205900492489226447985952272458150144351617364393783617720373836140718985159275785603771435414395177079722305264768017846434278876973460105853331616890795158098266862905653661489958528705849095842635298802217950448063763161794761509199167864610684424023952314696670700954796931815765123470832761947856087859226814116760765983766847567872162984651807928267361481589685320029725902915403566649387142297529230655009653337992684544812607209446680182003813480342815133634680594674253395534488251589179196324682056285365740697665666447499751145353611748667746003096846708176840808876942)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [4199373110760162767775937893888,2896650335486922270927977336381814061733379,29858083932583091976322824780813828,87588128288391682860859815896511048622956386165696843072935432,281815159173343196230200044816904394250,265862394982954168886372903193915430413,30830530399281401352353118770599439,34401432907372293261343950929171984,271182714549567412066698020513477563922,34888101777375073651259213396514323,265862394705648344612942549387177367063,265862475835275876673440246468148991513,33103002145452433817909320525551131,33103021987555305858152680596968990,271179956003212031039557772898600752671,372204529363633854591404245344308794912,233962301416365140424627338351949649442,28559851227771334232054041977853475,29208918073457376189238369511020069,2341300879343272075559443289259857728181798,5620277838513471104152997434859958932336875052,1287211732179710479923571814735222447685150040179250733,334985658634503496242735626774791329326,34401264547527393171484336630306351,35537218121317955232211248051066417,28559851265248772599962280142050867,180786691055414826935007816193742739005,218001829662727834746766376423557011006,2814891514334511264904423498508034680886847,200727545010051708318298544116743771731,3049095516132774056459739129932759820211797,233962301564917945434110974904051734102,36997581374121425610610668426499671,26936109651121710621469832621758042,265859879686846611030567468710196942427,2177924133907869592566920800272141586536035,22068687892318255800852101250422372,271182714549567408672370972777689912934,54455112777958980425319,21905774882800077508576728058009194,23853123972658047252902510973785708,21905457970150020451226353882207853,36835133924361464179372770690438766,26936753379942138965160792841164402,3288105366537777359709937374835,26936753379942138965160789619938932,29858083936209869489209903001540218,29858083932583092084409215837705851,3169281252668745956693143197310,29858083918075539419082903215707775,32453915507237153225034192329905793,5199432795414176724581936764546,5318301638800411886760642352771,5229169955971864506967905408644,5397655544949697129464526444165,5120262671966055852052971722375,5199490834480320189646515672712,5358043881839388128300522247817,5476883707463961467058070394507,28559851265248772473837299709253261,22068687852418981315028874801878670,36348603708474949819458535864702607,24502874092334789106400322591856272,28559851265248772599960081120138897,28559851261621995051026607250609810,3248480405686318590380841637523,34401264547528721337057643718284948,36348613544294975211994556972963477,24502874146737336648951355551454870,40891873363220764783220973956241047,28559851264042208053658877703493272,34401432944849288853340232105465498,19473054507772880967357754018109084,2439425823114748954056358815575385381967518,180786690887050145741343654714395563679,275037782020220157817186446940767881890587409561342927968755193153925995540075983785432737,19983776343622017019636671540078572498660529826,110356576607101797108096330946540970069349691233955,147926982216576353403176446289981878728987998475083583524508395723034080477477702415339192416721442468,993848156205877428237179536917616913653569662451259045,18724300373940215631110024492503094475237125298262221051326350502428827166746364299723567734199976,153389468663318245964267526486663534642534780550523778113158014026004040482836854055864666128722171561,1287202963437332084736957993318950218541094544068843178,447606166683197760683615782468577704922341420401486074406953391790,48552154674371923908271,48260448259738532115637536348169114435010262479134999014554058606752044720,46935312961154743868450063222611925548139649556478284795962853955782579889,27422946905149825990960749471700659,26773830569670458164952863059580596,8762595218031459423623622881810101,8762981469831269181649889574098614,43162017529416284924488251405866679,42269591506855611425834572349281976,42918628614172464879400884390434489,3169281252668782003083959244475,1742442454764274234044086929946928127186620,993845969037969559076463646693601009167681156938831549,1229735796255615920763281038156792148228149062811760306029954607663434617425821754043023237064378798577342,110355506171332270396523925940045996997198638978751,6669938462343471475432667843990904493600036108279608350400,105262583033126436868710354741890553928132723007791325388052161,13046170502201543743410023302569245081415803335084165142210,43893095500583696027472894103885508,44542112798440445962242664922519237,251166266672550398993835976663194941416700319276218558451435946540960059646685180077020876,3169280043742926342063968491214,2373971973440353332822661843203198518171344,135573313233,269067353385909366176260866733735918796893877866340105442787527188328678532967189048989394,24989711405600417246976269611570901,29858083935000943165185523323410135,26773880087272767395863820668868312,26936109651122596065189777316910809,36348603708474949585266953704740570,233962301564937288689856594746522212060,147926982216576353403176446290755009121208988941412475689505135435282895703157095482645406373888399075,271180036964489387983281088936362645220,34401264581377316174745946485429989,153399014568355070614761754863914455798946791009169125080861620365772738452983416603777447124584371942,269067353385909366176260866733735918796893877866351001789607492589855234218126993194227431,271180036964461581656322210144965105385,180786690887057399443330880924664698602,36997412993723163165631924591138540,2003742097826675095729134933127210449934061,36835133924360283479665671080613614,271179956122054274810954279288916678389,8632008733587092212050453876761567855357789432715849144055,4595523601084369933840924710649,4595523601084369933855957096186,36672854840491326939714692990801659,36672854840489556052283616873846524,26936753379942138965162995085645565,1039012195988160476104694914876542050328698213810686537714214820866386610690947112884876613374,36673023200336669751432079271696127,1287202962679106736687261877917839897664371684530460416,34401264526974473574346326309705474,273045939277187659313760062313200281640078074989592072327651637336213162665462135394146051,1481004571746467187767210688394810408146692,34400759436557670040780546878183175,4437010450491282843585693619976,3288119873500074831258585700106,26936278024267008336379222115620619,32845135911365889425813094083511805543514023056823938978993462535922777343041672582924,10397647078612417612318960092557227035223649143612059948816,26936436480592036955133001238615826,350924061353539424318362089001740211988,364890367446768142612498207916653975318,66696020751470984332238641286424865389959195665997090630244122,8587902609043610767447091326416085314339802405185391712067912070150631309934386591480550011268440834825787163,271179956122054274811332581657615800092,343610791872621556206735088097146541854,244597423605431249379850051064532735779,244597423605431250855589576961565300516,2836665593832969145147174658110594685703973,4437085405367838472092169279271,244597423605431251003613896115611932456,354247131343001714000621606652441073450,94768633643,2003742094175692808221605343241459750704940,1595404420867097256681728889255074673556724579534214960,271180036964486970131641859677476362033,89399793458,19179936792281565749173969120292328886955841331,134829235715175826989186813722765879493314447218489,107066489577455947733575308234805715739897082639289666769098554,334986226650931673685770582966497187643,334986145461866095072833575474259826493,25962722369331634455210688206870334,334986145461851585602031137876040488767,334986145461851585159093107324897466176,43567527025054892691789836785850177,334986226650931676194527776991533078338,69726994941178295346655622869542489703309127110145883716081802416869691352172385111408056139059566404,99063600965,1921986594551649649267268345641602916652872,33103358707245695955364507380619081,3169280052597579674625787303755,138253991913213185178547718289151760205,70713415545545459400986645076504941791578487937767881667778385,32845135913176134887349035952115235355463760888776050941071032956742465327917567842131,1211771632513133256206740811615162636442931013569943043942429183663467876106012836372514271256124580435797,29858083932583091850219831359346519,16458891953818143569227199245614054489710499678,120541452127,2373971310124390039708249346692825772103522,269067353385909366176260866732530715278667969643042167701487417722884333606268742723704675,291120647708517916223070978194240378724,289791906470760073696248072816679327589,10000865737349224923879386087177148045105038492752956341925377814225559031457971267109607928575072184598009703,19960139378827648578792758921860970,40288013329350044784491,12132547385307178685761299984929150615064680301,281815159004983350592168292084633474926,34401264525765547826800286557706097,153389468663318246450075579864367252947492411010755127123974956230137710283267945765600621600841668471,16855315794565857831356763715627413412816885615124782743512515370668416596719160106962583238219640,1644360049777642926700869471311629218846586,12359385130071333699518889848344281346536563035950099634047,33330803134422321693554480301903976782386483508179939475363071663236901787729782380417,244597423595542238536603576477093894022,2221522815901806024761582831198841428776839,36348603708474949729382141777057674,334985658654310536576153805993287620491,3060325610301572770359120304013,2297891166231496493352251135886,45600675622578395649938,36997254528935653899748888864331667,18057492946359418140028947745837565674643245339978430046492129132287114238172207229602131851614100,18057492946359418140028947745837565674643220820049776192270395398734679833225269329776176913979286,45191149905757299415808976963671959,271180037053621070811828468729099589529,150114232941359365327548948517099500094341368773232328334718609074705413862725564400573536864838621083,36347989616469513300632329734068125,345265403481905804433516766040874218834758409760042147024202172425770425206981918318265994610162179335036175158202259017940342689,289791500822561956476607513468725761954,350923493178663382704348382329758357412,107677697782156332955455546982673157297491663838976164132886438,3114405128404368115794575498863620751041787512733856765863,272548616055607403492399325438151572149038623114054573054559854347667716987804865683789736,291120890849837898483242070461631895465,29938094473203659080596152629401515,47371563053654512605100,159521477319061271096778319979743745965,26044991025021783096885719542011824,350926332983410195683655685715863607218,4061290860783724079604030772972221157221305784464220652078844993005168080991295412,1104537541719606767881145787784713431365877260693379004,312389269266093624316066273632409294781,18057492946359418140036187291257551908673123365305457012400561587413983457929855362805814730168254,1227499879202206489808016281553896080845273141905775425346189031813790468499282121805965164575365878519744,69127888258815198368348548475975210950,114098476999,3031204434928559205111122280012789196874414323282156877482446733769221494847313865,33103031854804450847416890883315659,2248360270018290800717692245966,4437085405367838472087873820624,25802961177047621543766245972650103785310886298471862568887967055464955356185512122323,126448080852,279013818114105099019368511695065299489897729673216696593001668990329221198769892275001301,33103031852386599208192030580414423,34401264525765105032823350836500440,40972993098104874074722926619269083,29938936276057447151195979118974940,1132574708316795968929658889488231364564958,18458467182013051050222201132035444490620913961595766415718114557066494957033284053694729220265951,301057951030461073290696672,4199393665450719392253900003298,141578684861917543494212716291667531747,3010956639023573810262206411540587285583844,159524073863649485707150368151249885158,205712778838913311648423129355998101982504283548446366685403912167,290168320450019574902429672,49585583558322320362825009473726303321880875401791713233145263257721509868,147926982216576353403176446290755009136018529957303330068899858078299050248001718273347625144025880557,11374643312998890359298734724256485501526513652,35421207493800379324406,2703769857682865580741826779128,23952922369697093820655297555366759129828923391]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 17464670509994818944878286307082641510122349557393386093128720838588055126101950828288609091940597497728316547819922122594587945937058915606672509432724048420578957505273844805365411211726550051440599166006305893385973121766816697986925196015875317408710130737848043950807267269880188099161663818667388024253924484972242792481805583157898892917560926810828263197043116876475662977839114368703529686965308261340237094325332061456064775969243371869529971482511388612153404066998196046001836364274502344552626538781823936908438732392961141894861163507688851171375716331499873230514859518249576295919532537070734368106664016038374306013498710836499464169489933984801014739500813588395869267412509477938129563328605790651252876214521265706170588628190031001672983269597850772130683273359473098756065236163204918426404531305414276786057913415485942081342231799691761558560190028930572998970136785579240477787844968504356861927630623158068459499175699809286988238239821669278494991523402729047061354652556563909919083786645812033903488728133388154911083485111355914739640581127847451154052516277728612828037811608184417090509053656976344107938184874800852820572819922191800841970495020307838286732003966101353102656339395882470521308718008805284658376158137371204465081133592892556164763044526607442905111312641389809997461798245613328870839323604617799735296373843210469953270056918761448927503112185989770149341374121988170999436562335315329874135948540000422695320148601494713547940963206856952092758171317202193579225777783952293072832832346267900936802824491791241875168281050485337389698638288921594905209316194405123360069153908124459702776194977643945580776035188998071035539966438339784776757311186550250322637475952848427753434279289741170150043620558094194556846011812329785839273007223969331981038281456509087122563278988181519375266271885563440583823856697442787776698046714550317416152516250677147878111706583417404076325244440022514002313268809691510336808965808107624931194739035158859230695227985804881712594010063033369652345408527684323666315218257402960440200263016717185103769203628782448232130736942430605873139195948948202318470247609440021702581459017801788134024210761421103553002958084051675602098222680102047847414248927556632853317912034889720219362175885783560978733673395347372406330264599758026132980882811282289682816212707773560225091641596477212713293042728607958787429996091162551287015093419231206435278397514876843987261250339002545361080141427684677944605498021950597972528220395833367304843687027136830928846926086499939033235869529844518213652007153519752974312974430061560267964330328091399662984840725368802047845790257415436385541983520167032666504972081483402146183684645785820945750011043172289870940427904513207759587851258120013254833297033885477827954745738416052694076620610336778998893345650855992425959560455212118849371476541951524795055057767467232755090565832153052232862788006931177936930931352909829115877834658613212910650193402915037993264208355179301254982111912641194119153593119870768259998198189140736591016293668716370123650590170102596290614916814229093939528683888074455335151015413717885211235146077127943716495136385948937635195202202160780858664650735664983059955071623867367622859370247712205703164293778530843010908685035186122289737783829715553108323867651980833191598399066940263434296980943261063949252190716146917332722805570007539467119713149062448971395364872316667303973429936929832283804026472534778804432211362001621852631325653065441370265786277934866845695932059540902912478713769664065986509230766871760973107357494646599211809769186974745106575498904221588929830800108787597116191207584780702435550907382983164776508587515906026217216813767354892312484582121201271491906788891617743655848881053333357633970416752662489806182002701268652837233867404813832998066688579304592063195815151868461078132833449797016647818804270199476001282421506228515143180067204347452249900638805529754268511907297377899504435319048519693992781347638479140)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [2901987845311006421903693513874058344994817,15577920661409089415911617509562373,285800814840509416315214717268281202695,87700089654342960473470415625929112378066974283785,16713943590071195630857140886214666,426767639664309891006306321,25111423198109535113332885581654124277511383157483258131879960,159522937622840962524201865169660287006,3268295909090913988742438033441,4496472679249391230081975818275,373574903601266207319234596,138253748573827632040485981406441773093,446118420186129790085994534,2297891170954313393351990286375,4199311454657918706149969074216,3169277632975053034082530236457,2009142084206316353665429595411869469874219,29858083935002714665112741000681516,244597423605431251003487779927513929774,169496772654139063991693975364025587762,141578684861917544822378289598755248180,35537188440981190927180290747734069,1219691643706588112381437673259745670076470,18724300373940215571810000791829044756168796453921359632953857804399992943843729991236038785767480,30831689114788491792050864470267961,2057533666328840067304292445755299488869248732315036955995180098889215051348511227721900890170,4549891071638355204385110300131858758770989115,12848960464113831284714535611809212740503681601742701697085,1053712003611705592291315170503120633263531596153526334,1508714005135660851992051983440464031559621441427511359,147926982216576353403176449007172037652694828294488782622686021219689232239137840413717690270060648512,2204283806928639909671502410380562015104070270786698057209119991760402449956966500506111055937,18057492946359418140036187291351929826174136948697701285154308039493092452745793008904212509890627,1592550110132024382740481360176909799977499658362656836,1101598100833398757870815965617958307325277028198357061,149841293847925596900392612494372080179661850092282195965000605713737744841785086823418529745539438663,45168465896376359538866765721869007032312165659602665837841247754489960521,2060145019191591904061881325642,2009110178921453277723011679075405555898443,16458891953820091007365321505732923084446472268,234622372461494951896500310352523794509,2009142086154061569830041111404025210837070,18323802804705044990663675112660850891997298250163811782265338182670926957777558006674489562896464,1053712003611705592289367989842019877606408576895555665,13144250228509732085025277803941118475626628276869793126482,25800473008111846123168991139436627,348930787247542048227791371861170952276,426761587546799704031467606,26694028038038880557350242817054809,220665883638975654828929671084488693850,680633860837907818989672339316824378447967,3496198979155406643385023731810,20690355645787014686121191260035172,1388506263144673708537363877336868237777000,3288214172222870059355428231273,18824175867664487706209633519147115,18324491325849531900335565336216987871109924973674919807994715176035011979695681321521353644054638,26936109643867417779956117622102129,8762912169371864912962428359252083,8141604095638547892118309990171948469500227379693858658423,282480259840127418054408643319870986363,2297891165050778758643886168188,27259962846216918454808796522817445065494906601402778817102660651091493951713621842049,1861977714913175872463480396745177733866888409989228329808093816482670096444957566131896064133,8032388858218151860399957738625159,343613469487408930241038062815040084105,1069699889406013868998261840013,343615579006593158382684746884321712270,18057427761208175436474188811994658158371035252346490819802435825564797492320978510267439368640656,27745630069273350614685709888146201965684066934167783660111479179223638791162375706773,27259962846216918346955848228163382626974618361280406576696831342295269724243129800858,36672904358092898354925688955771035,233962301564951795799691959301502408860,128626952999588363535025632936630347485101756389534,11419370027307789866745256002927312197103917220,20689969393986467130371974276323493,372869143173314688183540288100045854887,26936278010966315509361283783071912,1583419743359142987388688670030970116413065863226300588,18823977806930198898093036393470126,370205900027974678770231356408006351023,220660610242190475263288186011679856816,30830500677841897104213321788594354,364888988044835015278616128166884972723,27098339224645602340967028900698293,121319354994709242418313499966502631743266939312310,579284300198148244279009890291325492694439033891186931847733024951,233962301564917945434092967102612150456,271180037271510610378452472757127747769,5278710532890371555178615773370,4516285765835347066117178300603,271180037271496099726842235054797363389,291121621264178891503251272660145117374,33103002166009043196203233568364737,37078681289885978965094750128642242,233962301564917944548541147568424261827,66263839466624786077892,233962301564917944991317063940373485766,15578673360393458889242213577300168,282478231539745929082918361568576805067,44866631352100200764527135483402444,159522208010750405368408703335570086093,271180037271498519054347108594079242446,36347989618888102827630134586546384,1039012195988130814329397292229790546536612922698485948018097353107408920198714475701586368721,1039012195988130814329397400084386756155062955745941018739636202200831233151706618886164846802,25962752094399687247816819125557459,36348603708474949819454132448696532,372204042496676520563914927684375877845,24015393153007870083274670648596695,26309973458911816350915357375796114938979361593561,30831689114788491990253233103575258,33103031856012343342865699922680028,285804709201811064316636008327815829725,271182714549587963953205421798855547102,3288099321908715335158465960160,3466384448673411112218627905761,35537307324328882912408855878768867,22342886072019090701120872376674187463290312107376903758983187647006999258578366339329,26936991098281375648866253807163657,25962722369331634527283676212894028,353584626953448140462850116347560532301,334986226650931676194563805780498979150,233962301535226727747097546726480320847,1039013191181097849940999394718147020311499597484813327935939047109997421312160846060641130894,546329209269126762632302446688593689638892361587204096438724303250,7185372117009398029274453119819309335642628121213823821926423788099988,38734209426876690739063992791138856745017173711253,1229729234503441571727022075546881713600579163087349867218314120424059059592844131322382495759843413465498,212686783750385253642010752775200610717,128626952999618272787523561836642186912851334896033,3169243775968500065764688533923,289791906777763158809924318839562705317,121319087369427323371008308165183199401885728610727,7553024065143876083705322292051870954103562598462837103016,3169243775968500050368572725675,2177945404801116462586411520497713007827373,271179793743935201531046476143653558702,18323802804705044983252981401337813004642300328938093637457295664102158691126275532952442239719855,2373975297808347677849115158994580443404721,1128901077052554500416236856626485502908748450453062908307645496751369319504499423040925901558178330188221,13069936163378770895288750537315025535855667885306818959807,33270094733350513121612668244232880116291787384814053676561978559590980591857873721792,4679299420636222197724620696457101198556105700651062142360093090193828277307027221950207684810379189834324471,271182714549602470915340732974861392376,316820247726415549442500218427364350999653333153657070111143400268080404282488779414481133608171279961262421948365968066160105983]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 10113894463695871183243091290233292582748098005496980655412048242418938408156485766805654340899430033392436112877175059132951145614333091399178223915742687785299826148286712142377959565471012692154806996843323056409827811555741946142753480247540429123449789941502477848936623310016491821134184978579129693477902537291693597228028438257801010802538805768428299848286604937435712816423196602040093104407716487886189103818521849017752859757660970866501784928035613488699333159581794396017688365705912725864316067318657759002209825612340315844994593866917708220765574991868161570884286663566827017618286957314636802681488695670945274404064441493046098966858373939801454120584350662894391199615820769851567446771617964090274745853988491192256641617879851868506908742116289845737433103757957394228539088619383390689452310858762322766514220167055910522792401561699037277405775094922806241816150424459155459408969622440482793472370085579272958356379483207875300174616569523392271349169375024098429560416481366501648520932598404030437023171618069004923263726567126607804190467652941930625924471028790272480663329672009124464006204058031763467402830658991065631952831122652197698303428877140655572200436061459242564160398228948223506007124279697507570637021022808663966109779860209045210146958966773832873416791606698693858335978854453664050632828136508902278941910381535582702716816036422672445283976903279851329069327691593092431739315605769910874279551137659481670723772542198318641881789648718656399499281967115347133823557652750900176589461818240261015153008554317706413104847509014688758452586697373990783544158027628572681910708215226945404150382873712113318668033822892782295175961159043648644739723339771474299277120959941325678986019351316332520261041217205409513940943248593744517543280008400192002593922727014437953988139215504653474920408188457275869674371713715373932642780779519882496521348630844750307703283255455039283801976759324997627452302906186716602891953646150984544134819653935083345567263709053253787309081364906834318103687938049122192809222252934996047943021720474011938634401979072473720613437251579838341674913722474748388428740762764766302978959304137951080583501644772693002013356995540541769446168146258963070387132837480198832428879479990279740480290995501367963001658412239527044512607521965790608218633661598508698636708744934403648029432026868704317442167380513743262371491635428296568389115420463501135888306146104373284218099595995652453478980900527839178449189515986174378346467101983803237558993706219320624032965645292658801551506294023811321102933867904710144175696210158212929771239444480425885771555075207010717797228442930471591866039828035005038457389417776240190480790709146403460630447102415996105074484190917856387429965410620347951573173066133867932995599922688347123355676146806698188940064358045205312492627854740667518951833717562019127110461579277944379164047513465024740622713176773298103458320767505224082159478241212266906778797119191712157523512387451556931833631056837902342359475944429793566194565858712630642517994563415049616211000720828567600564454159673805659928312505340629454256263101870714823486319490337891897066500058387185979371910197396266891133832709145398766457264670292140300640491285089162248652274028879456079520540388274078927144794077345766529437899795184553054322711082108872707452372194790922758675281278995378787646734223873781067086412959646670348465140123116769607794729803615900792290287273)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [281816538674303064078691374547804265011,69726994941178294982382963543987213188010807708554181778583617042091279176952992558632934021538093699,94016959327315695140387263616058129800229274424691182665112197,30830530399282434243902862874024583,220671320513303650746328689111112129161,27423036036831769076487460338375307,380176407275727795746611374063621244163412610817038988,82526759442495531521024401911898291218284899516700471881670454340216118695561430441742234791664571821929561594513,26611551490636024528170818059115154,3763492480381030438511077399189,233962301564951795799818077683256171301,233962301564917944548541147577282632519,28559851265248772581945682073787209,25962752060549764190503218990455627,126832543455582372255943220965231357037039125385932975553068745959666939191249138987670480,3248480404210452950499029425106,3050580465614672569824460446678,40891863459700450500231559374445529,233962301564951795799691952692352555994,447606166437974528901801482594923707482724822594568421091072646110,180786690857339584946068513693184007135,233962301535207383605547890398465104864,44945903644966468406768773568964820125790593194977,8624598586899451919781008366078863050687186081747095738187102973767652905832017839641932087350983197171915746,157130338433474777887761520900474791404150870940644,33103358709663842742498945082858469,168818248102473925724553592955303611906772621990886,334985658654310536871517881755730975719,196734181541973276900448600354816367593,212690516020817067208064954489512500204,112543654968936352920353586962009383450412436823022,33270094733350513121630777030166134394680290652112397346653561085432087395709626358767,35040082120648544411170890207104337999197180148493720390884943016393738810586102891657849316641040457311501208551924146379767,37023411596177913222727579205823853732253671155180183299535803612199919498353915510633977991556948760271337557730577663663103]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 680714990485179123132370802183320372392886298446887999946387832211518458684197292120558335162837694421300490548883608605745284096153454964631055979762502911203672687107707217305986255785429679518561820168256012620102323343657838612403182924713594641360949371931282623173022716681580492087318359062185547842699202849508176226654598555133612911197271774023646488253632639522737952300698727733795429791969050051581057810717499451644401948833778159910679777171235870272322708987361199603398777038958085089513214497877006536233437291641709423893489427898698248902060989797135565588440400576423458252797565552720244761079896947565036361745520027254766917732035310563081756216468351773743872372056490057031123569048405812958626974065208728932687388598469239910436255747051164131453386724088798187394868019344444290204293821813259550605822210183819514313650003669483724041973203129615908743221028921940425227355258134133527532057047971440519825050198965197847368793326001361376362623467460614911171996521458825051554160958612666657821163680217786601146307124571576660445510942351575710867798300908939877141950404701925238137418771520541308904611443405886018216536289429340657153078145300445201478854714508764203413650506846198661976503518143477934803088834269382758546591124537628410701541280297366478767916769864017482666325303441794594794932080848716391071130303788472583592919816946801904751765092539064360342908531797819832832459915723421132801977677485547751358593885630927214751043791477840334838355244627016444454098852416206916857536516487259430906351701198171683073149147185051983919832039095258281434466988757461889886133285056613631225049990879359504569874112514316627863219419285354454763789750347213013380570487744948476531247895231173755421374765632156846215610603136884069169686642767437803174106768900917274645738432731357945807292165765460918521716095031556283705003518291041710474101646185114849916540010309413326609261364912225062564154295368129684557698218088950645126510594858704965344318475707726263610635234972782501134104956524166669565146963430000868619092856638573836073879469988391566177671851131284716116583149900763663686147787471018568645480862110445223604850126631955584949767553502010192445144992056928243089497531306893895963273774683546669814747404897780126758341275906451153367756341129189990500988130920339914785241043966119465355849695289617578390198579086341970256881413795510360628981780242573339839944716721501877817768485007515170499548382723127542187814884697724672304102563008071289216992767515493718830847428589676493984203404341824279460175793107887068922476514901477917077958382595212407753112577916129792729043536256031678505478223033046417184932603603313089895404070102456890899806080317996938375459759991263341194101947560031802061585848604626186355900544073466633379237338243541529512970731220061843203464637918610593810180949702031292187911725657996191568337895413794034)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [281811670430523060024118136724155440129,25962603507745049944881226211433474,6794577987854716311479605154320693656927712817333442678467390161558532,28559851265248772509883690526350342,34059303969006970095137757775276504860165527298564419361013944872559038686790205316104,40891804034950016671849786357062667,1003521582135027772663402089397748283572495597481967689646719893451090172254243345741200705232906901527567,220665883688493256400344882080453663760,244597423456874818921181256714821082129,265862394982954168886102676221156924447,121319354978374359577964099074269142554329829448737,180786691055414826935007816193742937131,34401432941222658986463332766325804,5486522377953713192277177360387315661870832685,285804709479109633116561196501484117038,334986145461851585454096897308658244655,26936258217225494326579274665303089,343615579333458902830439810956124036146,362783067045782875128423358230507911389651287833987415453174320577017746824244,265861258920425936322660413900134554677,86382728562829615009244046472673070159871659806352079931841590,2814902813746090523622507485805807757532218,30830530399281401442425111318010943,252563705030939839641123597313348869358,11107034378591728606936492443453446292455038256,30830530399283615249898735058951503,244597423605431250855913840532782488912,1655299685651887890159782656728240904864029639753342304,128626952999588363940782770988299100594499393822049,180786690887019920381739585985157635426,3268310416200443119517873315172,334986226650931676194527796782742379877,26936278010965872715445920715906406,28559851227770596326262297649487208,5516518345920857878089835912556,401546504414265233750728806486720291108759901489477426010223287666,28559851261621995051022207056125300,30181414054132545665014438540483957,30830500654868174100515509490851191,30831689114788491792050864470269304,353595011656118440685056017081438379386,10294117756187240220702403709581922388453577628247560946609539792285905810103596497916155842634605442592415102,26611640622318853075550610796060031,8141604117560938647612656664960098464539896412902682369409,571203542558132591001222187151738932584519485498172437936820802196942026732467949000917220765196729032067,289791906470745565996116862691509181830,5278725039999900685954051054983,571203542558132591001222187151738932584519485498172410996595656555190700674208782948526030139054041963912,571203542558132591001222187151738932584519485498172410996595656555190700674208782948821340180421344861577,69726994941178294799953880267546256419008726257101124389232868231834802298679229735759664842201472394,571203542558132591001222187151738932584519485498172410996595656555185383518797110333179778810761609059723,571203542558132591001222187151738932584519485498172437934993835838404588091528898676827784363527098178956,69726994941178294799953880267546256419008726257101122562266509689079005987573998629972988931736706445,371894766299326749498026909589195119883333312516741825112404155084436271930467847482378310535908806122899058760719758,371894766299326749498026909589195119883333312516741825112404155084436271930467843494694323181161187411477879530298767,571203542558132591001222187151738932584519485498172410996595656555190036465888797961007182227516556418448,48102831394628740729362044634402769365989711025710803593310926688688842767069627575657869027639122104397752016273,69726994941178294799953880267546256419008726257101124389232868231835532544657959856159580822519782802,571203542558132591001222187151738932584519485498172410996595656555190036060210890490589578235523901791635,571203542558132591001222187151738932584519485498172410996595656555201999112172954733740860404244972412308,571203542558132591001222187151738932584519485498172410996595656555196682849226922387102860878504647564693,571203542558132591001222187151738932584519485498172410996595656555201999680080423635692484369591876820375,571203542558132591001222187151738932584519485498172408003440303301501524193062245545578405883704193949080,571203542558132591001222187151738932584519485498172410996595656555199341305248207615937355799319759920537,249129521306577889910125704830343981732256024679261277856116221865371354714791891509792431480687348447418523133594074162971909530,100625282621472133052379068829796854850331073513031744199733283553621060525273136681258727663172951458,73927781769238843943162529194732153770571729928597474441698724,183035107967281331319512771169065447016541746371393716166524859939589750623992885052284328,26936278010965872715395334322429353,2221528797427796945896215346076442461740459,8141586158628462313562397142892870903499510295450670439853,200727545010089185166370624409654500782,25962752094399687247810222055792047,34400789156790314666822140180995505,26936109651122743585088175274859954,69726994941178294799953880267546256419008726257101122562266509694396891605607636062231385505160863156,27499685149959845143349825794336042176234490028882153590611273296590151104,10705141788953192020036699213558531475330571719,281816538377196244543788873229991845320,993848156205877428237341806108847068824440280237317579,126832543455582373360357472395800333579153764545379662970182890283456628498460406478020095]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 19229746748409651321622883735607472334340810627043712373239684220783824094705034789826142768874447340358495554104844719790692648008063776553208265845729361305587140640582593293892546536739832162343307039090477803458924090228676152480175507212576057653384128120024121534763012963441648269367751400103022061464727436381538371526321374381573044797064001161323508035362438279783003408699074525628101816315874615805527173388898780426532044494681830653392243882839714954392668192746222683081900687327469617831140245450178556753138686735895507592012373245978663871743728058611383303169301802383587069597991813047168075346162888055597578712035965906149818740546279505144016540951982657549094571282089805146280079017060876941472428474406237044115637821944437741953288608510321733936708016439108598494424389644009763272282618641366843259606265689207343458465838352911556434585855715216174258295437810397878194215493238315845556227979315874667788478196079686796601617209947106400384814814531659591004839652996745430813828293730530564921938408770982642523273311465329753641074911380347881900035936005104409723850853065890259537432514746159066600389553342521031296811051612452439285547803407036434375386397523885806754380512123977730491983461333080073484659800223846632881390540509218725462213335832084762288119724049633181136696682925541078168518867228380872490416963287335676616739787366492010063070223284690730935200916125146048233965214058412538417426232249845281628918831011832835473593795373714212734583664126543040527001610083664738451406917212280652364152088711859534262049290351336498684799804341227820473137919252404881500324321424976374715515985205691231583202960532810979144313925642738138003571980551968577014763960129201290865602377320896640633736725022870437076824476362778341218409988178810753907116800774072425603182121967193805139994185827259488541573434715148637637787629676355182274638759813080436983457885038544254620730803602620896810890403515019128983489172255686586108027858854792973854575294756613288277017967922317101283531847858839389441228974738651622193189378420191248362672844239366808841622907630760904540424272764793671620722598044448445412103911275496858315220421496836215491145297917678281892559044387375539049099842406426545541978763744668737767955407409016570813848513019388181655742612305553130011977340960589875615964194866835044506520152477194282584415464696763817686416968252509188640368640329403684567881172893503806334909480765693122701132021454408352107375208988135787803535743521385515049791970958870081376499636495488831570687621171873524697464371388754871664813755841985809310329017598438081439321930178909889312803477594275307299978667325791726962724984966787540114337827132741490207621583317502411156113181235527228680940802877198071731626176828246490061442670969369328829673233611127294677956480740861510785048489063215791577219802145026222846720939050616093660528903304501350334826120153350179994195515935582517398137383053088106908644245073107975002333451653025726555712598017207436904641076697571355581852869165619529369691591781263962940870414338513013421824624498404818391848035169225927861918584599604507525544969784981)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [244597423575720690355786571704232746535,36348603708474949729399737456827956,233962301535226727746971428355734249013,244597423575720689470342842971766300222,233962301564951798161055375507745414741,33103031856012343595320169145835094,233962301564951798161055375509894241880,244597423605431251298311434730594541148,244597423605431246723482811881663929949,40891863459700450770427728895450743,8141586158628819130934744450660123121291832237798641999511,21905774882800077508576728863317656,212690516020800142246590349681066221285,1305154585060237022967179129531308917505660347863670506,3169277632975053031883506982641,61873882743110768079272929775055310440910392639517419519942451,233962301535207383162880075824964312909,1916619171904739492078344713588810959593294,1039013191181097847222594622784052140122674267811459895964397161234273660991514328179388030838,2285765245982019353123123971488713005943278293954380467218232098510176370643144304545611128699,66695873811487286320617426540375675696233709014824008359714684,244597423575720689469982555006408499069,271180036964486971459933571157525798782,16414655234823635191283593362581036003948404608,289791906470754029510015992413751484289,289791906470760074139114065559625015170,4475894228336155312252432039184714474482054268152245266467503365791619,980516218044207988565208047492,26936278030309866492907713909137286,69726994941178294799953880267546256419008726257101127677611552226367747569766711264099067957182832520,27259962846216918346903186055820997578583026445878598570777600869091104200019474653078,877076629774086410166747934271788569830662515753605264844727099287,55467860934207481732023455785934130283841287102767347145842701376211012074826220607747725522082325253840397508507,164061766406640836222718953093450533224768923508640,20027555616769598372562069882227368344085372838,542829093806449887855222695,66264523978578942402473,27259962846216918346955848227942703269089930365676804604787186819854171290648691089327,656357158107653553887381579264458562976723412005443274007897626045618259178783826597593156279862752031286435134939059,67492398958009507858850209408037580394573506851047183474471128834705401085039966711142164116986524466075054219197,49585502663667755208219578760183035003570774327300049922150699763803889642,40891863459698679865002054337175531,2171703664388198376957261163904113075852787956585472902940810958190434094742946724133062057972,2211919251909773728005861520466228356967357781587899318784282782280924164695819067266758911429249923931477906790895130379595156998277420919468053193386799549694525152679714762115883007]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1913733477938929337834013618920295847326292257007104354424542777910905980600269274032513346407947650458686902475603016992684824869007410830466295007483749213249210875848327394133970468691186109618425355504873508721562982051125419681571833972137701274553849098550677609471243965781304620585357834789571212577750503046783284041607082467351710572834708000236385924250623954189391345293650270740717051644241430814711626174684398329689074120383428418709982244810638974738202480718613402634251939935927146784309608477971722714201124215979106737263758505785433770532574374935132060873843970505571698492985975331345881559763658303704808738720097057226514829888047060857272599212031682183100987931086238886396521203308697243870281422039987063683996533651508750231622518315049139106410382910801467059139161804844896584774572519382467997564179520584665945680599753062249291520742996357835307534761733124177653591949492784245362657636964341176385803447775599437292856507233107191715178931051354314863812179863025481718090018256966512613136926421493470477233897451558347895778165274762939976569045994061294523604419699164159493397422968948016244224955678179177751235858620761821271128337608428253788495246505876105540026188720325893663707904842063582185415703070178091507138591330356683789588946356369317123415420820956000546461387424793890778010438325743173992857247808594933905041123023041420585937405149082563023963212565132783417228230211216127087538423124831547126932406917986090371113288389642963208647954136597144805838292002082882195033956702989654558070279883897585332328630516710817527437201296715841105231017196119304257562022830408504707093696292254772080292883461005070694274928607349419082434955764636854668872923314091830612380556806956193411212882583803340649072465075932543102606412430850553247532552805273470781315215593043002172688219014344687573692744895112324329684384698287654523406562532368151022857555500252667755007420337721069639901336984471319368564727357886248484165520108825402407141777547652310889216866609963615881560448808412165783968900678111517759631765572738439280748095726689479311953426986107211864285296288266549818243560709272101199673135722624151290516743474446121174117080213124896142809366285564588016381202959679423460631826553500560771904494754091720238609754337247347963857324102912971371215949077329336269159398675020701692047192308908384318154333351304485535162221027600828892942954846022619042080636334983924118584230073612712724452691858117629093128428263900921581918148149891488577643989476302418574957150994634974564465732130851285124004143827863378285373396363357999649503384190703499603795202654261843563071117203844470780621515112710879274113203744507828631669338656203929667363858350792069394258589040216620203069099822484805469079354154340147227869732765238811006168773142452265021872123291333463805144928035060347798771687691035182408740900134604544507705381937103836795770276867044981718050625160364724704105872919442382242913716109)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [5376877839217861197306317094235586754850079194902131841858337512482812544375370939651075839280401505456118393204923015197,3327632183376088678566130084984260948436572102150505291630604822385549197852811299,27259962846216918346955842402767742965292691427768943632486835247893418457708167438377,285800814840509416315214717269086511157,43243166972457653642323422655717430,4199313872509557935408318423097,26611551472500956390102677898502203,44285042363987167374075116971497547774398423711164856358780444653843652668,8511596062155553564447495149846955131884947601911479467816566125872405187046992211635298831015997,1069691426925276478632840241214,7339766774710786969745629604938025221980179659593172771439549903963719309308372209127426984838265843319152703,4991224191936953741856147490364492922106085185442443528868632693474006158070402404052317400778695502045749312,609280296867303923566424254194884389905527976738579532332596764340086648176066198312251869319498358169665,609280296867303923566424254194884389905527976738579532332596764340086645904416498736493987375902468710466,7339766774710786969745629604938025222974098536690900414323123650045471885329028799310117946897005292604727363,4991224191936953741856147490364492922106085185442443528868632693474006158070402493190045301254101396030070852,609280296867303923566424254194884389905527976738579532332597388771854535379460584079276955414192625655877,609280296867303923566424254194884389905527976738579532332596764340087977728600348762145420633289009504326,609280296867303923566424254194884389905527976738579532332596764340087977728600348762883344452629743902791,3763492480380742175149576855624,40888108580347525053285560241065926017893049839144497388491839024939058446914731390725082140109681145419218919497,60127369418430766856156197723652324862303451565947510032944150220321077100360552974488078755905134180575989571658,40888108580347525053285560241065926017893049839144497388491839024939058446914731390675560910875291317403633426507,40888108580347525053285560241065926017893049839144497388491839024939058446914731390725082140109681149818339172428,60127369418430766856156185290146433553621199652567436184585785273466405291376215204112678953186828298190044897357,4991224191936953741856147490364492922106085185442443528868632693473989821858577725103292390642586715187945550,7339766774710786969745629604938025222974098536690900585962624227025024021463895840144746512195786977168171087,60127369418430766856156197227421891581060447355589367247539470286625146008036839002259836900403968188238895620176,60127369418430766856156197227421891581060447476917355174655305244700579400501957262827435209659757739454033403985,40888108580347525053285560241065926017893049839144497388491839024939058446931346903060416181820021673839973998674,7339766774710786969745629544229622340920065070457715997727658394449810301084535801025608707855028064505405523,609280296867303923566424254194884389905527976738579532332596764340086646147825227066014526573769922814036,3307908781126934531351048036437,169495393450277552311563808026006036566,227292201527487289119077196868307583638890649952850609693989603605210112660080749416554583,28559851265248772581945684221501528,60127369418430766856156197725109378406329720605669754352289507788286959576136798669149270955595554776619344306265,289791906470745566143690815281185595482,36347989618888102773586939058102363,60127369418430766856156197227421891581060447288186206959273906467014100596434247562767781273741404928714815414364,4991224191936953741856147490364492922106085185442443528868632693473989821858577725103292390642586714919510109,40888108580347525053285560241065926017893049839144497388491839024939058446914731390725082140109681145418950484062,609280296867303923566424254194884389905527976738579532332596764340086646147825227066014526573771533426784,28559851261624356414445013590614113,28559851261624356414445015739441250,289791419692917496797961727574533382243,690804753951394565622410492261478382802958289204244362380076666401842304088389867936862055071975564157042800550060134,285804709201811064169026026941120454760,993848158881901505218739533760214541955515054213406825,33103031852387927499872723498967146,200727545010089185018760643022959124587,371897321587053245090936726505346482053255111515699577317449183713423137202387353966847914056213787792884555197816941,36175377190621843296873086366920133368953507520622,4337865405509380056529762365795573104116115284504717878703434769750152904343696990253423534923582446459162383977615040625,656327998529549396311666230311608416036261487707005521991978413370679569620588273528393981135133620261146215237918835,172635677713472467566057937155487021425355574775303557003424785022149917003079520390725445553904583631428946267714673968043630711,66690577303360200516638482261790904947753847081882024176361592,4277353774493230518941759058484416259667624529845424852402947145555876319651623877250133030509617011859323520398557716601,29858083932583091850206636682813563,5516497791230301218431796682876,3386917733065594557456751425605142492953100616615145674003488607365313290599932029,669741501215052879916647627000404743659646,121319087723320984968784310167092935301088325771392,1604522732972379404910312231926406063919266147078840449,4277343923991718136459702027265310689648028539638775057841961514007759952267176355382434292871973549225996721417514754178,2743954517935775131537533415381500444168846248200369951592656802547801712672661107755240755439236783573184055230983151747,1229689590383769421905531476348898571395278636667913401160982952159192442041701860336506225429421767794820,1508504949279436751150566939593053154702677572873329638040518656243353679550153100431345237138358642883117105797457077286359791673477,23238318483541280446175275881047904752504316041,1220808805828762808090745342325282498109026214150965669194642946603470413657042603049566370882892442902667,1921986594145951935965295767297415696195840,2009098880077712182611919666799948358328579,3288119874385482509203531800838,218668147472155055475162881373266616585,1052807444689874501926574748021007374261602066979273396901517598121565196575994123464611031090133837029711,40888108580347525053285565214905507544305033697145022777366193461664075232757780172127332306873522186967173931346,3560994518424211052483351590898078420030979721712741453699230806650335575094010982249273104165321620280885758516791451991,122767958524508699808993404165122430926082313244813877364182685732584794058204261960337509173382193511,1005715116232775268835273966920682954146466310101515283367384561597559213965727697084144457104703851962788,13912185399618256642278381359990351580558707753305897634979012869681608291641555273552875580835599464629434383123625471524896125679570686040757871103]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 7299615013568452890857536603932600253560531900778941160435070162948641656926658337171313855191203512499071547413338160767862806740707083682869186055182100294955865619613696493220325948656420961364280883694947943209255490907281857045821942260675367956166968600452018325143857046606305341318319768298913770692324586510385901349493121284488201746442693894142541783467918661622489273375759770485479089217092236800388193177717039276738210490414855688488323327060386201701248400001348697979943948017973968872904395319863417115835918955729808309582089277972499458434702364005736473756666545808793376381712361509509544205311747773464108179991778974888945018135905753368217542083954725691444487566340472077260452353625635114568204199464492091258993268438131999773481618165168853413373820152308718168488315162003053893360723992617075551097010167107338586431269458972803547385491253077770044205322543379365597689654810874108149591632459371472409112082102502771692880415463481389951326322905200207863349481598015642418905058998155589910458917708015891647722577694166277853435737395980179722490930909305729444712848775961240648652125077658887982464799143867326442354517653002221468286306743722142502902545493142592430991703734469413375040928561887102496433428624794452114423486421758150310650103855655252453883686989275228463685677500544426406600249320232921937311590194661147191969488200682554713336500833815665863101304473209199946019502423524346761335052053204037183572688380051406627600262069487823492835971012011457062312836520436628719337515233674644990996805518600055744512978127277544316070482642397205692137680891848207836180914745392662599782748359080972239567611387235150027960960453332489964827744026633374266593282245428760193657217885498764005668505124789121895093961933035154614729733968784765325344987359288736969982640738162963612738725391420327585051045627711681042906961218981686098449479127924700619128505506512203396317072168137288953677424778447209601379615757026263259187957191499296907344433734969158524285590323005206342209807966078842150945014582679340319838451471301982270542463496246728195578563636058809173231859920534412636780721402386608342620951231259881901164231591332776966588711918827009288887850958803479863008275925064152473974979490962263210681274954514911711010320128216432129651476691395143753801215763704334433085136781554571616493937798835655491488230447156893897154638085717661380849926705068165344142586803256004701416459800972680525850485545520317870917022891988786240129275999112944308622231454283844568335186358291599035084624975061597110059682841846676239419996332378299525346006840934570211520115403467961656722700905977816755021068844934778136376203373800909186401892593470291421568077448931252860749544567496746356130777910302891474286713757493671434289701965464366011280614039254895422432283935350834087575235176803231323853527139043161499660763524049868493943543216037492915343061668754469756988563764858627993473679863910756965059420887435617277289605062652338648736179583275033758527717155010693513705267887631786243520330958449245067403248611871195080201925719842711417096544887037552369840140733090103820)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [14986323062073815894652515156875296743906532378517319014182456754465917243429005051391979559166479,36997412994932236667391085199467024,406205100509776448412703866263397185747982969245295001835881285905271514472983,34401432943640362997688000956506648,826535536858550931990496155410024920473542481227196301776351563104423795532645572368285448419172170179103,655125845414016226411997871503935792962455557679254757893007198438486336517533247999110886972989814304976685901128236,281816538684193284142797183596667249197,3327632183376088678566130084984259852131861917805004330626646016722659475454698030,3560994518424211052483351590898078420030979721712741453699230806650335575094010982249273104165321620280885778308000752175,200602206654577909654486920763879804631205060289099,9780483813697897700777375571535010351149205856496573278727326002494605344600887958398205814770823481576759908,1005715116232775268835273966911635592652742683022567110247191348766200959588806150975120814021440755049334,204715715824816203021845010916611597177,4475894228336155276334567800140446351199366220506645356078262772671354,1005715116232775268835273966911635592652742680411145662767001880658076268167100008814453089625249968923593,67492398958009507858829839048213453004892307766711975282300648322865485020539416478273787096964891116234524959743]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 14796145710819492403729679252167372715781905276366695257487342886458044678347127807515689753369334141157769822151326593395042220418114593885526368605666777435011069158868360043635335548291714650074828624048792735761966558682873520928783417601819022857873557588177363715954897118816809742588449888374730928280139802500968276933829536013123308330534527160912960598178821888737187122879052786862653125297317530066056742770558949692017261163469998716511010781596802976777420929720278462273470981405831239033579286121618273576868168252637968285303860177650053434689888359998482444621274070879456635319753388723500723674563906100987168400719036459966145910875976422821930851716789983785796794831814053087615381829336448056601768669363262497801879338919378276356530624171518080021845305269886288448174413325504448665407656129957875342194288988559898551513097291042310913938795391561113966307620726609435934983434461898053982040704942061991678196619609917449327574273921621477410001820145398327350337417134691415768879276673891973677173052734768903792740787469769519248091179075185777194608221568104856541187242992948553390193991429127449437248683722359304410806947075285750165886130602966371010994353643906922093934840454936783261107379699846857935447516609187594950466092335959654863289158666725762688761847796661672169740405796395332180485619809503587449708195528723190387976523210394035620403851044236593219052359539226816971331199083496701909705561090265572162679141587152409537177920519235438508009464733445179631726857623301788160744422301865254090550031520596667140244434105107381869553181755731749557264854866892523545815579079476709014203601529344953215171994703906609219777834141272676699722300031698636736120931485781451793099012508167134648481090228863096335049272582379434286626641477188593013476625276522483752228838464646635392885702899744476161480422134937449238664459276728606688584007980142560014098674293313112425936553917893903953846397146426119440749310775670186655702386094830401167312861564214587068182592757047847486077544968733286467934157558913454063447724121110426522225489561319348041525819616161833216418408161306162013357395111863881473957965823049004150795956021160550723912327654612729379658553634502019583961814941535793235564724754504013547625157411421331812161934065756724460339927285219659230825966794250532318017218141927676238101208941586581902578774283683515688984270458126656902608027454571479166604232429268740803793092000414725462286128417961882800635568585047282252217806357507174185367943132908625438997920488595142874617274490610141481573057683937450109944325722159892311449681766367705937671886717739410057640494601417557570647661370690950926785025653642564845342861101162945476717315620405246501159344269848123970455605722705094301985329022608)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [5885166042102290026089329069154952032547043850203472962856,1829385139413307604327699604094296942371770783958974175706318885616034782512857539129204909378,2902011109721995797385916848224164427146563,117291082251855400330199979598382235847565120021834,26527443219770142546153884169538713816992270888221342537013699498124190074813324323105148383183031560365641741466328119747929,4991224191936953741856147490364492922106085185442443528868632693474000713552775186697909892509599355870750044,30830530399283614961624373072930142,26043574681372147396584235627783520,362783067045782875129158986028253917231202653906146980710353969819216560006497,87771946927980509019011099358244404239927808362192060491051785923744195262722727546948284483387893095,7504898675062072118581608709399775481717532338813289012348656300399577756386743115308468320662194892751086953,5890275649405061774409083740150788986628892765309466695651108250850569942395065995767492610127436340000826733,87771946927980509019011099358244404239927808362192060491051862151648468905257449835706685942680102256,87771946927980509019033368530136074835592292404361812717284270479322634159726623550576552138634274176,48253138119926266055959213999922362228671852244550497233644223859323264414893386609374965176598220991314402583980,12359181533758600569914420111623316561777439782639687345582,117291082251855400330199979598382235814581113365936,719027789234016329883921355027825839722336636046336135295131757447205112529446047870788176841139363620286,719027789234016329883921355027825839722336636046336177201499044674178242433913838688625450383879142745553,249133570274386730182794292042050236562833229384428468738312238449433961355160404472744476938653266210393915152835998066820621823]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 55344785961597242680900060924749897137597611920244566107216362565598637396209344236738974189952102791587517954668670317765628591498871917888283853781264296377804918287774421966129358754967283936472174968222765935299653817827834768730807946949439152189579619261136050577096591877570810648469536668379849723534704906636868339843366020053955854267703987833842080027084653761793080622317742830573355884313681023516709231934054035711182846196938981502032498186307907402283643241685682678504048193785515271209833072592382348511400927351353478496619376972249059915074560605541451852937010075466310859608831286056647199611371314342130168485569819689516343906413757729090015480448194362053293431647681502048506780630093489210120158473813629660473614185800381297149261416781497760815615950874983254299412059571968908077646515834041399656972721325240778142159613439890125146246564550687522069169311054089460774430109941548287069806333127714094614545416582289482559621315112678534767548796081730545200651671652374907081667891212039326292739462442024126346603966014399085728206715108467685288137199350550165422135910204720293562762323567687769086480114892749389915233391886468388247643207765040951927772143320153568813955843087195555344870789989627133126779064969443474416513811398631008698629664071516549765965299712454344860961129152552304884698642843359249996160967905756832372078603399933594401147816961664985862071930334929286994883484361089580462375599329686644906169716075392513825011318577718840492102320949197174509322085430349720609453471048478929933978065890799912327666465281097642884900880440657507046144859343309936425680155066133176436711261342313744864962036202770542455816018150141512762592671952242070983399613705149124136724975276999387146063397854782265592228206047819231950732027400867800629206996008594991722250115808882097467252801683837370399798777434803296212130556652701860436764993535654086182910294871539427191630292221509317020330530004537432469909818709359317588419861127880422547832807847492172083524175331294425272208070358769900059129440051198913936347716471249368075156725484911716116150680398990765348408339863343643447913760505395367553966509104283920306127397423334378158486296484660574823095013986188490949221816051986551535373077061395745782480565726649548272438019844720139339291083794743443579217733332708817759570505389457596576898609044640488982437894754919772612074327517284894544594148973845835004007091637279459260678338045841171550786778009706983520687151215359975715641584252503227112061859056185044301291844216946742042239157862531812686613457445628840169433857737990047910097294271736864927139364428641345494206277164961036382339254248903192038115705653359496668395185290972122158529780288058296507902398967196664836793095080399324015593667780889238543530985221261501)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [2057533168641286529505374074592775154324492383469627984412362365274123506353840909727233222229,26936278010966315509361283783239258,93181836479570497475268013209216162269107357230685,151211763155050914203479578029714901989477260690628335434992111068088309971712959033679972909821208328,252573197228347327122024266126348167043,2901992500367765846565114264986868521445274,24345959507878324848429600046554698402671995959834874745068955084232462886873026275229,26936109645076196025618161952008094,30830500677841897014108343892354975,60127369418430766856156197227421891581060447288186207963536624342921460144959354618691193009304576565095524575137,28559851261624356414425221307574188,121319355060043456867103959883122723962839407634360,87771946927980509019033368531240489080431602350522478381370356039330304498860729501390641841544734709,117296211450481628068836917875408302354118252865535]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 3920759808492954544192562121923915153801119657684832605460745238216482907952195567125267836565629100809126928291487908741880811783019682793145814169604683598996448088780443013119689415310842835371742230581870959487622869903508341148510013513960391848259071488618263091484404862346272343232719205949522113737582535891627791654639983427513081614624866880802399848056252687476662268968313252995171408213487248134914695489524013102295183910875536444201374076469519422983346713813022331472724997677033616506017354243225822427367325998545801064099073251010766511180264648789777306075254340388679734114641307796238398697194012146925635962963293764539412878408225464553237458605903722248610849431171282560163823820163136810092175260630546863383963453325352411317781528600675760123689182006391378410289962342822227455515016910957224378119263885936712173435981545228982322868720993997643232962002149948021385854588595479121167596503727373853224296151458784899189232412431106633092329339385816624687217064877940046975341397538633582920076067133238865795675526983726111623221891569561895647258137525960607595827122677720854102616608422568952732234864207556540625906383016361805576713635315019113896490149096826470789042816283552145992021414029885829771497979158527735811309225133283780158685042674444531597072080537380533433606002478500603695327666436357797137596368089432396574607136856418060436850196896112540214892374943826182881335628558466351321655169011567636806458996161961548880695516742711693736642534137759281579744754065171471471543425095521614965464681175373863548219979849445018948640543950663567174600658399687592691365598709287238125189282736875184552917464892000666037921120270068028429128710743906170285036765826644667069364046980428367903082074606778870871968817296621824066014840132366219371275121468295431468639918524183378001135046134122084465759388836442247748336246607556044703436510951163215031357430921700580075194320403801796891367378130614063875562908768451798503490371088760251490012735818670484016901217088565880594366061045307856519855205430202517175664714791110798679119276792646953132158530623025057078889343854816786984714916459403204965310166192625664715827135744566259809827800304694101212824436138967138116032856379064954212283067033897017388071323546385074215569926155318459224324203469645579710335346432589269627615329027054002954870807529254519176135904669384169473011031733516447510475821276642864607918684341230833324599016281287821828989975393972264079094772527508601077127022872110602945799689130609707335690779938943893867529382840082427096395014103312240992481304449819717755497498972374010792377001196288674474483728723753424046074900808193215551152320898429039870034240533257036195633201505917763913544704473197482774923784042823682988392215429104526189453175123442035888725974720400)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [4697656369090224588371456874667818857372920664009620740900880171923068819787052469070085882882446340458129412,4679299420636222197724619482259401688360862241198695062192720093143029242760025676720826267319981899167934469,4697656369090224588371456874667818857262465762516112374961920775171534100271044896298774635795370491206805510,571203542558132592495681089139374756836785661002896438241184756189661765392088108832189366133761444521991,571203542558132592495681089142993259625451793917688331314070313294783806296697304295900783639650669537288,69726994941178294982382945452025544389518037651254024420074831169422113180904836688959432877223815177,69726994941178294982382945451473377720182620840298243241922612931038000321004047358340369972361013258,573444380992459056197687606770973208576858135288136273380276168078901055599775275800718181781784546617355,522115065303202436682525240673473776726203219473454942757895780852963031251664490053015632184373487079665510557788172,571203542558132592495681089142993259625451792109883031522706253310076452412889376458422415634008729823245,69726994941178294982382945451473377716887996065992445878958232170336577654073783213543504253124978702,69726994941178294982382945451473296837048998999414526297369657818631224010376209425490869896475682831,571203542558132592495681089138469910256769502242728667389781154080993755125743607107258231757367456933904,571203542558132592495681089138469910283736030928108592008616789044743615201400682473261338557924461619217,8511596062155553586716668145931795636683321315700156530224128142753713631949427111163831326451730,4679299420636222197724619482259400782851701095774707195508234793254782621499116052318532956603762627890489363,69726994941178294982382945452025544384577908319627021014955481226163340008991836678528987294639171604,4679299420636222197724619482274226694285986933840995794281133078246174248622168726802231964064644964055885845,69726994941178294982382945451473377716890808256633701662474903584877128729737314525576318849246144534,11107034380588329374762305537416834061007857690,233962301564917945138746848550918662172,1480973334888853484232439091458458029139999,34401264526974473646414918148335649,571203542558132592495681089138469247689120210348605073653218375486550319819282278750148936155041972201506,157130338400843564443795387540773098955725361031272,2285829400679516215599962015798723945831651252797833325073781918363195588218258921351054895209,233962301564951795799764034488533231722,25802961177047621543766251797825064089108125236387699963848327512549993076744784717934,314022468434755028120396639234105446751957593126559989988674203156848925349237669965607497796255909666856482784782467,571203542558132592495681015022483670006596835639472921855179928091275974168751346943363042599570912684171,522136709471645280329553470125160785430046841623889968625066911899074351353873484790755224853519013860878228096395407,15482488214793654027002073898232546189431431427489812292232022811452559910215694952592,233962301564917944548451068987665459346,4679299420636222197724620635682000263849902889655729251982719283328602911221085531333077925850946753959930007,1229731421754166354738946507345515464872784293512644319490257999129310460371131803604022767734937661221020,69726994941178294799953880268981846655290136189175918066116767883823281885579373422789492877281044639,1666422261185065200942605673247020913428232467647005149601985857842938653888167576974221912225,2384680080614467116731473389767599451736437035754124304965110958574246756893941605804597619830686226287169728618262084170016016672931,184143670566337494036989576667345476590403226729155265185168102241700230701377204755524865838794175684355712116647875122756167854,101246415106590427622988796318342677286040925285160868466043055,157130338400843564443726053226871340547427756583088,60127369418430766856156197724745127989037396404872355244882697636560779402483190271086580863459009352918055889073,7339766774710786969745629604938027937292901802483826810223695127916707026501822677694583174914009892399458483,244597423605431250413191978370270144692,7339766774710786969745628087176078314651025348213195662514914785511783110909536322483359052561079397358086326,1247685742734888305996648723607344483045027212800389137502984623910580713166168101387476216916188360091833,271179956003212031039557772901016676538,30831689114788491701978873265039547,226803681891469281064226608970090439726310436205623395601475503720159126255927149720938695,343794429332122643041855911793119877456859700312626384028127321548146258061517,38332820853851932243760077824525813552693586186202952957419190686363093435085725383742502844998054667918698981582,38332820853851932243760077824525813552693586186202952957419190686363093435084395831228164270698424077702398060751,38332820853851932243760077824525813552693586145759741344584503126695730688287749204996274364745256657538454235344,38332820853851932243760077824525813552693586145759741344584503126695373860028360403420671430816494341143522289874,4679299420636222197724618875064186224694041277558562175879538877512198240456288528412590980596734473873238228,38332820853851932243760077824525813552693586186202952957419190686363093435084395750098525856091742381913392916693,571203542558132592495681015022483670006596835639472921855179928091275973925283201117258632561686210521302,12677521534542935143349280575633035136612659370437069875415,12775601249158352030284214785370654924364258674256820414680,13143400178966165356290218071886729128432756063580884936921,13045320464350748469355283862149109340681156759761134397658,12971760678389185804154083204845894499867457281896321493211,12873680963773768917219148995108274712115857978076570953948,13167920107620019496350200008529138148442249002508559165661,12971760678389185722480331589053898572939050394869058087134,12873680963773768835545397379316278785187451091049307547871,13069840393004602609415265798791518360690649698688808626400,12677521534542935061675528959841039209684252483409806469345,314022468434755028940882557538515464623665858037374590627178304362790434829993575145162505960626516897639581089900770,27720648807008362086880094412638146849361393274712331752662698265583659235,4679299420636222197724618875064186224694041277558562175852600479332969492352640902437422620719001288751294692,107068132499493704576329857423700187754763996216580478093863141,314022468434755028940882557538515464623665857706063801094836249613891426021477029684947296542672133098916636266703078,106867265243961331460996603005346629858889362235180336797559016,1254933529927576459806387244351477795536344892329897294627728753835816482035159960401207208169,4679299420636222197724618875064186224694041282495477655934959800581432304086882646575629168151391845019134186,38332820853851932243760077824525813552693586186202952957419232591269681900543797257013525063218359067149735143659,249128116522294092308358659108199000889694719894044493903792229807667928816777726648062211611246589385075877299124840579339495660,4679299420636222197724618875064186224694041282495477655934959800581432304087044985087876369158192457414977773,106264663477364209438558876377529606453502894719689081676212462,571203542558132592495681015022483670006596835639472921860295273133813261774409655872130410544150098323696,571203542558132592495681015022483670006596836041256481764374238089167861514776045379824779312412871469298,217129273066018108842663756568521873936104905949633370613591343443647490271475,59196440571058516101926350527028092506585684478895618920518398670301931764,3235478297658832873426434907283445806471950232707735203439991257671925,26505038212770431376242653024125774822879173277693235091229715815892887798,3235478297457328048852995627084543896753495344782434848829527470221559,217129273039054866948137065330726370893194454334489982476026274979049403164920,26505038216066663677073997533575887816513431377284671772016178613205444857,571203542558132592495681015022483670006596835639472921855179928091275974412110549207798303520723294071034,4679299420636222197724618875064186224694041277558562175879538877512198240455963980148370873097005381955201275,38332820853851932243760077824525813552693586145759741344584503126695686086797352143730184252680145276417056286972,334955385490206925236515309494812065938579864282271722606525488592260951253986951628574650497534641184142075055155453,80118163883001635291951444129835011723176451136109072508786427413413033400938089155187674825507975000163231049982,13045353413541927616668902990543670504530551658554494920959,314022468434755028940882557538515464623665857706063801096644152999387004717382629668014766964461221134138559481096448,12677521534542935192347282793987421273261706252488880007425,3235478297457328048852995627084539908258152182349011982968003070372098,824322315235099713965089665348485095204244072570263695452952097942214858384104761682611591701834277955843,4679299420636222197724618875064186224694041282495477655934959800581432304087612892554360173995023363395922180,4679299420636222197724618875064186224694041282495477655934959800581432304087126055302749172467069537442965765,571203542558132592495681015022483670006596835639472921860295273133813261774399752351816127501950905329926,4679299420636222197724618875064186224694041282495477655934959800581432304087126065206269191602206557283133703,38332820853851932243760077824525813552693586145759741344584503126695730688287749204976467324116690573139799812360,1104562023165823761075296914447655388862983835234707721,121680716607477639059253861187555039354064690325770,301266862194673126824868327795146954787569867979092125375963850856723541764373,2009098880077761702631933017050561378363674,434691713674830450742596629748300588382687954310637384484769385577433541881593137481600720723305861850694061245180202,362783067045782876736366749503533518354177414772384627831038452436974474897711,99757478178645828038646971660450570450421823383858,362783067045782875129158986028254541690183827084190536243509223646868705913139,6770979117945249234866144505118924148519260006213192104151872004550026319430125018161142550077111422754597173,433471974672437470379717834509919206753221035171960394886606191817866535196793555242663077910824717123333992638163255,571203542558132591001222187151738932584519485498172410996595656555196682849306155385762963396195701074234,314022468434755028940882557538515464623665857706063801094836249613891426110680010479069789108815006189490291618195816,362783067045782875129158986028254140249546333572099273559323854746346773555639,898207368608240666728516737459731002663096346332722982676581103431088232936162177367220497273452385905109,362783067045782875129159039908704832728653928918740219579904121691388638931428,1633829685563713423561537223118979304662290696080549302345285701843387457784904202809600911871]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 835965278765898474574554118435134011855681282604051200602260778665127530722325731638284777296231011042131341458639362732639651840681862374704066163308414143264793050790042963023669318739789943390646909141159507018411535224750542237605192860381773333814252652629474448878461656322258181627245080698285331885289476168031104026090489402271545734026509360168468846653152908684499721304133385124113214578682079274012052120316431917489342584046252991831979285416700841081536172307941794131555592214612906347718922020845648366904858195033902787153313241893360829102545218117977979731109211060596464510802432910551468191550300412212290689316470278195912975903000848167317523066390583884033308815744319483365574868404989581074296512028621607574511479060227853051585533112855448146848148474939594210055065920510498233664842246909136675375125154658037344044254201973549951213606337444959948286811532600474400993211380501157140428715707324705108122638762791231859757995212853750756500047190522378451009530251069085077450452704529334025729450887033859234105643534613251841063123094828064544601611656827937314378635172530070332508523067778878237926321776571867368724399584577347184847740052705475035554477713392364994524448811668972161286030994245241120579116093193610424590167593555784789538368327461544180340801363720118018898528184306660427065221667246720551128365002696507987035931140946713451690052104993000338549491315324930055971340060543555518655883738698783719703226162883357099839349226360648447199305612832986207878072872603225524667931423626930235493381978083441158630335435274507808202851098663678453305519499249648072062163397735427377477017922464306856002851629514426069242547794429524157814661557749552006118798281457875604504901893537062384267985720499975060322022508916144428027162881644650063697201532134666160808927257863690930977995836224017528292970113781144507250390484310100810152954390800696616453840540346373982455919824755780678145880411571703864832200514441715774000344244314938649112289873389365956698182562977596546237556984224898464718377370143442123062255333666320530272359254131366468559188548539713610308588786169918149810072221319496035392798132219112116815184842137150880558402563904289631901139227133312572767991044428731125844074291820743282291235806837330422892327519225291168590366935326305643259701296819223042228591366986990533210115593004312550420797562965370375027475303494275370608968312951799754077889003771160486256830565368354902372267205401517286603949330695182261389481934664869470736521486959094981925471928200062049747548944701598428192982500510518713325721074993275548319777541607364323400961756301725356604012416139081059228955272605912007927881933472306399969956670580353566172665442749548284426149010684294558397922017910118861187975774017548260385643006918487856303250051937317186122351446088273083691630954682429995774046279216890371821230951444273849597858649742699047932516072302195028035749695511212235054431745930149166547292924728051432058764675146995331582259666615056676882924393241368140700817406539415167598361710812475995897481484192086356360133675640170998127433429538684545796100795819459278081072427659370540338308650057548776430291293909217934164313028355348751301150962865908170621113167238422286034868699466212968642897884578770166053653723785979661860154807133667800)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [314022468434755028940882557538515464623665857706063801094836249613891426110680010479069789125740410494061250382768781,13384332785133133332856248877113316465957517870424426869925883105099892144011914637421874138688328,44997404164303305083321460570770432514618328326669479685761865,81849801361930595798773918930388716300809611094860,1101609792847020088115727756833366619190928446237715277,949721497678330163571641451911835639533230950994159003047441909991786908769711332342246728315331191876430,13384332785133133332856248877113316465957517888385551331123342823155187635606170916921815133694810,13384332785133133332856248877113319760582292218128157121533616936427026865093896707830333153848282,1219691643706588112380994861314590930643931,13384332785133133332856248877248132657954503986749829436722175548599252449093524638874757993966560,149245476832829394530477710645275049726208289138560452128366070252663531750433531765660959469619880911628526779897123983232478194879432862719]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 93531936394373972833929910492256933556783318540680927265521632396220521155355062662325915527852411995992308628407231350110666965820894293444367137951748306507508615583060342094918759009672939767304786539818706733490884437068125673932429895588513105900593446524386142219292615628433048551130010615824911949681856396806580722405555598229256983126208909083403040807709285121038963906673971408835583553642439497679021324707421196382050014511577818605383547852266850709683659943359870843813054601127212584577420806389677474585619974847842596620886149823359713883534857617467806799604544780498181948073690442728822335397270291803217238645918153398092315023036052929450188196714370734135388719573558746921243824108763344448412068061226281814651894306427794930611693987777392315049766491319878121032750997295616639359587902960190620168368647289918928499603747274711443942388671451588165407350409948082869524630983698188133887808935640918895940084156924135057921249983591465005329975354015003949693023337399529452194358237407819530932701967995724932650194289887324596978302512711815685963473439695032477871814672380780417681977931353228140813048481561117981809026998822007826911031417953486842627266385721316300214438068760761241431733530178716912188630066055227160137562333631515647312039678404372522538731429319709076100558635824178236900020086769143582571687170752894829989996266244027475141275720465672438965476678651808561621360918745723505376745894770047768546328107686159575483837738848843784654509201261490472577680049876460301326651454620187628354373406846203822714268216608068214006346091584744149637818415380409289282437084860485517578329303260648482051016621082240933957460188203033957107894488544865916937831029056077980544329094907736834548590122238799307646243436742493906979779641899181371051819383193473875786827423890484597588214819871547512946441930854688618112495386269332873331111284859504696522006109088555225331201530023495669967487582250475891397034490039762037794092679689777257662415290102477601767706301483597160103188532776939722047535029993350980339860083904988368296256113909980291198514359872175041024624279948574274672766376569074553142880853358174860332688289757299335534624749355192991850295708134256720402377003908071210685047106626300368960647073522896475094226095316039858349012200740604908220789856265152033785253769190371603495299634567037051380570706553707676887519356466534075211634762444810119059481365636956493062161819790419386172346233207660608098727124197446398654148110901581861992419861042357860877068003438125995739855764978210310602139271322762864727607970639040198373062932721189457082139442063481461142004466262669066915233122791653105122980743069962120754322231209769678067942301820560772185266388437775667438955804124043440643793750)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [1633829685685196940045928818006996638910829818167044295645249402478014177735577215335598763175,147921341851363701367868362217791244728869242402739365114212268018110430685973284878829688513083747497,107067740045937040942628783519070908589411129642474086894513326,54842253607519856987515015517983124007439532344533319747218622,27436566659313252631636022816775379653322963189265871301575307191224392366884592492484588035110868446840174817175029875322053,217129273039054868153316072608177773758059168964787579529174838389685413326026,23594858167529844208449983543747379276386774220,74648442579282437472798355168534760888312585765163203762815732391565828075817991649420219278875012456,40891863459698679828946869039148394,74648442579282437472798355167430346643473275500225505935620504694419068733858994441387422209536011687,314022468434755030308014551974565875527685007744834461522859843827974915206086053731977780297914296305321956715113900,26936159154215434277492537510210989,30659766805527493859487903983580493509229680724267126809988015576008341440505293057456,44218356898065129713027610222177716,2069098250379591611520187693850012358716853,2207744914756076753055413140742097940605959355494270984352159431495032191441982682150731919882750124289477205424502932641374229763806671307063245933325433833849505194652326564517228031]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 405500486874036733760029590545631594276788947132770092821941136429180326010975127559531801888553892208887896861671859094817085523250027200267191337002822867317518448607461653008770475538165180794023730597383344430998040335033489549308359344580795126856909855707597573075124030258652423564057514810686835861111250519197712549659968648958722178115854993456384231093525756291601318876385396403670287837887572940280932876799096291034490403449325192315709787701941018734877515047935317256264723830838539612331349444619478103198911754973832955063497973616740142427151102219507992635141494363713041529662437508961532692585899673815525473429655534087791435460051644340691898204171257818684573824828790720262292235677084291416247628698145685787315596020796998625418579494709835346308824536174949810354256163914788885254802855452497451466344725296607381407638069649009895321149736135802367474841888812904695051378663038697919463423030767494216918539098564606008709669815584186803904713964354638663508247464944874598177565754468569043396964612224966439913606527281012312616566829389523971769895407268279951047808274329239195939504218925956280815196254484576762446099481621145709382406449335131397098361252825541335536106205104878989191118583664274528870556865236753750600015563395171861521322850314064159787818794917051034722073068892429839067902902138108269391338807901147122857507737162076274795347340262042595249548971479769948309089291501929502307590564888632050989839075090566098552508767226830215647141899968311652620455522311723136305762150802785339129988526994325191571943018919248675387283894589285609865065512085515743327403751143490659578683464299542470765132900515603473659923117788612578051640101364735388226787707213663642169524722990037831636844782953034121083603938170719022719353433725899064918709629247723061469477375440682930642479795135398748627087197351975435113236040225919677101802965466479631914613826613243038547971285708605243455631064285058996284442422047062046191943569699054557594254480292199904633194501309305335547522548006546191519674155415605063709732392780577397443527743456312783010642566032466404031050226677837961315888455913034074954292702776031854496095339876682251704292460871947630561315519618352931948780792956704791494684523788931691982193676631505977949205440903695044702009604617571068626323843473352955514014828710017469411183220221734756389670379038781466845854195086172367570413875823406194184436303767024332021500040657475025080091069813240718387026765976683802954417523058838130508431149946496050598025348938453162272653126548447467197823252146153759709079347361277103789028448769079588019712517648754880839132525290063746438339338880730893350267230843023661808403387248915473800216997402783886060363082065113461049081664361559907205385437)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [69726994941178294799953880267546256419008726257101124389232868231835532544657959856159580822251351800,26936159154215434277492537510375161,4679299420636222197724618875064186224694041277558562175837633970923732782384577526568305616837104089165836028,291111202716540207683765021667406275857385835020698707869351247081815317542957621217858079683769123775233504756057734770665303920,271182714410918124272408408377535508337,30831689114788491575878083698667378,119368080233318582582118221637673315940317157062802482350460093659996832720381040560025460,522137911925443178581757697568898469197708072490883101871336209530716874261120563897633532007155825134521647081729909,1708137167256135421040212760867038315926262695071222826371181123149415512701810091117604239114595507228550255864221695110069757259644,23071920447595523067702954170414077785572319484954649592139113221112513814924835794818,38332820853851932243760077824525813552695021789883005395412936807583103556705381044349916401405360110216964845443,4679299420636222197724620392848381497192628452327737178920869501601925947010005178459728262490567326419758980,38332820853851932243760077824525813552695021789883005395412936807583103556705381044300395172170970282201379352453,38332820853851932243760077824525813552695021789883005395412936807583103556705381044349916401405360114616085098374,314022468434755028940882557538515464623665857706063801093831864245484587605558727198820735311392145977545225744265095,38332820853851932243760077824708072160161580162648987810672755417318594067427992488882891019714482047750179499912,4679299420636222197724618875064186224694216527085327807057243262644405484674819137899292666679656901320486793,4679299420636222197724620392848381498186547329425464993443943824663230659165528809477047789848088460268777354,571203542558132592495681015022483670006618228403970679572417390459522153890939417647701121765429777379211,38332820853851932243760089761983530187600827865670918873626440430477334784088616287030048966931621937799030222732,4679299420636222197724618875064186224694216527085327807057243262644421820886643905986045577291171582162612109,4337686864567539026716617616883216233059580063301856466774355674209571341474150406412940372500831440998678780600247234446,38332820853851932243760089761983530187600827986998906800742275388552768176553734547597647276187411489014168006543,371894766299326749498127201022929941940789913487650315825456104811205781247497144616501538890475083471849352943742864,571203542558132592495681015022483670006618228403970679572418014891290041094333803414726207860124044865425,38332820853851932243760077824525813552695021789883005395412936807583103556721996556685250443115700638637719924626,571203542558132592495681015022483670006618228403970679572417390459523483443473568097594673079220428713875,4679299420636222197724620332139978616132513863192280405208977992088016938786168770357909985507329547606011796,571203542558132592495681015022483670006618228403970679572417390459522151862698446401463779019701342023573,571203542558132592495681015022483670006618228403970679572417390459523483443473568098332596898561163112342,38332820853851932243760090259671017012870101115751305978376477932139148352188575953919483022123208526179478908823,4679299420636222197724618875064186224694216527085327807057243262644405484674819137899292666679656901052051352,314022468434755028940882659395288788736764149017380517562932561024614636534956398123938079237862354098302429316624281,314022468434755028940882557538515464623677618502721580199223121627680968793391953591069292766068843263765209648574362,38332820853851932243760077824525813552695021789883005395412936807583103556705381044349916401405360110216696410011,571203542558132592495681015022483670006618228403970679572417390459522151862698446401463779019702952636316,38332820853851932243760082798365395079107005647883530784287291244308120342548429825752166568169201151764919857053,4679299420636222197724618875064186224694216527085327807057243262644416376369016599493910168546669542003290014,38332820853851932243760089761983530187600827798267759589623594486773648921011131903461405075832230314655659175839,21073691127132268110509751593824409077327192479945740253442591510534479909878225526565433441156826325827013742169180988354464,522114914923080701495107927634516904823979630390737662341864724645343380380939142832246612437849156424231270310064033,4679299420636222197724618875086434589863474140947760069996234383149989748611169291815660330213380880458690466,38332820853851932243760077824525813552693586145759741344461897490903880415502979265436535616675535046811930701731,27436395176856734369701568993271353671564991510068445226808706570234218527668275298260664791220332279023611089893619149156260,453161404079390362873452721229476084571969696742570461235449807726494383726802696622200548884043914492866643980562346,34401432907374064148775029999185835,4716004358018145160464343441926568237549775263581544454811906210642812170377385294390455186500525390620110847]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 2498924388090417732741062713032329431795244936353388640960194731298664701633408385368961444861760095389459123552773659554480647288509596284749947003437447939265212213912667968728776843955919511277590974550790190753977265011162747594532042727436420372206660178473463579088970609579214806451983399505874103342602466784654341159355593927958313480378945420895568967735321393170340162175815318478405523106505042192986667350429568373207462436370901074646549056581011103788664787585975132746145237058478267998395890292374989894014535428538510591348594810550432808340841512195337913556766138601187593892110215864271565227878720304557921975216339298904506411805356978255885375981701502464155650785999309750932363870143080871510263015014141802326005202285038233980471575570497008521979869638924937829241497014649764847884141324659293543285774536891504820655238718074132493483291515634546447287956450616717786043771862627183792074108068159109091149007201391058724322961953058384385424175412744722100458598222996940670720358601058003103509916539463143285628727172304618004333522168739214935220233146945409786012019463878508265043849892242384269832338420152675484875234497883158689967777945570031748415772967335195604594934792000646411269886209906996411110633525199196155838871792317357295213120667611257074177178579318926521215709246094008248550154565725446652692480757233993622408107628668268665146703267077144825968342072797928686424950161217839729333786211780440259868658999859909519053534883298178042443069615695671017217618502824311662447887350380956511292121136637258328234439907879970346555284885775913306886826808948514723134372885580827345413885338552127892348710310360037017356679576757042939042188741071242837652472335916398331918151645688071188060557469779721498520937863693859951005931986477305371673424705819818371540132769210874471790584524247729805392894899251898174236043875230311987317620694388526993678504552411841439309267369732268692557282366740677995145954826366888289617335437289506263221633991496117470937081401030749701084234383034413580412645342873764046288326816437723593172629991430580583172434800965966518253921275178710214107565956268898057226966696711367367278232738921479837168771599685383328167238587316152356414684923081201681589668254614179127507248751049122601238145873894651895181620552635323728324341239838514516449526010937022351442306485887284714316390959698573926571720528195120758540065022285593954242628239242920813739889216021414332711556367137050903388999756981146931784931751884196893173659790746643575029811849804284656542126402948804146432332866371301588382718485389164025937104909226272164982804136197929401072039964054819896336426702758816640656415126249482309675231980425940573063269325595066724515446511953089364278553406100668016633386633377307700242124003145039059964560220011364736292590731276887408813738774542656704256891223824098312068111130917607644016534611401742513826268648047590202588428887116403460787437821)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [3712298222218365852659324692311868084813575743050046174284700003380583604391747654322727462714968653081808101201789693952,3235478297457843018248964930083877851458131992335774723613103354916868,2816396549173399229212222793746978600667311026878078187726989137739787981348253734,8116814804926049819201088207041719079234884855791406395505,8511596062155553586716669581495035768116203718758589139931741936012654259084690453137867405373554,159522937622838544672977002262206787700,5215248346573636867732496397891746089794537317782680171986919706648832459113034596645338880151040306708555180613472202870,2297891170954205177217217212535,2572472061417513197083709911355518686197167050774295184992035812373962496355466883836649162888316172564620098533654114424,12316278117294646996828041190526104656992157534036222674781841345979722008443411063604111825023099,87695807845924646050999699215651124097720055345278,4679299420636222197724618875064186224694041282495477655934959800581432304086882646575628430227572506700656767,3288119874385482498208415920256,571203542558132592495681089138469026671454394577198189262856412594141368958258748017681029027608181977220,670513572756935440783799372440921282776309748688072838,571203542558132592495681015022483670006596835639472921860295273133813261774469076994016108797345256288393,456864139551102283910074783552624553670410792665194619566570099244915441283212,63734730825571374694227041947572864358395950975431843547590893802214410169137068634865524863979888715330471702670,40891804018022546440055358974865551,128983095350493317943826121997978807315475684503698,3742631031202629922963604888150773297028824512705986517803611708735105713753043094,4679299420636222197724618875064186224694216527085327807057243262644421820888266538362373896129225659743580313,16856000238653906218688987581537180491320646488777359321361380370384385531428377419197669668827291,16855311717509419309014380499604736374557926229466141701962573385726101736525929565287398775730336,3496198992732408484000396882081,3149775534307570989229278783911195584404203715872961215336577692929297070854779043,522114914923080701494941041409701673352743361293876265860379527731875511115892978985309795858494087585574828904657062,36664408835248551948159162307660655202126579214719224344081459831610912938,57979792097863341367234543816384703634822757099469283874093776361519952045,314022468434755030308014551974566239911503833569228275560211861721621942574701996602744358582369712870346651586375854,4679299420636222197724618875064198890227120765295528198919214224854115965554541361398473379662398165111386287,69726994941178294982382945452025544384577908319627021014955481226163340008991836678528987294639173908,2828372216202425797079395505750726620401007387412246574159449244996878908038478125739555912016428705460497474190055650455812208439589,40891863459698679828973265371279654,4679299420636222197724618875064186224694041277558562175879538877512198240455720512000128835509121904696996147,40891863459695875563564084185313589,8116814804926049900874839822833715006163291742818669801830,8511596062155553586716668918927386476222080125022026361337298500706183021162637776420196854116712,3742631031202629909797961932916536749543965855952493082861188446999127039272563056,571203542558132591001768636900898014469530629292186882652284413902723287817473096238536656578060340015508,4679299420636222197724619421513935383775926288702356190324256168313280913469666581129680542983780642553180575,4679299420636222197724620332206683906231824020116524402766522552872103382462794520092318224826227946149753337,61329823220810969468835615769737158993278891595222845497371073728238176568842104713952135827888167007797946102271]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 37886865118581890677932873803439404093490940853846081074726401529385559190610368982495614244568775337526769304158286123218292398568951244106611102284154842782814227242252993511017148502569481334655634494890184251813637023502649180840103820285210313061169758026419563574746629365222284116741924326898691461825361795033616852670331052044245499214095865857556235297638289211669614834332250022613156854890254527017631967819174757171052016379886377600010336270947584667417836520679419329444298168372511314835821119903637000303029470954795622117859230374507432699122518921087416400966318106071845192846408063250404349485536036491820759839665229891810086449056718396956008148354031192351296160944327027471977133057218213348627439125220193966221524168033539602755411101433526859065692290818409369112103363624664039194014834812043592427985382697194431414217922707305925656547662710895208380835181097502108499943930108315437090834702888100100913837718767964684464813780700978089680936194685017002344420986301739678079074859850236251847911833857685331822113824220611526596816972654940738891660411569902868693907856931688289799572474592905253138189498731706120092540135114906402206485119341120339473417456379153240062317626817287983702741451603018892788336171287607144829692663944343445932128176951702561143937316123164083595025059336097840058005161140324671891788307832007732883892893807567462178933460800891265908927413311912284721834831901668679466063501341009416517302457135506072839571518747641112226405564575627306444390535516705442898005815609500434759510759887409999269525486205085465164572995868729385305524324137841771883016368526497659156031593647879707490971845784555154347205697349776795649799287158462672660558409885706838912685584882093582059052410834364112081718387244177592305444287433345508195567367217583216484255416123576922723973421716436069723558180522803676439387996869418346309226160932964406244743510082531400436508738136570099352095188545547820563311817458537880263493723273669324519800917649032849338075341136293876182510523491761647023086892027565903574678331200029965395349589437699513516395826002126986728610666474229594452347426801605957186623309067485024951176645360171235180657568353839526777434419120636068183334352365426439482764226948945348186526624836906385956962948016431129827073050147811481432171725605364599060909166882129620630734793878419177342043139290877446415261844452288331275922613344249088295376908428288751487492442469857393241784334459888194618589759533453221426203918684126136236074543571996994828045576473991439660449801319880071817907561426345646217071868463304704790157660551615936162542607905486590243917115498081766118599043829012079286009379948227378538546694509963150015573722772417624424017695073492416452646841056444594270234827471247024596482937754172488229496456260788546171130848325951710742778717254395828178262897695585426875865087637165228630581309927083474755758074352804421680499622543798451852802)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [571203542558132592495681081727775315402334752038861839639191426768830879452221891979729505463381467968091,4337686864567539026719625186819363371965646183878385948258246718813748086367425172741973051288727179308362202405067141725,17623245799386858102578680626094263194418146392073596855116905790084909683651542279442999336350305,571203542558132592495681015022485216024774668510861436150926956819309718442903546324044309739831650530008,69726994941178294982382936404111776123854965223862141056156389989398910961334765431992316981795730175,101246415124550455868733485038575744935639506256483805342118656,571203542558132592495681207709568405602355375696382232104198423601219567592558911704711607047496694608683,38332820853851932243760077824647363757279526129172879790665550261605858977649406554886412169075244143990471242564,136964037370040883815268014011228112600595659366152523053661371570555949411278615727212558767247423274657737318880891165218512253915509142346,8511596062155553586716667041611940229188003983076431299355845987994086850005167521199369071211339,482184602079651576656630825921912335052504252505580805131483789408811725468492,18198567897909554667461955663723752406255416145,670528188620905853393799818676677133088096182364910418,33103021987555305858137285286703957,18824324462786328815595410224690007,217345736799291555392397673985711696488817620360766050673749795260042967680651211863503707,271179793743935201826572683689021158236,220661989465836056652273226418439172958,75762956804106891824723069645363744124803110531314735678637685078744814709815396548973764295415132336943140713320,3386917733065594557452332345959478449799659716175004690211660431841530629101204330,3742631031202629909797358889785234624525017773724095717502487939450215978586878833,148890899370232367044355818962690257779,2572472061417513197083709911355525151520723891768948664244606258666847277900658343630834015858227434499490203349352035198,36665312072448932166902277232392026202785605951444308914348760950405968767,121314627312943091577450937958299266373642361090948,7675456089156673827993884263222430034352687988602528969605,4679299420636222197724618875064186224694216527085327807057243262644421820886887334515370654468427747560633223,2595391469209481749340413799432718013789114828216572636357019673133591576757545230659407468444179338122509881868345797406619800974218,13630759780753479773091092093842316,103902420083455882656680686791495743782634305556038346134732098075386772806654500178236803600309400464,61480129946108494795461290210773129848316806766206121370768565248903281671585401817388146292591376113696577270677,271180037132850445646239468687337468822,150882063729369738921888591039685735321,8632008695585774720431430909521257510695886635266680992667,69726994941178294982382936404111964846774251331027374799847479454020668593913717150260627226599994268,36775740013998184426863807718741215751400207510697084804990654548130509728,203420686179817530295578359668707969824282369389807337003140935986910797281999284289156005,571203542558132592495681015022483670006619873908528000778460125258982201383780694146299451440639070286764,4679299420636222197724620271431575733084561519861970481599932025529529245523655264141757262082410319901209575,777481973821225459759644644870664628875030401567050147340790050447643810975040274725005309707087727975914197252894405664270962176347702919541758,2221522816064065301589763032807103091454975]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 81574918447116671417569677246856968044616186871817997660545111217196687146080248519500937460738175538270776916591014734075892286127634978577403265774332087141008216486487000835509477145729606630010847280063411386851347597946963868011362022700483387515854747609246168688447766350622669682685786500209257783168975685510434340827743874734754108510247919351118541423896476794739048121980089361982382973229402693502749164004242008662269952983785572604114999013368446685904479730941219249906117490129027094612585769180261107892524775390780293252138963323381661225723323914541754688516748143082087214073295025195078484134990803726128341643506889238417067440516061632928153919362225755611193134717643149642424767889327307847038961743190827240826537072912427569782138422206107159532343944451850698363495549728858095219827884289357739762880313079222233773281277197594202111767770502626059687865613387322020884564214048526508663163642995576779207452238687072996587803656089218713549205245465875209661273222464031266402197306728321755680921466330541527632374157334163660525620090684117399291336350160011441422969787950194907314981247602298451662110753250589006093834414582114452081234581838351633713144646871057864514550548710587445763040178778618961420588832090329231283834276052692018015359673795501821161506096209799498021826962928970191066757957085468640433796993572877435820056056248036316869604250201160745895965321362699277916266349997458318258275533439128901699335663101476877685325681678742082812405922063597080686041061275682711258501774251482115273946339136918044072453017273498466081379902743590183402817557874439727137982507454152563257502625208455266248132735387799109209800272942579224233650038928318631098042632626053820854057774638466318374095577099970696175385419375333368741984423389502116988700755103572349726680358374883489235269628221631278093047096491640009501156691562881307051180063589454471163493681622608739993862478795593789243053958456404826859591167129695716589165856947524177300967697298353897607266520214201184235000145518377083326996212959609037510908299408697309895140152444857633620508965678154662609460045189836765415364345997952057797918444950530354048849191578207843062020184377199213554778561983036733917462409780533648589775368510613375378610364574841742933120022409599895215801245210776497327843779620096505976831924185469703065049520985351245196460670584325102762795108375008145134923208231881714262366262512981051176995878331468937684278444133290770604943253438146277248913667404213585808283860150950525926142492194802706771969254590579588429806701019800416587048232378155598902377716005992340986441706218996093712656458417691682228874725895719799098004052308675987723442734083697582265299696457978755310933726475826178095138898546075711566149879033274676758332058436912226694632684098431580983268098429348304329005513495005623225815876618195884180358821993209564763760723568886489201688576018774657465960297904956768805752)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [571203542558132592495681015022483670006596835639472921855179928091275973925283201116520708742347892045008,571203542558132592495681015022483670006618228403970679572417390459523483443453756221262828536305075467480,49906512098199044648393408339454897343903197015731065940595575806379021771114557870433005519314808761578659362087,8511596062155553586716667041517550796368670994631542591153530742592819556445844095777896902276398,27018546640057439409997312358266161,245252869924484385076365051789734130998,1158556283470427961917959058408732212433456529231980694428801906950422616138373999664544577179913605539818817505617175028107204988984477058446660,3235562227833071654817362113952004947492449264326552784937317031851460,4679299420636222197724618875079023897035709436828236483959905853973221514557679749193762313176487378343278025,38332820853851932243760077824525909893523512482764601201151193186433808568431210607507719996943029218202838218201,4489226075927439181643972379862630553673929794314354188796085403760102,3235478297457843018250791851748365430779337927694348603841121156707815,2744206503623488160232896485666049922971113,75759268849373400821021182603134092080101346623627967834367857607587591364520458624645289365122342216593154618858,2572472061417513197083710512142623206158891582359969714085765805354021497654608997512723704143095333325069198213402179067,90988825645774276352642752088865750417172901672447]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 9717663719316708078908450233385796683936502540539637528184163428270593478583616018505291722065203830844591296942814061463264497039400874331870355778119714086816954887441234225327522616956936320826041632794724683662494309227717696686948173720942223919750937869979186444038353383773281545836318631895695146165807030375693159283789951376963668380045982152586558166394547761122835155834541198811965175205043762887343272531861991521722778480721929937806101950595063692699820924807592004290587523082097038058707683995154683748190360734088513644319951354154898664555941562544214156297425485516663718618362121112824551342992320636401837505774378257818518780830970207259829007887612186054619489553423693900764786678563296384402546666315217158262829889062497225901772701329850766560243254452790804079320569545590732726577798825347708808625074717914603040974434235286266105427840752288175339404328010355520502468144104195005935012129057042799631703399939251332930783182653154720344640997600775490297620320213181936435294315310013508731851629395749230941307501122431505599032859276552660518960699752355221269161511586070226230730221047255433674662844293013243706880269073994060754623258696026653912633438789484006347737513214515923535256814789274250246215934266686770241219885036833352168712347071411776755820474232126761446197685524152178871227931444697605028046595941181405134476884671804104350198027920813651800271548909450430620520083939815355437997298337435826318317918817833596395680683198873536562324444183013176272451391324120579489638045462128148551074642281652447779504915081931854095372292248912579535230081109496966274277415318469680747852961345409615869031625337593536559924573380375423590638174704907904248067962825831662856841455386637008983105447252184058009684552111797117156846983362372250110506012089815980194500212899128096352460123320068228623746491065945089933348892451135827092569153212007642011299243950894352225041897533672850746568399566644644090155448223013018428069222636569270713426165067785680738721201993133527904073621723105228791922468272848197110347350380617441494162002615127715183505542092047486081007464903048960569077902811740204620045510221014081145208515178109384493241915050134409434396794067696912578467671133723597708990687989161999337195148398321666585560534773808495042191732173458110202810369739425941108046899304022920113334741393071811935145813087164271399674828724460419304860086083853651510778009298023880709655299665661089159985756702996103890827406643442017274558873252670881060855665583156105041434338290883543206054840295918847877690045296897539801340697245499787130719986125777475919733135130976278485674629462091293429715544082650718405720121357033616873668573045370620184052340127897953847087941447841776997610523954309617138770859043173027356946609634612)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [51227256317479635241631297386462566796607142227884527865738777,1889952174657428470099053303171227308064397499811430679782256100942270144124302970,419653683752760239882737400521666034843514002430548474153751983798,1499385311125637341867819807683960346155499418620707886835232768016622140890873876506322155244,103854256410975724694355424082206949979160231621837600231372592,69726994941178294982382936404111951366800917608569945880210345933896351177498193573553597890917676929,571203542558132592495681148424018716096463317221099863396999327261249907403176618946505778326295430674307,1499433550933074805472531777172474657919884562388821570386739623900970828366531308858342750101,824295792116373127780121142185591606300132343899959598789076199500609304945595576801759492361712992106487,44048150186913560607327597341601218342600220615462557135316773594954009265506791430427049292667075380438346440301378726377471]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 681915731583171043317446635479390420701675457087792380871498452147962923149921620249330797524149182783386612915276485588208120739426919449604412294892283383877478065036574006782013892792821114803946189666206297237703757743609752815987513577718433564216792039891299809337349539105683727736376330284044604420274630187216725594660196604626937525418647652475163241560612738932880043976139891529243866611035163637000724417012375869046367991992940528767427357081529981120425766238068081739759678815335500326899510575025128130346730973698754431043531077194665483233971674645674621373118011245437831889880373802875062734100772542691673884076511541670177212452278899402211458333025058695224052329297087599234598648307256611630662134449918075712508860870019410850194629509452837249495766885872702646962466884293483158543495586309650420122241967878495758777758734167139212117961178256659449722779972637553474107906047428549747886221256118954648539077532574958642703888993256885448626820782417146594923454985951772669215536214340011014201333273163261572104080110252158892604493317938085156552203087855058239377014510706984148148179572318193048664094717845578950639912338237718723375606885343663579627277512746760757820961884436598147669690746054405490631194251350741074805873000375970980047384007639170526168233622240932967587763445182315350879057299218019685349682491630431933778527700731678213721115639097666815833761876635729970985052323974588997158389508883743495976726799430549770938801170367295333632451633699771695232620463099486799337932267895936103763191517881972428934830681744984075194953424083123658657192881730074240757659620393691771806068549593956151475190968122469059992589084629399057984276292182191703375974574415803300843419608859388186064219238045350764275343128402138651419051713497880573058382254344801485650850951158092479097395212630361166247576692971464979018716769984104787725442427919983409970680641948994268519338637750637217322979423782703966403119433837459004343714720880286594973742863549219066206075563813537758641916869090548571686553823331685619196644370862839721231171179022656581786471701212153085456104461628419556844847863781483662194297600437926612880403439810553995191426757843578345170516630230776597027739305593754259505972437240642450796111928899692832783908135106538405293561937539975292058046855975052630440203504486911951542853545885853526653675027117659592113365665811167920367207197119497242422061281448396722408282302829143751222780282347453542216104651034626699820727229379160300575190810374463758923884717151130267312803830048967034810225477052768232897359387661659182376832553793164414710705652850714676130037937397519239543640340571504315937871650368003789616411595249167565908773330031510865257222448874943097959957745479069650856670886401892954993481392931359152760162004)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [363550378093557642009349063161729475182575109932701319988169701246562085220842438143733086606664322618855994104610522080355662074,8511596062155553586716667041517572188330190137764885971705364493883831930846947349616189692295434,189002986804198771025404332902633581997759596119628446027302978719142426235668152855935247,100622044936080704074721819114452100357042162492082403618176530645537260510228365838241766802282625394,24831626730934757116159465724299473162283361664479305791619725716778459283297481275765,6752631129017328662777736518631881293793734646201464953034640111439432288696547058267589415914305668646025592,354249403042220101879105835976613804464,100622044936080704074721819116439938134270664921811750195743217600597761889723002774548334144001259977,69746999837472387757603740422163333523390023251981026868811276907784540730699542985594529401389213422395307702731,4679299420636222218096473097362908673450821868978565108823387783835840055946291194220313893986065513116187109,38332820853851932243760092248539003831840745417457066882771190694192368395776734300850825455812321561273750895086,777481973821225459082723332818363288669823309197614258435787119318696175120183076112559960766274354931323575069698009474563536615989006714386943]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 727382615227322286711947642805113279077187717855190903445613806433332285811671019287414954182554942073817751537353571474313376752782359957927786638147112251995801407187335394474046297503098415883352687439395329738538043459670575279837808325953981240782923120608127797754025581189579279712522029315625410519402453478719716017262016612937030817550104380219357680021914177400111472958655276352164823541804344643514671367934574908523285555134955602337777171303777841753251230773336111644404141097325588353893104225295866442327421870139318026319894615727629504427545927145708245797368622921817423738427337641949889879529377628717901979196018719560332577483558036690797396505707052270888440825746351444619965809806194718897523235242170269690588323017516073390782115815301930437997231202357927330269299854043179345851838168621364398491976119088411672384664120657388671635461834606857888061222772142042628450897229553855800102948614707562901942655084485846564244216452919377638800924578545313403010465864775242221167467191871009448089169770831513381382255004944664974158350101311955334204199679997223755311456154240639160777721449436048347970072651954860669842839943751957319516739335993085451804824904944385502819915747423566266076404067026053569369317445180737098601973899214446855966211213006370204884358389305667375459153717928665257817747013677826807350521127999014253962742153975639617609755223010847779023742920059308703342951637795056548464079657061709075503324307950667964851672109650257325395521361151637779889998502443475097110718869958929516735893072205526860840086993605978906187452858961244021985799540265636568262222830031564530320443103347284015027925626408307576285132520333643715415848268032357563198133318845228358685160058584131295698015818308349455228485377318951068251607291017358096327186486972143521885855156897279474113970546719502084412760733357842662117833415551111794768491911259264731526122441965412666689270786139349677482419289067972072605798685541243969233346491013586480608022501432187121159915254366586367891035164505682990289034011616183434438236512954061161373510678716233758115400210885500499477255371423486682640340046819295640699513084000161127091279499635386998186910226099739623016465322043314889133718862285862312670709695821568292160527835348235070823368764998378359194618785741455997503279765521357402707716333544058724057563097405666566357067388077720750577293041662157372318478579823376503064468178154389879843514535567975966312404909869926948182837735359911377994452956116298635483872512335696399751427227220736059003885728898822957152195211494526867240254893311845004052605869517606748268686248793891114090337082486695886017564182334150064834992423343738403841532299360396311032526724775380645850598863092293290163479072998808121415060740)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [5885300738478538869529462599031040603228261930829365754392,46900377592248538116694873175564545948862323177878889740459065658432662011728957038465502105787993092966513228373,1039013191181097849940999394716497899947347533524358226450531088796683130659724297015241325204,75759268849373400821021182603134314403627442893624574765972119240484379759065069002399793800979438115270680492693,55769548285046665516366550726326518127277069040856379586570884962245687958,2297891169773721772634578991768,29858083918074653849266580960492185,4199373111202884625542819265178,3288105365504759704776342026908,456864139551102285518018174823092443484959277313217586113097739443403892734621,29858083936209868984800147666287262,69726994941178294982382945451473283357074661038711258177118200628499315456278696000381702638590343839,379282642461150714350429521041707233779659656924888134948038308014687557810235272325046484830542304414093520421370528,63734730825571374694206670093957723797036574814937028785394854566275939473580952538331369404814964589456462559906,1355839157705511818906858761627954225887908,2572472061417513197083709911355518686197167050774626495781566346500791004623806826973319511850058210279622913985389640358,314022468434755028940882557538515464623677618502762023410835735647855373371921312323473325432491149383337231050193577,4489226075927512747419898403166652313403345643395640234984210759269034,7077611340071208662992498024428354956389144511124595693459347033143979,16719242843022568825105958741604994213939899824969790411823897896796380543368971646388251802642507723957243325058702534816697526847126190,50469007090711512527616658224097762579794617350229522712206066358367828655,69726994941178294982382936404111776123852152788021596906149893565829586720218664463148238132421442224,66894681393018948758303701556299993704904567650236906713758385,251173976639716419856086188279646344353566266429086908834279238174132162527043791581100722,251163716875157047942495055490802770473926159866352723859032647866360053101622092106578611,58860425058551217853592630117376326954706889361457262167926129127101414070,217129273039054868153316072602696250414014501960646301412745540599916011829949,1841225312573934534299976641690223199114997055998982072915313175565971389260859025468377162761365375933054751326803043417358703115064,571203542558132592495681015022483670006596835639472921855179928091275973681864570476792459889204917287818,1039013191181097849940999394716497899947347533524358226459171233226662542478113644198301383650,14571298893696257182506515511380621198422931090641972198083109885556954101926603111398,8511596062155553586716670796202392803255430307275620900688221567407823451507780780626785727527911,69726994941178295346655622868327647539955821538735931540352573761610951050641479327178822705261689832,561516921119475180707386967734661065189975268115805802440029321930242405999713733065233192388327157696236256917306345,571203542558132592495681252188205788408497241886201282950456713326128702564082988420004303363455450201067,69726994941178294982382972593778013802374734275206540591400332358644970636628029111763427565670349804,69726994941178294982382967165802974920080775754118706121561786922136003937707572449042861074514295789,69726994941178294982382967166023830803178073795316618309154651736614439424817024818808061849675873262,571203542558132594485156389732241919824553498004136713254013965640191877815021140133623702248289613233136,571203542558132592495681237365009114637691162115670963014614472250438696541173122015640072308582676282353,561516921119475180707386967734661065101033373091567408062157063366986075133260269561180297930229095889065079986043891,46359122283477600514711344231007787766157368826112578383450191000475624297746795912067411095999986780757148576759163125873652,38332820853851932410646307612564845718366070694009176155034468686138007125020840560240544736613711315740196453365,7780118508980880699978886956490806456849350205128806494570820362492530814997301332054546054751794077299227638,68694852760389710471529624967991773714258366527045900440413726857484889810665688999600421357084870348139286084599,561516921119475180707386967734661004296282424547385280922407969130935406890701074827058245369816205502044838396279801,949721497678330163571337909897424706798250493177094234481716255328741576663054440939769243716434490670074,529502791084904666347243361428478175915670348039904636839683894912706809508059671887232013913617198303634762227629051,2572472061417513197083711012866441025455165218375480056288341815055916444966276181737515528609357935007661784297273146364,503645224518520789364185241370218777887400419562917949173853031886607006301720552699368368039323626785285218005793789,63734730825571374694227041947572686492700183652996162651770588868401310255033254180627994677416162671383395023870,314022468434755030308014551974566239778102300069035258921967299660024286090443566899814918487318683306434561321319423]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 3138182923451590648072844024472487917390153321636464272227999267552760436087411429131324184203543842641052483895566511219142076417715117956365883459507007069125351540470730484346788225077715368954509835775940974931360084943418113136590744918987162066689193273557675159552633105428176654498123914049123892093073258334758315946342948584498270557085996048752607647484799928096211697289865093842181572793193541225949275184251919763720637146651297783942351567395375031187618889657609377607548682751962261680466706712272227936380062748391458433815844901692121170190443904155551171472350307609048594688083311228672059353256925036353972227298043184730466222726949867957821328859789778603276245738445094250104872407899492981925219559543257993409817542092869066586073267073440825691372758272344247204191345468393165903244262058304429518203163728834729637156874617341305783322266817654807063333785372390457950065278285593041319269922582814640349186353966351976873214967227947117668785267229683998001841607005533339299723957224419943241632928758160427851339130957785900100421910665274039949081190318827733090958251320504431558114756766094632432560350940456513212285765911085258525547870703027334277119124164004238864023037202745978837055117379954375977400662890639974809209820152898148298116472575453473307270621611080545211131479563638384849054923293313230207249047736629480283335867270434202985086384427001632914057008877868452650247672981678688233070300713112609117419599187798037909321757607127799721472984739703131780305819218294140079520573708976771467320710648725787265295452208608931860007515470539350119258962249248751787173782970731799144888633911553666245922161227391953813016059697105829055571913283011239804701763645132481586144966551651598092555924812986869002624990919989122936052887982580105522892135892956412921764542329186384867410186745135111270831361018799051453098729581473703116268856695644573811341378811610873249635829158138687974195555184972611198311280453409000218817454970084302991748197629664112919930944071884956572051950632795024282989335116792291337424343250974822664990693620438842088845134247275921801587863721894672656547312836651128916917724898940802468524800740952021148050214141111359157883388083074092623451230831564995952447600681751955423938299885027605155464225548179004957748394790960195058485330203130837723860611205793915510264847608442380592809591700826681128120664980487011439934403888149905067815769325094192186889353296706204328005886572566653781544995645366483134117582353127322341006913844749641347259617512067546536323504813098079068543656533861668747490282927136788110435164322389448198565136869977209983273962587948431511752756120437497000499457750804555636375357786396472420232070556907795864471880392387385114176185879215566055994369119911074665386448886984643260606311685339339032969320598879433530281367712848962101645617755037234201553707960080123125977308209723597780510904560425620914217961406085984236083196681787141573826467729073301433)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [314022468434755030308014551974564782702322574163642161023407361642227371594105118890701071198988639554420109144603648,4679299420636222218096473097422205079753215817727865149979667505109031385006871943910590555602574864271129601,69746999837472387757603740421131216563838496093146762408722631904845333325768966797290151433549939938815675317251,61329823220810969468847841964241691483128851403821368877577425460070067035490881346648032800619200860157699537924,217129273618701952435173325411292716424093640563755849085553592532919707089927,3833480324189334328133378473663200227042825351279351125544340538473862120641593766124592222451931198595603336012610255929,6972806996152375527889391202733366783691564163907214089084125251664402167456047014940428670298454593997225031,467954141136393350602219051960839871465176880606210347135949423584927188894988266734025215142173200946744161271397460,28559851227770596326262297650576471,32358860904664729297081322806401359469238679922999144824656726610332595514741121727581,30659633407611944328917853453467135067617939436810634100814045523738643718464634371168,21073691127132268202256426678949377000943377761965324206791678070309239017783220602774546890099452832402790371300212014693476,5476927231745397069238715464821,69726994941178294982382945451473296837047994614031155510625744138314652274849696573960897485103807615,6770979117945249234867638963946783134447552025852560520858139336820623505906395843398211260465739448648318080,314022468434755030308014551966607671702286663999001114883086474407419950627636608135600705065127713999650810715290754,8367254154674339006948770307173383710186213084188460969264833688864264708918329822049255401726512522189716619,314022468434755028940882557538515464623677618502721580199223121627680968793391953593340962266640157783767101871340684,11374735894397386297235991329865087251144686748,38332820853851932243760094237467773170586076641389563271685591980165882691118437477518156135244813712230533151910,69726994941178294982382936404222446708216234505768388641544495890212253132757430577970953133131676850,6253327187192516643294869165969025548477583723199129369784,38332820853851932243760077824586655362539103370197213471408777551864524110712836591473847603553337332534182263997,314022468434755028940882691993335451430395460949901715271416587598995905229582933827030862873123305495808705401306303,3833480335763025572480490878296530741971812797135685844976230562703528836819724856786002992934842619319003527217254874310,100622044936080704074721819114452100357042162492082403618176606870118301517768541168583010160922967424,211367616681540250388610334545190796674,1227499879202214639444255697721423630552997435537608790289454832030706359807576631912354802212843293523331,4679299420636222218096473097236919643355233239014792011112606040788330947878520576201237042678826853157944708,751348862987041397653464590033461295030968032300449157,4974505115936224263723904407091394181851325943323160681677990427475341,314022468434755028940882594210137363878357967420265128923092718634395284042167260697796622568893943908668776244166049,3349261682165680749128829047552516580064619393627199227407180829067113709033402983451592955838310803364105345413928828324,2572472061417513197083709911355518686197070707232921252084779517581193666114216961200653135343372870567353273860202020282,2572472061417513197083709911359601710939507382752506411588527928520336059695792388752144688842460431513465768932704108030,271192450442895643233978287588540956159]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 1092792365119066576090016550222934175015907358844304772309972527613872832472063440068588551561292389658576364491365642925934384582363787613441863285750014915795954587019464432116069987285393034506785313209983424369372486643331142894962654540843722977514297979628165857041674337626447076769762397058526276957985011529899071895557432507305107990955588451374329654128662637428026884937931017965816177289462258780155284336741980757624790215248774803486699008746406293168447277395979778547490229262752916128756328799107454922745040751456810392260621154881709433659461863897939426597186051748669125041643573220573379476171890930076451135099166196642693065729925561636322248398333054101022716489895736216601926571893105575743789393187437110155066338257051780277530687675521229962715341600355689454265515523866167077569002729283264254067918926237077478004906669935105834339920328032410685325933810845240327090953515462737517905401651788886501651152553247174910915304517668853605613712307994627838643631814302408818388917221704080664459819257757783646060169253829118436667461604186113190984641159239295428263661481284857517915234303988450041915899242090862968003646033050563041258362380944006626433792700477240606912526480470616683078507293996174697709739140700546745290374948925321108534923461459599564065515778306908423685841077757659769845542463923900996042821698778523993444385889026359431634929703710413709286779033989903584811842752265958412491436597285146173491646315254240919610567935096106637085228847908932519498277545968348186540049280596157692732711455102232587068910611156945639798584863076629345722609956166103373827397146750088897387434867316114003564836649135765520442192341904736795411238864739845012783628012835771466643200452625753439183597978418695073368003880810287810640545760940037915183339587785746023314943719676489910162010300362349373096404057512597611167490888340894151469295203308106261295931332033037442645448416262314603405480664278438566048677213977811169575238836910009965230458947483272517186554826195353754609984548006338947683747048551907159468895043596454503619394803222657406441402238421947302228988431383394832305983088075987665269994645906561796092107002547173150740374818123468893481219404900325070257176239079674050173477601623872382208984474977076909401419278709507388029893606724383701840969608197302651838885322408394650052145477637957490617587005836151364210494093392508089565344045458566814610492985801245183127133192217686933749016299562514356926443934184015572158004611526004687380640014673058192590387486121509271777959883699299727252584221174195536741326147062311385064764322586966372018461774891108302774210149569292080181042877382213008634463197928121177362629600543410696762895548804512720466581608288469155190430979701743540085748312135390255857469920515163412538792992187494821839611334448460140011831888931615045269366209773139877349421786368788134040049888093445593590186441)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [1039013191181097849940999394716497899947347533524358226450531088796708518101936204227910156049,91717390501349158767269027301491350861199037513491,257260510701228302776328830116529874791119078572864185112829187972837327744912355425869534370725795194282747970421470390686695192,4679299420636222197724618875064190748043679562606511759375838469021604939151849834568338647826261650255757224,1039013191181097849940999394716497899947347533524358226450531088796674667441117231662636318710,6369132329543478916413165766781864904387111554754537267856823113448361120768666591684253205842106279225032567896871862303448403373370331486759272447]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 2781349503970365735153890500895950636166477131999683660069141204102371164873761291338904916636806593706767074012855060152122089418508843978711075074546147793427847371521254963920514772204893177579737394647635985754409115903446205548484166692506976057433761261176853692478623524659049571632068202356851514315663086002096371583591925852842106950165011524762494702241466197316317619600390770936403003421778886015050456254802617396298513829628439112897493351840476886300515096544694574550682014498113952470567735020887175419826887498885323345852698225450129617115437177900962371316224862220408978850938497613531778844881054525561410363692214703743552275034361822584799217092700516768896203648229972665265017545375961069262106935956073406724502761415944137815298404999268277254418585363781009563630626762157594839279763351710057802280496122581579349117324877411292252736307219226490753123914290979299689048174442373007403090134941707433747207151180251132962445751636113191859816521613256623478244361895003585310989789944678352403760742229407588453464204180933396120052276088867141656785062960550515427774139927555875786794517061429703706497333019900493131973655133355471142832742006902184833780624851977378140931012981306503508468899642936604957832426838686857797583821239368831677828126823109875747451858647779736287576601657406900785349286129318198054228970017259359106784735820452827037649328741463340722148434498429110955592647708243734637165472314906645501064242693894388056699148792965637987446183833855421401048490082674786964718249083926979578895371955033156883081094605761256082924560163196081461936121203558271784843612648818013470109745425051282625868018087371439558526203052387826588751147019028793450205673603457917102993122760830099084616840432413832450738612564483986885401734485091507944239666259492858730541181397587462924536959630350477904497352433230735205885385799460559556631382179782808890007427679149925563603003434751705624361909500522845541447759271633563056663360294613479108319645093941385062724549870780503811326189294961347724479806944541134591318784695919766024628748261010683199403400786587345969082435983025666810842041482303256115062743590544620502846435218149733591167998851338193899572683765876680228088716855159429735253445188924658664480636748450723643742164345977887260227887778711486843569171576341255892212225671597313015127617428915346951851792861789721219675885379184227645138555409322483248519262244855994343752114916035822516848031432193930793331902548763910965868339776104775979555904637292262070318627242537884630866049560120954694670217809546791638518819508329562930072573954895274183009224384339121954837329079916146547530574413952329828100931597572996074408716074148670122143088286328130974764147094511078046080467526867046650190636629478710475001553502730509186976911862247695441674789509373882405947033057002)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [126832664939098858635375902675353747552166446963422635064762095800375325381176976514072993]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 418 s24 16384 (Replay.Compact.unpack 418 16384 50862402022546989628544782329014340299965034606051513892825281524245322113209559966829476579044493248514164133388394896171165738491439457612284084825223419007965908383614970007312877884161160547609685726500863699688185845482535286838533564387377080394356148664102787012200956255063940483480787951367597001188962923418541538139227274012015199942134716063802449050663437749944933150183587149116793402365414061638416616302232611712997174328306865251763859194884413517384046379718962983012015124598460554642706196614928595063831413093962145664778126523598851252457903587443724384658926036027038384089659320223398861812735460298968799300278956886796060234709361177355173667930773188022636937379918402302313139727973691164175482410677158696955479569445044925332237949751064335601663758887495317573998369779301396868110179763020851307820924850819808357818919827258126997363537697663826286167579973863102614988825344877816405839996556814657087696671514402193497380900754439114319572005721782367197794038672957589117692450868363514889780165665174939115015062443334365712018874283968425840048552039595311387082291119005329682351481201130245932058582942073338213052150323661834129030087992821399578487795995313043634450876015793558323540919122506452789598508560542600671182386370641261836720302355455731384606207972195755949021532758394472759353679250313829946685810929784062106301275230030371852341950842535289690856059014553623194843271714721727285227761408843193076952110825906746294295770187152591195602952979733089639797632743798288489804356928788860149828796788032615646446302723692466233431163651286940695339518852252806806869788467333675532616376440581427652277981053028327026606680138947787351864873356125584364812762328778299635325189672837753554153719054322080578199589610420588341994217890036283968864130471798085879122452097034245366311072182561323100715515356412987542055477518452651397069428349309050270004510832065402686490071194144227951335999796783540043298338831809451187998602818284022038358520507597908296897114375944146335784579560151803966171126326570419579411951154285461068897245947572132527843398566180199961853606790326282922449327901637119139207493790032841272606452083694482054455449375654536161175118804444707710471334861736669382879378187281)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 62420940194195059984216347492755134064954423035485696533135228367105876557832 := by
  have h := step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))))))))))) 16801
  rw [show get s25 16801 = 62420940194195059984216347492755134064954423035485696533135228367105876557832 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 62420940194195059984216347492755134064954423035485696533135228367105876557832)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b12 : f 12 = false)
    (b13 : f 13 = true)
    (b22 : f 22 = true)
    (b38 : f 38 = true)
    (b48 : f 48 = true)
    (b49 : f 49 = true)
    (b60 : f 60 = false)
    (b61 : f 61 = true)
    (b62 : f 62 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b91 : f 91 = true)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b120 : f 120 = false)
    (b124 : f 124 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 256 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 62420940194195059984216347492755134064954423035485696533135228367105876557832 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (62420940194195059984216347492755134064954423035485696533135228367105876557832 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=24 ∨ z.val=27 ∨ z.val=45 ∨ z.val=77 ∨ z.val=97 ∨ z.val=99 ∨ z.val=120 ∨ z.val=123 ∨ z.val=125 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=173 ∨ z.val=183 ∨ z.val=224 ∨ z.val=227 ∨ z.val=240 ∨ z.val=249 ∨ z.val=251 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b12,b13,b22,b38,b48,b49,b60,b61,b62,b65,b76,b77,b86,b91,b112,b113,b120,b124,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
    exact Bool.eq_false_iff.mpr (fun z => j7.mp (eq.mp z))
  have b12 : total t p u 12 = false := by
    have eq : total t p u 12 = true ↔ (∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 11 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 11 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j10.mp (eq.mp z))
  have b13 : total t p u 13 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 0) (portPin (p:=p) (d:=u) (t:=t) hp 12 0 (incl (by decide)) (by decide))
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b38 : total t p u 38 = true := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact eq.mpr (j8.mpr trivial)
  have b48 : total t p u 48 = true := by
    have eq : total t p u 48 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j11.mpr trivial)
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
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
    exact Bool.eq_false_iff.mpr (fun z => j9.mp (eq.mp z))
  have b124 : total t p u 124 = true := by
    have eq : total t p u 124 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact eq.mpr (j4.mpr trivial)
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = true := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact eq.mpr (j0.mpr trivial)
  exact block27 (total t p u) result b1 b9 b12 b13 b22 b38 b48 b49 b60 b61 b62 b65 b76 b77 b86 b91 b112 b113 b120 b124 b125 b127
