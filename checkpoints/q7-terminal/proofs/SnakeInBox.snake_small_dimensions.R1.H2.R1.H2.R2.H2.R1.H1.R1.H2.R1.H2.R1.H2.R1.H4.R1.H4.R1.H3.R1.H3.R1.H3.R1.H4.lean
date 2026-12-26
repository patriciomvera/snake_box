import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4374787)))) (.fork (.fork (leaf 4399639) (.fork (leaf 643768717489364360317315907589) (leaf 4243717))) (.fork (leaf 4276485) (.fork (leaf 4342021) (leaf 21441483431939))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 39033669476355) (leaf 13745036271623)) (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 22541666164743)))) (.fork (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 13745036271621))) (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666164741))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 22541666230281) (.fork (leaf 40133852274697) (leaf 40134926016521)))) (.fork (.fork (leaf 40134926082057) (.fork (leaf 18143619719177) (leaf 23641312026627))) (.fork (leaf 41233498071043) (.fork (leaf 24740152582149) (leaf 42334217707533))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 42334217674757) (leaf 25839664226311)) (.fork (leaf 43431850270727) (.fork (leaf 43432789811215) (leaf 43433863553039)))) (.fork (.fork (leaf 43433863536647) (.fork (leaf 44535522664463) (leaf 61028197326863))) (.fork (leaf 673482905652448238364382035976) (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)) (.fork (leaf 673482904471784551806394269704) (.fork (leaf 673463561658670717739598970888) (leaf 4227345)))) (.fork (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4342033))) (.fork (leaf 4374801) (.fork (leaf 29138736029701) (leaf 46730922074117))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 46732801155093) (leaf 46731190509573)) (.fork (leaf 47830433718279) (.fork (leaf 48932092846101) (leaf 85216110813211)))) (.fork (.fork (leaf 85216110829595) (.fork (leaf 698225385127853240133640929290) (leaf 4210971))) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 18144022454287))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 28, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18144022437905) (leaf 18143888220177)) (.fork (leaf 713101823203226734181224775704) (.fork (leaf 4342049) (leaf 54428711542787)))) (.fork (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 29140078338053))) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 31339772715047))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 732911281978543932467369508872) (leaf 732911281978507899821858521096)) (.fork (leaf 732911280207620468745741565960) (.fork (leaf 4227369) (leaf 4260137)))) (.fork (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441))) (.fork (leaf 737863646672391243276268879882) (.fork (leaf 4210987) (leaf 95110776053773))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95111849844781) (leaf 95111044505613)) (.fork (leaf 95115071070253) (.fork (leaf 95110776004621) (leaf 95115071037477)))) (.fork (.fork (leaf 95115071037453) (.fork (leaf 742796666782183246296282071052) (leaf 4243757))) (.fork (leaf 4292909) (.fork (leaf 25841409253391) (leaf 96214716899343))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 747768376060085868192602570766) (leaf 747768376060022817247728025614)) (.fork (leaf 747768376060085868192602603558) (.fork (leaf 747768374289135386171611070478) (leaf 4210991)))) (.fork (.fork (leaf 26941189365801) (.fork (leaf 26941189365777) (leaf 62125695688749))) (.fork (leaf 26941055115281) (.fork (leaf 62125695672361) (leaf 62125695672337))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591779518863261732)) (.fork (leaf 762625468075538427215415115796) (.fork (leaf 4243765) (leaf 31339772813353)))) (.fork (.fork (leaf 31339638497305) (.fork (leaf 32439015923739) (leaf 68723570860077))) (.fork (leaf 68723570810925) (.fork (leaf 68723570745373) (leaf 4399639))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 21, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 22, 62] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 54430859288579) (leaf 46734412161093)) (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 46734412128261)))) (.fork (.fork (leaf 48933972287557) (.fork (leaf 47834058006599) (leaf 43435608825863))) (.fork (leaf 47834057990151) (.fork (leaf 48934106505287) (leaf 812149115899509319876720754696))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 3] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 812149115899473287231209766920)) (.fork (leaf 812149115309177476872504115208) (.fork (leaf 812149115899509319876720771140) (leaf 4227401)))) (.fork (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4342089))) (.fork (leaf 4391241) (.fork (leaf 50033081294923) (leaf 58829174317131))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 44535523156043) (leaf 51132458688581)) (.fork (leaf 51132458639373) (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203942044074016780)))) (.fork (.fork (leaf 822053845287203943693542834188) (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244))) (.fork (leaf 4243789) (.fork (leaf 4292941) (leaf 4342093))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 6] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 61029271330891) (leaf 61028197556239)) (.fork (leaf 827006209981051255601953816590) (.fork (leaf 827006209390692394298373619726) (leaf 62129856716879)))) (.fork (.fork (leaf 4211023) (.fork (leaf 44535523156041) (leaf 53331750412365))) (.fork (leaf 62127843434573) (.fork (leaf 44535523155985) (leaf 62127843434569))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 55, 7] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 62127843434513) (.fork (leaf 53331750395977) (leaf 62127843418185))) (.fork (leaf 44535388905489) (.fork (leaf 62127843418129) (leaf 62127843385361)))) (.fork (.fork (leaf 63227757764691) (.fork (leaf 841863304062557166928214392852) (leaf 841863304062557166928214507588))) (.fork (leaf 4243797) (.fork (leaf 4342101) (leaf 846815668756404478836625424406))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 57] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 846815667870933741150711365654) (leaf 4211031)) (.fork (leaf 48934106603593) (.fork (leaf 48934106505241) (leaf 53332287332425)))) (.fork (.fork (leaf 48933972287513) (.fork (leaf 851768033450251791294591041560) (leaf 4276569))) (.fork (leaf 4342105) (.fork (leaf 68725718605901) (leaf 53332555767885))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 60, 12, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68725987057741) (leaf 68725718556749)) (.fork (leaf 68725718491165) (.fork (leaf 4366867) (leaf 876496006111077417330701516834)))) (.fork (.fork (leaf 4211043) (.fork (leaf 4358499) (leaf 881482221023039860632889884708))) (.fork (leaf 4243813) (.fork (leaf 62129454243913) (leaf 62129454243881))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 62129454227529) (leaf 62129454227497)) (.fork (leaf 62129453998121) (.fork (leaf 59930564993069) (leaf 68727060930605)))) (.fork (.fork (leaf 62129722466349) (.fork (leaf 68726792429613) (leaf 68726792233005))) (.fork (leaf 62129856897103) (.fork (leaf 62129856700463) (leaf 70926084202601))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 70926084202577) (leaf 70926084153425)) (.fork (leaf 911196409186092209084383756336) (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568)))) (.fork (.fork (leaf 911196408632676376074215096368) (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208))) (.fork (leaf 4227441) (.fork (leaf 4292977) (leaf 4334095))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 64, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 40] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4358513) (leaf 65428660183123)) (.fork (leaf 64329148440629) (.fork (leaf 68727329300565) (leaf 68727329169461)))) (.fork (.fork (leaf 4301323) (.fork (leaf 137997098901619) (leaf 137997098901611))) (.fork (leaf 70927023841403) (.fork (leaf 940910596906454227163330347068) (leaf 4243837))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 41] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 42, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 63, 64] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4268551) (leaf 4235779)) (.fork (leaf 950815326183454877938036244544) (.fork (leaf 4292993) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56, 48, 32, 128] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 0 2 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4538755) (leaf 4571523)) (.fork (leaf 960700713901814876047806603268) (.fork (leaf 4440453) (leaf 83022322917507)))) (.fork (.fork (leaf 91818415939715) (.fork (leaf 83022725570691) (leaf 91818818592899))) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 84122371432583) (leaf 92918464454791)) (.fork (leaf 110510650499207) (.fork (leaf 92919001325703) (leaf 110511187370119)))) (.fork (.fork (leaf 110512261111943) (.fork (leaf 84122371432581) (leaf 92918464454789))) (.fork (leaf 110510650499205) (.fork (leaf 92919001325701) (leaf 110511187370117))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 110512261111941) (leaf 110511187435657)) (.fork (leaf 970605443289473469417939566600) (.fork (leaf 128106594902153) (leaf 4456841)))) (.fork (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 95117487743109))) (.fork (leaf 980510172086854270676569718796) (.fork (leaf 4505997) (leaf 96216999387271))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 113809185431687) (leaf 96217938927759)) (.fork (leaf 985462537371051437238592258062) (.fork (leaf 985462536780692576485103419406) (leaf 4407695)))) (.fork (.fork (leaf 114908697059345) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120))) (.fork (leaf 990414902064898750246649167888) (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4506001) (leaf 4571537)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227)))) (.fork (.fork (leaf 116008879808643) (.fork (leaf 86321931657349) (leaf 99516071190661))) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 117110136348821))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 117110136283269) (leaf 119311307055253)) (.fork (leaf 134704470073493) (.fork (leaf 100615985504407) (leaf 100615582834823)))) (.fork (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 101717107744919))) (.fork (leaf 84122774184073) (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 106, 108] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 91, 92] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240)) (.fork (leaf 1010224359954776731096469012504) (.fork (leaf 1010214688548219814063071363096) (leaf 4473241)))) (.fork (.fork (leaf 4571545) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707))) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 121506572230805))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 105014032031887) (leaf 122608365592731)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 99517413531813)))) (.fork (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517413499013))) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 100616656707719))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 127004935774343) (leaf 100617059360903)) (.fork (leaf 128105521160329) (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792)))) (.fork (.fork (leaf 1049843277800703140339202981928) (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960))) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4571561))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [92, 68, 116] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 129204361732267) (.fork (leaf 97318390292525) (leaf 95119232770093))) (.fork (leaf 103915460059181) (.fork (leaf 95119232573485) (leaf 97318390243373)))) (.fork (.fork (leaf 103915728511021) (.fork (leaf 97318390046765) (leaf 130304007577645))) (.fork (leaf 103915460010029) (.fork (leaf 95118829920301) (leaf 130303739076653))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 103915459813421) (leaf 130304812884013)) (.fork (leaf 1059748007188411278803332268172) (.fork (leaf 4440493) (leaf 131404458746023)))) (.fork (.fork (leaf 131404458745999) (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622))) (.fork (leaf 1064700371882249584611865772078) (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 119] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 140203773124783)) (.fork (leaf 4407727) (.fork (leaf 97318524526761) (leaf 106114751783085)))) (.fork (.fork (leaf 97318524526737) (.fork (leaf 132503030849709) (leaf 106114751766697))) (.fork (leaf 97318390276241) (.fork (leaf 106114751766673) (leaf 132504104607917))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [87, 95, 119, 127] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132503030833297) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465668639113206580805684) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)))) (.fork (.fork (leaf 136905640845493) (.fork (leaf 4473269) (leaf 135802505322647))) (.fork (leaf 135801968320663) (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830362490931464203583542))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 75, 123] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [83, 75, 123] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4407735) (leaf 136901614297269)) (.fork (leaf 106115288719529) (.fork (leaf 106115288719513) (leaf 136902151184567)))) (.fork (.fork (leaf 136901614297257) (.fork (leaf 136901614297241) (leaf 106115288703145))) (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 136901614280873))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136901614280857) (leaf 106115288604825)) (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 106115557187757)))) (.fork (.fork (leaf 106115557138605) (.fork (leaf 106115557073053) (leaf 140200686117051))) (.fork (leaf 106115691372719) (.fork (leaf 140200686117047) (leaf 140200686117039))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 127] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140200686117023) (leaf 140200551833775)) (.fork (leaf 141304358510783) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)))) (.fork (.fork (leaf 1109271653573455062323789299776) (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760))) (.fork (leaf 1109252612881106658073752371264) (.fork (leaf 4424129) (leaf 4456897))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (.fork (leaf 4571585) (leaf 4596271)))) (.fork (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808731320451))) (.fork (leaf 1119166712108040133912984830020) (.fork (leaf 4473285) (leaf 1124119076801887445271303995462))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 114, 34] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1124119076506712518494186946630) (leaf 4407751)) (.fork (leaf 1129071441495734758279226654792) (.fork (leaf 1129071441495734758279360872520) (leaf 1129066605497276867736515969096)))) (.fork (.fork (leaf 1129071441495734758279361364040) (.fork (leaf 4473289) (leaf 4506057))) (.fork (leaf 123709085573321) (.fork (leaf 114912858284177) (leaf 132506252353743))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123709085573265) (leaf 132506252353737)) (.fork (leaf 123709085524113) (.fork (leaf 132505178546321) (leaf 132506252353681)))) (.fork (.fork (leaf 1153833264669805403740172337234) (.fork (leaf 1153833264669796396540917596242) (leaf 4407763))) (.fork (leaf 134705007206597) (.fork (leaf 134704470204565) (leaf 1158785629363652716748094996564))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 122] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [98, 122, 74] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1158785629216065251710269030484) (leaf 136905641107669)) (.fork (leaf 4473301) (.fork (leaf 135804115673175) (leaf 1163737994057491022556762914902)))) (.fork (.fork (leaf 1163737994057491022557568221270) (.fork (leaf 1163737994057491022557568614486) (leaf 4407767))) (.fork (leaf 123709622509781) (.fork (leaf 136903762043093) (leaf 123709622509769))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136904298930391) (leaf 123709622509721)) (.fork (leaf 136903762043033) (.fork (leaf 136904298930389) (leaf 123709622493337)))) (.fork (.fork (leaf 136903762026649) (.fork (leaf 136904298930377) (leaf 136904298930329))) (.fork (leaf 136903761928345) (.fork (leaf 122610379350171) (leaf 121510733439131))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 105, 77] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138003542139035) (leaf 123709890978005)) (.fork (leaf 123709890928845) (.fork (leaf 123709890928797) (leaf 1178595087880760525202285363292)))) (.fork (.fork (leaf 4440541) (.fork (leaf 140202833862875) (leaf 140202833862871))) (.fork (leaf 123710025162911) (.fork (leaf 140202833862863) (leaf 140202833862815))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 141304358772959) (leaf 1188499817268446144018875940960)) (.fork (leaf 1188499817268455151218130681952) (.fork (leaf 1188499817268455153417690808416) (leaf 1188490447982663666200514658400)))) (.fork (.fork (leaf 4424161) (.fork (leaf 4489697) (leaf 4522465))) (.fork (leaf 4538849) (.fork (leaf 4563499) (leaf 4588001))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [111, 112, 127, 128] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 133606032564323) (leaf 133606166782051)) (.fork (leaf 127008828317795) (.fork (leaf 127008828055651) (leaf 1193447346517305449837751713954)))) (.fork (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))) (.fork (leaf 4588003) (.fork (leaf 134705812644067) (leaf 128108474425509))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 82] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 135805324288227) (leaf 128108608643271)) (.fork (leaf 135805726941411) (.fork (leaf 136905372803303) (leaf 132506789404841)))) (.fork (.fork (leaf 136904835915977) (.fork (leaf 136904835915945) (leaf 136905372803301))) (.fork (leaf 132506789388457) (.fork (leaf 136904835899593) (leaf 136904835899561))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136905372803273) (.fork (leaf 136905372803241) (leaf 136904835670185))) (.fork (leaf 1208302022488926717672722595944) (.fork (leaf 141303956250857) (leaf 4473321)))) (.fork (.fork (leaf 138004750229731) (.fork (leaf 138004481728683) (leaf 132507057873069))) (.fork (leaf 132507057823917) (.fork (leaf 140203907735787) (leaf 132507192090799))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 100, 84, 52] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140203907735759) (leaf 140203907735727)) (.fork (leaf 140203773485231) (.fork (leaf 141304358904047) (leaf 132507057856721)))) (.fork (.fork (leaf 1228113899115946189564484649072) (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616))) (.fork (leaf 1228109365533442170262822191216) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 127, 87] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [119, 120, 127, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 104] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4424177) (leaf 4489713)) (.fork (leaf 4506097) (.fork (leaf 4530727) (leaf 4555249)))) (.fork (.fork (leaf 4588017) (.fork (leaf 135806129692899) (leaf 138005152948451))) (.fork (leaf 135805995344083) (.fork (leaf 135805995344051) (leaf 136905641320661))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 105] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136905641320629) (leaf 139104933028053)) (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641074869)))) (.fork (.fork (leaf 140204444672243) (.fork (leaf 136905775538359) (leaf 140204444672231))) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440055))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136905775308983) (leaf 136905775554793)) (.fork (leaf 136905641238713) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928)))) (.fork (.fork (leaf 1247920940039705221736103870584) (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552))) (.fork (leaf 4424185) (.fork (leaf 4473337) (leaf 4497955))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 92] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4522489) (leaf 4588025)) (.fork (leaf 140204578857179) (.fork (leaf 140204578857147) (leaf 140204578857083)))) (.fork (.fork (leaf 140204578791643) (.fork (leaf 140204578791611) (leaf 140204578791547))) (.fork (leaf 139105067245789) (.fork (leaf 4465183) (leaf 140204578693311))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 109] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 109] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140204310388959) (leaf 140203773386943)) (.fork (leaf 1262776220732490710621275799678) (.fork (leaf 4407807) (leaf 4432411)))) (.fork (.fork (leaf 141304358969569) (.fork (leaf 141304358969537) (leaf 141304358904033))) (.fork (leaf 141304358904001) (.fork (leaf 141304358772929) (leaf 141304224751841))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 119, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [119, 111, 95] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 141303956250849) (leaf 141303956250817)) (.fork (leaf 141303956119745) (.fork (leaf 141303419248833) (leaf 1089541)))) (.fork (.fork (leaf 1105927) (.fork (leaf 1122313) (leaf 1155085))) (.fork (leaf 1171471) (.fork (leaf 1220629) (leaf 1351717))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 2 (by decide)),⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 5 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 6 (by decide)),⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1368103) (leaf 1384489)) (.fork (leaf 1400875) (.fork (leaf 1450033) (leaf 1515577)))) (.fork (.fork (leaf 1564735) (.fork (leaf 1581121) (leaf 1613893))) (.fork (leaf 1630279) (.fork (leaf 1646665) (leaf 1679437))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 19 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 20 (by decide)),⟨(Wedge.Fifth.gone h fit 23 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 30 (by decide)),⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 34 (by decide)),⟨(Wedge.Fifth.gone h fit 35 (by decide)),(Wedge.Fifth.gone h fit 37 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1695823) (leaf 1712209)) (.fork (leaf 1728595) (.fork (leaf 1777753) (leaf 1810525)))) (.fork (.fork (leaf 1826911) (.fork (leaf 1843297) (leaf 1876069))) (.fork (leaf 1908841) (.fork (leaf 1941613) (leaf 1957999))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 38 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 40 (by decide)),⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 46 (by decide)),⟨(Wedge.Fifth.gone h fit 47 (by decide)),(Wedge.Fifth.gone h fit 49 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 51 (by decide)),⟨(Wedge.Fifth.gone h fit 53 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1974385) (leaf 2007157)) (.fork (leaf 2072701) (.fork (leaf 2089087) (leaf 2105473)))) (.fork (.fork (leaf 99515533533201) (.fork (leaf 137998441078801) (leaf 118207768354841))) (.fork (leaf 9664815120) (.fork (leaf 9866182672) (leaf 11275493416))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 55 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 61 (by decide)),⟨(Wedge.Fifth.gone h fit 62 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 7 25 (by decide)),⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),(uniqueC h sub rfl (by decide) 11 42 (by decide))⟩⟩,⟨(jointC h 4 1 7 0 (by decide)),⟨(jointC h 7 0 8 1 (by decide)),(jointC h 8 1 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 11678146606) (leaf 12080799796)) (.fork (leaf 13422977096) (.fork (leaf 14228283476) (leaf 14362501206)))) (.fork (.fork (leaf 16107331696) (.fork (leaf 2236427) (leaf 2433035))) (.fork (leaf 2433163) (.fork (leaf 2695179) (leaf 3022859))))) :=
  ⟨⟨⟨(jointC h 8 1 22 0 (by decide)),(jointC h 8 1 25 0 (by decide))⟩,⟨(jointC h 8 1 35 0 (by decide)),⟨(jointC h 8 1 41 0 (by decide)),(jointC h 8 1 42 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 55 0 (by decide)),⟨(endpointC h 4 0 7 0 (by decide)),(endpointC h 4 0 19 0 (by decide))⟩⟩,⟨(endpointC h 4 1 19 0 (by decide)),⟨(endpointC h 4 0 35 0 (by decide)),(endpointC h 4 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3285131) (leaf 3678219)) (.fork (leaf 3678347) (.fork (leaf 19932512272) (leaf 30133059600)))) (.fork (.fork (leaf 2236563) (.fork (leaf 2433171) (leaf 2465939))) (.fork (leaf 2482323) (.fork (leaf 2531475) (leaf 2695315))))) :=
  ⟨⟨⟨(endpointC h 4 1 7 1 (by decide)),(endpointC h 4 0 31 1 (by decide))⟩,⟨(endpointC h 4 1 31 1 (by decide)),⟨(endpointC h 7 0 19 0 (by decide)),(endpointC h 7 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 7 0 (by decide)),⟨(endpointC h 8 1 19 0 (by decide)),(endpointC h 8 1 21 0 (by decide))⟩⟩,⟨(endpointC h 8 1 22 0 (by decide)),⟨(endpointC h 8 1 25 0 (by decide)),(endpointC h 8 1 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2728083) (leaf 2744467)) (.fork (leaf 3022995) (.fork (leaf 3121299) (leaf 3285139)))) (.fork (.fork (leaf 3350675) (.fork (leaf 3481747) (leaf 3530899))) (.fork (leaf 3580051) (.fork (leaf 3596435) (leaf 3678355))))) :=
  ⟨⟨⟨(endpointC h 8 1 37 0 (by decide)),(endpointC h 8 1 38 0 (by decide))⟩,⟨(endpointC h 8 1 55 0 (by decide)),⟨(endpointC h 8 1 61 0 (by decide)),(endpointC h 8 1 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 11 1 (by decide)),⟨(endpointC h 8 1 19 1 (by decide)),(endpointC h 8 1 22 1 (by decide))⟩⟩,⟨(endpointC h 8 1 25 1 (by decide)),⟨(endpointC h 8 1 26 1 (by decide)),(endpointC h 8 1 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3743891) (leaf 3842195)) (.fork (leaf 3858579) (.fork (leaf 3940499) (leaf 4071571)))) (.fork (.fork (leaf 4137107) (.fork (leaf 2236451) (leaf 2433059))) (.fork (leaf 2433187) (.fork (leaf 2695203) (leaf 3022883))))) :=
  ⟨⟨⟨(endpointC h 8 1 35 1 (by decide)),(endpointC h 8 1 41 1 (by decide))⟩,⟨(endpointC h 8 1 42 1 (by decide)),⟨(endpointC h 8 1 47 1 (by decide)),(endpointC h 8 1 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 59 1 (by decide)),⟨(endpointC h 16 0 7 0 (by decide)),(endpointC h 16 0 19 0 (by decide))⟩⟩,⟨(endpointC h 16 1 19 0 (by decide)),⟨(endpointC h 16 0 35 0 (by decide)),(endpointC h 16 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3678243) (leaf 3678371)) (.fork (leaf 19932708904) (.fork (leaf 30133256232) (leaf 19932758062)))) (.fork (.fork (leaf 30133305390) (.fork (leaf 19932807220) (leaf 30133354548))) (.fork (leaf 2236483) (.fork (leaf 2433091) (leaf 2433219))))) :=
  ⟨⟨⟨(endpointC h 16 0 31 1 (by decide)),(endpointC h 16 1 31 1 (by decide))⟩,⟨(endpointC h 19 0 19 0 (by decide)),⟨(endpointC h 19 0 31 1 (by decide)),(endpointC h 22 0 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 31 1 (by decide)),⟨(endpointC h 25 0 19 0 (by decide)),(endpointC h 25 0 31 1 (by decide))⟩⟩,⟨(endpointC h 32 0 7 0 (by decide)),⟨(endpointC h 32 0 19 0 (by decide)),(endpointC h 32 1 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2695235) (.fork (leaf 3022915) (leaf 3678275))) (.fork (leaf 3678403) (.fork (leaf 19932971080) (leaf 30133518408)))) (.fork (.fork (leaf 19933069396) (.fork (leaf 30133616724) (leaf 19933085782))) (.fork (leaf 30133633110) (.fork (leaf 19933298800) (leaf 30133846128))))) :=
  ⟨⟨⟨(endpointC h 32 0 35 0 (by decide)),⟨(endpointC h 32 0 55 0 (by decide)),(endpointC h 32 0 31 1 (by decide))⟩⟩,⟨(endpointC h 32 1 31 1 (by decide)),⟨(endpointC h 35 0 19 0 (by decide)),(endpointC h 35 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 19 0 (by decide)),⟨(endpointC h 41 0 31 1 (by decide)),(endpointC h 42 0 19 0 (by decide))⟩⟩,⟨(endpointC h 42 0 31 1 (by decide)),⟨(endpointC h 55 0 19 0 (by decide)),(endpointC h 55 0 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4374787)))) (.fork (.fork (leaf 4399639) (.fork (leaf 643768717489364360317315907589) (leaf 4243717))) (.fork (leaf 4276485) (.fork (leaf 4342021) (leaf 21441483431939))))) (.fork (.fork (.fork (leaf 39033669476355) (leaf 13745036271623)) (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 22541666164743)))) (.fork (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 13745036271621))) (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666164741)))))) (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 22541666230281) (.fork (leaf 40133852274697) (leaf 40134926016521)))) (.fork (.fork (leaf 40134926082057) (.fork (leaf 18143619719177) (leaf 23641312026627))) (.fork (leaf 41233498071043) (.fork (leaf 24740152582149) (leaf 42334217707533))))) (.fork (.fork (.fork (leaf 42334217674757) (leaf 25839664226311)) (.fork (leaf 43431850270727) (.fork (leaf 43432789811215) (leaf 43433863553039)))) (.fork (.fork (leaf 43433863536647) (.fork (leaf 44535522664463) (leaf 61028197326863))) (.fork (leaf 673482905652448238364382035976) (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364))))))) (.fork (.fork (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)) (.fork (leaf 673482904471784551806394269704) (.fork (leaf 673463561658670717739598970888) (leaf 4227345)))) (.fork (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4342033))) (.fork (leaf 4374801) (.fork (leaf 29138736029701) (leaf 46730922074117))))) (.fork (.fork (.fork (leaf 46732801155093) (leaf 46731190509573)) (.fork (leaf 47830433718279) (.fork (leaf 48932092846101) (leaf 85216110813211)))) (.fork (.fork (leaf 85216110829595) (.fork (leaf 698225385127853240133640929290) (leaf 4210971))) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 18144022454287)))))) (.fork (.fork (.fork (.fork (leaf 18144022437905) (leaf 18143888220177)) (.fork (leaf 713101823203226734181224775704) (.fork (leaf 4342049) (leaf 54428711542787)))) (.fork (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 29140078338053))) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 31339772715047))))) (.fork (.fork (.fork (leaf 732911281978543932467369508872) (leaf 732911281978507899821858521096)) (.fork (leaf 732911280207620468745741565960) (.fork (leaf 4227369) (leaf 4260137)))) (.fork (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441))) (.fork (leaf 737863646672391243276268879882) (.fork (leaf 4210987) (leaf 95110776053773)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111849844781) (leaf 95111044505613)) (.fork (leaf 95115071070253) (.fork (leaf 95110776004621) (leaf 95115071037477)))) (.fork (.fork (leaf 95115071037453) (.fork (leaf 742796666782183246296282071052) (leaf 4243757))) (.fork (leaf 4292909) (.fork (leaf 25841409253391) (leaf 96214716899343))))) (.fork (.fork (.fork (leaf 747768376060085868192602570766) (leaf 747768376060022817247728025614)) (.fork (leaf 747768376060085868192602603558) (.fork (leaf 747768374289135386171611070478) (leaf 4210991)))) (.fork (.fork (leaf 26941189365801) (.fork (leaf 26941189365777) (leaf 62125695688749))) (.fork (leaf 26941055115281) (.fork (leaf 62125695672361) (leaf 62125695672337)))))) (.fork (.fork (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591779518863261732)) (.fork (leaf 762625468075538427215415115796) (.fork (leaf 4243765) (leaf 31339772813353)))) (.fork (.fork (leaf 31339638497305) (.fork (leaf 32439015923739) (leaf 68723570860077))) (.fork (leaf 68723570810925) (.fork (leaf 68723570745373) (leaf 4399639))))) (.fork (.fork (.fork (leaf 54430859288579) (leaf 46734412161093)) (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 46734412128261)))) (.fork (.fork (leaf 48933972287557) (.fork (leaf 47834058006599) (leaf 43435608825863))) (.fork (leaf 47834057990151) (.fork (leaf 48934106505287) (leaf 812149115899509319876720754696))))))) (.fork (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 812149115899473287231209766920)) (.fork (leaf 812149115309177476872504115208) (.fork (leaf 812149115899509319876720771140) (leaf 4227401)))) (.fork (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4342089))) (.fork (leaf 4391241) (.fork (leaf 50033081294923) (leaf 58829174317131))))) (.fork (.fork (.fork (leaf 44535523156043) (leaf 51132458688581)) (.fork (leaf 51132458639373) (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203942044074016780)))) (.fork (.fork (leaf 822053845287203943693542834188) (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244))) (.fork (leaf 4243789) (.fork (leaf 4292941) (leaf 4342093)))))) (.fork (.fork (.fork (.fork (leaf 61029271330891) (leaf 61028197556239)) (.fork (leaf 827006209981051255601953816590) (.fork (leaf 827006209390692394298373619726) (leaf 62129856716879)))) (.fork (.fork (leaf 4211023) (.fork (leaf 44535523156041) (leaf 53331750412365))) (.fork (leaf 62127843434573) (.fork (leaf 44535523155985) (leaf 62127843434569))))) (.fork (.fork (.fork (leaf 62127843434513) (.fork (leaf 53331750395977) (leaf 62127843418185))) (.fork (leaf 44535388905489) (.fork (leaf 62127843418129) (leaf 62127843385361)))) (.fork (.fork (leaf 63227757764691) (.fork (leaf 841863304062557166928214392852) (leaf 841863304062557166928214507588))) (.fork (leaf 4243797) (.fork (leaf 4342101) (leaf 846815668756404478836625424406))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 846815667870933741150711365654) (leaf 4211031)) (.fork (leaf 48934106603593) (.fork (leaf 48934106505241) (leaf 53332287332425)))) (.fork (.fork (leaf 48933972287513) (.fork (leaf 851768033450251791294591041560) (leaf 4276569))) (.fork (leaf 4342105) (.fork (leaf 68725718605901) (leaf 53332555767885))))) (.fork (.fork (.fork (leaf 68725987057741) (leaf 68725718556749)) (.fork (leaf 68725718491165) (.fork (leaf 4366867) (leaf 876496006111077417330701516834)))) (.fork (.fork (leaf 4211043) (.fork (leaf 4358499) (leaf 881482221023039860632889884708))) (.fork (leaf 4243813) (.fork (leaf 62129454243913) (leaf 62129454243881)))))) (.fork (.fork (.fork (.fork (leaf 62129454227529) (leaf 62129454227497)) (.fork (leaf 62129453998121) (.fork (leaf 59930564993069) (leaf 68727060930605)))) (.fork (.fork (leaf 62129722466349) (.fork (leaf 68726792429613) (leaf 68726792233005))) (.fork (leaf 62129856897103) (.fork (leaf 62129856700463) (leaf 70926084202601))))) (.fork (.fork (.fork (leaf 70926084202577) (leaf 70926084153425)) (.fork (leaf 911196409186092209084383756336) (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568)))) (.fork (.fork (leaf 911196408632676376074215096368) (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208))) (.fork (leaf 4227441) (.fork (leaf 4292977) (leaf 4334095))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4358513) (leaf 65428660183123)) (.fork (leaf 64329148440629) (.fork (leaf 68727329300565) (leaf 68727329169461)))) (.fork (.fork (leaf 4301323) (.fork (leaf 137997098901619) (leaf 137997098901611))) (.fork (leaf 70927023841403) (.fork (leaf 940910596906454227163330347068) (leaf 4243837))))) (.fork (.fork (.fork (leaf 4268551) (leaf 4235779)) (.fork (leaf 950815326183454877938036244544) (.fork (leaf 4292993) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987)))))) (.fork (.fork (.fork (.fork (leaf 4538755) (leaf 4571523)) (.fork (leaf 960700713901814876047806603268) (.fork (leaf 4440453) (leaf 83022322917507)))) (.fork (.fork (leaf 91818415939715) (.fork (leaf 83022725570691) (leaf 91818818592899))) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227))))) (.fork (.fork (.fork (leaf 84122371432583) (leaf 92918464454791)) (.fork (leaf 110510650499207) (.fork (leaf 92919001325703) (leaf 110511187370119)))) (.fork (.fork (leaf 110512261111943) (.fork (leaf 84122371432581) (leaf 92918464454789))) (.fork (leaf 110510650499205) (.fork (leaf 92919001325701) (leaf 110511187370117)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110512261111941) (leaf 110511187435657)) (.fork (leaf 970605443289473469417939566600) (.fork (leaf 128106594902153) (leaf 4456841)))) (.fork (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 95117487743109))) (.fork (leaf 980510172086854270676569718796) (.fork (leaf 4505997) (leaf 96216999387271))))) (.fork (.fork (.fork (leaf 113809185431687) (leaf 96217938927759)) (.fork (leaf 985462537371051437238592258062) (.fork (leaf 985462536780692576485103419406) (leaf 4407695)))) (.fork (.fork (leaf 114908697059345) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120))) (.fork (leaf 990414902064898750246649167888) (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)))))) (.fork (.fork (.fork (.fork (leaf 4506001) (leaf 4571537)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227)))) (.fork (.fork (leaf 116008879808643) (.fork (leaf 86321931657349) (leaf 99516071190661))) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 117110136348821))))) (.fork (.fork (.fork (leaf 117110136283269) (leaf 119311307055253)) (.fork (leaf 134704470073493) (.fork (leaf 100615985504407) (leaf 100615582834823)))) (.fork (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 101717107744919))) (.fork (leaf 84122774184073) (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240)) (.fork (leaf 1010224359954776731096469012504) (.fork (leaf 1010214688548219814063071363096) (leaf 4473241)))) (.fork (.fork (leaf 4571545) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707))) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 121506572230805))))) (.fork (.fork (.fork (leaf 105014032031887) (leaf 122608365592731)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 99517413531813)))) (.fork (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517413499013))) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 100616656707719)))))) (.fork (.fork (.fork (.fork (leaf 127004935774343) (leaf 100617059360903)) (.fork (leaf 128105521160329) (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792)))) (.fork (.fork (leaf 1049843277800703140339202981928) (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960))) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4571561))))) (.fork (.fork (.fork (leaf 129204361732267) (.fork (leaf 97318390292525) (leaf 95119232770093))) (.fork (leaf 103915460059181) (.fork (leaf 95119232573485) (leaf 97318390243373)))) (.fork (.fork (leaf 103915728511021) (.fork (leaf 97318390046765) (leaf 130304007577645))) (.fork (leaf 103915460010029) (.fork (leaf 95118829920301) (leaf 130303739076653)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 103915459813421) (leaf 130304812884013)) (.fork (leaf 1059748007188411278803332268172) (.fork (leaf 4440493) (leaf 131404458746023)))) (.fork (.fork (leaf 131404458745999) (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622))) (.fork (leaf 1064700371882249584611865772078) (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686))))) (.fork (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 140203773124783)) (.fork (leaf 4407727) (.fork (leaf 97318524526761) (leaf 106114751783085)))) (.fork (.fork (leaf 97318524526737) (.fork (leaf 132503030849709) (leaf 106114751766697))) (.fork (leaf 97318390276241) (.fork (leaf 106114751766673) (leaf 132504104607917)))))) (.fork (.fork (.fork (.fork (leaf 132503030833297) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465668639113206580805684) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)))) (.fork (.fork (leaf 136905640845493) (.fork (leaf 4473269) (leaf 135802505322647))) (.fork (leaf 135801968320663) (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830362490931464203583542))))) (.fork (.fork (.fork (leaf 4407735) (leaf 136901614297269)) (.fork (leaf 106115288719529) (.fork (leaf 106115288719513) (leaf 136902151184567)))) (.fork (.fork (leaf 136901614297257) (.fork (leaf 136901614297241) (leaf 106115288703145))) (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 136901614280873))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136901614280857) (leaf 106115288604825)) (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 106115557187757)))) (.fork (.fork (leaf 106115557138605) (.fork (leaf 106115557073053) (leaf 140200686117051))) (.fork (leaf 106115691372719) (.fork (leaf 140200686117047) (leaf 140200686117039))))) (.fork (.fork (.fork (leaf 140200686117023) (leaf 140200551833775)) (.fork (leaf 141304358510783) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)))) (.fork (.fork (leaf 1109271653573455062323789299776) (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760))) (.fork (leaf 1109252612881106658073752371264) (.fork (leaf 4424129) (leaf 4456897)))))) (.fork (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (.fork (leaf 4571585) (leaf 4596271)))) (.fork (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808731320451))) (.fork (leaf 1119166712108040133912984830020) (.fork (leaf 4473285) (leaf 1124119076801887445271303995462))))) (.fork (.fork (.fork (leaf 1124119076506712518494186946630) (leaf 4407751)) (.fork (leaf 1129071441495734758279226654792) (.fork (leaf 1129071441495734758279360872520) (leaf 1129066605497276867736515969096)))) (.fork (.fork (leaf 1129071441495734758279361364040) (.fork (leaf 4473289) (leaf 4506057))) (.fork (leaf 123709085573321) (.fork (leaf 114912858284177) (leaf 132506252353743)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709085573265) (leaf 132506252353737)) (.fork (leaf 123709085524113) (.fork (leaf 132505178546321) (leaf 132506252353681)))) (.fork (.fork (leaf 1153833264669805403740172337234) (.fork (leaf 1153833264669796396540917596242) (leaf 4407763))) (.fork (leaf 134705007206597) (.fork (leaf 134704470204565) (leaf 1158785629363652716748094996564))))) (.fork (.fork (.fork (leaf 1158785629216065251710269030484) (leaf 136905641107669)) (.fork (leaf 4473301) (.fork (leaf 135804115673175) (leaf 1163737994057491022556762914902)))) (.fork (.fork (leaf 1163737994057491022557568221270) (.fork (leaf 1163737994057491022557568614486) (leaf 4407767))) (.fork (leaf 123709622509781) (.fork (leaf 136903762043093) (leaf 123709622509769)))))) (.fork (.fork (.fork (.fork (leaf 136904298930391) (leaf 123709622509721)) (.fork (leaf 136903762043033) (.fork (leaf 136904298930389) (leaf 123709622493337)))) (.fork (.fork (leaf 136903762026649) (.fork (leaf 136904298930377) (leaf 136904298930329))) (.fork (leaf 136903761928345) (.fork (leaf 122610379350171) (leaf 121510733439131))))) (.fork (.fork (.fork (leaf 138003542139035) (leaf 123709890978005)) (.fork (leaf 123709890928845) (.fork (leaf 123709890928797) (leaf 1178595087880760525202285363292)))) (.fork (.fork (leaf 4440541) (.fork (leaf 140202833862875) (leaf 140202833862871))) (.fork (leaf 123710025162911) (.fork (leaf 140202833862863) (leaf 140202833862815))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304358772959) (leaf 1188499817268446144018875940960)) (.fork (leaf 1188499817268455151218130681952) (.fork (leaf 1188499817268455153417690808416) (leaf 1188490447982663666200514658400)))) (.fork (.fork (leaf 4424161) (.fork (leaf 4489697) (leaf 4522465))) (.fork (leaf 4538849) (.fork (leaf 4563499) (leaf 4588001))))) (.fork (.fork (.fork (leaf 133606032564323) (leaf 133606166782051)) (.fork (leaf 127008828317795) (.fork (leaf 127008828055651) (leaf 1193447346517305449837751713954)))) (.fork (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))) (.fork (leaf 4588003) (.fork (leaf 134705812644067) (leaf 128108474425509)))))) (.fork (.fork (.fork (.fork (leaf 135805324288227) (leaf 128108608643271)) (.fork (leaf 135805726941411) (.fork (leaf 136905372803303) (leaf 132506789404841)))) (.fork (.fork (leaf 136904835915977) (.fork (leaf 136904835915945) (leaf 136905372803301))) (.fork (leaf 132506789388457) (.fork (leaf 136904835899593) (leaf 136904835899561))))) (.fork (.fork (.fork (leaf 136905372803273) (.fork (leaf 136905372803241) (leaf 136904835670185))) (.fork (leaf 1208302022488926717672722595944) (.fork (leaf 141303956250857) (leaf 4473321)))) (.fork (.fork (leaf 138004750229731) (.fork (leaf 138004481728683) (leaf 132507057873069))) (.fork (leaf 132507057823917) (.fork (leaf 140203907735787) (leaf 132507192090799))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140203907735759) (leaf 140203907735727)) (.fork (leaf 140203773485231) (.fork (leaf 141304358904047) (leaf 132507057856721)))) (.fork (.fork (leaf 1228113899115946189564484649072) (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616))) (.fork (leaf 1228109365533442170262822191216) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496))))) (.fork (.fork (.fork (leaf 4424177) (leaf 4489713)) (.fork (leaf 4506097) (.fork (leaf 4530727) (leaf 4555249)))) (.fork (.fork (leaf 4588017) (.fork (leaf 135806129692899) (leaf 138005152948451))) (.fork (leaf 135805995344083) (.fork (leaf 135805995344051) (leaf 136905641320661)))))) (.fork (.fork (.fork (.fork (leaf 136905641320629) (leaf 139104933028053)) (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641074869)))) (.fork (.fork (leaf 140204444672243) (.fork (leaf 136905775538359) (leaf 140204444672231))) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440055))))) (.fork (.fork (.fork (leaf 136905775308983) (leaf 136905775554793)) (.fork (leaf 136905641238713) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928)))) (.fork (.fork (leaf 1247920940039705221736103870584) (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552))) (.fork (leaf 4424185) (.fork (leaf 4473337) (leaf 4497955))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522489) (leaf 4588025)) (.fork (leaf 140204578857179) (.fork (leaf 140204578857147) (leaf 140204578857083)))) (.fork (.fork (leaf 140204578791643) (.fork (leaf 140204578791611) (leaf 140204578791547))) (.fork (leaf 139105067245789) (.fork (leaf 4465183) (leaf 140204578693311))))) (.fork (.fork (.fork (leaf 140204310388959) (leaf 140203773386943)) (.fork (leaf 1262776220732490710621275799678) (.fork (leaf 4407807) (leaf 4432411)))) (.fork (.fork (leaf 141304358969569) (.fork (leaf 141304358969537) (leaf 141304358904033))) (.fork (leaf 141304358904001) (.fork (leaf 141304358772929) (leaf 141304224751841)))))) (.fork (.fork (.fork (.fork (leaf 141303956250849) (leaf 141303956250817)) (.fork (leaf 141303956119745) (.fork (leaf 141303419248833) (leaf 1089541)))) (.fork (.fork (leaf 1105927) (.fork (leaf 1122313) (leaf 1155085))) (.fork (leaf 1171471) (.fork (leaf 1220629) (leaf 1351717))))) (.fork (.fork (.fork (leaf 1368103) (leaf 1384489)) (.fork (leaf 1400875) (.fork (leaf 1450033) (leaf 1515577)))) (.fork (.fork (leaf 1564735) (.fork (leaf 1581121) (leaf 1613893))) (.fork (leaf 1630279) (.fork (leaf 1646665) (leaf 1679437)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1695823) (leaf 1712209)) (.fork (leaf 1728595) (.fork (leaf 1777753) (leaf 1810525)))) (.fork (.fork (leaf 1826911) (.fork (leaf 1843297) (leaf 1876069))) (.fork (leaf 1908841) (.fork (leaf 1941613) (leaf 1957999))))) (.fork (.fork (.fork (leaf 1974385) (leaf 2007157)) (.fork (leaf 2072701) (.fork (leaf 2089087) (leaf 2105473)))) (.fork (.fork (leaf 99515533533201) (.fork (leaf 137998441078801) (leaf 118207768354841))) (.fork (leaf 9664815120) (.fork (leaf 9866182672) (leaf 11275493416)))))) (.fork (.fork (.fork (.fork (leaf 11678146606) (leaf 12080799796)) (.fork (leaf 13422977096) (.fork (leaf 14228283476) (leaf 14362501206)))) (.fork (.fork (leaf 16107331696) (.fork (leaf 2236427) (leaf 2433035))) (.fork (leaf 2433163) (.fork (leaf 2695179) (leaf 3022859))))) (.fork (.fork (.fork (leaf 3285131) (leaf 3678219)) (.fork (leaf 3678347) (.fork (leaf 19932512272) (leaf 30133059600)))) (.fork (.fork (leaf 2236563) (.fork (leaf 2433171) (leaf 2465939))) (.fork (leaf 2482323) (.fork (leaf 2531475) (leaf 2695315))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2728083) (leaf 2744467)) (.fork (leaf 3022995) (.fork (leaf 3121299) (leaf 3285139)))) (.fork (.fork (leaf 3350675) (.fork (leaf 3481747) (leaf 3530899))) (.fork (leaf 3580051) (.fork (leaf 3596435) (leaf 3678355))))) (.fork (.fork (.fork (leaf 3743891) (leaf 3842195)) (.fork (leaf 3858579) (.fork (leaf 3940499) (leaf 4071571)))) (.fork (.fork (leaf 4137107) (.fork (leaf 2236451) (leaf 2433059))) (.fork (leaf 2433187) (.fork (leaf 2695203) (leaf 3022883)))))) (.fork (.fork (.fork (.fork (leaf 3678243) (leaf 3678371)) (.fork (leaf 19932708904) (.fork (leaf 30133256232) (leaf 19932758062)))) (.fork (.fork (leaf 30133305390) (.fork (leaf 19932807220) (leaf 30133354548))) (.fork (leaf 2236483) (.fork (leaf 2433091) (leaf 2433219))))) (.fork (.fork (.fork (leaf 2695235) (.fork (leaf 3022915) (leaf 3678275))) (.fork (leaf 3678403) (.fork (leaf 19932971080) (leaf 30133518408)))) (.fork (.fork (leaf 19933069396) (.fork (leaf 30133616724) (leaf 19933085782))) (.fork (leaf 30133633110) (.fork (leaf 19933298800) (leaf 30133846128)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348545,26611551472501694385986224773140522,43974660955555465882030788471492655,180786690887054981592196098807461842995,38944762048520955777485351886524479,180786690887057399296261342489443831893,4496476306026850073976747790424,29856974738307891843248747082846300,2177945403340812686520137377560824216293482,22068687851214777970012097658523763,334986226591506927531424742891830644866,419653683581096794793638123180729730394754512864105526852484239527,43567269502090665129625028923592873,1355834503622278357958254397286919171379389,4753999269073820604872522731726,34400878286054996355003299541553361,139864740051,145237709012,3644650234838908657026756776149,120540926167,297766625527204496884829708158133866712,281815159004971260743622292214492958938,147387617499,2951377208353343733151826251996,149531234525,139865002206,133428187360,281811264772426257750606996552715342050,3644632100508856551023087980771,285803329829589708031888176537700602085,1287211731688800043706501192404475069912759643485245671,3288099321908733349556975440104,220668398984603230484223859161219600619,28162481978542857772642165585149136558276651136449892769497761463355085037,225985960004859882678661500509356691706,24015492156778941693797094019338491,419653683581096794793816550920389458319948460266261589377697616143,334986226650931676194581820187061522704,43162096766047774152942870219264273,165507141555438184344390194306640253203,220668398865760987745790957904384790833,43242750948432238402841872903016834,1889953984902579879438490349732150136579909669250658194470298293352055332557722070,15482503044321934264503869221838673317027275948218874276884522060561678861314901316077,457057255497797203283366105926539263002532060916556426779652553380700396260454430646449997458821922207574050979066463971301135009212060867149702078904221905426833478143]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 3250232249719341274238899391850861620207428429534579092806821057697867754628806332400089805864991331454870042821264759776734336010949244389063763809628377391781560604680466034674730850760003587558740357779962625561934242337894336578592238510263732894612543253863262201417664940516385888571618512388507691354482430929294375615053750329473301744340056031779399983283437511991645492249533176484189125021675747840733510959959567741168295981637357771178737529854050496505530880707466251327572591707269401917673781981789108008103804287310457219354394953031834825419590043370343203321842750413613860894989116024510378053453956454049922600119660335573173676064821331039553971626918765494159283752882304938453875486309206017992314313201892672930231913833061581147752505179622532261742821682915937523926311486339344932898951457316887349047716068299485890468812573935472942120575259838646699250981020504680590066473321874087772319711178361614492292206784350465072688039378175671552739840217900871176598943796924894845081767586651983798810790835570887796061520502273687610929916961487537213927433696358539769710640545399400702372196572045516307472386557018822435666269029862679507213897753847752772414313572282727531469080063803825771136220703963129651068732292957109022993711190156766232210119876814904636063503856629208473238245712978802023187046747391038748891356531896550171543420110648968163862776162746398901442697346810369723233749420450463949269607274020630870640440806499819556501189758102469993387977336232853441079273883088336198710045173306196756643030459985041552836066363811287755123007344902691513553169651242766465011907880305209703816609542411938148075995654900248795076687406826856450051080987343595202671470003590732798625761832782653914927220698433459400607433187276320460686391511160120182771749297867384932973199950945489695717040452154890544671700492267975522837415228352711128350103999720101717012687990620920454362744547357706102263336068983908825793119415025474319844527157569953600251660963506185272693106671096788728489892260340837723306057654246655429301847631544176661018671838058870907825595370221321768680190081495715849283352302506590274596351825178244272576834108115410103096010524503069801746144626682361907394911254064874646437812793279221397957848059219085465905314029152749598466186351841512908948117406631130801990327035294106147503216150693451871383929181092030752469635953242156073344525542155438934953176771835314771385599201097662863166962918825880110863643265649075830628274680690707669592739651863435982166885363943013970391757478552085278099241275341504903941377345110041084990664102405805067359062250309218908752538028178906561609515745411540977195136000973344864369887165161986645082185967165891416944272343720183052768098985974876764415038831929174113867770112494484523300860128021365646976578984225968818613062515496084819235090582111277595030536060306303839079612994546835923674356842039233101258501188300490609409878376624388989598941637511130108579723588504119788930610541638055415583128867078676287158)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [4199373111202938668743448072740,38944762048520955705410162441327147,36348465030176330186136438178845236,180786691213871151963536491380830638649,35374632025900666463176820036080189,277024525183295481614825912517389186476579741734118305834895027045164249470473023402709571,44542568424457712653901311507501637,41945152189828673927506035142103624,334986226591504507170974256626002563659,4912454387537965143628763894352,273045939292017188477582854532214619755776092527739524095371315230018973494372756398445138,24502874109260193320881697697501781,26936099741556029352577140663915101,272548616055607401835750991644676453592020009473143382052234819541288813804750503912313450,274537909001246548404372520637263736952421834076332772921996675448861451792800637414445675,45434994447018386152554990564086380,138791064173,138792374894,138792112751,41944676733798531495709248820712048,41944914447302065171209562179834481,5120248157181329974775091892850,139867361907,139865789045,139866051190,145238495864,145239020153,145240330874,145236660859,145237971580,145238889085,269067353400738895340339796547040053034972443321360742355847603414873697518272489394180734,269067353400738895340663315907648707711316816417561948030151571703036697325662770283582079,146312958594,44218049870799285927118155486925444,140938351238,140939399815,140939924104,142012093065,143086883466,143085048459,143085572749,143087014542,143087276687,143087407760,43242988661935772078342186262139537,144158790290,147384472211,147385389716,147386438293,147384996502,147386045079,147385914008,147387093657,148457951898,148461097627,148458738332,148459786909,275035232237656335046204383524801903116177917130928914965133171137591611482422889900577438,44866710550035289767768710353130143,149534315168,150607008417,150605697698,150605435555,150606221988,279013818128934628183447441509976469836981566337307696704656882952736887458523156904841893,42269848960903835281478738002481830,42594367514562262008261894023058087,43243404621879115461828206064210600,42513000181990477314493308056507049,42269611266746657269405941041074858,42270799756893072633023721590887083,44217594224227918884573400583508652,44217990394058842542234905365320365,34401264526974030852492955592594094,40242836246231619887554211526120111,26936753373896771997326899487871664,1898644362608680133070078165370855583353092036070087108857699171362745370420752465394279027377,2931578632419250345192301826739,26936753373896771997313700248064692,32291636424574613711617968346075829,4437086614293784211702045217462,3763492480381300689683561190072,4753999269073784576075503768251,4516285765982939033117443494588,4516285765982939033116906623677,4912455596463784758257938600638,3941850147122770305940413682367,3307889435804919377075756274368,2931567749578026538715247284929,3248480404358026903089242706626,3248480404358026903088705835715,3882421773157893877671758271172,5051104882929962842485103203013,4516266421989107470946063880902,3288099321908733349558586053319,3288099321908679299764377227976,4753999269073820613670763238089,4199315081582879438439014732490,4199373111202938668743985861323,4912455596463820795851050586828,4714380351523042100809141457614,4833208089955706870690890388175,3406956073380423191238183490256,4437086614293820249295157203667,3803107770711898492090389107412,2931567748397308810611199840983,3248461060364195340917863092953,3248480403177309174984658391770,4496476307207549781085215986395,4476666848432160535651939324636,26936159182022499016046890506031837,4753998063689829875798022034142,36348603640773775629365205426770655,4437085405367964597072870511329,38944613459447729001544553591247586,26936277996459205673996728802874083,26936278003712760627722096963097316,40891863459698679883016460899717861,157130338340917974085266258838436898182709917422310,26611551472501989533895802172478183,354244615838900883189965544579389297385,285803330275256584802972368094839116522,2204199759058853030628836622400623045697520385986579781622731257671379762848853310530165052142,9927211731502707832411225465246933883144332388470191905307548370495279252326088217392871588793637554762453746,19180949504507318879431666278502548461569086196,2814898823222011153470953464510555282019061,372203474579307724337596985681841820407,1341079759840499971006083916684386130050996685400183546,2874788520043643710325391624171279861748475,2236792334680204808009131753415173096274322927466788148796884718048859775151226250879433085693,38944762048520955687397962955100926,38944762048524497642419495325668101,41378651200962698327502338215842570,26936109651121710621469840138179340,334986226650931676194744017943636218639,184170616413050429097791289881683639846701788566292,38944762048524497642430492320994070,2285681198112232474078801440849727241076198480149877042238539086569209332619404557618683220760,3288206923538307164594506208025,32453915510862602248068972507730715,334986226650931677965469251263178478364,2253088622490880696698506309835177190499374985851222062228360839379539231823191170319748862750,334986145461851586930250754379193520929,372204042546194121397460360335843201827,34401264547527393225536329593557796,5797086282011421563807322980385777983700895193552650077653144172892972,2931567749430452586125570872110,334986226650931676047007904981048890160,36348603708474949747400941826478898,29856826164950110498593756398719795,29856826164950110480508988338770741,41378641290187205579067108586394423,41378651200962255605637966211027768,18323802805700237787216235078160097201339733311730210760624704963938590190957091771755794582115129,2901980534962489597410538748409165874565946,3248480404210543035688134415166,180786690857339584945564070951157764927,36348613611995263976402144514282305,22068687851214777970012093631697730,3248480403915305045320213467972,334986226650931673833344533357150344005,40242836263157024156074383580238662,3049094187148236516265884678856758157972295,30830520495764334128664042811560776,26611393006504373730557868005102409,397739251164516792961962829,273045939292017188477582854532214619776728910974352364772780680738573020640138569031521103,446096283949101959950209874,271182714529760371142984030935738749780,334986226650931677965955710391947105109,273045939292017188477582854532214619755776092527739528747993868548484526799691619365196631,225985959905795665316196373805097718617,271182714559505990934601981783142306651,354245183993966258135752028319805182813,275035232237656335046204383524801903116177917130928919617755724456057164787741752867328863,289791500574969112473386972039515607904,36348603640774365979214358124204897,362234832558000212017263669949102101348,285803329829580036330057194135986017126,29856826164950110480566163481203560,10073995642926072409154318367026417150345910808859118536756583087767154590051590249964583276210239718282400620,18324491325849653383836667998020598425869310472491064152959335938817465627041109262259399997952881,279013818128934628183541802970824972185004659291353835303649866901739615479062135334933363,36348613544293647100473241506714485,334986226591506925170187458264700818294,24015403000916416018380011912565623,329668746621658110463587248389175546749,36348613544293647100473243922862975,281815159054502161532197105640876184448,271180037271499730046202059479529034625,30830530399283615249872344632398722,26936109645077081469344695127151491,3644650234838872628229469377417,289791500624483086086589599843102626699,334986226650931677965451300636611842957,40242836263157024156133766066606990,231768110670004899056406026046246970412424434975893337813375987069347502425531002452874127,3288119872614595078127415235476,354245183993957794326849152608494523290,180789044280397931634582743388680098716,29856826167367962083766625080087454,279013818128934628183447441509976469857934384783920537382066248461290934604288969537917856,29856826167367962137818616701555617,30830520495764333570149508827222946,281815159004973679185611375051235824547,34401432944848993723449451261203364,34400878286055291574972672421106599,354245183993957793293813470082250150825,359053624936848659371365293,2703702151933648721566110946223,26611551472500956462171267321205680,2931567749135250637747737105330,29857420400348812579478538015904691,40242836255903469238423998906766262,22068687851210498055109441380160439,38944762012252443247195133672199096,195463514412090472301343223821310568700104933003353280174658934834686091960417549815288761,285803330275256584802972368088396665786,2700778631646068291820592621434194481288124,36348613544294975410161736666747838,334986226591490001536878406972133348288,40891873363221060489669272447751106,334985658654310538347041256861419180995,9926833213547587642993764634089357567439970799792317322329147262448185200188644113538874122039438336308188101,40242836263157024156111775565616070,157130338079581116289985518898565199675111931024328,40242836246231324739686415571915722,329669314667782341886867595063940649931,271180767418438420582623331999615292364,40891863459698680045124049199436750,4912447133983083493446827643856,38944752137747086360564989118157779,265862475835275876673440246468148990933,33103002145452433817909320525550551,271180036974392908297564157524103140312,26611551471292030678585444024488921,354244615838900884223001227105633670106,4753998060147964961446329062364,334986226650931677965631449019753173982,38944752137747086234360845190075360,1256606171409583374873586564353371173032826596590524245531854117017440463085071353328661358412417108284389,3248491284542811467755845096423,297767842768886324823232579614715319274,297766625527204496884775658365538571244,42269383506330724898931301593289709,297767274722806825130981431736206660590,200727545010051708318298544116743771121,191421813086014941078386344390008411123,33573948000515376960747770253845822765204426612465564982473783392198207636254848619510,43833319174157359092727,3049095516132774056459739129932759820211192,119856381470070317562257912372277368867871340467199]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 70242879846463868356878634440656119744803872588789099897497485482067079473706784008121056113158601761023714686638607909009115391447454743503587005608443104542443089391353964908772629536670682018699581839294068231020782650302707594770424782674080121412547785722740547980538317042336699524870917508893799259721144838541654452122971419056972057119575249714339407278724989431507570789692044607049110680215266292036042831634748736774811774940727787017865880079958514814564411352536391905541777731333668574806748847244492843822911484426617597250830202928822931033007613199297834842580856404226200296581421777096450474767610230922711905732550840126337263764062822382788483201870651944295602221237390954693965569317575795741815999940624082735440061148864723111545016597488698306010585713422183537415337562993205979439150579423985420560625292714351141127213422862910799976737222462937316546755845490969382608729546972948765427679718330276931190607990444715993273933514481903351240067265615699395365766860253860308547582674487791455931802568634535428909947740317221361533182762696958959061422600020349696880925217493628344228644969467623493029498885570848264101693275510969496519667365695327774218260776307038179215606816312226842331501880505655790751426408239610184162648269377708217562563998573807195255437717247812426147185898794601682073239846198093424360753994442867749456052725414559021924956548043759530845331799412365683450761167803507633799630149611465409215789145236032423172931781978518520192983869912533126609711529980320827593134830689630804493984228055808835569932822442599359795164448426637186572312988805910899774798149074373581481720386508371137014719576628210959419948008445341249444516268507466140757244626128547774916296067630587704527142268405554544129816199454562003332004815472146885132182160190070698898133650777359186385579647872909143095809522069018325940504646819386621865978780898389862829171888053176912068003368269860830105402643015912457999737365627256998857851247844391190166462225388203024149824482757652981036575657692213075944358674497017370075611466867920922004382788820448427173258437245231715998949246259075470041763400615479418845226044104590159972273672229282310309016381010283916679046696787204573889835115858621166675732183911880221153039421777231204946748823762378771812254932308770235744453147345081357598799940609898949405155081382417335199530301539198088765443232677615320397353357025950596960357941366284983099944478981903762272827561642901315514551140253843944415775324904454832555700339996982134124800880179724358733347128428341229924930310874655831850380301831307049546929018436262161835800389066660517835700907746859882396794851607344339503476338807400263839144752976510046781148931912370687530893991081563586732122857142554033166774124299840753619909946606117632567498052908056618467467478495823138108926740802636058018367516409370348480653200855714293160537465630982696488848415841037866719220971178468073955874058458130770733184265172983559260053828773875807790091495671736072104950952791373648882708977922333978540847780481132714187941764427654141583017583835301539886571398282657627326804496472381952136477812674162435979419312792261553531982901692216962122486738541315251072967860275841005550670098832038008496500623996504302763903946106621304685517284186293960651850064984837207510215805060814357832356739263398413457719307480718397781156204027717027931912982760425989816904591898311854895401490848220363155924892823434638776139604263695736922403485836631920357504432946254146075775162795483138585189132699291841291354089110876125198324533440148075169633784837163633679401892264702241840860178151614333859765866796670495553256140680626966790087144843768220647182267986651258251402064287534482921165371180019194819214453687853563652943611682797808802194171942046235732234353443450747258409938358664589688995949822573774439726295952742642592577719540511556763175181946188444288771743282145037342107256102695480197430735924622410928744128253127819208126842093680645069653711382349728768484202545892475553167846106725654087885740038488667411319391989510512268340933250933054500341264774241294995765713102700548)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [4098382324281662226653780352375799473067867794995434474189289565463506617661559813,26936109651121710621469832621757461,271182714648602611815201425556213863446,135574623255,18057492967247358401197528929748264384732417967442884772574724774782490170191092146620318294119454,2177924133907869592566920800272141586535455,359054658098656165780100133,271182714549567408672370972777689912388,129132172357,54455112777958980424774,231768110670004899056406026046247019452281742684336805280480855879241378225182912328143943,32291636405231357677767748917236808,3288105366537777359709937374284,4437086614293658086721343984718,108525105623260828820473394025433130790347591488591,5199430377267353556949168985168,5397655544949697129464526443601,4753998063689829893392087127125,40891863459698680045194426265113686,5051103673118555368540612793431,4753998063689829904389082453080,4912447133983047440458673820761,4912454387537965128235332670554,197398795728060430382278419822793561179,197398795817199366765743537970797974620,163706025371154781616953599482190788302644208735326,22481764698193918681247726643659526863845069922,48552154674371923907683,43829788191502278693988,41945072953197184699051416328705126,2253088622490880696699058463039350823521536762428522773986166178111282855735248725697493374058,2901980535530763554595362145580479464707179,38944762041267400859782169448191093,5437313155211261957641855046774,36348603708474949585266953704739964,36348465030176330114072247071151230,271180036964461581656322210144965104768,180786690887057399443330880924664697985,38944762048520955777485337659217027,4714380351523042100796253967492,36672854840491326993900825030857861,44866235179851278362115325508883590,40242766921589124758391021220959367,34401264526974473574346326309704844,3288119873500074831258585699471,10397647078612417612318960092557227035223649143612059948180,1595471651057511637145781069908116348316134054427726997,1287202231928277182200142455520274339261030427176408217,13069936163378012610050340541493081863370829399430420075675,1595404420867097256681728889255074673556724579534214303,271180036964486970131641859677476361376,89397957794,334986226650931673685770582966497186979,40242836263157024138059985339192484,38944752137747086342447234636354725,354245508581859067495933253064964871336,33103358707245695955364507380618410,40242766921588977184368063338157227,1617090934604280949211939098245918508553392,1211771632513133251233387023299028481348436195666033243331537399512294114026625169669558457548737179194546,2373964665282911193225364101751031268512948,13732668690003615919140289511138450768788008045973467829429,10000865737349224923876401904910255504766638410841533373099441810306309202524937924116220392766723966390146231,40288013329350044783800,140321106430764054521464563864473331331981589222586,1256566527356689336439121618483987507795605617409762045479430798098069402293399867392347889534245449143489,163707095725272496357966734084392388259893162185923,36348603708474949729382141777056966,281815159173344405156019659441247261895,147926982216577348595972996139383259525186442158979589519720181406247825630114461236952741057777800393,36348544258338844324355649970377930,57856439492874973129535083649819840654492427909675110036149453,289791500822561956476607513468725761230,191421813670335937805569976023244346577,2941454345225658593522458629331,33103031854804450847416890883314903,36429733337224496290803960713221336,298441542483999347968495082008109159641,36348613544294532688310568200705242,338973910638288843731310175021873173725,406205100536751204821541493014855215512255814981604334441363222589855264838881,36348613619248819002176310619411683,38944752108731390950274806880146660,297767761342142300640305492685967758574,2236792334680204813439757480773807972124723477613947696635645719925256089141127349595069125871,2057554056581547698086557985291485243521636783422855035052561931937923069229033498518765343984,3288099322646693184499247092977,40242826342711010330433475649770738,13247584645229734153762334567582472138498610419,40891804018024022179603245971543284,34888131550802225155689387042215157,1486422505706640579242003248976725815694583,18724300374935408427666206273764054756006491294260541167395020777086672779119415157749160404849912,1617136797513395282441248437478981676143865,350926333013140101358080030046031254778,680633860837907818989672339316824378447101,204994516979870503797220830608627383565173256525054,36835133924360283479665666785645823,18290432084325340776468830838359032843633264620160426207332378287238447511169025302636789677593863,15482503044323701542977163435207276346326517951159200218793618387648004346471420531980,1365044731779098162411349780462920655878653089398494480,343613469487408930241038062815040083219,227315350190570389196951915093632980245,180781498580257865092398186884493481238,343615579006593158382684746884321711383,3327632183597065869902085501117564243343348449745068480622910563365267225171105048,36429733317878731373643538887611674,26936278010966315509361283783071003,32291636445128713828308099138688284,66263839466624786076957,271180037271510610378578591142101390622,372204042496676520563914927684375876895,334986226591504507170974276417211864352,10544766652727750797221336467015691039235003956271843382564,26611551471291883068604057329112357,312389269503788992339116048424494634280,35537307324328882912408855878767914,13732668690003615864693781575792508071997690160757914473774,750430433181945815379398576720712732711729806218020373497479959856,4115774765669445286193883093470196760804011682968407803226948027103165151834777177546777924342270253857684947999908435256,334986145461866094040086127722213676345,40891863459697646811283146866955579,150108592584296348317274056970232107459863644434923124081307536815344630000558851061202766043601605948,30830530399282434243902862874023230,22068687851214777970012095779476800,3248480404210452950499029423426,36348613544294975211974764958094660,26936753373896624423361109497648454,157130338433474777887761520900474791404150870938952,40242766921589124632175881371555145,265859879706664532434231938141869577547,29856826164950110480574959842727244,175401428183101427229613827673078337083423846733136,112498021908509621475820009055347863115289884623480265897678163,26611551471292030678585439728964948,29856945013238510975154495763682645,29856826167367962137818615896118614,7549614500735505621528542875798604100841877822919458419154095506363736,2795186844312511989723999302817391484853909515633562188689035814763836153447311792773208881769986211061663984379637900457948664599903,34401432941222658986463332766324064,271180767418438420582623332003373389153,180786690857339584946068480707029898594,285804709479109633116561196501484115299,36348613544294089822331010536084836,125703770752719159187607211191646153839816340673893,2249014550538211724528619796911770336465052081126701870331287347624184722931004774016005608807,42269690552945876025491641313924456,1238694775224335290225325228417472440106243618888504503092758051371157124033033384800180906165487694943593,18032285609954950694629839758910384616047337412970436678220970442712546602337090147705,223316165433604157278380379417680015676324630609746383425223930803772100661175818964702605,18032285609954950519337528267679153830951233318975772500895597931885995142298826347943,131516961423640746595709135162278177591342435161007293733093844446084065872539907534186622090333394346,665273915421749021368629804579286557167873686668879724529147764012874678213924867733526900103854516442619,147720483716750954654413031568827628183152503349033193444253079184544085655136181064996351]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 132566497232423834241303870509750414139673893256964188524928509235955068773674795096049392470735432445366284311268287394526961517861673472076244564729684239157704976259609028599748784182382011535542174516334328057865456454780970697929782467042205633918309547978324916914862331943171619067350165181444052393675352669243284979715529813326315682825124976775326814237057370734700680547122010319038807256280011781242182916071172714436744361981083068806509561151256545258104748917606125876401214678292877059906411120809324746570382853346136992143254271181025365234900519351882816500412891620425531062832436267210383775160342103366466819610934644954441332211478107465393407246521979668454763762274693807825282650417894576288319400374495029225129127650231376804476892714928874050005658926257749670321033541451936691885420305696739198584103791900642677420963825870492121479595675334944690109020428385367315254617599440889215017557645145713724322822941850307206886381149509989540672348428214118205486956627878947046832860652222727975262836686927321885024356217969284691786452930839656842886519372172828363567979270998790854075691512504511659735184924971390167347066224806558644528274224488943148151754433801881924548367396830900631491406735897937115581583378324731582062220092070100303919360806490836161002881651308413689601675930519063812354888841288335357367177006498911657746738693098049936113753981057752133843169297576195181668169643374659255817387767856555112241787864785589440864905925680614504379110999667196412245370225306220288014779085292559497872745903998908019299530855692530744920331599196292145113370090959409898831760471900055254026676507125827854092404040868386617351867599627925235261955684030916663671236273054222639994595252965949680032354255332348979802804673595097938835782665673078474781174931479487773682534691094920341807331603124769763011735208344805021468678004797703559067003340266072484765491081991838013924344913709289567546856636282102328401017813923294465152081026276504740818333678820536408361131834276977971839708232374344223000820428670987606225741559186667559645016407695128159522672514681437612640079631331766889908074229335445305620826087744689959504681716921063023565186552229152014675408220348993487490169917055659165081560219188926604710705734456823473515969939938354842844556662820067707922132338105884779898654595663648494496416226597785828042487205407173135682604655344268137573572721346735811713672265760768480460257370230162291971594294680447176415519482849564785911155561311885711592605331794694189958047311596247418552382825069513039448543287521576697985570082888088677640965724471611444995831122048573156140123158068628862150076021407163093443534906440063952211836141405762695530976550513863120582703652049235303761222740813493912996120952039636744146670034550317385267717874705397626279263842312593237408605613178528055790942601192455456836201821627567580934360256154689766820131960684505673527158829778134663719462735565752701807259170675561755531937109630679960980806725575290371437182266667157964815865674715787508094495137856368925256447561307630561336702072989044015265965078556788244605387011484940561906770103331852440438304994791319890637176352694301222040172419382038488693354359943377871556538665202849699223274798500188066524499188021352275907079621432786940224233341960280857650131442765533221195315111600228265402116264545289457613218859100857119119303257916425855888821394802192267214670270117556046971931826609954328803988551214502090719509206491556248867371171376264180406504320413194597821497936613821384572)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [1238660052619079359910600789440864812257343313466269746158805719547747641499862197595591324337891822802907,9913353851761654352623507684480198614648317013457645090790161809022955252244183341843734893533169,29856826164950110480574959574226930,271180036964461582246708094695778293747,1655299685651887890159782656728240904864029639753340920,231768110670004899056406026046849572179021556329221573598003923045293328548199549766113273,197396767378154087021622458298916771839]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 18968021442456057113288791052240396581641787062057943579316711924190008409343027014918246334919905645830320422991133773259444444239042853530374730738214230345747587684449731245864990770272633579653267044841070835779735193277645280911004767315504119283251696458463111240467079941545378935034495474579432648180116141976786446265238778142136261259269394432050774125431856650594475734606411164252938743386598267536667711596720900813286764798732644108086828027238177832125225874909189252684196287119266980002379534576157098952103927274967689221762566006881592728538243388687434502791840024548827139360479648985101237702088346326360826471065872408678021131963051241995307817795632844790431917478954333297661307940495769368075750722657951545856062343471383402892237307832375512831829519760139216935484193250753976132371806589299340260582005800560870102602621465823463839765335233411300053385087450092948198367132361612274752344612398030428873402425687651855142911067229629813974252323979600642313224002778697613197694408465623927201679967958274637217054657800171632655631395132498021474196346238499329571176261392855738719412238408659811029942527844237056102083704870263246391855764108008989472323232970667854143266088140517326863026225560551118165606942575582612658749021142571719240836930440719092557507872905619633731174050733770756032707237002562817219436159531092972692656092974630443277565576200525274973710639677786363033420898521063563073706208071577747404470297755709743071303309103783741680865176706022686260299413092642302350356489978448346045348761239110750796824113184591820895800009934549189752322799408240296090237326929517788622820151166478398391570236070397329322448951202392933286766703740219170228230615305694376903839989675815810366404178304463772204944825004877546572961376346144317063912877721173115516922804791710559401883549398388462532413621275636940767352568084713791828432540121991512093158398997266748385499595788084277076728727271793883151757716922187926113423920708105609014674668260105002198305719550710675288519329355848689472709135662800751545603994247230717948322098957656030911099565804413650489975067984342448814189613261694641229442806735324184151110011452993561006546958019806164846526769500709846568238429513969310587354121211074619535895194429919357156175909261797477255397883272743078919742297373735592703536594380062444368622212679993077915439338089206033526353233773124686105917929469707147745132974756732553433271352847049217376243452942247295151135330433516782050963978269215806512242689114820037671231057094356056764609102756118884386387229981515922454470363818431887640275682204358140109564807575204497795954696874570865801077340707545859007364685213014173281254977097802284139217640220995103824190750399267454)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [251166266672552209239081785313902007265824802663922733771064688951220485029796416266344452,4529389938591578280423510511052432729011388803958165268229482326595780834586744099186972043403935549632478687696378763327,689579754231973120327103480778578327390844416905455478320275944234024675184272073801817078875322071103105704097061038,9913353851761654352623507684480198614648317013457645090790161807887001665155289835511900119603544,11419337388782131768570388366828925458493217125,24544275313399396822710252480321696492756492743874231094595909506703995278074005132949204032179401858688295557349132118104575]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 12033123379079915252874288135089678002111560782345973596892835082840181006021062135835595101218948165694892123731531677629634529070095841842846727598806314498286683024784677458566380684495615314469981218288578086833841906753352473430418166958500842787609407052831264821178808724721084291584198767428279426999564753606192517586236382172073309571253821329186072897111347192287996835414283908840449757380178412037431374202359359262575293605584814319879419485202264213176197393679974140752579836127990627376655861605988710527719883813646490481193227157394160786509497767942928542724896971663381676005400562563149643229206733210387586500228467942206461960445072680480345649098537337173801208177771381709666004691074162680036805226404328874829802617007464316408579060212329309022782340872818174954529701035690683586964691953259501182078004150907534215674743554536686238344307460807385931840677991520323754611898898233735476662862949898516021592985226790644839963478042283810160784283669720534577273703088027460595684869646715637637603297472525038263424954280294197168868583260504740418283146428581181841183310720336968479225346290306285789386904667664726732203835954882307929266182866204831431663678245301961327934815904476849796068129239806828703015632896932705445366309687004679668232820979573058724619985892114847505242133680660547705636228388293179594673266744233486539459954278992713203779941600481001975018414188251728108212554343698565882662157721116072637105343497255828555516120175899548887657795632846808975467027800006683753940088205918217526726463769376279041818685436459594607610779952299375405292238069098273945670440082248834303714351179357827910219914327297861871411539676048084064884627156072849754919959378824886239959456573239429159158872912669158432836724764801254922889641327843514387008063850610192375147950610922537148474334178170046876543333042481213842578308913345809961131852785137214129425080253303870482151177753346554924472519609177004558810510026040380455482655605536335066144846317925422027704241499743155999719705117283455062712273768112356096179786088355727524329174906055379532169143158198926554158633200533158481542404136534490580091634224862762442615486459864851996996850358459549389641494206365624549855934441255282154360996219939524269335054123127249186668279684262438012109773614981377627884272032977695228949656599013427639137252876479261004260598022038766990963982981975995361758276583685903652927940519297208005591745181343730214015233437535555210966321046845578692881377989037055074296385876851945274801902154656347685304467394406078187619435188788512006508569623118240465999171024867919567917977208646612086379202813425078255919717143804168560452339928538535125273215780166618656774713549205317827350348037287487006069698)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [180786690857339584503274565343962733071,9913353851761654352623507684480198614648317013457645090790161807886942241610829807280806726572703,5376690679688465039665617322881740099409132522117035741453276392028851590192922521549347167306262045680829890305640733695]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 663451712639849749080523476717885209558346759835337788033880171382658970158051882693133579977428291669391309297357495888907789747198760856288743891841023413172035838194064842000715186893822527118515466769974016731002648007161232087337167361726100564163834814786306332044664482613386980514163313964937921142697148522272470352728271802634301660991539742702810608616023594435017140240786316140034554402036560899826922764105010156577976470859120428879565141825764323336087783999364639645917829697452698654789682630048738428276359032015100480893825052368326825487546987606927553380479937086316340303671027576108989390906823398973022986352985739572188852769944338767735921975407721764636484337511591854280290810246813113426886052840887906355258112591681343579978341154915565812932246477838760588253189731234048307229230145698741167435648974892170753192739850306249902128823255737451715624015756246913713492487078967120555027944522345532307094587947250444946761108824935675960319366879425568433747966584282982702520178751893214892758897946204445089825384076877690678912457937567311252015928872863175010581404279516947305962380249082236165938442751787171322112235611576570094633712151734759178724776636446949713365462712567860071797829041017410265551283481035467889374800402139013173164986059071908509021228192641175865446456148910940488714300654274027559272050438809148268892480750707873063307760413626081618492009185380386780951052696632324139332022278727407985670119364418228070525634635441124478577255155819836795087815147869887835077306751205896291267935424427561500088223938308165770420194431850983138286308180277347468532300039072092871718288438835739413582613473682018086983886582526736647947006541986191907949544933151691537492377840575447051517515050014037172835400317986078104879216415153792289286391014205284881989376421951801402925205414187016266499154670931429092183649326733188780197074272976417271802866317578472968866518858953868179372306060235729100038540354271751742395227690643429933445914133743024248523032749145638829089014551889182735096996244700487838422833721763435638896627069523640142251787142210507558214792456886061158230781344479873650532871632599282593219528427169285892394736035021826383940596601443420625831036945714293052002810136938707363279609613492540316346381892264732072320577797542341362967553621240160311914666452454592475209445664592961946071524493868685123793584890827714550069783319174340996808609128405515774697905558260637098937005747213316617303740500237489797612548526680586388318361116619449379472028551241274343385350377413680134163793756119533555493669787297417191513625081488248809869767063304324308617380267852201560655332109344237799764042644841096253866737948237943607564822058596363749726476755980341741565)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [38332820853848377894456414327087567079661684891673960405161932965564126554974000197172389661950458727541415975945,4679299420635788317194386514537056528279014269003168994770747058589148661888818911928132661187770702006164490,38332820853848377894456414327087567079661684891673960405161932965564126554978652738586169819360258152303708707851,4679299420635788317194386514537056528279014269003168994770743770210464667355630281635966632302884139892317196,3644632099622890358545768160271,169496772654142690473770691678209317904,223313615651038524262341222042971281544992600475879292251256415951917244478277343083502641,447628466847568779445480528354078213791512286851922060579388365908,883687174537688380616547361731776097611937291244820724366769757269,4446988934242293590981405941053,14986323062073815798311684236632884886829740254054695419414385627519597462558597966452480844864835,40891863459700450932555125316394310,11010211311182711262594633828085362899635614750996121001290,1829385139413307590754559057384718484502031851472440336455722585237076350608537608340969627013,8238818232178894949334632423810171615624498625451474972368101087037127404096103155542667556726750296544484822,20398325932017296960998695338741152883280743027351312985465212569055596963741985514497882741631318801590615408230346864036181427343171071]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 2913674330588395040044296315969547897925623240285607952144335020475818834098105353953993823208025357734873513405019198811361305599623599509788246599270770462993074916078612787469425517876123318546865488488997629701954472975659075242909263655948960923182889833637700894127455251156454298832518565256342900338221224145876294901454684078240369183777416226005059992422603949882590384378168206946442766415732663581061899743021275003492108440646761801992844010479484980452765091925977976408987704277681634274719799361041487334629405077691453079369684327084578227393745627289368843226229928814563672814143246318362740745270782340089823749218018072484217210834455270824278088778579333150687500092357808644690538316047275920008794983082661503613630481849401979924863689553764457542711641341539330245047951092952131691624687476091246852528087094038450616811165227175007310377081441261732658784319448738448614966558106698202873964053912020919790900159234615094939677593838695740544141072399987685140217027822887143466609063425326057267305536233210039661907258041229040280298781144954655790298213909850592456924075231786454814169908683543478399663136812750282224986749216071279313618568947891769090778211705903186982898132537504113789192011005072310014592199842731147648952103583667701768781858755242601074164628937058191250887713436055862383514591850641480477380430535929721897639614126300846434067813829113436634503815671305062545396443353117779524811684712730387509129465843365985326924192940738454201316977123537415911096896679317453969157707286966896828147505291826319127954356580462914481094336971432150746870085043049372420389117838128904948129634386907346088997075751089462522333075230107360491435987356380079312352549352937541175061203932163145983501006719072012898501042250927530912029532299428383834705026605627128247765099472285625058979274247396587451556109134248244025345941481714737041760966308826633955336668444941972530280002410895765727246639144311889639688755623464866198525873434506937602220097495593776996315402184229090347180410186084998563629532945806394841844754066280129510162848127182471263044582416923297547587894314693552398696460139371329066858131497210171214903124265697520993516754893623316768418642634886867686908742298852832335187628678119053360599911034751077537026915896340971463279936124763403607182701287052878966397796733745434541562851993306125546859558539662855961971880471615817513902712893661610786000469304374474283648852188889512242934358309307325905475390466723905525767737015729536687914639816607442101569486807972455578797221835616116700685870119856266139538644704275280622951336764563473016132105481881439041151889186360340236736601144438859340252195817349240753096174061326526658463971137053367623788274573424829700404502170746495390258802623326471530990304683922826874479534619313648316094825828507434643469628807909005952049538266978586835705796)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [126832664939087098280038975478617287614909594275308868978496897821512043462494484533714684]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 253 s7 7680 (Replay.Compact.unpack 253 7680 13697791125448560748434999594181820842661160817556847653655502780810504357509118450830873800188021354954544761471557568543207272671384903492348066529110776400988424367693810850954421627862384729104182605519168671004490515410199308126440333981831260263116556727134140763452170657750919118724298016132816966848348465271260931829253672758906735933766301586756981904941821373077581641438329040106028920413260189109473626402041637404985338485040381491731109604352063282014583416107125417307512177009607349788275975493163303867286854128048493018582856583499268072632993388510858122172826742405088239279323590951133754824326461760131023983359685340312804754446662637223300530156738965424556887159202322791334170288164654085089219090560383553776211758892463063157129741267534393344848513316450621001207609366195509227716230029576896838890578168996020028594666114822112664712890024024640720956509355515558544212851437110956386082399625852025334608974869951397278532337929769747830049113836198242335325723220288672244380045892237710806061337491018338791182572990006843998804232759548763141210530003874488067671528947831673563249339843125787968152666839753111876609910211333832679281004256074399606610813750049662505772939117654553252381622928296125396892966274483348646783976956660850657253099146546434862718577956347560924904365825344639254475690170630003347516126949441)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 62419173374090228279591607462156269398460707989686527281073054282719678431240 := by
  have h := step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))) 7932
  rw [show get s8 7932 = 62419173374090228279591607462156269398460707989686527281073054282719678431240 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 62419173374090228279591607462156269398460707989686527281073054282719678431240)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b22 : f 22 = true)
    (b38 : f 38 = true)
    (b39 : f 39 = true)
    (b49 : f 49 = true)
    (b60 : f 60 = false)
    (b61 : f 61 = true)
    (b62 : f 62 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b80 : f 80 = false)
    (b86 : f 86 = true)
    (b91 : f 91 = true)
    (b96 : f 96 = true)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b124 : f 124 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 256 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 62419173374090228279591607462156269398460707989686527281073054282719678431240 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (62419173374090228279591607462156269398460707989686527281073054282719678431240 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=45 ∨ z.val=77 ∨ z.val=79 ∨ z.val=99 ∨ z.val=120 ∨ z.val=123 ∨ z.val=125 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=160 ∨ z.val=173 ∨ z.val=183 ∨ z.val=193 ∨ z.val=225 ∨ z.val=227 ∨ z.val=249 ∨ z.val=251 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b22,b38,b39,b49,b60,b61,b62,b65,b76,b77,b80,b86,b91,b96,b112,b113,b124,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1.H4 := by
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
    exact eq.mpr (j4.mpr trivial)
  have b39 : total t p u 39 = true := by
    have eq : total t p u 39 = true ↔ (∃ i, q i = (fun h : Fin 6 => (38 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 38 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 38 (by decide)]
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
  have b80 : total t p u 80 = false := by
    have eq : total t p u 80 = true ↔ (∃ i, q i = (fun h : Fin 6 => (15 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 15 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 15 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j9.mp (eq.mp z))
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
  have b91 : total t p u 91 = true := by
    have eq : total t p u 91 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact eq.mpr (j8.mpr trivial)
  have b96 : total t p u 96 = true := by
    have eq : total t p u 96 = true ↔ (∃ i, q i = (fun h : Fin 6 => (31 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 31 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 31 (by decide)]
    exact eq.mpr (j10.mpr trivial)
  have b112 : total t p u 112 = true := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j3.mpr trivial)
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b124 : total t p u 124 = true := by
    have eq : total t p u 124 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact eq.mpr (j6.mpr trivial)
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = true := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact eq.mpr (j0.mpr trivial)
  exact block27 (total t p u) result b1 b9 b13 b22 b38 b39 b49 b60 b61 b62 b65 b76 b77 b80 b86 b91 b96 b112 b113 b124 b125 b127
