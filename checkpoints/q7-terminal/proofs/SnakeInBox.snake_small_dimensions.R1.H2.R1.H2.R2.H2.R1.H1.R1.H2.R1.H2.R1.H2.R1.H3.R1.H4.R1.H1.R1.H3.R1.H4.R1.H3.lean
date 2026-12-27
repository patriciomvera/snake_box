import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4309251) (.fork (leaf 4342019) (leaf 4366867))))) (.fork (.fork (.fork (leaf 4374787) (leaf 4399639)) (.fork (leaf 643768717489364360317315907589) (leaf 4243717))) (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 39034206347267) (leaf 648721082183211673325238550535)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4210951) (leaf 4276487)) (.fork (leaf 4342023) (leaf 4374791))) (.fork (.fork (leaf 13745036271623) (leaf 40133315338247)) (.fork (leaf 40133852209159) (.fork (leaf 13745036271621) (leaf 40133315338245))))) (.fork (.fork (.fork (leaf 40133852209157) (leaf 40133852274697)) (.fork (leaf 18143619719177) (leaf 14844279480323))) (.fork (.fork (leaf 14844413698051) (leaf 41233498071043)) (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 17043571204103)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 25840603766799) (leaf 43432789811215))) (.fork (.fork (leaf 43433863553039) (leaf 668530540958600925356459376646)) (.fork (leaf 44535522664463) (.fork (leaf 4210959) (leaf 18143082831885))))) (.fork (.fork (.fork (leaf 44531361898509) (leaf 673482905652448238364382035976)) (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364))) (.fork (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)) (.fork (leaf 673482904471784551806394269704) (.fork (leaf 673463561658670717739598970888) (leaf 4227345)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 40] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (leaf 4342033))) (.fork (.fork (leaf 4374801) (leaf 46731190542357)) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093))))) (.fork (.fork (.fork (leaf 46732801122309) (leaf 683387635040142859982180859908)) (.fork (leaf 31339638366229) (.fork (leaf 4342037) (leaf 17044108140551)))) (.fork (.fork (leaf 30238650343447) (leaf 47830836387863)) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 47832446984199) (leaf 31339772583959)) (.fork (leaf 65426780774423) (leaf 48929945346069))) (.fork (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568)) (.fork (leaf 693292364427837482149534138376) (.fork (leaf 693292364427837485998026178580) (leaf 693292364427729395758477246472))))) (.fork (.fork (.fork (leaf 693292363247137775041065943048) (leaf 35737953378329)) (.fork (leaf 4227353) (leaf 4260121))) (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4342041) (.fork (leaf 4374809) (leaf 85214231765019)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [3, 27, 43] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 44] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 85218258313243) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (leaf 4292891))) (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 51129237069845) (.fork (leaf 703197093815532109814848192524) (leaf 4342045))))) (.fork (.fork (.fork (leaf 17044242358287) (leaf 34636696870927)) (.fork (leaf 52228882915343) (leaf 18144022437905))) (.fork (.fork (leaf 35736342749209) (leaf 35736342749201)) (.fork (leaf 18143888220177) (.fork (leaf 35736342732825) (leaf 35736342732817)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35736342700049) (leaf 54428443107331)) (.fork (leaf 54429248413699) (leaf 29140078338053))) (.fork (.fork (leaf 55528894341157) (leaf 55528357404677)) (.fork (leaf 30239724199943) (.fork (leaf 727958917284660587363893002246) (leaf 4358439))))) (.fork (.fork (.fork (leaf 32438747504683) (leaf 58827026571307)) (.fork (leaf 95111044505643) (leaf 95110776053797))) (.fork (.fork (leaf 95111849812011) (leaf 95110776053773)) (.fork (leaf 95115071037483) (.fork (leaf 95111044505613) (leaf 95115071070253)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 2, 50] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 3, 51, 83] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95111849812005) (leaf 95110776004621)) (.fork (leaf 95111849811981) (leaf 95115071037453))) (.fork (.fork (leaf 61027123585063) (leaf 61027123585039)) (.fork (leaf 96214717030447) (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766))))) (.fork (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)) (.fork (leaf 747768376060085868192602603558) (.fork (leaf 747768374289135386171611070478) (leaf 4210991)))) (.fork (.fork (leaf 4358447) (leaf 4374831)) (.fork (leaf 35737416622125) (.fork (leaf 26941189365777) (leaf 62125695688749)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35737416605713) (leaf 62126769446957)) (.fork (leaf 62125695672337) (leaf 32439284441139))) (.fork (.fork (leaf 63225610018867) (leaf 98409982107699)) (.fork (leaf 98410250559539) (.fork (leaf 757673105447744466510940487698) (leaf 31339772813363))))) (.fork (.fork (.fork (leaf 4358451) (leaf 762625470141591779518863147028)) (.fork (leaf 762625470141591777869394378772) (leaf 762625470141573763470884896788))) (.fork (.fork (leaf 762625470141591779518863261716) (leaf 4243765)) (.fork (leaf 4358453) (.fork (leaf 767577834835439090877182820374) (leaf 767577834835439091427274178582)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 89] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 35738356228151)) (.fork (leaf 4210999) (leaf 35737953558581))) (.fork (.fork (leaf 31339772813337) (leaf 35737953558553)) (.fork (leaf 35737953542169) (.fork (leaf 35737953443865) (leaf 772530199529286403885239795752))))) (.fork (.fork (.fork (leaf 4276537) (leaf 67623924949019)) (.fork (leaf 35738221977645) (leaf 68723839311917))) (.fork (.fork (leaf 68723570810925) (leaf 68723570745373)) (.fork (leaf 35738356244527) (.fork (leaf 35738356211759) (leaf 35738356146207)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32, 20, 60, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 4358463)) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129070137081888))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929))))) (.fork (.fork (.fork (leaf 4325697) (leaf 4358465)) (.fork (leaf 4374849) (leaf 4399639))) (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 55531042054213)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 46734143692805) (leaf 802244386511814693860875452420)) (.fork (leaf 48933972287557) (leaf 4227397))) (.fork (.fork (leaf 4243781) (leaf 4342085)) (.fork (leaf 4391237) (.fork (leaf 47834058006599) (leaf 43435608825863))))) (.fork (.fork (.fork (leaf 56630687899719) (leaf 47833655336967)) (.fork (leaf 56629748359175) (.fork (leaf 807196751205662006868798095366) (leaf 48934106505287)))) (.fork (.fork (leaf 4391239) (leaf 57730333745223)) (.fork (leaf 812149115899509319876720754696) (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 38, 42, 50, 2, 98] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 44, 52] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208)) (.fork (leaf 62129454063689) (leaf 4227401))) (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4391241))))) (.fork (.fork (.fork (leaf 817101480593356629586108497930) (leaf 4211019)) (.fork (leaf 4342091) (leaf 4391243))) (.fork (.fork (leaf 61028197523471) (leaf 827006209981051255601953816590)) (.fork (leaf 827006209980988204657079271438) (.fork (leaf 827006209390692394298373619726) (leaf 62129856716879)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [35, 55, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4211023) (leaf 4260175)) (.fork (leaf 4391247) (leaf 62127843434569))) (.fork (.fork (leaf 44535523123217) (leaf 62127843434513)) (.fork (leaf 62127843385361) (.fork (leaf 836910939368709853920291733522) (leaf 4325715))))) (.fork (.fork (.fork (leaf 51132995625029) (leaf 64327135158341)) (.fork (leaf 46734814781461) (.fork (leaf 117103693176853) (leaf 841863304062557166928214392852)))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 47834326425623)) (.fork (leaf 846815668756377456688769843222) (.fork (leaf 846815667870933741150711365654) (leaf 846815668756404478836625522758)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 34, 58] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 34, 10] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [34, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 35, 11] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 48934106603593) (leaf 48934106603545)) (.fork (leaf 48934106505241) (leaf 48933972287513))) (.fork (.fork (leaf 67626206978075) (leaf 52232909840411)) (.fork (leaf 67626072694811) (.fork (leaf 68725718556701) (leaf 861672761804897222335639683100))))) (.fork (.fork (.fork (leaf 4342109) (leaf 866625127531766708720460546078)) (.fork (leaf 4211039) (leaf 4366867))) (.fork (.fork (leaf 124801751228515) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 63, 15, 111] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4391267) (leaf 881482221023039860632889884708))) (.fork (.fork (leaf 4243813) (leaf 4391269)) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 62129454243913))))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 62129453998121)) (.fork (leaf 67627415068771) (.fork (leaf 62129722712109) (leaf 68727060930605)))) (.fork (.fork (leaf 68726792429613) (leaf 62129856929871)) (.fork (leaf 62129856929839) (.fork (leaf 62129856897103) (leaf 62129856897071)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 69826572574767)) (.fork (leaf 62129856700463) (leaf 906244044492244896076461097006))) (.fork (.fork (leaf 4211055) (leaf 4260207)) (.fork (leaf 70926084202601) (.fork (leaf 70926084186193) (leaf 70926084153425))))) (.fork (.fork (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210184163819568)) (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176))) (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4334095)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 55 [53, 51, 63, 39, 23, 119] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358513) (leaf 4391281)) (.fork (leaf 67627817787491) (leaf 65428660183091))) (.fork (.fork (leaf 67627683438675) (leaf 67627683438643)) (.fork (leaf 68727329415253) (.fork (leaf 68727329300565) (leaf 68727329300533))))) (.fork (.fork (.fork (leaf 68727329169461) (leaf 926053502972490749277473914966)) (.fork (leaf 4211063) (leaf 4358519))) (.fork (.fork (leaf 4301323) (leaf 69827377979507)) (.fork (leaf 69827377979499) (.fork (leaf 69827377979483) (leaf 69827377979451)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 25] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 51, 43, 123] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 4 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68727732068443) (leaf 68727732068411)) (.fork (leaf 137997098901619) (leaf 68727732002907))) (.fork (.fork (leaf 68727732002875) (leaf 137997098901611)) (.fork (leaf 137997098901595) (.fork (leaf 137997098901563) (leaf 940910596906454227163330347068))))) (.fork (.fork (.fork (leaf 4243837) (leaf 4268551)) (.fork (leaf 4325757) (leaf 4235779))) (.fork (.fork (leaf 70927023841393) (leaf 70926889525313)) (.fork (leaf 74225961426947) (.fork (leaf 89619124215811) (leaf 107211310260227)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 81, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 97, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 89619258433539) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (leaf 4432411))) (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4538755))))) (.fork (.fork (.fork (leaf 4571523) (leaf 77524764762243)) (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971)))) (.fork (.fork (leaf 108311895646339) (leaf 960700713901814876047806603268)) (.fork (leaf 4473221) (.fork (leaf 78624276406403) (leaf 91818415939715)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 70] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 82] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 109410601984131) (leaf 91818818592899)) (.fork (leaf 109411004637315) (leaf 109412615250051))) (.fork (.fork (leaf 92918464454791) (leaf 110512261111943)) (.fork (leaf 92918464454789) (.fork (leaf 110512261111941) (leaf 110512261177481))))) (.fork (.fork (.fork (leaf 970605442699177659059233914888) (leaf 128106594902153)) (.fork (leaf 4456841) (leaf 4473225))) (.fork (.fork (leaf 4505993) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 112711552868493) (leaf 112711552835717)) (.fork (leaf 112711552966797) (leaf 113809185431687))) (.fork (.fork (leaf 113811198697607) (leaf 985462536780692576485103419406)) (.fork (leaf 985452865374135659451705769998) (.fork (leaf 131405532487823) (leaf 4407695))))) (.fork (.fork (.fork (leaf 4456847) (leaf 4505999)) (.fork (leaf 4571535) (leaf 990414902064898750246649168008))) (.fork (.fork (leaf 123709085196433) (leaf 4424081)) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4538769) (leaf 4571537)) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 99516339626117) (.fork (leaf 117108525670533) (leaf 1000319630567095617528907464724))))) (.fork (.fork (.fork (leaf 4424085) (leaf 4473237)) (.fork (leaf 4522389) (leaf 1005271996146377638875499642902))) (.fork (.fork (leaf 4407703) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 66, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 66, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 67, 91, 107, 11] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4571547) (leaf 88521223397525))) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 4440477)) (.fork (leaf 4538781) (.fork (leaf 122608365592731) (leaf 1025081454921766890906921844766))))) (.fork (.fork (.fork (leaf 4407711) (leaf 123705863954577)) (.fork (leaf 123708011454623) (.fork (leaf 123705863938193) (leaf 123708011454621)))) (.fork (.fork (leaf 123708011454609) (leaf 123708011454497)) (.fork (leaf 141302345244833) (.fork (leaf 124805644050563) (leaf 124805778268291)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [96, 112, 16] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 99517413531813) (leaf 95119098552453))) (.fork (.fork (leaf 125905692598437) (leaf 100617059377319)) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719))))) (.fork (.fork (.fork (leaf 127005875314855) (leaf 127004935774343)) (.fork (leaf 127005875364007) (leaf 1044890913106887354177939357734))) (.fork (.fork (leaf 101717107876007) (leaf 4407719)) (.fork (leaf 4456871) (.fork (leaf 4473255) (leaf 4506023)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 92919941079177) (leaf 128104447402121)) (.fork (leaf 128104447385737) (leaf 128105521160329))) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792)) (.fork (leaf 1049843277800703140339202981928) (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168))))) (.fork (.fork (.fork (leaf 1049828770395719859609753681960) (leaf 136904835539113)) (.fork (leaf 4424105) (leaf 4456873))) (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4555177) (.fork (leaf 4571561) (leaf 102816082665643)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [82, 68, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [84, 92, 116, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 129204361732267) (leaf 1054795642494563965795006758954)) (.fork (leaf 4506027) (leaf 97318390292525))) (.fork (.fork (leaf 95119232770093) (leaf 103915460059181)) (.fork (leaf 95119232573485) (.fork (leaf 130303739125805) (leaf 97318390243373))))) (.fork (.fork (.fork (leaf 103915728511021) (leaf 97318390046765)) (.fork (leaf 130304007577645) (leaf 103915460010029))) (.fork (.fork (leaf 95118829920301) (leaf 130303739076653)) (.fork (leaf 103915459813421) (.fork (leaf 130304812884013) (leaf 130303738880045)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 4424109)) (.fork (leaf 4506029) (leaf 131403384971431))) (.fork (.fork (leaf 105015105871919) (leaf 131403384938639)) (.fork (leaf 96218475782191) (.fork (leaf 131403384938543) (leaf 1064700371882245078263190896686))))) (.fork (.fork (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)) (.fork (leaf 1064700371365736244199323451438) (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)))) (.fork (.fork (leaf 1064700371882249584611865968782) (leaf 140203773124783)) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4506031)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 119] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [87, 95, 119, 127] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4571567) (leaf 97318524526761)) (.fork (leaf 106114751783085) (leaf 106114751766697))) (.fork (.fork (leaf 97318390276241) (leaf 106114751766673)) (.fork (leaf 133602945179827) (.fork (leaf 1074605100974805312646807699506) (leaf 1074605100974805313197704495250))))) (.fork (.fork (.fork (leaf 4407731) (leaf 4571571)) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465521065160616904392756))) (.fork (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)) (.fork (leaf 1079557465668652625655670014100) (.fork (leaf 136905640845493) (leaf 4424117)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93, 81, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 1084509830362490931463398277174)) (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542))) (.fork (.fork (leaf 106115288719541) (leaf 101717107974313)) (.fork (leaf 136901614297269) (.fork (leaf 106115288719529) (leaf 136902151184567))))) (.fork (.fork (.fork (leaf 136901614297257) (leaf 106115288703145)) (.fork (leaf 136902151184565) (.fork (leaf 136901614280873) (leaf 136902151184553)))) (.fork (.fork (leaf 105015911276699) (leaf 138001528610971)) (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 106115557187757)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 89, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106115557138605) (leaf 106115557073053)) (.fork (leaf 139101174472877) (leaf 106115691405495))) (.fork (.fork (leaf 140200686117051) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 140200686117039))))) (.fork (.fork (.fork (leaf 140200686117023) (leaf 140200551866551)) (.fork (leaf 140200551833775) (leaf 140200551833759))) (.fork (.fork (leaf 141304358510783) (leaf 106115557171361)) (.fork (leaf 1109271653573446052925511303232) (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 80] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760)) (.fork (leaf 1109252612881106658073752371264) (leaf 4424129))) (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4571585))))) (.fork (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451)))) (.fork (.fork (leaf 117111747289221) (leaf 1119166712108022117865006071876)) (.fork (leaf 121510330736837) (.fork (leaf 4424133) (leaf 4473285)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4587973) (leaf 127008023109831)) (.fork (leaf 1124119076801860423673539772486) (leaf 1124114240803434059977488121926))) (.fork (.fork (leaf 4407751) (leaf 4473287)) (.fork (leaf 4506055) (.fork (leaf 4587975) (leaf 128107668906183))))) (.fork (.fork (.fork (leaf 120410416455883) (leaf 129206509478091)) (.fork (leaf 1134023806189564056888371396682) (leaf 114912858317003))) (.fork (.fork (leaf 4407755) (leaf 4506059)) (.fork (leaf 4587979) (.fork (leaf 130306960629963) (leaf 121509793849485)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 115] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 118] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 70] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860)) (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076))) (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948)) (.fork (leaf 123709890896077) (.fork (leaf 4424141) (leaf 4440525))))) (.fork (.fork (.fork (leaf 4489677) (leaf 4587981)) (.fork (leaf 131406606491851) (leaf 1143928535577245169356555534414))) (.fork (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806)) (.fork (leaf 1143928535060736335292688089166) (.fork (leaf 1143923699357457876775989264462) (leaf 1143928535577249675705230868558)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 119] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123710025113807) (leaf 140203773386959)) (.fork (leaf 4407759) (leaf 4456911))) (.fork (.fork (leaf 4506063) (leaf 4587983)) (.fork (leaf 123709085573325) (.fork (leaf 123709085573321) (leaf 123709085573265))))) (.fork (.fork (.fork (leaf 123709085556937) (leaf 123709085556881)) (.fork (leaf 1153833264669796396540917596242) (leaf 4407763))) (.fork (.fork (leaf 134705007206611) (leaf 1158785629363652716748094996564)) (.fork (leaf 136905641107669) (.fork (leaf 4440533) (leaf 4473301)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 111, 119, 127] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 122] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568221270) (leaf 1163737994057491022557568614486)) (.fork (leaf 136905775325399) (leaf 4407767))) (.fork (.fork (leaf 123709622509781) (leaf 136903762043093)) (.fork (leaf 136904298930391) (.fork (leaf 136904298930389) (leaf 136904298930377))))) (.fork (.fork (.fork (leaf 136904298930265) (leaf 1168690358493065901385463300184)) (.fork (leaf 141303956119769) (.fork (leaf 4456921) (leaf 122610379350171)))) (.fork (.fork (leaf 121510733439131) (leaf 121510733373595)) (.fork (leaf 138003542139035) (.fork (leaf 122610245001371) (leaf 138003407790235)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 44] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100, 124, 76, 44] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 105, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123709890978005) (leaf 123709890977997)) (.fork (leaf 123709890928845) (leaf 139103322218701))) (.fork (.fork (leaf 123709890863261) (leaf 123710025195735)) (.fork (leaf 123710025195727) (.fork (leaf 140202833862875) (leaf 123710025162959))))) (.fork (.fork (.fork (leaf 140202833862871) (leaf 140202833862863)) (.fork (leaf 140202833862815) (leaf 140202699612367))) (.fork (.fork (leaf 140202699579599) (leaf 123710025212121)) (.fork (leaf 123710025212065) (.fork (leaf 123710025179345) (leaf 123710025179297)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 103, 127] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 80] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 80] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123709890961569) (leaf 123709622460577)) (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952))) (.fork (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416)) (.fork (leaf 1188499817268455153417691201632) (.fork (leaf 4424161) (leaf 4456929))))) (.fork (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (leaf 4563499))) (.fork (.fork (leaf 4588001) (leaf 127008962797667)) (.fork (leaf 129207986053219) (.fork (leaf 129208120270947) (leaf 133606166782051)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [108, 104, 80] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 127008828317795) (leaf 127008828055651)) (.fork (leaf 133606435217507) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235))))) (.fork (.fork (.fork (leaf 4588003) (leaf 130307766132963)) (.fork (leaf 128108474425541) (leaf 134706081079523))) (.fork (.fork (leaf 134705544192197) (leaf 128108608643271)) (.fork (leaf 128108608643239) (.fork (leaf 131407143526567) (leaf 135805190037671)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 122] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 127008828350631) (leaf 1203352075904991068102371623014)) (.fork (leaf 4588007) (leaf 136904835915945))) (.fork (.fork (leaf 136904835899561) (leaf 136905372803241)) (.fork (leaf 136904835670185) (.fork (leaf 1208304440598833875863278780520) (leaf 4588009))))) (.fork (.fork (.fork (leaf 138004750229731) (leaf 131407411962059)) (.fork (leaf 138004481728715) (.fork (leaf 129207851638955) (leaf 130307900154029)))) (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 140203773485263) (.fork (leaf 140203773485231) (leaf 140203773452495)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 101, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 127, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 127, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 103] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140203773452463) (leaf 140203773255855)) (.fork (leaf 1223157303181730225354450518126) (leaf 4407791))) (.fork (.fork (leaf 4530727) (leaf 135806129692899)) (.fork (leaf 138005152948451) (.fork (leaf 134706483716307) (leaf 134706483716275))))) (.fork (.fork (.fork (leaf 138005287166179) (leaf 138005018599603)) (.fork (leaf 136905641320661) (leaf 136905641320629))) (.fork (.fork (leaf 136905641205973) (leaf 136905641205941)) (.fork (leaf 136905641074869) (.fork (leaf 1238016210652010589123188785268) (leaf 1238016210762704572061983604852)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 103, 87, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 114, 106, 90, 58] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4424181) (leaf 4473333)) (.fork (leaf 4588021) (leaf 140204444672243))) (.fork (.fork (leaf 136905775538359) (leaf 140204444672231)) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440055))))) (.fork (.fork (.fork (leaf 140204310323383) (leaf 141304358969591)) (.fork (leaf 136905775554777) (leaf 136905775456473))) (.fork (.fork (leaf 136905775325369) (leaf 136905641238745)) (.fork (leaf 1247920940039696207939779362936) (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [123, 124, 127, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 108, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 108] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)) (.fork (leaf 1247920940039705221737177874552) (leaf 4424185))) (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4497955) (.fork (leaf 4522489) (leaf 4588025))))) (.fork (.fork (.fork (leaf 140204713140347) (leaf 140204578857179)) (.fork (leaf 140204578857147) (leaf 140204578857083))) (.fork (.fork (leaf 140204578791643) (leaf 140204578791611)) (.fork (leaf 140204578791547) (.fork (leaf 140204578660475) (leaf 140204578398331)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4465183) (leaf 140204578889967)) (.fork (leaf 140204578889919) (leaf 140204578824383))) (.fork (.fork (leaf 140204578693311) (leaf 140204310388959)) (.fork (leaf 140204310388927) (.fork (leaf 140204310257855) (leaf 1262776220732490710621275799678))))) (.fork (.fork (.fork (leaf 4407807) (leaf 4432411)) (.fork (leaf 4588031) (.fork (leaf 141304358969569) (leaf 141304358969537)))) (.fork (.fork (leaf 141304358772929) (leaf 141304224555201)) (.fork (leaf 141303956119745) (.fork (leaf 1089541) (leaf 1105927)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 119, 111] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 119, 95] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 111, 95] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)),⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1122313) (leaf 1155085)) (.fork (leaf 1171471) (leaf 1220629))) (.fork (.fork (leaf 1237015) (leaf 1286173)) (.fork (leaf 1302559) (.fork (leaf 1318945) (leaf 1351717))))) (.fork (.fork (.fork (leaf 1368103) (leaf 1384489)) (.fork (leaf 1400875) (leaf 1515577))) (.fork (.fork (leaf 1548349) (leaf 1564735)) (.fork (leaf 1581121) (.fork (leaf 1613893) (leaf 1630279)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 5 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 6 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 13 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 14 (by decide)),⟨(Wedge.Fifth.gone h fit 15 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 19 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 20 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 29 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 31 (by decide)),⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1646665) (leaf 1663051)) (.fork (leaf 1695823) (leaf 1712209))) (.fork (.fork (leaf 1728595) (leaf 1777753)) (.fork (leaf 1794139) (.fork (leaf 1810525) (leaf 1826911))))) (.fork (.fork (.fork (leaf 1876069) (leaf 1892455)) (.fork (leaf 1908841) (.fork (leaf 1925227) (leaf 1957999)))) (.fork (.fork (leaf 1974385) (leaf 1990771)) (.fork (leaf 2007157) (.fork (leaf 2023543) (leaf 2072701)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 35 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 38 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 40 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 44 (by decide)),⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 50 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 51 (by decide)),⟨(Wedge.Fifth.gone h fit 52 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 55 (by decide)),(Wedge.Fifth.gone h fit 56 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 57 (by decide)),⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2089087) (leaf 2105473)) (.fork (leaf 117107719839761) (leaf 137998441078801))) (.fork (.fork (leaf 99517546799151) (leaf 138000454344751)) (.fork (leaf 100617461096501) (.fork (leaf 138000991215671) (leaf 10200743947))))) (.fork (.fork (.fork (leaf 10201686040) (leaf 11678081070)) (.fork (leaf 12080734260) (leaf 12214951990))) (.fork (.fork (leaf 12885426187) (leaf 12886040640)) (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 13825064971)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 62 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 41 (by decide)),(uniqueC h sub rfl (by decide) 7 60 (by decide))⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 22 25 (by decide)),(uniqueC h sub rfl (by decide) 22 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 25 26 (by decide)),⟨(uniqueC h sub rfl (by decide) 26 60 (by decide)),(jointC h 4 0 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 1 11 0 (by decide)),(jointC h 4 1 22 0 (by decide))⟩,⟨(jointC h 4 1 25 0 (by decide)),(jointC h 4 1 26 0 (by decide))⟩⟩,⟨⟨(jointC h 4 0 31 0 (by decide)),(jointC h 4 1 31 0 (by decide))⟩,⟨(jointC h 4 0 37 0 (by decide)),⟨(jointC h 4 1 37 0 (by decide)),(jointC h 4 0 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13825564750) (leaf 14228217940)) (.fork (leaf 14362435670) (leaf 16643981323))) (.fork (.fork (leaf 16644137080) (leaf 10201751576)) (.fork (leaf 12080799796) (.fork (leaf 12215017526) (leaf 12886106176))))) (.fork (.fork (.fork (leaf 13691412556) (leaf 13825630286)) (.fork (leaf 14228283476) (.fork (leaf 14362501206) (leaf 16644202616)))) (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336)))))) :=
  ⟨⟨⟨⟨(jointC h 4 1 38 0 (by decide)),(jointC h 4 1 41 0 (by decide))⟩,⟨(jointC h 4 1 42 0 (by decide)),(jointC h 4 0 59 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 59 0 (by decide)),(jointC h 8 1 11 0 (by decide))⟩,⟨(jointC h 8 1 25 0 (by decide)),⟨(jointC h 8 1 26 0 (by decide)),(jointC h 8 1 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 8 1 37 0 (by decide)),(jointC h 8 1 38 0 (by decide))⟩,⟨(jointC h 8 1 41 0 (by decide)),⟨(jointC h 8 1 42 0 (by decide)),(jointC h 8 1 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 11 0 16 0 (by decide)),(jointC h 11 0 16 1 (by decide))⟩,⟨(jointC h 11 0 22 0 (by decide)),⟨(jointC h 11 0 25 0 (by decide)),(jointC h 11 0 26 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 105563317338136) (leaf 10201096216)) (.fork (leaf 13087473688) (leaf 112160387203096))) (.fork (.fork (leaf 113259898847256) (leaf 116558433779736)) (.fork (leaf 117657945423896) (.fork (leaf 136349643374616) (leaf 11677319203))))) (.fork (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12080930868) (leaf 12214255651))) (.fork (.fork (leaf 12215148598) (leaf 12885426211)) (.fork (leaf 12886237248) (.fork (leaf 13690830883) (leaf 13691543628)))))) :=
  ⟨⟨⟨⟨(jointC h 11 0 31 0 (by decide)),(jointC h 11 0 32 0 (by decide))⟩,⟨(jointC h 11 0 32 1 (by decide)),(jointC h 11 0 37 0 (by decide))⟩⟩,⟨⟨(jointC h 11 0 38 0 (by decide)),(jointC h 11 0 41 0 (by decide))⟩,⟨(jointC h 11 0 42 0 (by decide)),⟨(jointC h 11 0 59 0 (by decide)),(jointC h 16 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 16 1 22 0 (by decide)),(jointC h 16 0 25 0 (by decide))⟩,⟨(jointC h 16 1 25 0 (by decide)),(jointC h 16 0 26 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 26 0 (by decide)),(jointC h 16 0 31 0 (by decide))⟩,⟨(jointC h 16 1 31 0 (by decide)),⟨(jointC h 16 0 37 0 (by decide)),(jointC h 16 1 37 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13825064995) (leaf 13825761358)) (.fork (leaf 14228414548) (leaf 14362632278))) (.fork (.fork (leaf 16643981347) (leaf 98967723868206)) (.fork (leaf 100067235512366) (.fork (leaf 105564793733166) (leaf 11677491246))))) (.fork (.fork (.fork (leaf 13087653934) (leaf 112161863598126)) (.fork (leaf 113261375242286) (leaf 116559910174766))) (.fork (.fork (leaf 117659421818926) (leaf 136351119769646)) (.fork (leaf 100067638165556) (.fork (leaf 105565196386356) (leaf 12080144436)))))) :=
  ⟨⟨⟨⟨(jointC h 16 0 38 0 (by decide)),(jointC h 16 1 38 0 (by decide))⟩,⟨(jointC h 16 1 41 0 (by decide)),(jointC h 16 1 42 0 (by decide))⟩⟩,⟨⟨(jointC h 16 0 59 0 (by decide)),(jointC h 22 0 25 0 (by decide))⟩,⟨(jointC h 22 0 26 0 (by decide)),⟨(jointC h 22 0 31 0 (by decide)),(jointC h 22 0 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 22 0 32 1 (by decide)),(jointC h 22 0 37 0 (by decide))⟩,⟨(jointC h 22 0 38 0 (by decide)),(jointC h 22 0 41 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 42 0 (by decide)),(jointC h 22 0 59 0 (by decide))⟩,⟨(jointC h 25 0 26 0 (by decide)),⟨(jointC h 25 0 31 0 (by decide)),(jointC h 25 0 32 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13087703092) (leaf 112162266251316)) (.fork (leaf 113261777895476) (leaf 116560312827956))) (.fork (.fork (leaf 117659824472116) (leaf 136351522422836)) (.fork (leaf 105565330604086) (.fork (leaf 12214362166) (leaf 13087719478))))) (.fork (.fork (.fork (leaf 112162400469046) (leaf 113261912113206)) (.fork (leaf 116560447045686) (leaf 117659958689846))) (.fork (.fork (leaf 136351656640566) (leaf 12885450816)) (.fork (leaf 13087801408) (.fork (leaf 112163071557696) (leaf 113262583201856)))))) :=
  ⟨⟨⟨⟨(jointC h 25 0 32 1 (by decide)),(jointC h 25 0 37 0 (by decide))⟩,⟨(jointC h 25 0 38 0 (by decide)),(jointC h 25 0 41 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 42 0 (by decide)),(jointC h 25 0 59 0 (by decide))⟩,⟨(jointC h 26 0 31 0 (by decide)),⟨(jointC h 26 0 32 0 (by decide)),(jointC h 26 0 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 26 0 37 0 (by decide)),(jointC h 26 0 38 0 (by decide))⟩,⟨(jointC h 26 0 41 0 (by decide)),(jointC h 26 0 42 0 (by decide))⟩⟩,⟨⟨(jointC h 26 0 59 0 (by decide)),(jointC h 31 0 32 0 (by decide))⟩,⟨(jointC h 31 0 32 1 (by decide)),⟨(jointC h 31 0 37 0 (by decide)),(jointC h 31 0 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 116561118134336) (leaf 117660629778496)) (.fork (leaf 136352327729216) (leaf 13690830915))) (.fork (.fork (leaf 13691805772) (leaf 13825065027)) (.fork (leaf 13826023502) (.fork (leaf 14227767363) (leaf 14228676692))))) (.fork (.fork (.fork (leaf 14362001475) (leaf 14362894422)) (.fork (leaf 16643981379) (.fork (leaf 113263388508236) (leaf 116561923440716)))) (.fork (.fork (leaf 117661435084876) (leaf 136353133035596)) (.fork (leaf 116562057658446) (.fork (leaf 117661569302606) (leaf 136353267253326)))))) :=
  ⟨⟨⟨⟨(jointC h 31 0 41 0 (by decide)),(jointC h 31 0 42 0 (by decide))⟩,⟨(jointC h 31 0 59 0 (by decide)),(jointC h 32 0 37 0 (by decide))⟩⟩,⟨⟨(jointC h 32 1 37 0 (by decide)),(jointC h 32 0 38 0 (by decide))⟩,⟨(jointC h 32 1 38 0 (by decide)),⟨(jointC h 32 0 41 0 (by decide)),(jointC h 32 1 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 32 0 42 0 (by decide)),(jointC h 32 1 42 0 (by decide))⟩,⟨(jointC h 32 0 59 0 (by decide)),⟨(jointC h 37 0 38 0 (by decide)),(jointC h 37 0 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 37 0 42 0 (by decide)),(jointC h 37 0 59 0 (by decide))⟩,⟨(jointC h 38 0 41 0 (by decide)),⟨(jointC h 38 0 42 0 (by decide)),(jointC h 38 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 117661971955796) (leaf 136353669906516)) (.fork (leaf 136353804124246) (leaf 2236427))) (.fork (.fork (leaf 2236555) (leaf 2301963)) (.fork (leaf 2302091) (.fork (leaf 2482187) (leaf 2482315))))) (.fork (.fork (.fork (leaf 2629643) (leaf 2629771)) (.fork (leaf 2695179) (leaf 2695307))) (.fork (.fork (leaf 3022859) (leaf 3022987)) (.fork (leaf 3285003) (.fork (leaf 3285131) (leaf 3481611)))))) :=
  ⟨⟨⟨⟨(jointC h 41 0 42 0 (by decide)),(jointC h 41 0 59 0 (by decide))⟩,⟨(jointC h 42 0 59 0 (by decide)),(endpointC h 4 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 7 0 (by decide)),(endpointC h 4 0 11 0 (by decide))⟩,⟨(endpointC h 4 1 11 0 (by decide)),⟨(endpointC h 4 0 22 0 (by decide)),(endpointC h 4 1 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 0 31 0 (by decide)),(endpointC h 4 1 31 0 (by decide))⟩,⟨(endpointC h 4 0 35 0 (by decide)),(endpointC h 4 1 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 55 0 (by decide)),(endpointC h 4 1 55 0 (by decide))⟩,⟨(endpointC h 4 0 7 1 (by decide)),⟨(endpointC h 4 1 7 1 (by decide)),(endpointC h 4 0 19 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3481739) (leaf 3530891)) (.fork (leaf 3678219) (leaf 3678347))) (.fork (.fork (leaf 3776523) (leaf 3776651)) (.fork (leaf 3793035) (.fork (leaf 3940491) (leaf 4137099))))) (.fork (.fork (.fork (leaf 2236563) (leaf 2302099)) (.fork (leaf 2531475) (.fork (leaf 2547859) (leaf 2629779)))) (.fork (.fork (leaf 2695315) (leaf 3022995)) (.fork (leaf 3481747) (.fork (leaf 3580051) (leaf 3596435)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 19 1 (by decide)),(endpointC h 4 1 22 1 (by decide))⟩,⟨(endpointC h 4 0 31 1 (by decide)),(endpointC h 4 1 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 37 1 (by decide)),(endpointC h 4 1 37 1 (by decide))⟩,⟨(endpointC h 4 1 38 1 (by decide)),⟨(endpointC h 4 1 47 1 (by decide)),(endpointC h 4 1 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 7 0 (by decide)),(endpointC h 8 1 11 0 (by decide))⟩,⟨(endpointC h 8 1 25 0 (by decide)),⟨(endpointC h 8 1 26 0 (by decide)),(endpointC h 8 1 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 35 0 (by decide)),(endpointC h 8 1 55 0 (by decide))⟩,⟨(endpointC h 8 1 19 1 (by decide)),⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 8 1 26 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3678355) (leaf 3793043)) (.fork (leaf 3858579) (leaf 3940499))) (.fork (.fork (leaf 4137107) (leaf 18321965080)) (.fork (leaf 20335231000) (.fork (leaf 21543190552) (leaf 22080061464))))) (.fork (.fork (.fork (leaf 23019585560) (leaf 23959109656)) (.fork (leaf 24764416024) (leaf 25569722392))) (.fork (.fork (leaf 28522512408) (leaf 28925165592)) (.fork (leaf 29327818776) (.fork (leaf 30133125144) (leaf 30938431512)))))) :=
  ⟨⟨⟨⟨(endpointC h 8 1 31 1 (by decide)),(endpointC h 8 1 38 1 (by decide))⟩,⟨(endpointC h 8 1 42 1 (by decide)),(endpointC h 8 1 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 59 1 (by decide)),(endpointC h 11 0 7 0 (by decide))⟩,⟨(endpointC h 11 0 22 0 (by decide)),⟨(endpointC h 11 0 31 0 (by decide)),(endpointC h 11 0 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 11 0 42 0 (by decide)),(endpointC h 11 0 49 0 (by decide))⟩,⟨(endpointC h 11 0 55 0 (by decide)),(endpointC h 11 0 61 0 (by decide))⟩⟩,⟨⟨(endpointC h 11 0 19 1 (by decide)),(endpointC h 11 0 22 1 (by decide))⟩,⟨(endpointC h 11 0 25 1 (by decide)),⟨(endpointC h 11 0 31 1 (by decide)),(endpointC h 11 0 37 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 31072649240) (leaf 32280608792)) (.fork (leaf 33891221528) (leaf 34293874712))) (.fork (.fork (leaf 2236451) (leaf 2236579)) (.fork (leaf 2301987) (.fork (leaf 2302115) (leaf 2482211))))) (.fork (.fork (.fork (leaf 2629667) (leaf 2629795)) (.fork (leaf 2695203) (.fork (leaf 2695331) (leaf 3022883)))) (.fork (.fork (leaf 3285027) (leaf 3285155)) (.fork (leaf 3481635) (.fork (leaf 3481763) (leaf 3580067)))))) :=
  ⟨⟨⟨⟨(endpointC h 11 0 38 1 (by decide)),(endpointC h 11 0 47 1 (by decide))⟩,⟨(endpointC h 11 0 59 1 (by decide)),(endpointC h 11 0 62 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 7 0 (by decide)),(endpointC h 16 1 7 0 (by decide))⟩,⟨(endpointC h 16 0 11 0 (by decide)),⟨(endpointC h 16 1 11 0 (by decide)),(endpointC h 16 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 1 31 0 (by decide))⟩,⟨(endpointC h 16 0 35 0 (by decide)),⟨(endpointC h 16 1 35 0 (by decide)),(endpointC h 16 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 7 1 (by decide)),(endpointC h 16 1 7 1 (by decide))⟩,⟨(endpointC h 16 0 19 1 (by decide)),⟨(endpointC h 16 1 19 1 (by decide)),(endpointC h 16 1 25 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3678243) (leaf 3678371)) (.fork (leaf 3776547) (leaf 3776675))) (.fork (.fork (leaf 3940515) (leaf 4186275)) (.fork (leaf 18322145326) (.fork (leaf 18859016238) (leaf 21543370798))))) (.fork (.fork (.fork (leaf 22080241710) (leaf 24764596270)) (.fork (leaf 26912079918) (leaf 28522692654))) (.fork (.fork (leaf 29327999022) (leaf 30133305390)) (.fork (leaf 30938611758) (.fork (leaf 32280789038) (leaf 33891401774)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 31 1 (by decide)),(endpointC h 16 1 31 1 (by decide))⟩,⟨(endpointC h 16 0 37 1 (by decide)),(endpointC h 16 1 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 47 1 (by decide)),(endpointC h 16 1 62 1 (by decide))⟩,⟨(endpointC h 22 0 7 0 (by decide)),⟨(endpointC h 22 0 11 0 (by decide)),(endpointC h 22 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 35 0 (by decide)),(endpointC h 22 0 55 0 (by decide))⟩,⟨(endpointC h 22 0 7 1 (by decide)),(endpointC h 22 0 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 25 1 (by decide)),(endpointC h 22 0 31 1 (by decide))⟩,⟨(endpointC h 22 0 37 1 (by decide)),⟨(endpointC h 22 0 47 1 (by decide)),(endpointC h 22 0 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18322194484) (leaf 18859065396)) (.fork (leaf 21543419956) (leaf 22080290868))) (.fork (.fork (leaf 23019814964) (leaf 24764645428)) (.fork (leaf 26912129076) (.fork (leaf 28522741812) (leaf 28925394996))))) (.fork (.fork (.fork (leaf 30133354548) (leaf 30938660916)) (.fork (leaf 31072878644) (leaf 32280838196))) (.fork (.fork (leaf 33891450932) (leaf 34294104116)) (.fork (leaf 18322210870) (.fork (leaf 18859081782) (leaf 20738129974)))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 7 0 (by decide)),(endpointC h 25 0 11 0 (by decide))⟩,⟨(endpointC h 25 0 31 0 (by decide)),(endpointC h 25 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 42 0 (by decide)),(endpointC h 25 0 55 0 (by decide))⟩,⟨(endpointC h 25 0 7 1 (by decide)),⟨(endpointC h 25 0 19 1 (by decide)),(endpointC h 25 0 22 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 31 1 (by decide)),(endpointC h 25 0 37 1 (by decide))⟩,⟨(endpointC h 25 0 38 1 (by decide)),(endpointC h 25 0 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 59 1 (by decide)),(endpointC h 25 0 62 1 (by decide))⟩,⟨(endpointC h 26 0 7 0 (by decide)),⟨(endpointC h 26 0 11 0 (by decide)),(endpointC h 26 0 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21543436342) (leaf 22080307254)) (.fork (leaf 24764661814) (leaf 26912145462))) (.fork (.fork (leaf 28522758198) (leaf 28925411382)) (.fork (leaf 30133370934) (.fork (leaf 30938677302) (leaf 33891467318))))) (.fork (.fork (.fork (leaf 17516986432) (leaf 17651204160)) (.fork (leaf 18322292800) (leaf 18859163712))) (.fork (.fork (leaf 20335558720) (leaf 20738211904)) (.fork (leaf 20872429632) (.fork (leaf 21543518272) (leaf 22080389184)))))) :=
  ⟨⟨⟨⟨(endpointC h 26 0 31 0 (by decide)),(endpointC h 26 0 35 0 (by decide))⟩,⟨(endpointC h 26 0 55 0 (by decide)),(endpointC h 26 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 19 1 (by decide)),(endpointC h 26 0 22 1 (by decide))⟩,⟨(endpointC h 26 0 31 1 (by decide)),⟨(endpointC h 26 0 37 1 (by decide)),(endpointC h 26 0 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 1 0 (by decide)),(endpointC h 31 0 2 0 (by decide))⟩,⟨(endpointC h 31 0 7 0 (by decide)),(endpointC h 31 0 11 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 22 0 (by decide)),(endpointC h 31 0 25 0 (by decide))⟩,⟨(endpointC h 31 0 26 0 (by decide)),⟨(endpointC h 31 0 31 0 (by decide)),(endpointC h 31 0 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 22483042368) (leaf 22885695552)) (.fork (leaf 23019913280) (leaf 24764743744))) (.fork (.fork (leaf 25570050112) (leaf 26912227392)) (.fork (leaf 28522840128) (.fork (leaf 28925493312) (leaf 30133452864))))) (.fork (.fork (.fork (leaf 30938759232) (leaf 31072976960)) (.fork (leaf 32280936512) (.fork (leaf 33891549248) (leaf 34294202432)))) (.fork (.fork (leaf 2236483) (leaf 2236611)) (.fork (leaf 2302019) (.fork (leaf 2302147) (leaf 2482243)))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 38 0 (by decide)),(endpointC h 31 0 41 0 (by decide))⟩,⟨(endpointC h 31 0 42 0 (by decide)),(endpointC h 31 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 61 0 (by decide)),(endpointC h 31 0 7 1 (by decide))⟩,⟨(endpointC h 31 0 19 1 (by decide)),⟨(endpointC h 31 0 22 1 (by decide)),(endpointC h 31 0 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 37 1 (by decide)),(endpointC h 31 0 38 1 (by decide))⟩,⟨(endpointC h 31 0 47 1 (by decide)),⟨(endpointC h 31 0 59 1 (by decide)),(endpointC h 31 0 62 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 7 0 (by decide)),(endpointC h 32 1 7 0 (by decide))⟩,⟨(endpointC h 32 0 11 0 (by decide)),⟨(endpointC h 32 1 11 0 (by decide)),(endpointC h 32 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2629699) (leaf 2629827)) (.fork (leaf 2695235) (leaf 2695363))) (.fork (.fork (leaf 2744387) (leaf 3022915)) (.fork (leaf 3285059) (.fork (leaf 3285187) (leaf 3481667))))) (.fork (.fork (.fork (leaf 3678275) (leaf 3678403)) (.fork (leaf 3776579) (leaf 3776707))) (.fork (.fork (leaf 3793091) (leaf 3940419)) (.fork (leaf 3940547) (.fork (leaf 4137027) (leaf 4137155)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 31 0 (by decide)),(endpointC h 32 1 31 0 (by decide))⟩,⟨(endpointC h 32 0 35 0 (by decide)),(endpointC h 32 1 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 38 0 (by decide)),(endpointC h 32 0 55 0 (by decide))⟩,⟨(endpointC h 32 0 7 1 (by decide)),⟨(endpointC h 32 1 7 1 (by decide)),(endpointC h 32 0 19 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 31 1 (by decide)),(endpointC h 32 1 31 1 (by decide))⟩,⟨(endpointC h 32 0 37 1 (by decide)),(endpointC h 32 1 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 38 1 (by decide)),(endpointC h 32 0 47 1 (by decide))⟩,⟨(endpointC h 32 1 47 1 (by decide)),⟨(endpointC h 32 0 59 1 (by decide)),(endpointC h 32 1 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4186179) (leaf 18322391116)) (.fork (leaf 18859262028) (leaf 20872527948))) (.fork (.fork (leaf 21543616588) (leaf 24764842060)) (.fork (leaf 28522938444) (.fork (leaf 28925591628) (leaf 29462462540))))) (.fork (.fork (.fork (leaf 30133551180) (leaf 33891647564)) (.fork (leaf 34294300748) (.fork (leaf 18322407502) (leaf 18859278414)))) (.fork (.fork (leaf 20872544334) (leaf 21543632974)) (.fork (leaf 22080503886) (.fork (leaf 24764858446) (leaf 26912342094)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 62 1 (by decide)),(endpointC h 37 0 7 0 (by decide))⟩,⟨(endpointC h 37 0 11 0 (by decide)),(endpointC h 37 0 26 0 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 31 0 (by decide)),(endpointC h 37 0 55 0 (by decide))⟩,⟨(endpointC h 37 0 19 1 (by decide)),⟨(endpointC h 37 0 22 1 (by decide)),(endpointC h 37 0 26 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 37 0 31 1 (by decide)),(endpointC h 37 0 59 1 (by decide))⟩,⟨(endpointC h 37 0 62 1 (by decide)),⟨(endpointC h 38 0 7 0 (by decide)),(endpointC h 38 0 11 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 26 0 (by decide)),(endpointC h 38 0 31 0 (by decide))⟩,⟨(endpointC h 38 0 35 0 (by decide)),⟨(endpointC h 38 0 55 0 (by decide)),(endpointC h 38 0 7 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 28522954830) (leaf 29328261198)) (.fork (leaf 30133567566) (leaf 30938873934))) (.fork (.fork (leaf 33891663950) (leaf 18322456660)) (.fork (leaf 18859327572) (.fork (leaf 21543682132) (leaf 22080553044))))) (.fork (.fork (.fork (leaf 24764907604) (leaf 26912391252)) (.fork (leaf 28523003988) (leaf 30133616724))) (.fork (.fork (leaf 30938923092) (leaf 33891713108)) (.fork (leaf 18322473046) (.fork (leaf 21543698518) (leaf 24764923990)))))) :=
  ⟨⟨⟨⟨(endpointC h 38 0 19 1 (by decide)),(endpointC h 38 0 25 1 (by decide))⟩,⟨(endpointC h 38 0 31 1 (by decide)),(endpointC h 38 0 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 59 1 (by decide)),(endpointC h 41 0 7 0 (by decide))⟩,⟨(endpointC h 41 0 11 0 (by decide)),⟨(endpointC h 41 0 31 0 (by decide)),(endpointC h 41 0 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 55 0 (by decide)),(endpointC h 41 0 7 1 (by decide))⟩,⟨(endpointC h 41 0 19 1 (by decide)),(endpointC h 41 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 37 1 (by decide)),(endpointC h 41 0 59 1 (by decide))⟩,⟨(endpointC h 42 0 7 0 (by decide)),⟨(endpointC h 42 0 31 0 (by decide)),(endpointC h 42 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26912407638) (leaf 30133633110)) (.fork (leaf 30938939478) (leaf 18322751608))) (.fork (.fork (leaf 18859622520) (leaf 20336017528)) (.fork (leaf 20738670712) (.fork (leaf 21543977080) (leaf 22080847992))))) (.fork (.fork (.fork (leaf 22886154360) (leaf 24765202552)) (.fork (leaf 26912686200) (.fork (leaf 28523298936) (leaf 28925952120)))) (.fork (.fork (leaf 29328605304) (leaf 30133911672)) (.fork (leaf 30939218040) (.fork (leaf 31073435768) (leaf 32281395320)))))) :=
  ⟨⟨⟨⟨(endpointC h 42 0 7 1 (by decide)),(endpointC h 42 0 31 1 (by decide))⟩,⟨(endpointC h 42 0 37 1 (by decide)),(endpointC h 59 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 59 0 11 0 (by decide)),(endpointC h 59 0 22 0 (by decide))⟩,⟨(endpointC h 59 0 25 0 (by decide)),⟨(endpointC h 59 0 31 0 (by decide)),(endpointC h 59 0 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 59 0 41 0 (by decide)),(endpointC h 59 0 55 0 (by decide))⟩,⟨(endpointC h 59 0 7 1 (by decide)),⟨(endpointC h 59 0 19 1 (by decide)),(endpointC h 59 0 22 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 25 1 (by decide)),(endpointC h 59 0 31 1 (by decide))⟩,⟨(endpointC h 59 0 37 1 (by decide)),⟨(endpointC h 59 0 38 1 (by decide)),(endpointC h 59 0 47 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4309251) (.fork (leaf 4342019) (leaf 4366867))))) (.fork (.fork (.fork (leaf 4374787) (leaf 4399639)) (.fork (leaf 643768717489364360317315907589) (leaf 4243717))) (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 39034206347267) (leaf 648721082183211673325238550535)))))) (.fork (.fork (.fork (.fork (leaf 4210951) (leaf 4276487)) (.fork (leaf 4342023) (leaf 4374791))) (.fork (.fork (leaf 13745036271623) (leaf 40133315338247)) (.fork (leaf 40133852209159) (.fork (leaf 13745036271621) (leaf 40133315338245))))) (.fork (.fork (.fork (leaf 40133852209157) (leaf 40133852274697)) (.fork (leaf 18143619719177) (leaf 14844279480323))) (.fork (.fork (leaf 14844413698051) (leaf 41233498071043)) (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 17043571204103))))))) (.fork (.fork (.fork (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 25840603766799) (leaf 43432789811215))) (.fork (.fork (leaf 43433863553039) (leaf 668530540958600925356459376646)) (.fork (leaf 44535522664463) (.fork (leaf 4210959) (leaf 18143082831885))))) (.fork (.fork (.fork (leaf 44531361898509) (leaf 673482905652448238364382035976)) (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364))) (.fork (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)) (.fork (leaf 673482904471784551806394269704) (.fork (leaf 673463561658670717739598970888) (leaf 4227345)))))) (.fork (.fork (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (leaf 4342033))) (.fork (.fork (leaf 4374801) (leaf 46731190542357)) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093))))) (.fork (.fork (.fork (leaf 46732801122309) (leaf 683387635040142859982180859908)) (.fork (leaf 31339638366229) (.fork (leaf 4342037) (leaf 17044108140551)))) (.fork (.fork (leaf 30238650343447) (leaf 47830836387863)) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 47832446984199) (leaf 31339772583959)) (.fork (leaf 65426780774423) (leaf 48929945346069))) (.fork (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568)) (.fork (leaf 693292364427837482149534138376) (.fork (leaf 693292364427837485998026178580) (leaf 693292364427729395758477246472))))) (.fork (.fork (.fork (leaf 693292363247137775041065943048) (leaf 35737953378329)) (.fork (leaf 4227353) (leaf 4260121))) (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4342041) (.fork (leaf 4374809) (leaf 85214231765019)))))) (.fork (.fork (.fork (.fork (leaf 85218258313243) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (leaf 4292891))) (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 51129237069845) (.fork (leaf 703197093815532109814848192524) (leaf 4342045))))) (.fork (.fork (.fork (leaf 17044242358287) (leaf 34636696870927)) (.fork (leaf 52228882915343) (leaf 18144022437905))) (.fork (.fork (leaf 35736342749209) (leaf 35736342749201)) (.fork (leaf 18143888220177) (.fork (leaf 35736342732825) (leaf 35736342732817))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35736342700049) (leaf 54428443107331)) (.fork (leaf 54429248413699) (leaf 29140078338053))) (.fork (.fork (leaf 55528894341157) (leaf 55528357404677)) (.fork (leaf 30239724199943) (.fork (leaf 727958917284660587363893002246) (leaf 4358439))))) (.fork (.fork (.fork (leaf 32438747504683) (leaf 58827026571307)) (.fork (leaf 95111044505643) (leaf 95110776053797))) (.fork (.fork (leaf 95111849812011) (leaf 95110776053773)) (.fork (leaf 95115071037483) (.fork (leaf 95111044505613) (leaf 95115071070253)))))) (.fork (.fork (.fork (.fork (leaf 95111849812005) (leaf 95110776004621)) (.fork (leaf 95111849811981) (leaf 95115071037453))) (.fork (.fork (leaf 61027123585063) (leaf 61027123585039)) (.fork (leaf 96214717030447) (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766))))) (.fork (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)) (.fork (leaf 747768376060085868192602603558) (.fork (leaf 747768374289135386171611070478) (leaf 4210991)))) (.fork (.fork (leaf 4358447) (leaf 4374831)) (.fork (leaf 35737416622125) (.fork (leaf 26941189365777) (leaf 62125695688749))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35737416605713) (leaf 62126769446957)) (.fork (leaf 62125695672337) (leaf 32439284441139))) (.fork (.fork (leaf 63225610018867) (leaf 98409982107699)) (.fork (leaf 98410250559539) (.fork (leaf 757673105447744466510940487698) (leaf 31339772813363))))) (.fork (.fork (.fork (leaf 4358451) (leaf 762625470141591779518863147028)) (.fork (leaf 762625470141591777869394378772) (leaf 762625470141573763470884896788))) (.fork (.fork (leaf 762625470141591779518863261716) (leaf 4243765)) (.fork (leaf 4358453) (.fork (leaf 767577834835439090877182820374) (leaf 767577834835439091427274178582)))))) (.fork (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 35738356228151)) (.fork (leaf 4210999) (leaf 35737953558581))) (.fork (.fork (leaf 31339772813337) (leaf 35737953558553)) (.fork (leaf 35737953542169) (.fork (leaf 35737953443865) (leaf 772530199529286403885239795752))))) (.fork (.fork (.fork (leaf 4276537) (leaf 67623924949019)) (.fork (leaf 35738221977645) (leaf 68723839311917))) (.fork (.fork (leaf 68723570810925) (leaf 68723570745373)) (.fork (leaf 35738356244527) (.fork (leaf 35738356211759) (leaf 35738356146207))))))) (.fork (.fork (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 4358463)) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129070137081888))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929))))) (.fork (.fork (.fork (leaf 4325697) (leaf 4358465)) (.fork (leaf 4374849) (leaf 4399639))) (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 55531042054213)))))) (.fork (.fork (.fork (.fork (leaf 46734143692805) (leaf 802244386511814693860875452420)) (.fork (leaf 48933972287557) (leaf 4227397))) (.fork (.fork (leaf 4243781) (leaf 4342085)) (.fork (leaf 4391237) (.fork (leaf 47834058006599) (leaf 43435608825863))))) (.fork (.fork (.fork (leaf 56630687899719) (leaf 47833655336967)) (.fork (leaf 56629748359175) (.fork (leaf 807196751205662006868798095366) (leaf 48934106505287)))) (.fork (.fork (leaf 4391239) (leaf 57730333745223)) (.fork (leaf 812149115899509319876720754696) (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208)) (.fork (leaf 62129454063689) (leaf 4227401))) (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4391241))))) (.fork (.fork (.fork (leaf 817101480593356629586108497930) (leaf 4211019)) (.fork (leaf 4342091) (leaf 4391243))) (.fork (.fork (leaf 61028197523471) (leaf 827006209981051255601953816590)) (.fork (leaf 827006209980988204657079271438) (.fork (leaf 827006209390692394298373619726) (leaf 62129856716879)))))) (.fork (.fork (.fork (.fork (leaf 4211023) (leaf 4260175)) (.fork (leaf 4391247) (leaf 62127843434569))) (.fork (.fork (leaf 44535523123217) (leaf 62127843434513)) (.fork (leaf 62127843385361) (.fork (leaf 836910939368709853920291733522) (leaf 4325715))))) (.fork (.fork (.fork (leaf 51132995625029) (leaf 64327135158341)) (.fork (leaf 46734814781461) (.fork (leaf 117103693176853) (leaf 841863304062557166928214392852)))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 47834326425623)) (.fork (leaf 846815668756377456688769843222) (.fork (leaf 846815667870933741150711365654) (leaf 846815668756404478836625522758))))))) (.fork (.fork (.fork (.fork (.fork (leaf 48934106603593) (leaf 48934106603545)) (.fork (leaf 48934106505241) (leaf 48933972287513))) (.fork (.fork (leaf 67626206978075) (leaf 52232909840411)) (.fork (leaf 67626072694811) (.fork (leaf 68725718556701) (leaf 861672761804897222335639683100))))) (.fork (.fork (.fork (leaf 4342109) (leaf 866625127531766708720460546078)) (.fork (leaf 4211039) (leaf 4366867))) (.fork (.fork (leaf 124801751228515) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))))) (.fork (.fork (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4391267) (leaf 881482221023039860632889884708))) (.fork (.fork (leaf 4243813) (leaf 4391269)) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 62129454243913))))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 62129453998121)) (.fork (leaf 67627415068771) (.fork (leaf 62129722712109) (leaf 68727060930605)))) (.fork (.fork (leaf 68726792429613) (leaf 62129856929871)) (.fork (leaf 62129856929839) (.fork (leaf 62129856897103) (leaf 62129856897071)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 69826572574767)) (.fork (leaf 62129856700463) (leaf 906244044492244896076461097006))) (.fork (.fork (leaf 4211055) (leaf 4260207)) (.fork (leaf 70926084202601) (.fork (leaf 70926084186193) (leaf 70926084153425))))) (.fork (.fork (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210184163819568)) (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176))) (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4334095)))))) (.fork (.fork (.fork (.fork (leaf 4358513) (leaf 4391281)) (.fork (leaf 67627817787491) (leaf 65428660183091))) (.fork (.fork (leaf 67627683438675) (leaf 67627683438643)) (.fork (leaf 68727329415253) (.fork (leaf 68727329300565) (leaf 68727329300533))))) (.fork (.fork (.fork (leaf 68727329169461) (leaf 926053502972490749277473914966)) (.fork (leaf 4211063) (leaf 4358519))) (.fork (.fork (leaf 4301323) (leaf 69827377979507)) (.fork (leaf 69827377979499) (.fork (leaf 69827377979483) (leaf 69827377979451))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732068443) (leaf 68727732068411)) (.fork (leaf 137997098901619) (leaf 68727732002907))) (.fork (.fork (leaf 68727732002875) (leaf 137997098901611)) (.fork (leaf 137997098901595) (.fork (leaf 137997098901563) (leaf 940910596906454227163330347068))))) (.fork (.fork (.fork (leaf 4243837) (leaf 4268551)) (.fork (leaf 4325757) (leaf 4235779))) (.fork (.fork (leaf 70927023841393) (leaf 70926889525313)) (.fork (leaf 74225961426947) (.fork (leaf 89619124215811) (leaf 107211310260227)))))) (.fork (.fork (.fork (.fork (leaf 89619258433539) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (leaf 4432411))) (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4538755))))) (.fork (.fork (.fork (leaf 4571523) (leaf 77524764762243)) (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971)))) (.fork (.fork (leaf 108311895646339) (leaf 960700713901814876047806603268)) (.fork (leaf 4473221) (.fork (leaf 78624276406403) (leaf 91818415939715)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 109410601984131) (leaf 91818818592899)) (.fork (leaf 109411004637315) (leaf 109412615250051))) (.fork (.fork (leaf 92918464454791) (leaf 110512261111943)) (.fork (leaf 92918464454789) (.fork (leaf 110512261111941) (leaf 110512261177481))))) (.fork (.fork (.fork (leaf 970605442699177659059233914888) (leaf 128106594902153)) (.fork (leaf 4456841) (leaf 4473225))) (.fork (.fork (leaf 4505993) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003)))))) (.fork (.fork (.fork (.fork (leaf 112711552868493) (leaf 112711552835717)) (.fork (leaf 112711552966797) (leaf 113809185431687))) (.fork (.fork (leaf 113811198697607) (leaf 985462536780692576485103419406)) (.fork (leaf 985452865374135659451705769998) (.fork (leaf 131405532487823) (leaf 4407695))))) (.fork (.fork (.fork (leaf 4456847) (leaf 4505999)) (.fork (leaf 4571535) (leaf 990414902064898750246649168008))) (.fork (.fork (leaf 123709085196433) (leaf 4424081)) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538769) (leaf 4571537)) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 99516339626117) (.fork (leaf 117108525670533) (leaf 1000319630567095617528907464724))))) (.fork (.fork (.fork (leaf 4424085) (leaf 4473237)) (.fork (leaf 4522389) (leaf 1005271996146377638875499642902))) (.fork (.fork (leaf 4407703) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))))) (.fork (.fork (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4571547) (leaf 88521223397525))) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 4440477)) (.fork (leaf 4538781) (.fork (leaf 122608365592731) (leaf 1025081454921766890906921844766))))) (.fork (.fork (.fork (leaf 4407711) (leaf 123705863954577)) (.fork (leaf 123708011454623) (.fork (leaf 123705863938193) (leaf 123708011454621)))) (.fork (.fork (leaf 123708011454609) (leaf 123708011454497)) (.fork (leaf 141302345244833) (.fork (leaf 124805644050563) (leaf 124805778268291))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 99517413531813) (leaf 95119098552453))) (.fork (.fork (leaf 125905692598437) (leaf 100617059377319)) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719))))) (.fork (.fork (.fork (leaf 127005875314855) (leaf 127004935774343)) (.fork (leaf 127005875364007) (leaf 1044890913106887354177939357734))) (.fork (.fork (leaf 101717107876007) (leaf 4407719)) (.fork (leaf 4456871) (.fork (leaf 4473255) (leaf 4506023)))))) (.fork (.fork (.fork (.fork (leaf 92919941079177) (leaf 128104447402121)) (.fork (leaf 128104447385737) (leaf 128105521160329))) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792)) (.fork (leaf 1049843277800703140339202981928) (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168))))) (.fork (.fork (.fork (leaf 1049828770395719859609753681960) (leaf 136904835539113)) (.fork (leaf 4424105) (leaf 4456873))) (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4555177) (.fork (leaf 4571561) (leaf 102816082665643))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129204361732267) (leaf 1054795642494563965795006758954)) (.fork (leaf 4506027) (leaf 97318390292525))) (.fork (.fork (leaf 95119232770093) (leaf 103915460059181)) (.fork (leaf 95119232573485) (.fork (leaf 130303739125805) (leaf 97318390243373))))) (.fork (.fork (.fork (leaf 103915728511021) (leaf 97318390046765)) (.fork (leaf 130304007577645) (leaf 103915460010029))) (.fork (.fork (leaf 95118829920301) (leaf 130303739076653)) (.fork (leaf 103915459813421) (.fork (leaf 130304812884013) (leaf 130303738880045)))))) (.fork (.fork (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 4424109)) (.fork (leaf 4506029) (leaf 131403384971431))) (.fork (.fork (leaf 105015105871919) (leaf 131403384938639)) (.fork (leaf 96218475782191) (.fork (leaf 131403384938543) (leaf 1064700371882245078263190896686))))) (.fork (.fork (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)) (.fork (leaf 1064700371365736244199323451438) (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)))) (.fork (.fork (leaf 1064700371882249584611865968782) (leaf 140203773124783)) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4506031)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4571567) (leaf 97318524526761)) (.fork (leaf 106114751783085) (leaf 106114751766697))) (.fork (.fork (leaf 97318390276241) (leaf 106114751766673)) (.fork (leaf 133602945179827) (.fork (leaf 1074605100974805312646807699506) (leaf 1074605100974805313197704495250))))) (.fork (.fork (.fork (leaf 4407731) (leaf 4571571)) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465521065160616904392756))) (.fork (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)) (.fork (leaf 1079557465668652625655670014100) (.fork (leaf 136905640845493) (leaf 4424117)))))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 1084509830362490931463398277174)) (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542))) (.fork (.fork (leaf 106115288719541) (leaf 101717107974313)) (.fork (leaf 136901614297269) (.fork (leaf 106115288719529) (leaf 136902151184567))))) (.fork (.fork (.fork (leaf 136901614297257) (leaf 106115288703145)) (.fork (leaf 136902151184565) (.fork (leaf 136901614280873) (leaf 136902151184553)))) (.fork (.fork (leaf 105015911276699) (leaf 138001528610971)) (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 106115557187757))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115557138605) (leaf 106115557073053)) (.fork (leaf 139101174472877) (leaf 106115691405495))) (.fork (.fork (leaf 140200686117051) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 140200686117039))))) (.fork (.fork (.fork (leaf 140200686117023) (leaf 140200551866551)) (.fork (leaf 140200551833775) (leaf 140200551833759))) (.fork (.fork (leaf 141304358510783) (leaf 106115557171361)) (.fork (leaf 1109271653573446052925511303232) (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776)))))) (.fork (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760)) (.fork (leaf 1109252612881106658073752371264) (leaf 4424129))) (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4571585))))) (.fork (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451)))) (.fork (.fork (leaf 117111747289221) (leaf 1119166712108022117865006071876)) (.fork (leaf 121510330736837) (.fork (leaf 4424133) (leaf 4473285))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4587973) (leaf 127008023109831)) (.fork (leaf 1124119076801860423673539772486) (leaf 1124114240803434059977488121926))) (.fork (.fork (leaf 4407751) (leaf 4473287)) (.fork (leaf 4506055) (.fork (leaf 4587975) (leaf 128107668906183))))) (.fork (.fork (.fork (leaf 120410416455883) (leaf 129206509478091)) (.fork (leaf 1134023806189564056888371396682) (leaf 114912858317003))) (.fork (.fork (leaf 4407755) (leaf 4506059)) (.fork (leaf 4587979) (.fork (leaf 130306960629963) (leaf 121509793849485)))))) (.fork (.fork (.fork (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860)) (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076))) (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948)) (.fork (leaf 123709890896077) (.fork (leaf 4424141) (leaf 4440525))))) (.fork (.fork (.fork (leaf 4489677) (leaf 4587981)) (.fork (leaf 131406606491851) (leaf 1143928535577245169356555534414))) (.fork (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806)) (.fork (leaf 1143928535060736335292688089166) (.fork (leaf 1143923699357457876775989264462) (leaf 1143928535577249675705230868558))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123710025113807) (leaf 140203773386959)) (.fork (leaf 4407759) (leaf 4456911))) (.fork (.fork (leaf 4506063) (leaf 4587983)) (.fork (leaf 123709085573325) (.fork (leaf 123709085573321) (leaf 123709085573265))))) (.fork (.fork (.fork (leaf 123709085556937) (leaf 123709085556881)) (.fork (leaf 1153833264669796396540917596242) (leaf 4407763))) (.fork (.fork (leaf 134705007206611) (leaf 1158785629363652716748094996564)) (.fork (leaf 136905641107669) (.fork (leaf 4440533) (leaf 4473301)))))) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568221270) (leaf 1163737994057491022557568614486)) (.fork (leaf 136905775325399) (leaf 4407767))) (.fork (.fork (leaf 123709622509781) (leaf 136903762043093)) (.fork (leaf 136904298930391) (.fork (leaf 136904298930389) (leaf 136904298930377))))) (.fork (.fork (.fork (leaf 136904298930265) (leaf 1168690358493065901385463300184)) (.fork (leaf 141303956119769) (.fork (leaf 4456921) (leaf 122610379350171)))) (.fork (.fork (leaf 121510733439131) (leaf 121510733373595)) (.fork (leaf 138003542139035) (.fork (leaf 122610245001371) (leaf 138003407790235)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709890978005) (leaf 123709890977997)) (.fork (leaf 123709890928845) (leaf 139103322218701))) (.fork (.fork (leaf 123709890863261) (leaf 123710025195735)) (.fork (leaf 123710025195727) (.fork (leaf 140202833862875) (leaf 123710025162959))))) (.fork (.fork (.fork (leaf 140202833862871) (leaf 140202833862863)) (.fork (leaf 140202833862815) (leaf 140202699612367))) (.fork (.fork (leaf 140202699579599) (leaf 123710025212121)) (.fork (leaf 123710025212065) (.fork (leaf 123710025179345) (leaf 123710025179297)))))) (.fork (.fork (.fork (.fork (leaf 123709890961569) (leaf 123709622460577)) (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952))) (.fork (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416)) (.fork (leaf 1188499817268455153417691201632) (.fork (leaf 4424161) (leaf 4456929))))) (.fork (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (leaf 4563499))) (.fork (.fork (leaf 4588001) (leaf 127008962797667)) (.fork (leaf 129207986053219) (.fork (leaf 129208120270947) (leaf 133606166782051))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127008828317795) (leaf 127008828055651)) (.fork (leaf 133606435217507) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235))))) (.fork (.fork (.fork (leaf 4588003) (leaf 130307766132963)) (.fork (leaf 128108474425541) (leaf 134706081079523))) (.fork (.fork (leaf 134705544192197) (leaf 128108608643271)) (.fork (leaf 128108608643239) (.fork (leaf 131407143526567) (leaf 135805190037671)))))) (.fork (.fork (.fork (.fork (leaf 127008828350631) (leaf 1203352075904991068102371623014)) (.fork (leaf 4588007) (leaf 136904835915945))) (.fork (.fork (leaf 136904835899561) (leaf 136905372803241)) (.fork (leaf 136904835670185) (.fork (leaf 1208304440598833875863278780520) (leaf 4588009))))) (.fork (.fork (.fork (leaf 138004750229731) (leaf 131407411962059)) (.fork (leaf 138004481728715) (.fork (leaf 129207851638955) (leaf 130307900154029)))) (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 140203773485263) (.fork (leaf 140203773485231) (leaf 140203773452495))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140203773452463) (leaf 140203773255855)) (.fork (leaf 1223157303181730225354450518126) (leaf 4407791))) (.fork (.fork (leaf 4530727) (leaf 135806129692899)) (.fork (leaf 138005152948451) (.fork (leaf 134706483716307) (leaf 134706483716275))))) (.fork (.fork (.fork (leaf 138005287166179) (leaf 138005018599603)) (.fork (leaf 136905641320661) (leaf 136905641320629))) (.fork (.fork (leaf 136905641205973) (leaf 136905641205941)) (.fork (leaf 136905641074869) (.fork (leaf 1238016210652010589123188785268) (leaf 1238016210762704572061983604852)))))) (.fork (.fork (.fork (.fork (leaf 4424181) (leaf 4473333)) (.fork (leaf 4588021) (leaf 140204444672243))) (.fork (.fork (leaf 136905775538359) (leaf 140204444672231)) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440055))))) (.fork (.fork (.fork (leaf 140204310323383) (leaf 141304358969591)) (.fork (leaf 136905775554777) (leaf 136905775456473))) (.fork (.fork (leaf 136905775325369) (leaf 136905641238745)) (.fork (leaf 1247920940039696207939779362936) (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)) (.fork (leaf 1247920940039705221737177874552) (leaf 4424185))) (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4497955) (.fork (leaf 4522489) (leaf 4588025))))) (.fork (.fork (.fork (leaf 140204713140347) (leaf 140204578857179)) (.fork (leaf 140204578857147) (leaf 140204578857083))) (.fork (.fork (leaf 140204578791643) (leaf 140204578791611)) (.fork (leaf 140204578791547) (.fork (leaf 140204578660475) (leaf 140204578398331)))))) (.fork (.fork (.fork (.fork (leaf 4465183) (leaf 140204578889967)) (.fork (leaf 140204578889919) (leaf 140204578824383))) (.fork (.fork (leaf 140204578693311) (leaf 140204310388959)) (.fork (leaf 140204310388927) (.fork (leaf 140204310257855) (leaf 1262776220732490710621275799678))))) (.fork (.fork (.fork (leaf 4407807) (leaf 4432411)) (.fork (leaf 4588031) (.fork (leaf 141304358969569) (leaf 141304358969537)))) (.fork (.fork (leaf 141304358772929) (leaf 141304224555201)) (.fork (leaf 141303956119745) (.fork (leaf 1089541) (leaf 1105927)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1122313) (leaf 1155085)) (.fork (leaf 1171471) (leaf 1220629))) (.fork (.fork (leaf 1237015) (leaf 1286173)) (.fork (leaf 1302559) (.fork (leaf 1318945) (leaf 1351717))))) (.fork (.fork (.fork (leaf 1368103) (leaf 1384489)) (.fork (leaf 1400875) (leaf 1515577))) (.fork (.fork (leaf 1548349) (leaf 1564735)) (.fork (leaf 1581121) (.fork (leaf 1613893) (leaf 1630279)))))) (.fork (.fork (.fork (.fork (leaf 1646665) (leaf 1663051)) (.fork (leaf 1695823) (leaf 1712209))) (.fork (.fork (leaf 1728595) (leaf 1777753)) (.fork (leaf 1794139) (.fork (leaf 1810525) (leaf 1826911))))) (.fork (.fork (.fork (leaf 1876069) (leaf 1892455)) (.fork (leaf 1908841) (.fork (leaf 1925227) (leaf 1957999)))) (.fork (.fork (leaf 1974385) (leaf 1990771)) (.fork (leaf 2007157) (.fork (leaf 2023543) (leaf 2072701))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2089087) (leaf 2105473)) (.fork (leaf 117107719839761) (leaf 137998441078801))) (.fork (.fork (leaf 99517546799151) (leaf 138000454344751)) (.fork (leaf 100617461096501) (.fork (leaf 138000991215671) (leaf 10200743947))))) (.fork (.fork (.fork (leaf 10201686040) (leaf 11678081070)) (.fork (leaf 12080734260) (leaf 12214951990))) (.fork (.fork (leaf 12885426187) (leaf 12886040640)) (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 13825064971)))))) (.fork (.fork (.fork (.fork (leaf 13825564750) (leaf 14228217940)) (.fork (leaf 14362435670) (leaf 16643981323))) (.fork (.fork (leaf 16644137080) (leaf 10201751576)) (.fork (leaf 12080799796) (.fork (leaf 12215017526) (leaf 12886106176))))) (.fork (.fork (.fork (leaf 13691412556) (leaf 13825630286)) (.fork (leaf 14228283476) (.fork (leaf 14362501206) (leaf 16644202616)))) (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 105563317338136) (leaf 10201096216)) (.fork (leaf 13087473688) (leaf 112160387203096))) (.fork (.fork (leaf 113259898847256) (leaf 116558433779736)) (.fork (leaf 117657945423896) (.fork (leaf 136349643374616) (leaf 11677319203))))) (.fork (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12080930868) (leaf 12214255651))) (.fork (.fork (leaf 12215148598) (leaf 12885426211)) (.fork (leaf 12886237248) (.fork (leaf 13690830883) (leaf 13691543628)))))) (.fork (.fork (.fork (.fork (leaf 13825064995) (leaf 13825761358)) (.fork (leaf 14228414548) (leaf 14362632278))) (.fork (.fork (leaf 16643981347) (leaf 98967723868206)) (.fork (leaf 100067235512366) (.fork (leaf 105564793733166) (leaf 11677491246))))) (.fork (.fork (.fork (leaf 13087653934) (leaf 112161863598126)) (.fork (leaf 113261375242286) (leaf 116559910174766))) (.fork (.fork (leaf 117659421818926) (leaf 136351119769646)) (.fork (leaf 100067638165556) (.fork (leaf 105565196386356) (leaf 12080144436))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13087703092) (leaf 112162266251316)) (.fork (leaf 113261777895476) (leaf 116560312827956))) (.fork (.fork (leaf 117659824472116) (leaf 136351522422836)) (.fork (leaf 105565330604086) (.fork (leaf 12214362166) (leaf 13087719478))))) (.fork (.fork (.fork (leaf 112162400469046) (leaf 113261912113206)) (.fork (leaf 116560447045686) (leaf 117659958689846))) (.fork (.fork (leaf 136351656640566) (leaf 12885450816)) (.fork (leaf 13087801408) (.fork (leaf 112163071557696) (leaf 113262583201856)))))) (.fork (.fork (.fork (.fork (leaf 116561118134336) (leaf 117660629778496)) (.fork (leaf 136352327729216) (leaf 13690830915))) (.fork (.fork (leaf 13691805772) (leaf 13825065027)) (.fork (leaf 13826023502) (.fork (leaf 14227767363) (leaf 14228676692))))) (.fork (.fork (.fork (leaf 14362001475) (leaf 14362894422)) (.fork (leaf 16643981379) (.fork (leaf 113263388508236) (leaf 116561923440716)))) (.fork (.fork (leaf 117661435084876) (leaf 136353133035596)) (.fork (leaf 116562057658446) (.fork (leaf 117661569302606) (leaf 136353267253326)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117661971955796) (leaf 136353669906516)) (.fork (leaf 136353804124246) (leaf 2236427))) (.fork (.fork (leaf 2236555) (leaf 2301963)) (.fork (leaf 2302091) (.fork (leaf 2482187) (leaf 2482315))))) (.fork (.fork (.fork (leaf 2629643) (leaf 2629771)) (.fork (leaf 2695179) (leaf 2695307))) (.fork (.fork (leaf 3022859) (leaf 3022987)) (.fork (leaf 3285003) (.fork (leaf 3285131) (leaf 3481611)))))) (.fork (.fork (.fork (.fork (leaf 3481739) (leaf 3530891)) (.fork (leaf 3678219) (leaf 3678347))) (.fork (.fork (leaf 3776523) (leaf 3776651)) (.fork (leaf 3793035) (.fork (leaf 3940491) (leaf 4137099))))) (.fork (.fork (.fork (leaf 2236563) (leaf 2302099)) (.fork (leaf 2531475) (.fork (leaf 2547859) (leaf 2629779)))) (.fork (.fork (leaf 2695315) (leaf 3022995)) (.fork (leaf 3481747) (.fork (leaf 3580051) (leaf 3596435))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3678355) (leaf 3793043)) (.fork (leaf 3858579) (leaf 3940499))) (.fork (.fork (leaf 4137107) (leaf 18321965080)) (.fork (leaf 20335231000) (.fork (leaf 21543190552) (leaf 22080061464))))) (.fork (.fork (.fork (leaf 23019585560) (leaf 23959109656)) (.fork (leaf 24764416024) (leaf 25569722392))) (.fork (.fork (leaf 28522512408) (leaf 28925165592)) (.fork (leaf 29327818776) (.fork (leaf 30133125144) (leaf 30938431512)))))) (.fork (.fork (.fork (.fork (leaf 31072649240) (leaf 32280608792)) (.fork (leaf 33891221528) (leaf 34293874712))) (.fork (.fork (leaf 2236451) (leaf 2236579)) (.fork (leaf 2301987) (.fork (leaf 2302115) (leaf 2482211))))) (.fork (.fork (.fork (leaf 2629667) (leaf 2629795)) (.fork (leaf 2695203) (.fork (leaf 2695331) (leaf 3022883)))) (.fork (.fork (leaf 3285027) (leaf 3285155)) (.fork (leaf 3481635) (.fork (leaf 3481763) (leaf 3580067))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3678243) (leaf 3678371)) (.fork (leaf 3776547) (leaf 3776675))) (.fork (.fork (leaf 3940515) (leaf 4186275)) (.fork (leaf 18322145326) (.fork (leaf 18859016238) (leaf 21543370798))))) (.fork (.fork (.fork (leaf 22080241710) (leaf 24764596270)) (.fork (leaf 26912079918) (leaf 28522692654))) (.fork (.fork (leaf 29327999022) (leaf 30133305390)) (.fork (leaf 30938611758) (.fork (leaf 32280789038) (leaf 33891401774)))))) (.fork (.fork (.fork (.fork (leaf 18322194484) (leaf 18859065396)) (.fork (leaf 21543419956) (leaf 22080290868))) (.fork (.fork (leaf 23019814964) (leaf 24764645428)) (.fork (leaf 26912129076) (.fork (leaf 28522741812) (leaf 28925394996))))) (.fork (.fork (.fork (leaf 30133354548) (leaf 30938660916)) (.fork (leaf 31072878644) (leaf 32280838196))) (.fork (.fork (leaf 33891450932) (leaf 34294104116)) (.fork (leaf 18322210870) (.fork (leaf 18859081782) (leaf 20738129974))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21543436342) (leaf 22080307254)) (.fork (leaf 24764661814) (leaf 26912145462))) (.fork (.fork (leaf 28522758198) (leaf 28925411382)) (.fork (leaf 30133370934) (.fork (leaf 30938677302) (leaf 33891467318))))) (.fork (.fork (.fork (leaf 17516986432) (leaf 17651204160)) (.fork (leaf 18322292800) (leaf 18859163712))) (.fork (.fork (leaf 20335558720) (leaf 20738211904)) (.fork (leaf 20872429632) (.fork (leaf 21543518272) (leaf 22080389184)))))) (.fork (.fork (.fork (.fork (leaf 22483042368) (leaf 22885695552)) (.fork (leaf 23019913280) (leaf 24764743744))) (.fork (.fork (leaf 25570050112) (leaf 26912227392)) (.fork (leaf 28522840128) (.fork (leaf 28925493312) (leaf 30133452864))))) (.fork (.fork (.fork (leaf 30938759232) (leaf 31072976960)) (.fork (leaf 32280936512) (.fork (leaf 33891549248) (leaf 34294202432)))) (.fork (.fork (leaf 2236483) (leaf 2236611)) (.fork (leaf 2302019) (.fork (leaf 2302147) (leaf 2482243)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2629699) (leaf 2629827)) (.fork (leaf 2695235) (leaf 2695363))) (.fork (.fork (leaf 2744387) (leaf 3022915)) (.fork (leaf 3285059) (.fork (leaf 3285187) (leaf 3481667))))) (.fork (.fork (.fork (leaf 3678275) (leaf 3678403)) (.fork (leaf 3776579) (leaf 3776707))) (.fork (.fork (leaf 3793091) (leaf 3940419)) (.fork (leaf 3940547) (.fork (leaf 4137027) (leaf 4137155)))))) (.fork (.fork (.fork (.fork (leaf 4186179) (leaf 18322391116)) (.fork (leaf 18859262028) (leaf 20872527948))) (.fork (.fork (leaf 21543616588) (leaf 24764842060)) (.fork (leaf 28522938444) (.fork (leaf 28925591628) (leaf 29462462540))))) (.fork (.fork (.fork (leaf 30133551180) (leaf 33891647564)) (.fork (leaf 34294300748) (.fork (leaf 18322407502) (leaf 18859278414)))) (.fork (.fork (leaf 20872544334) (leaf 21543632974)) (.fork (leaf 22080503886) (.fork (leaf 24764858446) (leaf 26912342094))))))) (.fork (.fork (.fork (.fork (.fork (leaf 28522954830) (leaf 29328261198)) (.fork (leaf 30133567566) (leaf 30938873934))) (.fork (.fork (leaf 33891663950) (leaf 18322456660)) (.fork (leaf 18859327572) (.fork (leaf 21543682132) (leaf 22080553044))))) (.fork (.fork (.fork (leaf 24764907604) (leaf 26912391252)) (.fork (leaf 28523003988) (leaf 30133616724))) (.fork (.fork (leaf 30938923092) (leaf 33891713108)) (.fork (leaf 18322473046) (.fork (leaf 21543698518) (leaf 24764923990)))))) (.fork (.fork (.fork (.fork (leaf 26912407638) (leaf 30133633110)) (.fork (leaf 30938939478) (leaf 18322751608))) (.fork (.fork (leaf 18859622520) (leaf 20336017528)) (.fork (leaf 20738670712) (.fork (leaf 21543977080) (leaf 22080847992))))) (.fork (.fork (.fork (leaf 22886154360) (leaf 24765202552)) (.fork (leaf 26912686200) (.fork (leaf 28523298936) (leaf 28925952120)))) (.fork (.fork (leaf 29328605304) (leaf 30133911672)) (.fork (leaf 30939218040) (.fork (leaf 31073435768) (leaf 32281395320))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348547,29856974738307892275596510602104837,36348583872420101510567642270797910,297767842154853557047076814216054706271,186104251986539797038821883895200616599,43974660955555465882030788471492760,204715715923834479875035254791665914011,22717804197570936019325552790081763,2795589178279578608743152335584827031729545696354209435879,319035490642062546810317962949732339945,42512821916204311943080085215842538,319035490701483669729160002654377611500,180786690887057399296261342489443832046,2341300876828104719811335405163223560130801,180786690887057399296261375476134842611,4536095224758256227553485590772,32886730854116157514563312765433374896712696566008,29856974738307891843248747082846464,25151990491887668129870123727786242,281815159094122286975633414628268478737,334986226591506927531424742891830645010,36348613619248819020206102291976555,204715716399240931661029344854877540717,43567269502090665129625028923593071,252573765581478272060221599536183153009,22717804196366732980586532435136883,3169205089899514502266808701300,281811994949073091083036218040371122549,34400878286054996355003299541553528,145237709177,281815159004971260743622292214492959099,3644650234838908665822849798524,24989711405599679413259709092335998,147387617663,42269670743487100654289191162679682,29856974738307892383682901658997123,149531234693,139865002375,3347527697054309484932488565128,272040336582231908244263305,146312696202,281811264772426257750606996552715342220,223676219365146526047015312,3644632100508856551023087980945,2341300877964058310528334680027441021751698,285803329829589708031888176537700602260,2991094064391856910206391095702,232140323415797669238149528,28337441763843861025178,2206991148294064896001969964121238533673771585601999573403,40648345780556591932503439260586397,3169281252668872079474821173662,22068687928586473165191941049291167,25962752021863400093065534578921890,25962752094399687139706233443357091,3624840776063483376198047175076,334986226650931676194581820187061522859,281815159004983351034998308820271501769,34401264525765547754731697400451531,209004190203027195483829063202642501465242642108880671530757198284,43162096766047774152942870219264461,24990355211806855621439434022064591,2308641084901010426155525582032168899842512,43242750948432238402841872903016915,144701559254,66265298808847388578264,4199373111202938668743448072665,201928716485395986417762046632531460244212011824172450282334461764334802227879732312576474,1768274060123221133309754346519517548645246270561425684100210628294981905426527702809764729307,1768274060123221133309754346521164258504201340106938756652641478170811554128942772460242637276,203918009431035133428149261713049200851787590923447740940101942324153879709986699820437981,200934070012576412912474072694308095880277151704167287155948675982593407261169157874946526,191982251757200251365974244353188153510449476320393938822414684705622720547282760394904031,1898644362608628242834468969159134891016049202664079720718535878879240662389811817000397738464,297767842154862020708585894520412967395,138792767972,1644360053834124907879560590187592115753445,4575694797429831507103958143464,2003742094175831478059071972453712238383596,22717804197572706780649241734025709,571203542324484567502328329885949227640501255501765605665229826440640045291698839010323996545352924172783,2911758289621937579575088452080,319035409512424133531801831671721890290,148459852275,37321971159045143031472553543995893,319035409512424131465748481017742627318,2504627776457083889428273678758212391047674,34887626399937359663776897543148028,40891863459700451058728490971697662,334986145461866095073265998020944335359]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 46444605296815272383464299975926233346084255441687649568095113364220567108521087699159579432446195011003066825426649346141592363064361441724583493618206641417826918784398204284202900958913000678820511429843353142463952687421353686123266190098668427606816775385827620628894062260038355788568177369786169233961778128839157011809822918325601576374211992946442128862715441688449316535659733829741646037881336630065491104529568425699843181399780022750554490907020510961419585046199736414594389108674625587839934855223404195630562625137766295510090927631337966669750389669094323316229731899348621349515200800444420436431847302706251685840952575009935408285989899268161569913118107890160698797944500988943080850165158285912284455406803877991624298559135446373711479434437939031778958946720819328925413845035110667706135583350222866873141454302716430545457660981626440427175893958294951605085945645691144994823583780790291174618269763666934246674467106474601877389352986755332812536085187118672214586475501782092406047862506184686686436772043583295586499590364164019848774074452810194299226486803533220262595489735893243707792491269098524397230920921530537788789014423597410169676406777637867777403799038785737167015357967638591458991541247769741646718264744221374892786133957274272669787432970821532869873500919985327433831855727227259215270635913134883046638586130835398791691671816758821383349161990003405632343002650699024196405045622384259276033355084134118643101379811953625694779794905003485239020591205903500090088572702600478928870269925708444594644389547484201931318070100144049608888038953536876252601945136303505493095134623222885625433496474317809878268038754212606549934008802029208090978235555528182830605120383184660769522306177327477769814051394683901864006962474123268984688034664953141082856048332223583782269465714302438890039882868747849036853224451744158803886860470650265003483438061521632872192700238526672897738347854431494475431842066488394691390240142854473750926407088698727834547625509331807962679230603632159635238294576981386914335521409375777406429674317291673883246398265895604938566487488071998698308633714151995490368952570091461079711302065299291763434248076460549294147114728819315697865076009249627503547684171613279704366475359781513526713113443782114618948926513645639249002817774225840954497642625334156851793146552471699837111500170848082864145189637731579181518630049090716634472684825014671598202782619813253301902592249170486389660446921044965092785230769333156873367810713381904263229758325081216547108277547361475890714032819426814437019361470611556637526850692669624571479332862483810750045326582419092964761748000845717527532445814196823783474605308693535192262835488026073116238218308256666970637241666562766212868832155616769199310486433953017303123388869403293311007321680313253522467741219781389165721983332150919322805553634148562420341288992567187572598760818422399280345807473684359008074539112948921531734571536394892153476268252842362472186948066656941446442591119949732713084846340902297413630648215785752697486517027783150041633613433006649882230848814955103699543045035477229714803042910786139178127337878287788743164477313389435152455842041622733822502502798811906966170)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [34887794776707811614253449079099907,904032306555553959086944797447808493758212629883982344,41657524977320113908159717963498964063937754141197,34401314102605517420796239815283216,24528084718332081654354745201941906235385394495137608295403891111156421784810688123409,4575714140242945341170752360978,277024525183273767174544608786294517167627478106740398504734024754352994536425967611056667,44542568424457712653901311507501597,41945152189828673927506035142103584,3268289863133308068728265839137,4199313873395037688543783948836,200727545010068633427437175704557556262,273045939291995474037301550801119950446823828900361616765210312939207718560325700606792232,170155869668251019964563625116552663594,305741587804222453912633502745214980652,8511596050217367332167475542542968219309276669099311549042754073818374324282997034260969007125039,4476666848432088471460024291888,51226986577310893736816702984243538263930889895969499671433783,82218789639018702207973088394879979391055334478395,1101580559825538042718301262144090851154053824177017416,8511596050217367332167475542610379605111852461013923987382625680803582274851911673976140394435146,2236792334680026923313574304162774634060401759900959790596232436498759073935128949784436052555,63734730825566726285684529786689497741515835043088690582597559777660466615283612523261770831561458213239478850130,380176407275923842260080016913644009504578146004177493,180786690877146625427060612515202601558,271056646346356330119125865212870014265349171281089682794564579204730411806678705517400664,4199373112531194322840518398557,42837340469862738669863241236419171,43486615319706200879726026239840870,272548616055585690045592011957310476785650539733481725946885971135409890297716305643999850,274537909001224836614213540949897760146052364336671116816647827042982528285766439146132075,45110475893359959425771834543510128,45434994447018386152554990564086385,138791064178,138791326323,138790015605,138791981686,138792112759,138792637048,138793161337,138793423482,41944676733798531495709248820712059,41944914447302065171209562179834492,139867361917,139865526911,42269195287456958222492404841288321,145238495874,145237447299,145239020164,145240330885,145236660870,145236923015,145237840521,145238626954,145238758027,145238889100,145239806605,269067353400717180900058492815945383726020179693982835025686601124062442584225433602527886,269067353400717183550504336220282730904947346677900291924802723297157773818628572015268495,146312434321,44218049870799285927118155486925458,140937826964,140938875541,140939399830,42593713841115384949275560861864599,142011306648,142013141657,142014452378,42918232394773811676058716882440859,42918707850803954107855503203832476,143085310621,143086883486,143085048479,143085179553,143086752419,143086949028,143087538853,43242988661935772078342186262139558,144159773351,144159052456,144158790313,144160363179,147385979564,147384930989,147385389742,147386438319,147384996528,147385914033,147387486898,147383947956,147384341173,148459721398,148458672823,148457951928,148458738361,148458934970,148459983548,148457689789,148457886398,275035232237634620605923079793707233807225653503551007634972168846780356548375834108924607,44867086978116139380684467528078016,44867007691916920606535985130705601,149531693762,149534315203,277024525183273769824990452190631864346554645090657855403850146927448325770829106023797445,150607008454,150605435591,150606222024,150606418633,150605370058,150606549707,279013818128912913743166137778881800528029302709929789374495880661925632524476101113189068,279013818128912916393611981183219147706956469693847246273612002835020963758879239525929677,42269848960903835281478738002481870,127616597381139409817474135336864092879,41945350216704183943947613135672016,42594387324021037397513925176824529,43243424431337890851080237217977042,127616759660223279954587549687678735060,43243642335384419916664407853503189,43487744333112172858460556668048086,42270799756893072633023721590887127,151544324373458365521513712977047196376,44542112777886345611356556604084953,44217831937731452542039522345358042,43893333193531506056603218662593244,43812342201985809133755960339600093,44867027501375695995801217406472926,45435034065935641765066899723588319,34401264526974030852492955592594144,24649501524096189748261968583072688018092286599630426059855280977091650662582974976737,1768274060123221135123312484497811467216779267386326509007555863118820592468733998209637585634,1768274060123221135123312484497811668231166349420038946380139417548687071215066544009457996515,37159692081219635016118158491751140,1898644362608628244644493439964529908406123176478939064687449509871703921969227581446060282597,30830976061325863755319075576124134,3169281252668908119266956415719,3169281252668872081673844429544,4437086614293784211702045217513,4437010451524426632295009489642,4437086614293820249297304687339,4952064843050818288247934423788,3763492480381300689683561190125,3466384448821147227396076671726,3644650234838872628229737812719,2674044787859293618926168249072,216680227991626147812073671582868935409,3941811461496542637806823084786,3941850147122770305940413682419,3307889435804919377075756274420,3307908778618033211142551573237,4674761433972263605541853205238,3704068939906147500674024936183,2733473164185317259833700913912,4952064842608042356492755145465,3882421770796710636236935664378,3248480404358026903089242706683,3248480404358026903088705835772,3446541139975180761164048896765,5051104882929962842485103203070,4575694797429831507103957062399,4575714142308998702820923478784,215350837716757361802056450171237143297,4575714142308998702820921643778,4575714142308998702819847901955,4575714142308980677426222142212,4199315081582879438439014732549,4199373110022220940639400628998,4199373111202938668743985861383,4892629212726920901417802076936,4833217762395335503453115126537,3090043418600422826864725463819,4437086614293820240499064181516,4437086614293820249297305211661,4437086614293820249295157203726,3644650234838908665829292249872,3307908780684086572791647114001,3149471793893482829642153792274,3248461060364195340917863093011,3248480403177309174984658391828,3248480404357900795702069695253,4496456963213736239909952492310,4496476307207441694694159094551,34400878289681773813847194585010968,281816538684205374286563181400411247385,38944752137747086342537396467274523,4437085405367964597072870511389,305740695368295163999969028906449015582,25962722369331634563314672255537951,4199373111055364716153771660064,34401264525766285732600836907078433,244588337076039802588127547318951383842,40891863459700451058748290502497059,244597423605431251003163463579737821988,69726994855616318652755474847134076564959775740882027145438241211769888636769530893192337861103883045,36348613619248818930118715507741478,40891863459698679883016460899717927,16414829489969283978913743081716961672618578728,26611551472501989533895802172478249,26611551472501989515868194491077418,2341300877963929563555027906908830953804587,244588336937369961579110928389862036268,281815159054502161532197105648929248047,1481023850745019859579198114395175669470000,36347989610424589072672802137445169,22068687928594885456985493307167538,29856974740727514964384231824331573,269067353400717181673337169679918081358592783511876384884607386784847534239257095077139255,1211817838318201631243715713523550632703165694856564180834524260447976601258634243727499180655753747272507,305740289611161948329642283204863234877,33270094733347861947766779545441169638988691705218458243303460525900610120299909255999,30830530399283615249872336041448258,305740289611161949215212099532488086340,319035490404367179230296328083927470917,36348613544293942248382821322199882,19983776343617473274592404213491803012799566670,36348613544294680244246560344675151,19983809010724697684683687476414479662195315538,36348613544294975356125141701792596,5516526806482755459275999810389,33270094733347862217372830444839262909208362431011539112965438897487484831904242897751,25962752094399687247816819930993496,2341268975356205881830385713793776831861593,297767842768886324380384625457659941722,36348613619248818930129712503493469,25962752094399687139712835882324830,41378641290187205579067107781088097,36348603708474949747403141386605411,3763604910925408855148904452964,41378641290188386404907991969534826,41378651200962255605644567039120235,41378641290188386404914592797889388,1287211731689061390534399006215223190654449637381280622,391676690357924280350636441941607777775417469145605068152862675829,41378641290187205579067105898107768,93181836446898737465609506441047436784487570871165,122967302024486634758480929083760579460,69726994863763466029437765940994413155454900893753800655704714942978469072776923512976657274420892554,319035490701512684686700505707836347289,4575714142308998702804813190042,36348613619248819020208302120735643,1287211731689061386546065902521368541196404962178274204,41378651200962698327502338215842718,334986226650931676194744017943636218784,319035490701512684686790593093546546082,279013818128912913743166137778881800528031860516228302632201397319745702169541932499899300,170156113057150545239565824215749497768,2945653665003042088581688901435088437089193,163707095801495743952019379278539381762534942348203,228286848015114678893762991872243422016709942312517779094684677191918695063600835221558188,22068687921332918247471179847046061,34401432944849288871359028661457839,34238985495089327422093531833013168,37159860451945310204367207345001394,69726994855616318652755474847134076564959775740882029703244539725027594153427350962837403692490593204,275035232237634620605923079793707233807228211309849520892677685504600426193441665495634870,274537909001224836945753506481545736943979528624611828739466828185224785252163910145446840,6794666874427430964334647017627693672864952515846150320810748020528059,4660468099328200743428171859348325602598550055893615406642469757353009191685495300129444730652034267528301700534424343484,46605715477242317753776492958358183799209707389161536901354429,281815159470450015765102546134716814270,34401264526974473646414915732411327,369546073282943220349425811689477051329,30830530399282434370021246505751490,334986145461851586930250754379193521092,372204042546194121397460360335843201990,6154876281482826839552003768441090460240063201800580568009,27748455804794756830026510030836691,21073670942222078823266258302448715585376460380673446275953365052610612655626630313738599416239045683508033204452124050691065,356908589101488369437269097148018037754,24395938915641151418728764856465294587428866014213036772147834119300647032539655762744977715156219083022605860353673510167879478937752575]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 170080831870886186041734554086013611979729824177048119873242813296767600941409242488174570329032661820091285390335981140513666977917693038341212626228701658840671957667182330230711846077957775478739856485668106722945135467975534948880315803536928610233192773252750564386692562439732805735071434619128412549811453104905996114561125335839423419774772696092073825927399225417976025501717997351675906360887108966054623230062652263962344223064957875399274106168341194377856597112817516764389802330937598852177934476819958343265017041203853155576644448783928533789564025626399194900969820006723273819894247537452611252809829917543702507928492603837073081536896898170659769134801599915941440218815365270323733124488622793205536743749146449854940146437594611819739660356863913983481958332096516144317534499691585500090014002382087269343540097536415425428608509233401201467300565920321418472880968308285500782077901681130036706571265448751723299143517787281216863193044442759812599946008965685898325973156896271632913044803110979060493386950611776725388321666343603748093860733107798413142358927004896537195664981608790385970712667058431937096576095802655514557812104778512850081555787750329257346203259522756101058981204307514293577408587778050493789014247398016851130975241793266439242327767854309390002363551834524145016668595125310263219965936056857129623616422790336997835879081699058275688367988558295457981874167060689032381272076009606687860366988425343602401382507803675799018053404422445980632390363016534040158843688824210923061246892516558299768238786812558786063686892220955709468714435340817177655317525111283363942607055615198471668954087200983983233278313060246334433417001152732189018392077612047019833681828758253115042450321079380329273745478251207356144430815779362717627409732655812446868937157112533793178036964955326099002487835897487394143646869533894865180774304907192464561248105238110292029831378744929027114124952249868198955862021097384317984473453558440385014066913632800129380434215433981768608051916655927165197426472636418624435953255229289352530778290805978850455717836745064926534424092256772027576322243857793102832829854754817047942603435719871323750991616143950943777236257704361576672381114112158524511167130857492104413748744818799339304323998718130718180453821246268476022884687161196353623623987114480944404034447322644705132745330270406528848083563225180658019259207536609542168334714278856669646601908814763039568458674059972308276290017656552152904106197014427011058880359891295046388526594839140922010406852418104753161561726557248567209400307860999611332456064799879324179090441517224486140891425835951774613872236201463241277352143420009929223302359696065460943501175873366996592266215378509256101887241397085957647204126414895294350361548808061076170562092863930544674340444024935457208975111002329127615964404927647898984656854330061866580886600103899446145748006685072599250794113340486522704744033033800948226669902647870272822071351409461812379457747664287163119161336890223956224362757002174053506862328690273696202501311845399333914061540896514136135859397862105646839505897530346483718090425812524508886981537187590001232065680377234166730401074168282138728614632387987345158788070286197870741942138926845063728443080803596179242991958573602227741007741093112178681260849867309813173167645733965671385234506375169553164100331514459424408468346246789837697767640576210202990697195792630138347461370095073148698943163255311335890841553448167501894176494101023854358795666380827359034543015881301631735079150213022227599518371949961453459500298997530122780536071037810546674978913095191070386801739297290374931808053250302420561611686004812147096749481533655527688542723396721317212065268654693247377251854223385623750496817823376168277513838119474219772468535419628106046808355089099344903856607775861917148686037145266479868462896962502861713514249309220865598646150936515462597922743279984084547681970602826859941762349781827571594734688341448179438957982748279798755551853227353310023612668692717465474172154)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [751327671079381300143742187551609514912241527158019142,949721497678260896886654642025969557550779366489610763656002822651967522751129785012713624484660722046060,36348613619248819002193903611188425,29856974723799896564089489206973728,1481023850745019875295676635358312045745468,3320379818487225754949524332162969597910865619129021991666946491518582270802302273,36348613619248819020208301852235076,196210475538831934647383962920441103879534943507786,7405832655303098032860191661279645585153106096633852204365,269408099156990343750078204944663368059641247310124366,3666789717468756055520180534594975302442822852179804280407148453795154,5268825141150053860269454464339,200728924837970407901520284693911999891,1108272408001235750387120553821703246287438796964747384725984764235998438329845388591889487258,38483200975587119560932431665571397055409928195679166663593840051407930660633599870330731435040923045080980362660,551691821498705228800536376530497750837985396018699722406223961322241087556904113771479127152674554353198851796014540,96427268349917295493294766749517722777402472100565562131125716,11240909647793338245559957897831933917141210581,4575714142308980684023291909596,41378651200962255191273814338541022,69726994904505182084494095814805563013471669283169617378476411044327504372943331578750595361300125153,168821191800840131848027118312841203506587338118631,69726994904505182084494095814805563013472271933985053831582621067365277444054408869403340050010314216,24528084718332081654354745202064505878654665603806276057575915845845920914585376298473,11419206684459291127826202024778307053372052975,1393966065514727857230411935946739586700789,3049099504547007381474554782149330145973750,42146343004153655092878945001124683252051742628957988938384356517647360470797073859098549062774834452183732740860729295934972,1643411102991821406254633733224223608536249053305050623]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 12634479902508359731679008929807757896836456901940543692999361970190009334373747600858541634106221465869764753991223096105968454639535329780511121749180691285050114991524690918430039482054154484331449514335105557550095376176273896355452248578089044619026573045105089131890254619657654396276144092952497766545205071944411763303455859986069260096297898427676349193056313218252706208477787318260859288596374431670320422804208221443428704871717644145898514870894332557635467637891936045879949429051125126024729038503233294923442975473646094468980475895538638356366236750997149726801544565210922434139891233494069134974489188681919630505827727846631530807124981624145261815674057478729228706647620931864002672368989986533750277349407602642310101001580271742652066678552703949768243203646253322109495990185145971267025259763075499850350382523695328978634346980701890805918112461049039221680721093170223985011424587184608456772964186617588545755382355050700557646928776496531165365269930016232360568869777846248205404734735482499845075415460518322941972107431112447023851086014669570813534765277484747081182632436729290046154018198357831661024773740554741283031861371866624588431087462326143453957400514291749984427588004822470157715041845251132106513403276110301713416225563374701620084254241659048706195403557020118585412967575917465318376243545500515458790569289106197669088289847098426220417788512602073076616004449440198127100947264659575702606585422025438311663941141077234292077660103397400864290838895881700913320211797865889171852126478177384805952519478963390005050488357669281799121790662269619003236427329036357899723005595598315742355170879540918480020185481970318597984899973440307115852661818102847285731672433732453570988987274050895544580134802180867393593409228533713229224734192177799749540429580788871760426596484266893110498835380530898299787061366218758186792497564377090429534619974848876104033868598238223563113467321289492938149358640420081337494165884555964058129178337280309582647740214818707214727473041203235385125416753666503581883345379941829290377217564384606668139964867343645219945496604695566431834318878092426033393763079361754152164994722433477987636328545469806429528374873136324486246514534995671097462336507464536720398284844280317092883660227509841149382415985944685693895856948224986810099871816202343762112727104852145042912340150310347597372835087184161247260006506032677594899607845445654824403243536761970770515844301276227277158712200893913303170068644099381733975084290313664284387344333724587362373590306430524370519306641922449601227292454046899828825342387496981228105927335352515783099633657297024222154035828311471151316131588415972204707579584592110507037205995154106362601574703417961081221616018962695890130127727570763144432280713511549239291210455420819286496497325794200603330896725177476325320)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [5796994133755034577786113395244497461675590118990002115650786989184566,2918332036073958453217871385927123748329026,36348603708474949747400941826479683,364893288519859483262943973452960306764,29856826164950110480508988338771583,4679299415441067845847166457254525961239021627909280290706239126592821861907265253182592672888755575092450948,41378641290187205579067108586395299,319035490701483669729015869874115712750,41378641290188386170687825192130288,16414829489969283978913743081716961676645406449,34238985495091836323418146429048562,10397712951781865617691682382360370661298580483895691843317,297767842154857183824535649307485181691,36348613544294532688325962169227005,2439425823195878592472441344927449115694849,29856974723799896564157659196331779,297767842768954025997386648549674227462,180786690877146625427060645501893613322,334986226591506925170187436274468263691,36348613611995263976402144514283277,200727545010072261828227523482348885775,3248480403915305045320213468945,334986226650931673833344533357150344978,348928272010818129802198241841128773396,1039013189845401777274281273660001813095200880544789866463242172525389546272777463941713467157,25962128096456232452716146101065494,341258444614200919313745958197302217302307576102360856,319035490404372015081274842191508805401,2613538737392615551172728540020537033758490,2297739421088169939501042668207129659283227,5476929649892202222477537253150,1101591521132577405905987367026640840396003506485925663,44866938387828230500183356050052896,85178064500997042872472319033092063620190626613237173457098531,2814859607507293618933214021940750292457252,446096283949101959950210855,2989205819798077798507227785252851453859624,353583896776798888393265819896591226666,26611551472501694385977413647636268,4575714142308998702785752438573,8438462950027488275032746026440495,11683460271360928952060639893886770,4575694797429831498292830639924,269076216857204259325090026749644489617224637506310446368041555348365264023416065913034549,19148843016445345784024781799429944,4575734691981878789866722367290,41378651200962698327495732555650876,446104400660633770826766144,180791640716103037802978328794078910274,362234832558000212017263669949102102340,25962128096455789640779783964759878,285803329829580036330057194135986018120,36347989618887069809970807240136522,29856826164950110480566163481204556,4437085413632196007489959270221,1229735796255624064928539731925942698372945668600011638895416427229463235649959479487550887649322451113809,150114232941360360520389984239784742288265542176752152036453718000952607058817052006036506889326991190,7405832655303098032862185503273322958962461807224272721751,29856945013239396436858044321011544,200727545634048443732645679314963470170,29856964834787577434037588602558299,3644650234838908665820970751837,2989209807968922211905000851186354768156510,157129178440825475785569305188822543174088672089953,34401264537855839094671104567023459,29856945013238510993142506262533988,19914371984280752450276400072592597764486571597561891083544396689228626163215282313066,904032306555553959089378854991524403604803207920097135,2955855452973851280430014272148134914850399103835100559975686028298854211208902516022020420278376727110821655557304897497548416194420,354244615769565360657607717522465986422,360822198849347080130616976580582875347949109354870673825156985876324976954211732912844289584762784071145221625647570495306045304,42090562382721712225642074846662540811777272082869948189819489773965585778364034882151968544118271104512489002873,36348613544293647100473243922863995,134472423808343525672186717381100637300792832268156,42090562382721712225642074846662540811777272082869948189819489773965585778370016408083477019050677046962559227773,29856974738307892383735682780534655,1377018814961397298710094143134070100016189727008233346,27098388727737259745465289083918213,3644650234838872628229469378439,252563705030939839788697532302248220553,186104251956814728986137381747525162890,1644360053834154618443012178489415758813070,269408099157033899893044085076450046244453651451058064,42090562382721712225642074846662540811777272082869948189819489773965585778363370268154076085886671295802996004755,305741506674584039602324779197553579925,949721497678260896887383142868696720704336762160048238823026265197691535357817752794014600995051095496607,24503042582760059558288850816505760,231768110669998565020079765620670154834731833066276741294854676498010732554166230606976929,4199373111202938668743444895650,344805887039256266552459877143859534330079412902870615571001260228330098361187627470902971798694631108527967864723367,5138008103359584011919198589680485938937655283553460472390074435298533420210453476819146105666822499412842410,4437086614293820233901189404587,354245183993957794326849152608494524333,180789044280397931634582743388680099759,42090562382721712225642074846662540811777272082869948189819489773600210369030645187769014004308849397064171362226,289791906767859638938543304787067803572,4437085413632196022885269641141,37321971167507476194809173950994359,2504641069548526305335372002714241869420473,163707095806951563424863613256766459896982276577212,348267877318712142683245419468543039422,289786957275600183955413245449687635904,2232718262727357972854263000207688050458092003105538141926028402974627001957398214076218775490,11280538133259982205459231384879482356524236259778277808067,334986226650931677965451300632585312199,69726994863764960002842968330799021180127308820639044758472457908557433078398292329361042473604388810,34401432944848993723449451261204427,2417957532314413218604419279847526140283184925008571896675100736611160729233414290498673177561261769365064961331903613609245491173326,18457301995443837480417649404913108796343133393917149581138310399309722893641515427985727729211344,212686865157322237048653658938628544465,4199393661761154389335370635219,41468604950067456088024,2703702151933648721566110947289,34401432943640510751799977752795099,25962752021862366931282220647487453,180789044280474099126541025832138446814,5002634209217168460701971743419709755276561621007481444326,35537218124944732582975341588060137,204715715834672573900997489475398572010,22068687851210498055109441380161516,20690078347217329317116301106878447,2484485358861823792242048416588328819165210972416260976889280702775484901190466248899761178493619032975057966468754791131928504408063]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 15043077236915479420975202117992564327510521603500687081115720655612791371885567858944714292660107372135059702383810765361483738865041991177917598014298368588858341717313915917125859804094636145716988410169397578362170845455058472147671831084813504918883958726866531393000774046434964587127914211062392376260080420835792259748724101666694330564251908362073477482367383284080783153506339328769316275299169962687521736928529917105646141079597045026034692594883799648012799615636915031599930549149427329958601552859108229027522923431005559857238835310203075377802563115779259220163979222367586449613808254580890460967293375700002527813446021882697554720509428215666422973649236233544393123742176604360273672581039506399074717460787183018507960973588815053657397349532907459187933297932555560877232906020229901318680065862255583197962764218372934334811844835697492409603721164286086996471275439657424251349166557137700780302645616508702004990819044755422677085842604204336318533408595013492896808664170231248934333942701237688668695338411687730056463442065805338822147871022683700275567650612321882011818241918304841098190783328160554991255856772999960390259334951005287789226771717374930345758696094967066141217955332657614996517515209491411525949394543324166638049289330709703623137389305989018548846682241157808315092787256856096405244963836367274126003205713259373076608349423448634977431364127893240656544948562804074044593287747396367799050328394635429325639741302523441179025518583693019886696934518431757638542709532270852771814032720005775348767979161799007861043605304905403148217218109007000123817169126750835880339216329807006192449851272831614575616734479208880170102309007399534219218325865246892285269826934017943550774378267571846958276104055579834685861191903470031289114934277737757034679125711633219354415005135277372757601713591689729578789404807700862246251598559365115102250128868512740422743909885200458082867321090146087701714493143735455416331254641621243696890998339067869369498206877870488178256933617009028363895269952385530200368652189509283713865311989393775116168507220024083972760982380643640831380392466191715389617472535128149419760822050676108155635590752988903445284205343146390363382322078865123375435592823908101680828031309027761029563427582152085793289163441380802940601002644038823107791141855488971733229518469836696060168600436025359384530143695352251106540421960670696433862823969906974428585299757165919086246562769064913541605127850301822837228409139907469559576518366746138738937483014684388983238583359812729836243984281563391191020002833103334948975833405455441184008724978581817514424922017056095377335730437041782716869023214535832746744334779557238616265228680416625065042382034960428173303270640975355874921327334257355160825570543345341483075598321033937260950432275112471184761978497337332106393438303543254776121696578943511309160108527565408560175646360748404274711830766749264384522548936205167241097306302978440197771531738468859830023071064071150048834612306490339953557955050243529042996884570377312179583811338676817353539572149137000384479020184339134118021303875132994623069209028383958814544908362495109309782758184215001323126907334220671972180591286725883270183841927135979666229573140767857897314678137502058949)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [42090562382721712225642074846662540811777272082869948189819489773600210369030645187769014004308975500055176910855,180786690887019922300471196623978010676,36348613544294975410161736666749031,26286993318060046896767398479763560,107672401642208914668847549764440535324932992090149148984907887,334986226650931673685770576366206195864,180786690877146625427060645504041392281,180786691213873569667601768049503639721,3644784443313814243617940183211,334986226591490001536878406972133349548,40891873363221060489669272447752366,5051103673118321141768980502708,9926833213547353970521852645325379363707007397627664711767445912824063251611712090055449612003040647990253750,29856974723800044570442618959861943,34888270128757788061640817137621178,2896650335486922270927977336381814061734078,119857585710319015125355296985217002404918193133759,3644646608061341673967591004352,26611551471292768566362782057076931,3308045391662886267323211520196,30830500677841897302371705392896199,334986226650931677965631449019753175256,5620277838513471104152997434859958932336875737,1287211732179710479923571814735222447685150040179251418,334986226650931677965757481639330191582,41378651200962255371417799433361641,334986145461851586929980538401551292652,41378641290185286793371471048579309,334986145461851586930250752176412170541,351586728002387962581041538487933835567,3248491284690277327364642052401,204715716399240931513455381269547981107,186104251986504738041974677508349729078,2814873566510986447612229861306187923953975,1862167348761093205970323260641212109592888,42090562382721712225642074846662540811777272082869948189819489772869459550365193728667171587950707887236205091130,23059329904700641910780984190823566856069159228,271056646346356330119220254646090812027683952157549589649478758655132303609777009159870782,69145772936278731734955738222617690085625003496784169928325420181098524733271859917450998037740028680285408303428,4536115777825355249546074102085,54455112777958980426054,27422946905149826026989546490665287,37159692092101738334143883918809416,21905774902143333542426947486849353,32291319492581300620417374741436746,32291636405231357677767748917238091,23853123972656866553195402505591116,203386325559850936588295129537867520333,36835104198083304975548885372082510,36835133924361464071286379633547599,36672854840491326993900825301064016,4199325962653197797241613719890,4199373111055454801342875605331,3644649027684030461684249827668,3644650234838854561045811730773,3644646608061449760358647896406,44867007691916920606535989697026391,4437010451524300507314308258136,3644649027684030448490648082777,4437086614293658086721343986010,3644646608061449813135206029660,36672854840491326993900826643241309,5159836853209985630387390552414,42090562382721712225642074846662540811777272082869948189819489773965585778364034882102444897622609915191297677663,42090562382721712225642074846662540811777272082869948189819489769580946969336019332595162695938398760524901882208,42090562382721712225642074846662540811777272082869948189819489773965585778362041040158291170308915393922068486497,42090562382721712225642074846662540811777272082869948189819489773600611798789735565491192844099155207189501679970,36348613619248818930112118437976419,5308427139790646515001352919396,5199432795414176724581936765285,5546268806876909395149768038758,5278687557543279717963870378343,5278660957928441062175480715624,36348613544293942230364024766208361,5159874335076400882013458012522,5120204632899912386988392814955,5437269626206829298261298420076,5358072899601013922925197597037,5397684562711358952885683886446,5159816296010221388152397011311,38944752137747086486667977705920880,40891863459698680045194426265114993,5051103673118555368540612794738,38944752137747086576755363416119667,36348603708474949819458535864703348,36348613619248818894087720539560309,34401264537855839076652308011030902,24502874146737336648951355551455607,4199393669877974005338281744760,34401432944849288853340232105466234,15577564092362419610404890259659131,15577583899403343360427663064013180,8511596051710976398041439469068195866306225178181716730797524852327758280520666457400918864861565,69726994863764462557960010419604079408261430033189797115122245685693744023577157031317122978872334718,35374988619123491063346348387080575,42090562382721712225642074846662540811777272082869948189819489772869459550365858342665064045887159790766345263488,319035409512424133236744013890695731585,19983776343622017019636671540078572498660530563,18457301995443959082496186365909648844063550545413006529885031360920031026631679914259250042935686,16414992826172372935346372078371774988754131335,147926982216577347563930140810980288360383009779775539556618646689274105844317682792844577952827480456,157130338340949876287351654427621723573700173142409,41657524977319448158416254658033963592196535982474,1269252069309309767784629197065474934240549375475554699,134471621232004077869383223513994243210203210652044,32886730854124797821054468377034102546341315058061,32887310717063413337113088666322112093838343510415,157130338340921962499440171194290743612240146373008,116932263533857536659232071598319016421005533419921,447606166683197760683615782468577704922341420401486074406953392533,6794604315927633450776279633827625209982678424247710827861520495024534,330041766593454182076881304,26773830569670458128924066040617369,44866938387828230500183354170775962,4199335635830786269336103491995,150114232941360360520389986052459402809339215136967949103912255751574836598774286424906127148197648796,14151953126166178239683131009727262818079879380607765371441878533495430833994305071293449154107806,110355506171332270396682402819027104447519955098015,1269252069309309763796052773776183699364047160143354272,44045426392708423395071100377240362059033928528443982909827624067044426910739198534341649229855319492023904166313083415927202,2430953611362396539340380868236401094297677196968004233141626540062892783187368355,38944762012252738467190888383650213,69145772936278731734955744190860606970781627412416467132783433216883440128748644404584400829371989850812269566374,37159692092102476203906832300874151,388070205934956382462777770,25962128096456084878763556424653227,5279133646005376947520297605550,2824649826625587335597751313562497305232010550500316082757642323790447236680521601471978776663671397750434696345117890991,319035490404372015523870596959331948978,34401264581377316174745946485430707,99063208372,23059569502703561583224357057891538744301951425,8511596051213531359430912193822757893153760373224151597578873303115010746459276978681971935910341,126048834611683217209884935352998440941781655921485589804872464825770746795723030885794311648496359881,69726994851541251325001663683010600753993330267207336239143465549735550950491625517712552285471611338,2824649826625587335597751313562497305232010550500316082757642323790447236680566213851411579379985300014967430885249489355,72151925799181246985300251459544250555344856798860203218922133369468313674065330737865401239731292233611637529036,8511596051213531626250263561023724274185946711796436656741878116567930454308372708312502612629965,8511596051213531715189443603648560752809422978313314379414470400842287439490496374890528032004558,8511596051213531715147830379705374370480090920983439886277954759190275776348833340349512266389967,8511604211293316173419016293374699906202609275394366971720582340609683568641390068831863934392784,8511596051213531715184015849465561556148943088391032133733848370311085538051146800640157104052689,8511596051213531715180397346676895425041956495109510636613433683290284270424913751139909818751442,8511596051213531626219505845419571400590681042171716683872822402454653224208343729491591315954131,8511604211293923272272842758874501383372564299446266426196758858432868224696237278934118441261524,8440646110385286988662157239002805918568406176521673393776636835794818967388174638476367816324281439587768789,69145772936278731734955744190860777420357033562168546797704911181567785583766745363253435582480037384161891293654,69726994851541251689326215051659499403208421913165423179509902246363325366057962297942165017682090455,69726994892282966226842923354593560044390905907852571326018034183057589461193555433518567848235080152,69726994851541251810713350901709997902903065169374658046636372948974378402638401867691445021390772697,69726994884134822321401229297563141979653873661078913385917759274252613718396676239194130859344107994,8511596051213531359430912193822751309528593044140992702160180981371828212993611450579725706172891,8511596051213531359430912414719092428984428779270634797858495129014488451696517037663445953124828,69145772936278731734955744190496527003064709361371147690175501386572334301444469203018720755653992830685914700253,69145772936278731734955744190860821884519300691587589448963154517724401239440856969230026734192296422803673029086,8511596056187006957368428262648666406327722452439645049579125234824262177564370541340525148084703,8511596056187371207785720586849463805435251862234640500861447510984496892391196585894001124678112,1030352308396641478108112775263871267675028678275398874991849256424139219495435656145685915819091456793057,69145772936278731734955740709598167016012805603911852421217273814531345658006834885982188482075817335070044297698,8440646110385286988662157238958335423921396591749584908995058016559202567574282259666870196228617365056756195,10128661091753979621208217405381753744273206930780763095833603898499256585547369602323580577024603945407977956,571203542124207261893243739560391837783797962946422052487579068181732477688388669247177395420824858630629,40888108580341509612962660781106400262807842184108392664844113859860787809077687293833090418288855206551844133350,4640544229233920592755315663363467602531820197377035058049297868358601031178805915436219052758692171078056087768382151143,69145772936281192458778870583054238905700725235864327350429854451337612634998895500365716733826450111990438402536,69145772936278458328615146314370312375209466930099455845499495646300361064510148730085619438628776015858029926889,69145772936278731734955744190800069017474979528702313613116676215735210370046366003214316444675696625249228528106,69446386386874329200806794454816684923496552987541427761387205140912515266656633540438271227890248381177125771755,4640544229233920599475096702578075987185240164639147297755572652420272938987879660979197154548974851201494445877459261932,8807608129782866974004706693218430168894793487157197427109152764558722214193930838491985930886265726927215085,360820133009067404452422454290353045987605942505013107997307896357227945252775514393326790490974777278659823963472477264508197358,36348613582981044305644446177335791,34401264526974473574346326309706225,676059967987373452141364326253952152976934657837145585724801315071849802676353488062688707912434721950808017356757503]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1017230747931069931139304016717047376362596706836944618213259608097926347842383536270401689490226316877081418570593014245657074441116043247619079806006623261669733316185200815969724328753696018496444543445999440295752115182940214251232139969077481031416892714103273644671705519604433435155125773455529154425838840531770108134694936111177924172533893171293208278849182283800923197387633490714761219718831352208006236568112144155678881543212691055710549989946438658180675710079811965710539595907756942438932317759052743404445224818886250824530590762991203932231419227477336254791594178098800073151083048177620912257107227223371822184247533271090532132380186868284975121071145488482931480011913410107864752506920337195863492303565798535006750774910054801674504827845522723848440281733350049375385647785767175987689963142740832422627522150675377146884706137054211166114505701216106754551621428131819344074800230980732791957093768336591747835265386099516968746245891543900872086162540823246510033997445002603873390972415922428918440767370362162935617706165819620032925342733841023501411783028189610301819836992588446336639236858129133166018094432552303436452596345180539374602127105642976580120763321854514986951689869709708160107099631245626271050427631876421528913457980443214474435031344484598446764501513546064917941383761488866802012307369963057789484302484277191589992288185861057415313491747951683335529756310663896886392895846663260358695646878195976522126360841760541619496872637024628958413853499996272123882110056116463737888575267072527990080664425304877548959146969752884910978364076941096225706572198054548268139462586735674274344473514545872083344123908449452827277290237259657819028030415952557075418412544825279750077340456728638241208111395772090419099967535950958859865969807806050260699540695146622850228703571352099834228656198162169179264639502757800941214494609166536014335122908564907924635924815708339451399201795183818951752061266713088780147213615564354041452211407590942300826188527301537291132371010019893959942264769624016248527626011551274359298855963984527767933118844269698038954977390061767114288010214507818902285744814828718728591642928780985146846812957329758616808483275726804501872294779327552127147425474321706260899607476917533948642002309641804437585922404349437799010916171376730572245065687976160828257954184921563480995067628363223389721699015514229366962938334591981374946144879407544253250830131199185052564946273508778173927924419242062084393523302804625390154093504900151520664403599008405259990353985285655029828422804684087368871561337756705705352666095785299076601108327383725591933152844467386477235248206626653815529952278427130386139593486730825285155573176315348044724011305261765035979652443368857537838280503667810983253992068525597657203496117794236921685300078303743844006304355184740025594346889243487187210593218128790536249018911992968936146651380997849828229530322119686866492512439515817641476897160713721836118088553920097607391598250207845381738059322912716562215794016630100673862187469759048904452164436116681745874808021099092169107471911318371818372164941408943673302378827206663608558365060066819914868096600177387371281442742946792229494368146045924856377458042921549159305990270009530394508438517185425766599491008580420640737097773777697747615460986655241747583195630559887519462072072941680984190193547287715868625033723100998208536757037219714693755169761655652110072248699217514869812487813547827708087837996577355240764283606502621349169347378929185750617295134894251256333861862722022257543024804942226940828012652044719353805198999395054990132660)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [126048834611672275673406401143123171080888554461792474623365536658471251628109728148275218392728246787,4437010450491282843585693620743,676029001627697357432015566186393421344869224221028548834273508210933509234617670118081039107763022262835086067079688,107878491364148956194409894393100151851063487492381602188728841,281811264703094360667074004142065293834,1481023850745019858370272204675566182570507,1287202231928277182200142455520274339261030427176409615,850780496270947030184113091622970377538553910440664842034571483665,656358961788357118175860275486096937661796304402419519988585854762855997951625705906271612145503090989510914924976661,4437085405367838472092169280023,1764090259550600431028786122832968908118553,4565831178013690097371721865757,180781498273245108719594865625443506719,2836646320513669412425570823782266377968160,24528084718332081654354745201941906235385394522360197649078968188226390379352145041953,21905774902142890748511584419682850,107066489577455947733575308234805715739897082639289666769099504,41944805523086898376633254590782215,37403298918646232928454766711544673,9171381261204932511828412091348095080017296630266249026408,25962722369331634455210688206871401,784085683530635077968717756201354253310828,344805887039256266552459877143859534330079412902870615571001260225332923343104491225302493523630414193977979117345649,15386820631307650839028915008526215077310701213480809273391247323516951860275086361840304422755194,656358961788357118175860454747252997982102470286529977157154214952253703149735481403939813206498528985963282391210876,10142324025361441522929803233074159,126048834611675259734545495926838361759945965926422969185415864008136975031764285051172134487599455219,3416560508131095548436699401614850582113344530693132431321189497768050279810898943]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 52768987342672845194688100612599170465698427175647258436770663717611115179191090279178441415039886287975917544454727606819319088516071620666403596463590234231819082183832007065418670178773693954563299262995949629216627088407475667526144910188574408544329350903428910080804927819426272126809840873130019032782536194947694792441067815656924076214355705675262122287358454910960182263723257881720320512724676250824418534408140057153902792145749864832576469151090463080593681489864363161738243287448476131372678469822489926928918739135617166696227523891241166692257147546331455418340604270612098939634449938721731462369501269828135137320266872547172409457902810310230244845356406910160425938333488006377917761502154715580650015105233316575196071895914000259850806842712648140295537956308293559676594416487341916171873465289283518090110430165445162251933933269919062925171632690855938970478873379482509425780017155109490368820311281322174770329079503046507180462771593978330243890085038128807293889551368554845540257408019395969226294717634025431924096539678924086162071928676030466260396328095823480470677341807387535487954759874316573636601525733930494136742126990793045953505813337390879115020684919537181624762540238098532436210393905797206354125963639577020990987569365659772445233021624552368829642913983540345927504783838606124697330399933073320447690255329301292584268425002806670255226960643669179921046630449482448029144695559319188896618350151942449026397098358202047473264722827215519837541773597324388120479631674374180621671249536187539944823806308860269676967280916483499233034006732918291912053610521972089619153122668250992039406900707081330374472066283609453721481421833149380107033037297873307651467453273416701983545002668051816530678666410639245334330008114289278016800175956252755199146850464434308882782234826676522473834241447253389293720670265461226025541581883798699574093227452222758638724422634733402452518541175978953439646891308830730727777765097906722336251514306130221558360640106587828236639980534766342788065251118480447556332776421303705249355229943346178232119444279305767552790367444847456155701583693108348940703883602011032773371698005827716521677991924959284922976848742881864940025701502247068509121846556461602989251546696437428764812926269482972553998645586642253759318828770519529159017368122369768084561140205521540636052724653671409379144080520230037644635964967793499426259951364070618800120475513317278281573535277317113852645339558982877874049309341228505158110316972073703601125587149232431999741924384696423175411997815233904702549107432438723089958517047573947195371217771865554055464414389420677508737607943111044276695104846809054683152076997880133385051373352983738746819709971142759818321759625679249602552680003430588170471269540078556833177229064574543994435144545359329012266040723132997065772060)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [56446249137612610478852692262095627793583968424840726791167015,3654504183290926645164457958681,43243008471396465965006680765275418,36348613582981044431769426878962971,42269215117469833962630544577699100,137185238301,42090562382721712225642074846662540811777272082869948189819489773965585778364035693577104499637735447086036524319,366309541181893057318067490,32845135913173483713503147253323524878160665209175802723029626561270224807911269899556,1211771632513055842871579116777572489257691062253838768205435348995794306983866007414109294595923771956518,571203541823825934336344291125976437047016382398858422309906850942783382550544778699540879018913066753319,4679299417081505889429453139607999684909256923232934702773979190291033897787341879699525292438063025242610984,4679299417081505889435421382695334416939322307609804082264979659551884392672787682137070032446766901725601065,4679299417081505889435421018444917124615121510210696552855184664100602070396627447422243206402213425749007658,4679299417081505889435421382739798579206451726652455340508315816167540066784393658728221744705805543507336491,69726994851541251689326202386899739071749547460088937854269980794958752561621270482268914152183536940,4679299417081505889431940120084930072711364050915427594627612623111958632762310410889969628226717809878605101,4679299417081505889435421382524884841533172555530139160787014975206429374571829013102316924399233552103873838,571203541823825934336344246655481790037431610310373640731087615326383568658165969201920783354838535740719,563979546506720717335901170555640845630100887024058431706837074624835367294393836075058583444505216667575629851499824,4679299419542229712561813576156819760630996003390356807208249429378935624822924794418221378859494730272709937,4679299416808099548837544892230289269372690238518851876849444392127365136076154514320926181185398597864234290,4679299417081505889435421321986931534885288841376619494030013826976670672293427643017932228106007989062835507,563979546506727437116940385164025499050068149136298137981621136296743176368139379053160373727185340105933738928610612,319035490404372014933664860804813430069,29202631740250242312155932779720883849965817581789711091942142905718110775640066661687,571203542124207261893972336733994731632467353371673143773535520224259010279162054414264004888651567832377,269415041646639487052476478322663701749358368716332348,16458891953818143569227199245614054489710501187,25487344890047761835311400015360962962777229772060232689785146040468578135807332446444809562268499293589301950345485593855363393161108805,8807608129782866974004706389720910678607292323102933390495453067777454028543315771631077774468828423889460551,120541453640,446097317110909466358947146,136925088326930760595301629074065333580,1227450119248225813985518365845005074411212164635817976449002673357090763954547074790307943177838895078734,676029001627730954970680778228216355192954570918331230508216487977651433955143577591178392347027347556878156906470736,1256566800896537268722765115488776236715821125691423283920938686194629637384739635363934119089381508160850,37352234708708509146375563924111817121697193476127594987818621377719250231886210235672105056671322514260941822740593081687379,42090562382721712225642074846662540811777272082869948189819489772869459550365193728667171587950833990227210640728,10000865737349224862763333200505815499650447420584117369210361384105457238695630585516066000885859859374316890,11240942316894404649329824191149957957310029160,4242378712779976897796057850690280844515626531315454680439,2357306247030429951114795392395,303281904157937472985456203155066277919982425180083257344954053827993140408272237813444228282652956728913126332676944099752910229,2357312293725581489278889860572,94907467507469072060819555301767416234613090607086480537074533381193254180954448960411747912985738679491794588245274684481003451252639636991]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 102929650068283316629390836604471392525519189475464066979141322702511549536955807205602833276534661999018040594766544547724215715170525775593800688721095747367195940210361394399477711914379086653085088564553462763177944360723491749626531466794076163523967608382070977416374318321511241973502534618921685522156935234209662286453210468795508488984517875249532353960488939310324896096831598839666157221172903017497836759661080545703076052410593848409713486140949370065292435745729346160647371506753028657509465320594324177462952036871681586813478595536059376480186527208252479033856398541931545363750949574295086097272602570439144580906478419375130639799171043887499311358104626951223227319395600572785277293421453764314151997217375896976156075980018614391473401364107459220387650530158692924046589384545897071567139368845776137770532579660926887128667080031993052393231093021258824037529539680667359679881897325098794726333177229158587689984567429071998650200215512746131155321080439379791367242812294891951076961294002827466018945836116621251801526722247294090606465879266624677468868867545740056245051821411335555892690590044140351708506894928977367801469432136059173057995526767607952718301222214614908101844387754512364517960953575555724515142541053686674377113608130875043397138476374251436931590072416239241454143969984382484584669662763596799186144717089000602530940709367452334545751024366551696953059737484810357047985267020381154894474820163583218310728665360501205548928354386967322467759255820500441720478251890622238239769773387260795830321017417176558206635866070401660159604053606637030869785594773490152738864997007294787035538293037606742720242044036890817400499238672559096995558314677264679498386509305425744809844713272052666276793029383036997514883430152416257628444394836594373004260736867172016292102274623869834505893924242938587801365509858694317379057895241943119306437320731838755804711533808105186136354533492058786902344671832547943340782569279106643111533649928767103832857829599008173681285466363671458900495044116408354371592001899133666841075253200574011482200918736418740462476686925023397098816693988847215403415402573345978749619874088567071597041170107435265624338358787115563786294458571134543320757347148316721758686941480658930191286784556713866307011342752826139681573911438543119722294123460144998460473790167957769472472474581324757172682082376458214405707584754254376593249283705947024457536057251852518245748310540535763055664913774464998015883251691525413315589531671309991213575737587442405594217719932956819729716820943096697424218581665902281096367914835634775272463925121653830938592110665216202839341336729995271569292071375472641018010159962632154223937212085641625908426774990485777330451491297197346033542759810758804239818448543235456821118867999891712552330447327121711859018594273601083878737661049301398467349383571952141117483465595068672831763282485409517121642257823315127750910984664715457616307802)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [2744207168724452118982367041917144436317758,39748572687414252355324113266074036296762196881537658962304757658957578099892321528062730925792839882682082905492395720285818,314022468232904753559841122592775029625566583280878363497196789280211984615399987113892600046267878539566871967014526,14485701100529427538930175873006071539439855758428786761789897630669378293503869003422943312125644,571203541823825934336344194766151358664620774124457653968468408683370197785304572838586946535637246910157,1121691652802420556894952824491749973466832,1350377354109706111757177282031937965825746,4679299416261286867628362058678381383284367637888757747558574925183625200492976216502692527188496580777975520,784093659304257979536988587522660961099489,40288013329350044786402,12132547385307178685761299984929150615064682212,334986226591490001536878426763342651111,27259962848024512634609694271205908021563745546900901599430665883270874987946295467753,281815159004983350592168292084633476842,2351396536292033328735733392543822376463151521605026738389213448959945778433533633611213027167295331053856278860308564741134974295794,69726994851541251750042021390419143773686501071254381995193484416387244798740372921560429876071210740,149835219634793190183779097392747276375024705744102117804045613903034194743243696301083157937307295493,34401264578959464535507890432220935,1393966071600005408008508408919108579499816,13462207169725315612130214870421882424164363564284810895149,198774839040538521262847820946224116212067358318423,1673766737666134964335397118454662136223767105859278825171927073213894363360160336764845402255743601281139956887417060338957170479073190170107748,172635677541974002028883048678723459920414531755737046111288194352204951715244925266784877791756731168412217240559312864798678945,34401264525765547826800286557708194,1292694288905870612804988277623417606917104955931937111850655080632486985894246242181973014950950802453318576457847372329409975157692907170930624,2351396536292033328735733392543822376463110772430519332830760757898170814579747038982918261339973943696682652314234304821572325711811,170161873974571344808099921005570170830,19262640425304006450581701518966896264869409020634196933080645816820087882904087926556397696739474967439820792990640753439303925651054569,1292694288905870615513086705948754110939311813633724110413944403292480637694321669538373151313318349822692273411072755535092329973814115237470198,38332820851608633152356016986732654032442403974971717441131609342415005139573010627491078514408462623631787270138,101249357518984266873266172052357242889152594116431092716249085,36429743257671247787974670924881919]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 6851344850174855932514223290332023450307556490272834571860076325476861924525150450993208002202275315794257953794402937246529299272168708223326310318402476256439751335808346791844490552075153285064163955357859823142450829667786773564149416069871562273166311747340512327874493574648687549145228261456815454570079126393313769464239582390171261932252104998004892448077745612954793836795142750396190965361631095295287841806025701194236743685791941808824721189035918157243548682975935096786381329822467426548038450907894455088192433151359085479859534489388308101306170601028314825742451798976416897287765520437001546776377304634804512057909697967132921869239119563677483309240147596322562310506201799255563666417282430838113608601368163234551316245955890037039104814149288012870626781124004075978775748449274868767697955817659404521937839597526670818503368191469427255719728329338649020538814803130569051567268604812178145646906508454709331238184259815250268626216320954086992560584685885441965677853308843391382978791799047940353248545844990979666643433337963091671484686310515814323042559149363908048323451887504572071711235315520273945543289000886207783661562957988102841444004141962116305149464134196705830620716211188645789116450672488503596418522137391833844857571724580670397021245770765029537935891038693328068119219674761149322159902366384468698021775202852601202378775007534311578316664440096339461307546247468284091694560038292498369255343864840054422850502475539058024624292830984278512805778123294027568554993497044844535510701072427686992629194385983184190431916588979738936630587369164051285910463552303918672183178923739361893864574874478571411845378410689018295413874093363930929321021279407750140835881448262198650398125295703060619739012378629678383063967162680861155008905276778205296766875963616768468968128136875596330570819386153093112677871182202475143642687534864601266905820424708589505394625487231429242427181972938637481328860007824219293160395796499728260136672780869458646718764206570694690441575903339889062627320669520674860207759658667713794301692825904893211116906819624695207459701233370653991430312041339983819317022365470234511110587575333359399212794381663608842425940942749664207809152735588738740478585287299438163175392815755528169353551159950735320807960145994513082212004593058859490152145793257709688574280512573921728550818188664977359947156844919788522088582679909957765853471434635035113439961684130360878688610127074177932016380337232338940296099488513296939965753145396660991275572065849691637241371668253991323229504087768952805566151758284342542115978333355613699617620073138565419502194200109040623841924785008601937675367084527084941691824343427379187794636682444728412515632902220287743767169334367564220142742268597113907848533886228901146666513442742056240307240478926311842928735184105024003959564888699691011274977557480108222260)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [4679299414620782021483295930844654698064115746261320617494440210585959533167472075181394190469250720945250343,129688130735383526733525354437764974526791965595470370733879447001127887893166130476108821171211667460489272571707720191233006023827002993569290912976729122758609373142063125733567,571203541823825930356847647801852566166623262746895246453226163661666693457021547508966220891153127022828,287035709996581173696841322167120704471122642387182412917751715535743040907245142131184329091545029014585669228031462028519514450,173312929573676827725043625136600475242113773085269130401667899119570382001796230421903228089592641493439458600277735450765009240,2582563900554939655330360457902355502728794458540806947318844208455826847990091770888282849962995430685634434785211425149,4679299414620782001112935438917430762853789032632685542019479780491531377734210845979003148273552057843163528,107677624387012185618076835011109063578630764753077550701126027,6890638782912143549278771666912022378068211401245703577997,4679299420362381976596509416876823059129907697925950430483348243481945087511638090001522383232583787696202128,287035709996581173696841315445698860069780861352671659527111381294614524345274372714100360551295664121242363320344163517481460177,21073691127131065656709619065839307945969322974779378524001527671000430790275398188868276734991492154917520684504898594775524,44715231907040337175015,21073691127131065656709619065839307945969322974779378524001527671402214350179477778260842410253562749597253350227343669567979,1365866597003607564179721054066560322259602780445368689853492748062978058831465660044464001856055451708154467658027107423446774564367669745787388,8582974788779172601589685601026152908754994366165712740863]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1655838335836279364305661139153471234909842736454095873785056892280342297622087526752416187444829426673629224822861228372018127826522285233527794873763792901797607765700318503724323969642504429083824803965089079625279359138292401951363027500820180909181771922079780449130331880673509799956207679895914998246431566591880344518148732758004737562797403030423556722601707298617645986004833624876022576702628576633001779549164796308307654874225465116617747788863925446463994161286170531387113583188415040911872179108133631627891338948446327777254890204268958022832951978278163910951994275474197352222008035114371334905211600790189838413822775336427180875509947580364525995183744016958444644308155289000381368446178829951658146441163438600005087902196734111043130953519608172478915352130968162067377650709636374182411265741654005008821004264699009562675845757272960144285811682449944218138359743217367902355384973463810425066339760196133384661706167903157146580802699314926026953597626595776048530030112679737135987754342148934108326493927505949541866600463381052210459898807203702504967817446579582533340395959221395699280459315908451846913596207729740899997549219377188673872567040391073418858129734764832449823726826280820536731459252331654256054716146414980493748883099165922394960625378214152045403787039412009210032410500242160710429152724119878496047450710212191637920616814562632326264066768816897577548293868280689054426173497478399144747824067469476130826828799893064728263885584936100141611030682234145266156789828136346547095086208596277158571127664229987347575466197843089653168020501172188352422913968064740708689242757703969418194002034803747176285592319305079260660694199213567241371435829372954397008232536593273668605345816788673492361603022425494576616887905120576795517695281370373941212588591439594427349814749577391519164130687899811718963744619030002884836871749527319961219637122593425191233565685363618019296185007428079234108990719251755217637146920517083037206159124242791594225032601533366066335247682810024266295192981693215186635438687887475664990080288832687021346933943564058465196099442643516530483211081677680997424508276140995218144176442430197365189172510633911030175349991613387934666372397190871808744468050159455226641511514941083861281924579703852913879965529696664239976190987893392011304460261195946924456471905957571585382322661328217134903743841013626471514704915233835452135886271411856900700163071335558466004426139950606708918240187166305373937447047854046356982597416533433526491100075472944383783183040101368585336659294797590809259242002949620895142458613795770525435214577468477957223496990089500835299253423497787164908871258537546381695116389091449123641414031217863782425509100938085956644393646767320102237701506950609243181389301500713919953)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [571203541823825920906491869376308851135618612084413241761274748690252862346176882232029606717914936877729,30659633409419539115345529209838523029947622711078815732881002213022288989543973036707,25802961178855216438046874442779725763341605613448466929751471188675028276530951791269,81921844586565923770839156600219507534032025105111884847265014784608089530960343437158684027902897186491024384678,344805887039256266552459877143859534330079412902870615571001260228330098361187627470821822343565332936655335881548455,190364379786527528689797573576860951731489330012856,69446386386874329200806794454816499652533724461306458843166989105522899491019097652926783099383601757769477235386,324943386143256340579071561369160097809336003904857224663217092275761558100941049152997643040632003702904283580377792922203038424,11630833820878625641701612081226914523534843596687638581770483004316763933000715160256234296709910892863858820961716305501085780176052964,11630833820878625641701612081226914523534843596687638581770483004316763933000715160256234297022153996074149990619814903266440309516051182,344805887039256266553828296810634602524358196869675726760538521387903932757842897998620746999810350842867080667177712,5051103673118429267748898939679,273061421201987072562792049536866147121575295079177294996822337237550381606617533648741157,2373971973115795161455315081770989543465834,324943386143256337422501849396902326137833546120106992853856134194155193843603867115632675326509160566437489250592040980576314242,51428270740472225194211899191369712057894246768574322333754244,8807608129782866974004706814701932176403554548187543490944088664632633166120059881616989107956341514925351814,9188854482894030307047865784972874349216539529,12359480849659569049674617276993623146098765096913126564748,178648237786948145564560056746205676998854360549056492479419683319843523392366219916524916149570220082589529523839124642935599111648548332446,5578377235679351487190640549006499383905422932346231545504533032478930278859922963150524074675494145482842288003095831457,223313676389084181381632987080756953024794569320969855549194918904356150349606367682208691,5150075991603139823789614244827,11214098274708274697570832361387196624570414130304729373917909414967200955322942941238404951372158013934234529037976162509923760134017513574514140137,8971147588710105626487267998235508336494499157593658247760433505845711125054128143027038311107389553682284840541085842805016139257695085717828311991060690607370724217903758963489524147356626950661119]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 54099402271140871886552356444756894516774337317288706226532910585924127160354078658042906595332281901110241541107071516860833031434725791497815948167494612727144893224515290197420795004992888557419421787607394055796007334095257384541529885340026422794949536922393714687787352488135165346437100014672717976353501612223676201531185493319038314547444624564537796288197913579305420949538832014343237154174925138521451706268003047676690256488754241659079542854867545099366959534589607898748664594161340654422081879227319819929241496479444102367402023754706404239450056323462634360717849624111534089925135233729101268614986584421234101962355221034436585466132809874752229602199934802677213881645275945165402872954306812250385462553343486555625724923506773140320944025187162127293218329914352622049804161197420363570330069471335798089277896612337450212849034090957418666798639049872163573210220438485823721609808014062623039113910956535616948350731093754554016941984017752284696000551706769896446712864551301893982421581547577874174528206075518294271952500796230343048537572293236291665539799852663442966556811453095286395940087721717184428137316214586156901265861733855690730264215282153207847198463502469675358591665486072207630494703122865600316291102364395079865074576703077352907229826474459333435753871762153682524969286187973017186180223433687422256279134176547463783706761483184153620152886505060158633504351386648850287780078005082964975068056614429860760944551883309629922241735855406508540450813246419615741478173732218919045953903740920127269690902893305702298245756371008874822762777710403467681432727774966630679987749992410177465091185262385010112098467773452079740846677234943810251872554784581431309250501293548484009563099951730498309800083321234246571766925838971446620327687719490665772618933048434378738416498407322439444431257978497323553279431104403653048692342602578148323633387046733381003414546678694971086818090388610486628461839835504146052380504341903232017152294916080489372505336186805142198380480644715423203702063008783200055549416769040980288801686475593267110211664155753337454706487428107341301703448520619032210722994248086089780320845335334172582809625619720558148887535755535424527153617862310272492550585640250067071891288104082631302833180939123750220884632554856703162521900614163579841370336357751603418458681440093702052741534574985688248797118502352467474047411153958773889090219173234231281185155866337638394841469288319286401500194774917628911807436698630738733260721356310891876183786516201243167219531888998185601720570923805427880367662939942274552614515502267847406983007401242095850119391510499614340267827273663680906794520008259637878176505354246082737139338228206981191892956798542447312783732713588403963255317641336133318773909958865247282722752864815326435483072)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [307596149418457077539071430404436086028325582356431085537784566284230806578490,21410724587843139125857592169588558459635541360,591068576146892772842922594565750163900455158696847753360445684842510523073328987639042811109679186024974800799245773,1604451117518751465092107609254293023752399835615045073,98208112355397277028211505076896286360113423360035360791882986688099038103781577254965832320530406819991248057223665682220557069949713930147859571779071]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 5274249053227894845351546837854668969066946612326089627237137272805491294933703752857384586162925493222448723234807025487105235559470782882883385212200844475432744736118961489550073044273550418476960274947316945359000766772819843910197989449857120248177569153025404003613425917201316992885994931272864220111689392766308902774397232801882025740388864945336057429383757089554149122459629205674648701775960650765129279029155998060464791559302319883648726880490041387092925259611206416135270338364316614788029289202179004721942898427921306634085731342696482347067009553997898784408746890469601376334014365963216334571410544828624716623486334247107517403792044573468955936926982346568251822569275347954495013747338069938426330384755478462124645783496091751372899583418580154154186236342692081149658748285742804368921062361673223374309890085603300010569066318775352843548929558368380269832161300707530533545981862648800930549286261789280801801854451774157511473493435435884324812591843856738347538509310586010670390922632864113882320040871392349336057915992025240143536958691178100157787007451292337294535215716006681356016732183620576008098804976658759240010418574016274069398813435239786774316439378415317336148951756271173160440253325910019917982078831802538644140143059935203166649063027934010386368817823245283790770454241050230884605683127031653518888338593418471170661671583807537630369445781321153519982188148053956394078439894643379533883885839042287046072959846313028865546311150091818004912485257550926663260248647707750333364518243553791164357167142879285452032402555727590446889154220945980581237174284828347630380276552034395720153502756260624633759964467732394488274837659397352737400364685984691041925139883736194890784544047510656681431786551686522749439761929211785362296767640250791078848033741707336430218542418961145974092031759241535683623356049196852532473893890844502001457661411888424933842887423865291612940946801633324990488928299791163401046098950988710949107176925728255979090646374241180622833559783568144478443640234330686382150363252451950225675136382469802472763457143712471047207934007619733921209040067622125280725197095209691158627598271807025064661992221596302287988269735105533371180208902295368361503486708470142157610943695978413396049520799040452987271311570948184631695620732366745925542824720185026937893598508455351826343628268646648771340627154709148140041982642791636850117828087413167645200791928408343638891518568719041891076368996096728573155715779869180365115276334754103608636804044796472286416243497717580851174957016651672018381784595717700420893074958547661659793944731242729614890942819858680299804392829055291090481080306181419815887605003021618859017619540955414501706291298926389343940826352758659334278316)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [39667978249091813189000886317476187370219655033226798715848440119597567116334312209515358447645335704865630802768378632185383,829419474954409802416448413734490844494884033455875334750361888303,18823987712869545808363579396597311,5138008103359584011919198589680485938937655283553460472390074435253980932469450142271874126476947657127470662,69726994851541250110655745772812593452262401128390043710927772412281408081828231605041901256180868679,36348603708474949729382141777061450,312682026313056282676049076058820687429827432629539378268647728718,2297891166231496493352251139663,303281821485570323264683574855274185204617729186245776304237022602411134790313629819833994522861185920523675743207751589570913943,303281904157937474488615200555542423221701051157452086407623774063190260043514539033080681520168124021278592615066499303698704031,1825311563630141148993197078103361032173366738508046917131675088679582200953943960715910031026,21073691127131065656709619065105009439436125392850968369454021666783661818653240204351338217151738623116007037491459620185827,2484599081642246695355955950296448059283426199010014687178342086772275636640088255581341404853598608505959166489692586539368061183758,67342092232705967092068670966346133540541108288216073800071980899488648094639251595356980649275106219227709810490,573444380992369419154030195847334968644611443878928212340616846000061081467412217324303493399462072067910,126832664776050025284507333109831117973790474857393931150137564395948737517893421661464394,949721497678260897882818869390804925519892819162344556884565084004248927295866988150642782969654686558032,297767761342142300345193644895234991953,4519251309120121097570385792210516665719675581743319763018978101640313789187706723228075406752478085210001583447988086636,1341027145737047138200293249100863464807590474045368179,30039783859240477374934864414577003847712575432489919017036824475831740285,303281821485564166400381752796732931643061079206079645405072908940371838328313049997521442934821876635917645917595832662748145561,412805936764608685968516519239710775548753154030228386527093381316524576771581695845818780943278618864939836138832260149746554048455882344564767355128337873305327478731,2572472061266967943445710485082743554171230707038162266821668097124753172526384341576538718840331983148605465587838199766,780532045046505526240538814954990601494456308547151333547812531939303238142004571320472481067351378892443940635785120865896006251164095198898154,12587670686919127182456840569341001536431824088075836831673310951590363920122106308828775258929581729532990859604824352964830341758347188576373024755,381315335880618680343146285702184956031993696492424267783801465107125709035850607795463233830995237575155494996232571834357931417735697109700990967121095429168084589398465807697761914058214406481022517067869990191998975]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 365952066076521305815918589194958815459199504581479437945840738512053848382342142041215331641665496245672183264222337609812864804844271457789973622832686267101197795059710356160478557818395441180630740171097057955636025902522376938916341565498379176439969491279168405140784988834129571991866780435830915177014261239704264268243625785737378634865799478337145475410830933822870123743783819393085874786209928856692511862525271432553702620043117838402951426315373146325496715922681900149014191388919910359833738264351056162855125563774951514692417174379009425955813591570435887000684247646055263577605335278011084100158075303841895758124387243968998527562919024169238685886643960816201778739664356413982242318251205629828353432354110328110034721356853247201317861941665887097647358324442641078473970136103513720646981805400116613984468746660425881474480092767616813434822317294567163594391020552738437917952940674976435071795433216136251154580530811696237511965887706205474526787328001551126954615954472360663897792359536873112847525747270802147621108275283872233210749016928808803295230653730804351973777797191306956283830443397627527434126144959035925403366374646986611733788805948634308385353622125705470553926643249818755795931060558501868791250514599121209710905821758299920314203357720893169513443576568938915541522341354739067804273700420029307933397587015090513677321458202477170755293604720776753348030681722851873694120736033658717372578283442619965176650435310672114996041688013298886577738709199788839909746223697023648159397098790635481162774490224024295530369903955581979439778503166974912346311344821204766211858970230095486700075738993319912310318533035097492714786920189129803966170590394784115519813315320990993931216133963153883198289817219040009541996490899066402263289984917077706561791530771696712993298689551135261000492602055158430247718172754661782920690439864464317406917783971133618601492919709238563920329040844307734115747361134397920138715606881586260838225779207689694866856275028264716508892738711296183178438956245456104585214797728051039351625250241238606071409510444876963415054995840489096506461032867760067631596852186564861460941648534755460492640355913161069882013833710823924363385174556627557467327740525273553231466729900301611796927932414069377298534144511843134012227372547793870378682921296571802622610561070931467831070297694627565366806154216592243943155347040830322226723315271680890575408996985321236873674436511354379422985805709910325045064206518042348593423899412309289653913557105440473166321585328877349184534028117478538873451666669474952410217606655737870356050692989619791963328367617022250347428329452404507340904463407359294079394791188731956053757868334059961095409169424953060049208370586656805819639328536736578490042668560485485322892678686370876494057593277448117096024448)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [42269215117471162128203851665418304,2572472058110489915422286844857948214829379154620387097285522916091071816689189875120190602108997275776357542984079747379,134831242885678234715287371766528706132179909978454,707652137124090411412792605269799617784867019889218399336326932911,69726994851541250110655745773475201554640943857960600800936858970978132610617294898867367457306290611,36348544258338844324355649970383284,1075147203240287192897231120770976809877455074102486896716824171286816863962395485334816798562155061422518,319035490642062547105465872527131683267,1003475371490507827580998405312689148412838916682169612637608903916689917044737660385234099204631757433314,72151907442232792549082048267865557030929344774509442371116072217346257541917669705626248505567993542439235332579,8807605888943698430519888521476019896808261063782973464788411857235965794270291255104048399951391735641385444,8807605888943698430516407258821151390313173388045945718907708664180384360248208007265796283472304002012654053,789932182297990574635589363151285695613276977147769118984766925291,3248480404210434936088977517037,204715715834722140449933565816050690542,2662066188260140202666609662295063876148332597647623301067739185337898995883315840430294776749776351577912326744078664410615611763199]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 11450443248102796361976540024136339913409841905787846444298393985814107243130671440822882205484649697599513564339586495131822940610657920584191473159795361699918848854380593406220658606061742060732036017181235908624305926771369986827744247894354058425542220196685816764495772940203904646534173411883199156934136724797646446657902930978485893385871146747421540543741364341056352994912780636573008651721703952935474253269545541285242708955906452666391275882511625512187045140675229867534564732446781497284246325518817463475347785716416133362622794691302196568191839531118026329496144074224357654217606479880566298749178101680629490395689675883882089601580215692097297777023641050137042031116102585649407143470825153156256769221052692128883716504278099065990643270233231986966829472263157156258588524112178175066354243183120052900314878871207000661203766328761686314567622744008615407254958271435543344041618693537983990810140782076918500147995445069526452291524650007626108483048813811215565209902207352606638034890227751105742047013898881206209869596727639600466769433704491927377953793483207870097623225638241649473820115173696562828473375479041012721292598671932867006375921866251647187770388791995885809237893103683895190618534438838908686625321742705653876710141679412562090750329441798502907713589869124800569028999287201966781712467182988506024378037293780692901600906520430962547417584581784409857720274861171392589232511998715075442563246352046728999658086760416485567112757436347120842520788338064127760842632858529786769579078803220671998241855787064902755722624622529244382169363696560249970770316592173431017574484098861332512619910199583727451682731564617260955205359347492162400472216372788064366249276375160417879232810588006150359027528688463086771392203054860620183761272671163791739750491243498023495552177505158093211490323995539309307652130853508233492496918068391921088063068961373376075957148171886537697328242628832484502779910822681027845158897752501520061673658797770632364217905647905467870682645901022795340499169886167405019854443569724954266609297408055770107485849240914633077491462360209514834326583821614530786105723822261715855042821237579062680311768608587891146183628252899555997554069677110926940079661164538186626913859323084644560548538264684360018911099311717733896855649670502433627051944470175311597475129113340115281882000942378363738572900358457337800225559488440032176424052851271023888625293723330973170320295166208857232580211710571633734144797216696070700441685357830906023588249378418155359997071514433560634604496715039604990566742698722398339095166119070783397181816252326924091437785409307342200579624923602912867835039004418066590691084812430463774423872086393553335719353960079234830528528713366219043893215387820660374322722095739621984464612609500575884271459359612323341831486373676377466381)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [8511596051213531507648406466407787286653125137742925257681612843296070322488502331165697460251636,107677697782156332955455546982673157297491663838976164132891638,3179183572912907672899575458811,47371563053654512610300,41378651200962698039232371055111165,272548616055585690045659428279827665338542316355101152712322473579502316459694598887353343]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 906582749481309392737954322593867122886411465625298105769678110439865182404025813385208725559385205762761386891899617780190150691263059802106084336034586283942256194943223925659674595044314582483653430781657717825204865987494933294106472422605023463113796588214352611474664377371716228672656221292572241745667107050742504417204335508723776262855061994203728554976368859547521912306598587998430323868240585617668582130986223039090006556196866152164627006480945887709925255390240536399717406316512759898798501669912606500495683064522113938915946327558947359427277857086755456254015167647842802483946999812541464962964923491004320223402382689248682416110753810238971187187042655682977346118600112716458768696464081047865341498970408451785251606755345315266522578047514026175986061379489571882689675301958537130758136816297580419849670613336894137001381548857923072057754409332097843565197355156618322244651571922005777970489714306075304105820516368626733663790608308127868938592590225357069492499134129990017846559931859948986162054779889338731301016863951350372300320169396729792507230969278962506687936521892066800644404011766623220282883939035459885685743136442081258641153218194194484256787374499960151550009257386823071097688951962013208302096922791924208766490426252322635777158547256761256388625514145674957103780227206062514186717911510862246897259208502645501104777271453345700524777143627829396295488762078366878525743596701589717060693159256989910845914228379600993362993200742913019935923298066329141516797901066885221735885330870290516689259169671721437554367161968965714832348013459328627794656997760092943442848209562554736908226329391023597952859291154596127153666158477735607598895370100783524484386902059499292223179694897971835898417450762354861778031286160297249694785431412568127302511420613430213299372568355886775823900764628424290488351787018220059173709193141783034920111190865262587388265418467982790507309172823551285614563003022507619852933130191846024788103763752845404519252183008623436125672048025064748702649003563463158430945352074470716562354355823276399047631546797186852032484730908151243636002283511934681109109154988743042129853440828138071754705837053524091236225534466771524565077688784336780434114926173493529640732660537980467276013111527990731066330065127809807322922018569375300632407564741021486858929911461784398188826374588790671432456273345189937500810475789454327979380426964254705200787909720503200879544744286684522032281692648326722408331601428442918228493964663274355835780480690842780627771454154718790072446065926947113161669212287544562393627173562060285004338730561859039785050439171992766343745936406399728781367412596765642582818299006476319184632970242177945359680227487061892251531971646102693674164281070278155896)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [571203541823825914441289796043654417540964364135100316773990351235888968280473542007909836225893760084999,1104537906381506617713100182263364248012994331827317778,14767376979867085314798589668502548,2249014550538033861544410538759952922267833560025021959837511866740340643307081676911817567253,36348613544294532688310568200711190,343615416985061271416071563395457952795,117293223237729331958773604885836222712803345148963,5437253912680417963442908179497,36348613619248819002176310619417647,25111423198109535113332885581654124277511383157483258131885106,3169277632975053034082530241588,18323802805700237831698493282499018451796349191473491635050702332089801619029007266798972816632885,29856974723800044570442618154560566,1481023850745505210664221135494759848356919,134472423808343525672186717381100619281996276280376,3016268536164266604342101360234427708220789828257075801145,435153122846040751122372680534862246407555690609691903788678695030045490588730,8511596051213531507648406466488672064775187065004043043392181499709659306485923943131391172127803,134832714892794891364724915893480248397088736521276,285804709508811731431063030512051760189,980554908393378670689491463236,343612495882255743783493773517729803334,522114914923042622553447935647126011616347220318372033165496298022323024570135626799716881956735574330624343366216776,117297638436786294626685437540822718055559859383369,2572472060365311082754304710927015767171036566293404829818648092589273605980600272247805907179487663651171285480113286219,42090562382721712225642074846662540811777272082869948189819489773965585778364035693577098453975619705812428106829,40891863459698680045194425459813455,23853213104339695100575195242540112,45367538330288920593064527618752346883515163832466021680304647742379398667761782930619302650446471635608254995977711124589656,40891863459697646811283146866961499,38944762012252443247208327810133085,3248480404210452950499029429344,20989287219498662785483556035806365538874285390481545352992810514939000845495599912496586124357280522517069514208040080659642790656978019,1119553376611930238258924976790311678721527968246213744,26611551471292030678585439728970866,26611640619901001400292555427687541,44542489191459199945113047043517558,34401432941222658986463332766329975,1075147203240287192897231105980347103037730128893047133398081445213000961339555431913399072867892961848440,218010673040912707910636591971207228537,252563705030939839641123597313348873353,54642514125023139691639922715373495692567398758354030101113994,2901985852442746694258853760808720586091659,204715715834672573900997509266607877261,2674044787859239593324167933071,353595011656118440685056017081438383248,26611640622318853075550610796063889,40891804034951787901651199498923155,4199393669582826097960979573911,334986226650931677965757479436548844696,19983776343622016633375197667468509182659308699,3169277632975053031883506986141,40891863459700450932625502382075038,36348613582981044359694239849688223,1595515864559848627354934287348645479722874296275676322,4446988934242293590981405944999,362783067072718128982640814904432303999261950193666551264017705025099784563886,362783067072718128982640814904432794642878907221050742126889671883594373049519,760297031302518255372360051019120439147562500345031324765222350004,697754600885477211883748728502318361937412925087718507214635740341,112496354532402129203304231190930091179697918961329848215579830,1220808805828762798640875327469952993289368694227907527530921996130745002405431134081370064105476364741816,42269779679792558284298376375839929,14986323062072480198597941394463245473355795411690894864524651949736975656555524442934061496904922,223313615651023145625057982470540445545473898430848977332520525514170905116452176393710812,2814982567425897039696767430598189690989789,14986323062072480198609701528526410399453501839855839730165999682554579776340781853809865174134263,1005732887778421462230797843495228379553967807911478983090470723223878825607950459543786351062627643403772,27259962848027163606185224261632364159770295551525967052494403110103089721719359319549,358128478660700684386060226544534594027995177587861200145365547476241619231465499481855702288134539969336504487005985539937644031]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 445916781871499388059840502963715501079099842598384530519127307043654782722929658996669707083778336698157430191411416367044640126923831022455030818659675559127506772892876080170779105452636670920336069480268906120535615621014341411891145498735253200384946979854777505522379063946450585054047551733083149951268591836952177277392616428202732120995853166137522589335900547815120330398487806405437228818165403900451077797005588522051443185056469849748821904373341057589871257933304699205381916869622510582748097826327216019294948714208179679903265303206620408959007374033686477567469525533504955023133763064971302942279643929915510766650105384905597278705048241619112101297241411044492620057400999799550195328427299054547766478698205287023944303057877764964314452441629313573281448363746058735160740370708625391787148194054006904976133434448381183109830518582965623903899762079176377687929411990222448675213842324208305740157470020851467271114764659644256923282429362218020178875825676498828727066676875960179427565902027616748406443629765186875028168998197050619259985993514758939156029032587386446539244616324701735369605033188732862208283185739700197840770436623443150849351615803905823889675827813697982650676116517669257920689627083258011030289237576848862286322593884462054601544724581402395979759167676390547278959259683524230698513638854985121542387430802906218006325000543965540309688592063707076735303079332403466011188421555972766380057982381927672202877101767977882981330865195088344942158878546149093276902344488884095481389822320776443550863515754783034568879160958634051428970699315813785857232533431789365522672716105225630501803912447529718472249970353394689301358521543427528564609503706269774124006399167551044318624487298970935897746002433280486600667094300613187926291751829250371064878975827552043830007769468222505664435681439544137088831741549261003463358347893928972745249179844106570494911408678107632973619714926130113162873876939780182313447202138736058833853550297721898411371385538938848555142194481422645778715575083945634933757281393376924981001436072666957682277890015621222552217349468605463419531455828556339536243846499450460176353936148000489298735470055558160568681712304145519064092293925248645721597794706629840081771722066518449238612913959890373941342429782834565664327579149997377781981482337001522225178899498906606006820397301069989888214087746528788732998251434452806268331167800486588394371093418265520646845663966099263625039888356049507186572205456702270733878905788533981798206095946544462992526809956857395939939319291636176407473951562415177625741818800344166072524727148888312356902232340992254010372652700504349502037764294320946032215093742493523686842451850982029932353437881437191935472170249758105428525562443185323537134563817944271046195638986346368158489149901783251316945656416281715885410521671552640141065190402315851383757852644496038121050783786899048661970529634892728354445923575604910508154744177394141078695683067860808483998214117074094229931384863971195449243876512858938111192789010542114771474805978343451502997017710437162293667176410864238200899027091766641417388672414259468635900138018136762915790734019474160506583127780880607399004614)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [25962752094399687247799226938994264,16458891953818143826721147187325968373443047137,1829385139413144555490704155104910163064293715275749130740500124761997760403574100113548750562,8511596051213531507648406466488672064775187065004043043392181499709659306485923943131391172128484,199442100303353386801586143067024868764095366044618946423104112728963725152553587463204583,87771946927969566996954302079254259895907516779906796858622075678522149675611852861631673707628965660,334986226650931675751265480666391523103,87771946927969566997058049981517600383179484720848196112810148975946470536694615968343218776231227187,87771946927969566997102544901500333955098543533464169552651224576390336007723368433557804491850493931,48253138119920250615762592369171391756051578287894360535694581313098516928259816032516665741047939159835906519039]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 684854961263272636947328408988825368269785684817040455629708809322795821329977395663550286588008850545395075782637908764677003751573110958022105610080843349985559336243124088876093257387745984585517916825282299430652328627157920059193054234557129438598004473998944403058427234161891472267935002436384735411642825155613083501667086980921522846015152328301104911681422476922183233577166763066843701383397619264481994578832015618077397091802834299193336751477486547888114365950881472572696465890934749372442909132059244685057614159282928087199734889660380348729502534688694570964201861618652924480854042288455445816512949802001824558954538962014384010465743951017853715988394928541195151217015701163304423966281009972886920240611331323515992414715452460400158250523747772836384117728409329058676504413253041794668811606617589508038523560715055525974386046413830852572615839988905358699489852339637651636345782406727960287083210786363890851267966703996070395010587391875683027732800791349039701233592320773494329973508163474702676636589477764347691804000934359449127782005823868156444049904639657564895242264550882470212424840166197677219106899362269440281433604325159864969602597913490422263005407910541694783357016011193501498026215368019207088483966006378718281487782318720356129001211351416232042017968896829095429587647421017661584547671961846611343414062039372916478136266230988264156595359945429894470758862417005571678474536484224006175179130524052854127194332845084256439942705039398422970376069510814003777885063835911757568449033577176681011142708093952520794518169388776662422125429274856159656147149687157938537664658226076896035168874854934011355757072672102131981659997252873546002476293641013002654714557967884629412638647699522622074472860004515694816165037184969721454091348695274356552346186051597716001066266354113418132044412331968450597282875256718324721645044295627852746602896014400026951334250452161609326942385924603425856770014026043707872954693279539122749582770710087125509412048855151615830892212104031106510234603697875342895090309495047704437942133432882124426147610619132275847815613730157414052169303636673844788998366626252792744412318559386648151547206769795394699714517133664629704317946994393835916716858110759962893404172316910539037012704713100188900872966504646510315866320681057112782075631326090379240093907937695512186815005458324329836154558533539115417934806698665809296157580156796213286652938593694184466593246341018476718717565087871944766661746592431825626475871831467092582808860164691158409814114299156152620589534455554478057322290841337021344526341997395137549595038118614179975135786731753956386946839218604627280203933816834786996785335780852061781657871940957260734931681421718412023863563508296070494577162190876)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [4697656369089490281699868717602070621243358227965334641008516952280954854332304321754389604177248626256490575,4679299414620781944073442153214088829753683668009997540995793007287019618150848998613591426159449924733874256,4679299420635788317194386575260292559435572954168622678922374302128247131110054273244649557003404801430630481,571203542558079628563767885075325277156061458745712026924751718498111277912088794723133200299803851993171,4697656369089490281699868535417576425391751937208912531979171245734439461045416235608773908142920365892546645,522115065303202436682091339771386586838553429716824844350343669375477103028684639382800576239406739187599560734257239,4697656369089490281699868353292367779229611098589358041314581747486167770461325662534726684261921972488876120,34401264526974473646414918148337754,13462207169725226381918853267535079741531158491879471591522,157130338400843564443795387540773098955725361033404,3971523233579271012425745969455,4679299420635788317194386393120258906354388537581316036800646976038651018515257545343552800283709154533683504,38332820804573445018276267602913535634408384285791363426816453368074889819673981529102495475622533692693263003953,4679299414620781862582552197621281205040806432856106867444189767269448717938999366074168226157456888302776626,4679299414620781862582552197621281205040806432856106744835564108578470616693899034341667854915389979122315571,4679299414620781862582552197621281205040806432856106867444189766912615014696941053348276819853325115219620148,9780049302123488751419500081771909907109902821630061466834954245682431084484222596601569881465168712651878710,9486481479276759597933315007173242778687942503016521482996542874240904956344896541168607506667072624772886839,38332820804573445018276267602913535631694286297957227056392820419766493847015074583923620424834877912869314343224,4679299414620781862582552197621281205040806432856106867444189767135644246747815627224953916521566719266894137,4679299414620781862582552197621281205040806432856106867444189767269475943187052451346881804827879514109489466,79967857157698094525043617911680968389292280231663331265797257998080626159276665094176780637265576593837390934331,571203541823825910959784203811191553390151028123369267982489665867014077598899493038096523310557680480573,30411147036409546041687847149064459362573264082338430996834444192088814953573730319117141354419839014533457806961462460133694,38332820804573445018276267602913535634408384285791363426816453368074889819667999029536076101197876302931688534335,334955385490157646749390117118823630975153924305780662231728609861647652039792262666701070733280927108567048378233152,571203541823825910959784203811191553349707816510755217875435071826177773383549482837671340647864110002497,69726994851541248896458032691795843914759254945160549057059879955072526487837300486198912597706780994,571203541823825910959784203811191553349707816510755232842308321194438694216805070454823310381032442802499,2572472058110489899742979556991530466466525948746675028344586116126532547336171446202386829477866044311350671785240670532,4679299414620781862582552197621281205040806432856106793884403805706810741986395148132040991128401650101891397,2562130941038199254198098041584955845412065771437081206926702125646119731726784119794248138193476356981803671641848986081333705027910,38332820804573445018276267602913535631694286297957227458102802573105948504359104774916303765407233731063365873991,4679299414620781862582552197621281205040806432856106867444189767224847227541938099984056161046075766904828232,1191613929833443381265455751295104151804630163783778713116947566351891311469422619646768126377055305707849,4679299414620781862582552197621281205040806432856106842924261113415265098489241486972765694915491376559927626,69726994851541248896458032691795843914759254945160549057059879955072526477933780171915870398513787211,4679299414620781862582552197621281205372117222386641043312555342782579323690671454530896261926461346848813388,72154586259816633902543510601255569024997602159291471233341468006860627435726607459230739793613215370807246696781,13384332785131797636801675114836081387403767019923405287064370743870310862220044030416839931703716,4045305509501151048376403342520862360240765086139759448088110367003561949779864494238134674997784645325880492873847255470,109644454175799686240531105046464593673180493609135696294427818526176222175088748994994654593406841275,1554964687517602533308489169792581579459001753549880780371630517115150014030464694970738572280197075585708062670012032009506098816399625529963007]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 5957622511468621266537482731595151386852746798393676267340238953253247812630547048336123348617704070397272339668988897741340231569451721148419985272364049980294434838143858541101605896657778535539211103694384375625265526574027520704179743310621575065811662314135722150371472283701007391324828187561257936855043329920170473176114994859437056452441801872466598306944101149190666209381513765173980799248782547757486069044857053927926795377308580455557350258052484321307748417969180787856299738861422928312416428315638432263608333868521021033732826837166219108633002124617448033931993009190755972466012254017530328548334726945599840045560981287049564599838867097673533161597717684060092032797367730958100405011411986651651075616252819703159671844906732502352863668816894358524655528610814778881887438359289491756656783075745990890474309341844020815966715017296759745276076128720086840023352857636713927320686193814503136357290477288129554911464984361623041885264192666526873427367540709326130635056695001967264642545715739573809002115497077785673687755038617841868700202003643221270101741290775457131886946367876662299781113009552136734177691633774194209185059798890299724732836247898662406098376572921649115714696880562326051491625518897280861089116367000581718307259829504240622026500153519258744425002607115670617991480523040409195647768428803438384106876171418936365076182842505796648925118161621064644653802834323971544819905220474174144328901852480044498290280001741711376159274796155411220671444372564918351610110461382004135982806575805377363135175240512783180242482020283314094399409636782270108953968929635059296458736769937708966329401914318668855220597021471699400477094179171284013509032113300837256593847117354277204264751742165936586461037314654537740245063864795687445056391937196625210696622073972757650681216703367634822881987267794949954756115916002344171853101609172702569759910199444381027579962825830674695492178908977611967293728392641931214263083826598611361198597267297708779693941690090389621630048825622411283335225458120969780157152553090278685431761889991558865068841785592537815131732895156526714765944884243285489724506224825047621676655441488194693879510412913019697057147131711571157486008791819294784611183812297535698559948021676953027473295550848819078656647521919820319592238436119053308605302544116791432654581145925507879044545139797229105314198302890643584610254636065821206070874051500100723475257632670061197886585195825705206363084683987922694433360212824995386672151188171493814265221031288158293214727940194679338491905803004707371803712549989538126114187475864222989470510949169016330814346821082416884257415354856225014639893594898254046116972922617658064057799158970398522429467361251687823035065077774880657355349793871979337447283437584031481052502408114458261647195036824893206108133234755482268389226466848416080915217824549468325387589230771088162503530102843285866473842283293618692315466943425979039965051313759152809830165366880251985100)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [38332820804573445018276267602913535631694286297957227458102802573106171517255607951882734536970918231268994953741,4679299414620781862582552197621281205040806432856106744835563743158459793570945750057830837525007678180536888,38332820804573445018276267602913631976140506824365554168115925559016982065961169862352307194323615006043752477469,4679299414620781862582552197621292965837464211958685811537588569215940193598532100301920218582445952319206174,55317554208903940965115629567780086961717912856100708280709669516969409036318818892860494308182319868842977899295,55317554208903940965115629567780086961717912856100708280709669516969409036318818892860494308920351763579384476448,3046561925523681042521580407303332260311738465255471893240240194549696679363337312266463880505691346946646495450319926049,4679299414620781862582552197621292965837464211958685811537588569171338703201633242047488038487859836372497186,38332820804573445018276267602913631976140506824365554168115925559016982065972469679807566759144161710710460625699,4679299414620781862582552197621292965837518135143632000907596611562343153696987706857617430714831521435464484,312758719854154715055420079077359370306928204944222023203014427818231705128980840755535766034537825634140059723674255953259246373,2351428351924378553919222204519260075762923773598081378247063245961373481120486341376103927342703093906105947740397827369101892367142,8511596051213531603987424711854861876452763217491075123494114728667736739953991145744642015867700,69726994900431110131839948649739868431956125004413511938233452839101429033927765212869070126888104757,38332820804573445018276267602913631976140506824365554168115925559016982065961169862401835676375034735690596332342,38332820804573445018276267602913631976140506824365554168115925559017115886782530008293042585337949370838547542839,69726994851541248896458032691795843914759254945160549057059879955072526547258422371897165792864744250,21073691100041133258694488530874670547213408266306651735677422964417747884235003454780944448982746949708264786018927382737724,9358045556782049847000712413574275673497233258069218562147336708097856825579003692465669131064242034779992893,127611567303932744237049807640706921281,69726994851541248896458032691795843914759254945160549057059879955072526547258421633991374047463715654,1287211732179677784901991516364742964950085630963397447,2572472058110489899742979556991530466466525948746675028344586116126541527899606336891566210542907279214532613721475363660,8511596051213531626219505845419571397778392339159153431321951784470725035529847275263962906735437,38332820804573445018276267602913631976140506824365554168115925559016982065961169862372125116465221311411276329807,1287211732179710479923571814740057855743388497766429553,571203542558079628562978601727301966131090479912554528078327803339692122560783712589955182310491284419507,4679299420635788317201348857721593036738350263637596921421160201732472452018365076330047339315690055701476332,42144890482439765457853344396540801942554386816862723509153168985772690726909357576296230343500776096477181157317321720706047]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 2518829107040395026941485470951244274983817771538415383368806825396302090552778200568604648470587007111669672663838540849818213389699784858981751622396800244596403867465907315378056424279952837355919592773892621804364776096704740237421440470791741416956954823567765428600294391092776592455050022614194031099156253974049779704558799331565452652771589083849002193143684830614971045632928818595283644751175789289843976530960983608032420977265856696613272863896725369401759725212321017820026340704815080168143590439687062123163902597170046527700908897766874223879031290240327571533839455943906665399295710104844232135048858677478527169300876746542242393403593716855322851234300024463146246130788317891577428894610973135139144675124011566708885190134727354270777766301699307242632856816818013196677143019530611791723754879923154188083606059398691373091206703930847306402156425997278947347518917982790271627253854892956725008151942174245848516748083893385186140288830847508741509642532083922238425865824003172033972839601323444983563147363574917607823437966823901448579032346708856373006169846825641275200408554769642992661335648191751075147820960796144166677603522172412101064925162447326288549611457086015685017575617956743273512071225973694081085318017615487724417755408166674433634335252101197344684922039466295160894328193956815618112377290866253537200461417192098323721472568846219998846046304300325304802777422553783128523429086329260957309544319384609296123415151749624522666217999721768047825602105112308598381253441927521725664234020155647410964440899129416486399263089166928123080037774638037655026843437411817206487020842735893290141546788382095628841060500224253292962137230372912452716598786347556982893922708263153593236723579259888065110696105113726104144074028880802024483459182820784304595490721042380511109597276363686766089110814474260642170210240008876601824174337321618532313615825087682972065854332990543209624600702118792016941866758851208351546004693569714248957436010038272419009065241564659109080801209334541110843933644603623411809918392588468687756709433481574164571082286380853531231328486418854895083835398526740990932882817573621818657053098957712337285174397286339626556305031920303157856071250626477720462755129030005600277382587018788883017096688274759250793063650118665268529765296071573557961265642434927909504678636014172987965297491498111398067849256826085206948795786384334955728697603868733001379832405393860330415803049573385707016188189983698293775624234426877422802205036494959485115626417109425911436044843470479976824312645297744559398703868246998812172053968241597040693739152486671989102179382070428208597369318314840527305047479165166939065087353307930407191733911996267222546579145468916391307143098670102329880850668986962611339001498597743746822941882732228177543774906042205167582892225978657112100767913126769381254370052289937499529721733379671364658908587304703726282917885329682621170999444736837648)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [8511596051213531411309388220960712691630644163034396455652860244879549165518972932151806036915233,1727533340596457304648157000868720928324632966335464513065898834686715108756092589117022975020,8807608129782866974004706692966462963217685901039158883691517537658719463523998424606814958686413100106757166,9358045556782049863297997420587065388866338659240918343716190129425056967315144799736172911124431687288730671,16718704890270787138116692363847460887484243856917286337462153102920368417036624950195842535268005544779238336316687934145236222552946010,69726994851541250050014042754208074415489423887028089285685600309010340714228686665356415237781304689,1039013189845401777274281273660001813095200880544789866463242172525413727445554946334911477125,1039013189845401777274281273660001813095200880544789866463242172525390757854982268380592059800,69726994941171829658655652168199063105545266940507073562550354289153309826537681702228384208620991926,568921782014654197568243757075391204397800453630200986976784195693314577485070859145921837111426916484882033973245377,19263078541640565231457209084045742529939724087540245703653413871983583472141333137823549852402397718980461988547461774664646220975289811,314022468031065666784806851676271010962174642750387964134403464014362769588812722214635278443491790251814783396459997,172635677713457689859765154588359004516076359135505079107921242311797798764576111337532172844290999845864960192464722899320813053,3383679019506244207542359574775656397928019856771664769684353386132991]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 2861926316052439079841814025643521143169943686723005046177945811149650549599336291918551581398217318192011896227528215969900893473992728748749889510082681998749324521228853627376807704112021838117674494227598450058268642969201613880351085622643781654961906957373654667616164184912917407770072478546181051451903993553233417984004809524408776583358017105341932170135464504762222299635513356572930558253319386442150793993681428633464216269237076819707758609002045042923984224092644787969509642318087136732673860938133354452352624589519218535990562534980489259143104228263200886978402233966926148386023957530758071708165046106444231801355932895474010733433303596948745107321788269138089758004977831706798145686562690497611434716212626623972146956898008465443663758615278279159300683520484766982985802683347766607117159441477423689321300196379354531026109150689294788509235424664967521847512244966580271671353965091369511039553225734111320151156285840633658709959765855103945734049640259728238407005285425209391624466235449367503893025849005837497261658582759389566289742806102948249993772476176569651721111515094600833291261800550108785369575969731273549978149612150352274630781785700249658290355794626623124970842805307957477236527255576705653585734483899143188411903596759362703129579787831018512535039902301809133327127965430229590687991318037562504628075673537108820323205609408260965668060603980486513593298608031248496235093531405913603601285443249591565834016224981604484462619763894158398311299151118626400467966098039397400288386935437898151050762045671478934325102570822377986220941528831516199052584329816368086087817484317640973845253851046663937058477541207128508303355824344059134524367083995289189115832837805314822090049055704102993149228457936905378109747862780967431270483881858350374849288855927212222030866454561023633278083379956290360492162680429066914214769833231851577400417430424242502161679739042674520509558164021816252723540253392203692676356129089753081122636243523808422271892123279828401641259281669961937253562537860794014602982292311395459982595696086351624356613916853400455569106107491542723915018855807064833326251342964545064663558192117245281901016952656808731845573904754856300708995171923180325766359676485383800533219131978843447265460552538654736314131597944705357241283486417121991490159862362381431878829207575579527651306900812378368682608945585331129629102722783456194926002085360549093218947279507089762949865060763531783101473095898281933210312334721326763588235892192437731533281588135700191757864187589800868437233939339832079113691255989147882412498199325149146780823150663030713978959053322359630410654230482988874530745036854772365025808658226197729008718211232846768617054299123990670118189405654413261704239371496011138372934922335398030692107485153733981177785482407166873028775461890208632398821602308825152837506938291559107429810487860629609376274451356)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [126832664776050021639926913288574440075097763738377669246001241763353216097737960857908808]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 73 s19 13824 (Replay.Compact.unpack 73 13824 18507276449182763231928544644657867561564843363068536105296105403893268493765965770778791222852308486566709001157579455736012777292002667495019077737557243385935946273391547658648700436827747758837070011194185283874493293259109701984412735518900952869148360520487474638373269661480712587037185364158224994888191885401543457092014156127188479012236797620361782933867066298308299954507340713544)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 61514547676923695490278496453497234165139168359085336004577437000484899913736 := by
  have h := step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))))) 13896
  rw [show get s20 13896 = 61514547676923695490278496453497234165139168359085336004577437000484899913736 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 61514547676923695490278496453497234165139168359085336004577437000484899913736)
    (b1 : f 1 = true)
    (b8 : f 8 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b22 : f 22 = true)
    (b36 : f 36 = true)
    (b38 : f 38 = false)
    (b48 : f 48 = false)
    (b49 : f 49 = true)
    (b56 : f 56 = true)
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
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 61514547676923695490278496453497234165139168359085336004577437000484899913736 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (61514547676923695490278496453497234165139168359085336004577437000484899913736 : Nat).testBit z.val → z.val=3 ∨ z.val=17 ∨ z.val=18 ∨ z.val=27 ∨ z.val=45 ∨ z.val=73 ∨ z.val=76 ∨ z.val=96 ∨ z.val=99 ∨ z.val=113 ∨ z.val=120 ∨ z.val=123 ∨ z.val=125 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=169 ∨ z.val=173 ∨ z.val=225 ∨ z.val=227 ∨ z.val=251 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b8,b9,b13,b22,b36,b38,b48,b49,b56,b60,b61,b62,b65,b76,b77,b84,b86,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have b8 : total t p u 8 = true := by
    have eq : total t p u 8 = true ↔ (∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 7 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 7 (by decide)]
    exact eq.mpr (j10.mpr trivial)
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
  have b48 : total t p u 48 = false := by
    have eq : total t p u 48 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j11.mp (eq.mp z))
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b56 : total t p u 56 = true := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact eq.mpr (j9.mpr trivial)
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
  exact block27 (total t p u) result b1 b8 b9 b13 b22 b36 b38 b48 b49 b56 b60 b61 b62 b65 b76 b77 b84 b86 b112 b113 b125 b127
