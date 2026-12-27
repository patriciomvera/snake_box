import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (leaf 4268551))) (.fork (.fork (leaf 4276483) (leaf 4309251)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))))) (.fork (.fork (.fork (leaf 4374787) (leaf 4399639)) (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 37934560485379)))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4243717)) (.fork (leaf 4276485) (.fork (leaf 4374789) (leaf 8246941245443)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 39033266823171) (leaf 12645390409731)) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851)))) (.fork (.fork (leaf 39034206347267) (leaf 13745036271623)) (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 22541666164743))))) (.fork (.fork (.fork (leaf 40133852209159) (leaf 13745036271621)) (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666164741)))) (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 22541666230281) (.fork (leaf 40133852274697) (leaf 40134926016521)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 40134926082057) (leaf 18143619719177)) (.fork (leaf 57729259741193) (.fork (leaf 14844279480323) (leaf 14844413698051)))) (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 42334217707533))))) (.fork (.fork (.fork (leaf 42334217674757) (leaf 25839664226311)) (.fork (leaf 43431850270727) (.fork (leaf 43433863553039) (leaf 44535522664463)))) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)) (.fork (leaf 673482905652448238364382052364) (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 673482904471784551806394269704) (leaf 4227345)) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265)))) (.fork (.fork (leaf 4342033) (leaf 4374801)) (.fork (leaf 29139004497941) (.fork (leaf 29138736029701) (leaf 46730922074117))))) (.fork (.fork (.fork (leaf 46732801155093) (leaf 683387635040142859982180859908)) (.fork (leaf 31339638366229) (.fork (leaf 48933971894293) (leaf 64327134912533)))) (.fork (.fork (leaf 4342037) (leaf 30238650343447)) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 688339999733990172990103502854) (leaf 31339772583959)) (.fork (leaf 48934106112023) (leaf 4342039))) (.fork (.fork (leaf 13745439023113) (leaf 48929945346057)) (.fork (leaf 18143619751945) (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568))))) (.fork (.fork (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580)) (.fork (leaf 693292364427729395758477246472) (.fork (leaf 693292363247137775041065943048) (leaf 35737953378329)))) (.fork (.fork (leaf 53332286906393) (leaf 4227353)) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 4, 44] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4374809) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891)))) (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4374811) (.fork (leaf 703197093815532109814848192524) (leaf 52228882915351))))) (.fork (.fork (.fork (leaf 52231030431771) (leaf 53328528793625)) (.fork (leaf 53330676293663) (.fork (leaf 53328528777241) (leaf 53330676293661)))) (.fork (.fork (leaf 35736342700049) (leaf 53328528744465)) (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 54428308889603)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 54429248413699) (.fork (leaf 29140078370853) (leaf 24741763391493)))) (.fork (.fork (leaf 29140078338053) (leaf 30239724216359)) (.fork (leaf 25841275035655) (.fork (leaf 30239321546759) (leaf 56628540153895))))) (.fork (.fork (.fork (leaf 56627600613383) (leaf 30239724199943)) (.fork (leaf 727958917284696619459446849542) (.fork (leaf 31339772715047) (leaf 4210983)))) (.fork (.fork (leaf 4260135) (leaf 4358439)) (.fork (leaf 732911281978543932467369508872) (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)) (.fork (leaf 732911280207620468745741565960) (.fork (leaf 4227369) (leaf 4260137)))) (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (.fork (leaf 4374825) (leaf 737863646672391243276268879882))))) (.fork (.fork (.fork (leaf 4243755) (leaf 4309291)) (.fork (leaf 95111044505643) (.fork (leaf 95110776053797) (leaf 95110776053773)))) (.fork (.fork (leaf 95111044505637) (leaf 95111849844781)) (.fork (leaf 95111044505613) (.fork (leaf 95115071070253) (leaf 95111849812005)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95110776004621) (leaf 95115071037477)) (.fork (leaf 95111849811981) (leaf 95115071168557))) (.fork (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052)) (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4358445))))) (.fork (.fork (.fork (leaf 61026049810471) (leaf 96211495673899)) (.fork (leaf 61027123585063) (.fork (leaf 61026049777679) (leaf 61027123585039)))) (.fork (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)) (.fork (leaf 4210991) (.fork (leaf 4358447) (leaf 26941189365801)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35737416622125) (leaf 26941189365777)) (.fork (leaf 62125695688749) (.fork (leaf 35737416605737) (leaf 26941055115281)))) (.fork (.fork (leaf 62125695672361) (leaf 35737416605713)) (.fork (leaf 62126769446957) (.fork (leaf 62125695672337) (leaf 32439284441139))))) (.fork (.fork (.fork (leaf 63225610018867) (leaf 757673105447744466510940487698)) (.fork (leaf 757673105447744465411428859922) (.fork (leaf 31339772813363) (leaf 4325683)))) (.fork (.fork (leaf 29140480991253) (leaf 64324987412501)) (.fork (leaf 762625470141591779518863147028) (.fork (leaf 762625470141591777869394378772) (leaf 762625470141591779518863261732)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [26, 29, 17, 9, 57, 89] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 18, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 58] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 762625468075538427215415115796) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4358453) (leaf 4374837)))) (.fork (.fork (leaf 30239992635415) (leaf 100609005248535)) (.fork (leaf 767577834835439091427274178582) (.fork (leaf 767577834835412069279418597398) (leaf 767577832769376733023948816406))))) (.fork (.fork (.fork (leaf 35738356228151) (leaf 4210999)) (.fork (leaf 31339772813353) (.fork (leaf 31339772813337) (leaf 35737953558553)))) (.fork (.fork (leaf 31339772715033) (leaf 35737953542185)) (.fork (leaf 35737953542169) (.fork (leaf 31339638497305) (leaf 35737953443865)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [19, 11, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 34638576115739) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 35738222026797) (leaf 68723570860077)))) (.fork (.fork (leaf 35738221977645) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 68723570810925) (leaf 68723570745373))))) (.fork (.fork (.fork (leaf 35738356244527) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 35738356146207) (leaf 787387293610796814962434359326)))) (.fork (.fork (leaf 787387293610801321311109234718) (leaf 4211007)) (.fork (leaf 4358463) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 25, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 22, 62] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23, 15, 63, 95] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)) (.fork (leaf 792339658304644129070137147440) (.fork (leaf 4227393) (leaf 4260161)))) (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4358465) (.fork (leaf 4374849) (leaf 4399639))))) (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430859288579)) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701)))) (.fork (.fork (leaf 46734412128261) (leaf 802244386511814691661852196868)) (.fork (leaf 51132995575877) (.fork (leaf 4227397) (leaf 4342085)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4391237) (leaf 43435608825863)) (.fork (leaf 47833655336967) (.fork (leaf 44535523123271) (leaf 52232641437767)))) (.fork (.fork (leaf 57730333745221) (leaf 812149115899509319876720754696)) (.fork (leaf 812149115899509319876720771080) (.fork (leaf 812149115899509316028228730888) (leaf 812149115309177476872504115208))))) (.fork (.fork (.fork (leaf 812149115899509319876720771140) (leaf 62129454063689)) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553)))) (.fork (.fork (leaf 4309321) (leaf 4342089)) (.fork (leaf 4391241) (.fork (leaf 58829174317131) (leaf 44535523156043)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 39, 43, 47] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203942044074016780)) (.fork (leaf 822053845287203943693542834188) (.fork (leaf 822053845287149898848545570828) (leaf 822053844696854088489839919116)))) (.fork (.fork (leaf 822053845287203943693542834244) (leaf 53332555735117)) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4309325))))) (.fork (.fork (.fork (leaf 4342093) (leaf 4391245)) (.fork (leaf 61029271330891) (.fork (leaf 61028197556239) (leaf 61029271330887)))) (.fork (.fork (leaf 61029271330831) (leaf 53332689952847)) (.fork (leaf 62129856716879) (.fork (leaf 44535523156041) (leaf 53331750412365)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 55] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 55, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [35, 47, 55] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [47, 55, 7] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62127843434573) (leaf 44535523155985)) (.fork (leaf 53331750412361) (.fork (leaf 62127843434569) (leaf 62128917192783)))) (.fork (.fork (leaf 53331750412305) (leaf 62127843434513)) (.fork (leaf 53331750395977) (.fork (leaf 62127843418185) (leaf 44535388905489))))) (.fork (.fork (.fork (leaf 62128917192781) (leaf 53331750395921)) (.fork (leaf 62127843418129) (.fork (leaf 62128917192777) (leaf 53331750363153)))) (.fork (.fork (leaf 62128917192721) (leaf 63227757764691)) (.fork (leaf 841863304062557166928214392852) (.fork (leaf 4227413) (leaf 4325717)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 57] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 846815668756377456688769843222) (leaf 846815668756404478836625522710)) (.fork (leaf 53332690018391) (leaf 4211031))) (.fork (.fork (leaf 4342103) (leaf 53332287348821)) (.fork (leaf 53332287348809) (.fork (leaf 53332287348761) (leaf 48934106505241))))) (.fork (.fork (.fork (leaf 53332287332425) (leaf 53332287332377)) (.fork (leaf 48933972287513) (.fork (leaf 53332287234073) (leaf 52233044189211)))) (.fork (.fork (leaf 52232909840411) (leaf 67626341195803)) (.fork (leaf 53332555817037) (.fork (leaf 68725987057755) (leaf 53332555767885)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68725987057749) (leaf 68725987057741)) (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 68725718556749)))) (.fork (.fork (leaf 70926889394269) (leaf 53332690034775)) (.fork (leaf 53332690001999) (.fork (leaf 53332690001951) (leaf 53332689936415))))) (.fork (.fork (.fork (leaf 53332690051105) (leaf 871577492225609515379708264480)) (.fork (leaf 871577492225609516479219892256) (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248)))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296)) (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [46, 48, 62, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4325729) (leaf 4342113)) (.fork (leaf 4366867) (.fork (leaf 4391265) (leaf 124801751228515)))) (.fork (.fork (leaf 124801751244899) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))))) (.fork (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4391267) (.fork (leaf 59930430972003) (leaf 64328477483107)))) (.fork (.fork (leaf 57731139264581) (leaf 64328209031237)) (.fork (leaf 61029942616163) (.fork (leaf 65427989127267) (leaf 57731273482279)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 61029808365607) (leaf 62129454243913)) (.fork (leaf 62129454243881) (.fork (leaf 62129454227529) (leaf 62129454227497)))) (.fork (.fork (leaf 62129453998121) (leaf 891386950410702958152473182248)) (.fork (leaf 4260201) (.fork (leaf 4276585) (leaf 4358505))))) (.fork (.fork (.fork (leaf 4391273) (leaf 67627415068771)) (.fork (leaf 61030076801099) (.fork (leaf 61030076801067) (leaf 67627146567755)))) (.fork (.fork (leaf 62129722712109) (leaf 59930564993069)) (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 68726792429613)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 60, 36, 20, 116] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68726792233005) (leaf 62129856929871)) (.fork (leaf 62129856929839) (.fork (leaf 62129856897103) (leaf 62129856897071)))) (.fork (.fork (leaf 62129856700463) (leaf 62129856913489)) (.fork (leaf 62129856913457) (.fork (leaf 62129856716849) (leaf 70926084186193))))) (.fork (.fork (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112)) (.fork (leaf 911196409186092210184163819568) (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176)))) (.fork (.fork (leaf 911196409186092210184164016208) (leaf 4227441)) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 40] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 24] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 40, 24] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4334095) (leaf 4358513)) (.fork (leaf 4391281) (.fork (leaf 67627817787491) (leaf 64329148555315)))) (.fork (.fork (leaf 68727329415221) (leaf 68727329300565)) (.fork (leaf 68727329300533) (.fork (leaf 68727329169461) (leaf 921101138131064978430174593076))))) (.fork (.fork (.fork (leaf 4325749) (leaf 4391285)) (.fork (leaf 65428660084791) (.fork (leaf 4301323) (leaf 68727732068443)))) (.fork (.fork (leaf 68727732068411) (leaf 137997098901619)) (.fork (leaf 68727732002907) (.fork (leaf 68727732002875) (leaf 137997098901611)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 25] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 50, 42, 26, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 43, 27] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 137997098901595) (leaf 137997098901563)) (.fork (leaf 940910596906454227163330347068) (.fork (leaf 4227453) (leaf 4243837)))) (.fork (.fork (leaf 4268551) (leaf 4325757)) (.fork (leaf 4358525) (.fork (leaf 4391293) (leaf 4235779))))) (.fork (.fork (.fork (leaf 70926889525345) (leaf 70926889525313)) (.fork (leaf 70926889394241) (.fork (leaf 70926084087873) (leaf 74225961426947)))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4473219)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4538755) (.fork (leaf 4571523) (leaf 960700713901814876047806603268)))) (.fork (.fork (leaf 4440453) (leaf 4538757)) (.fork (leaf 78624276406403) (.fork (leaf 91818415939715) (leaf 91818818592899))))) (.fork (.fork (.fork (leaf 109411004637315) (leaf 91819355463811)) (.fork (leaf 109412615250051) (.fork (leaf 965653078595662189055595044870) (leaf 4473223)))) (.fork (.fork (leaf 92918464454791) (leaf 110510650499207)) (.fork (leaf 110512261111943) (.fork (leaf 92918464454789) (leaf 110510650499205)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 110512261111941) (leaf 110512261177481)) (.fork (leaf 128106594902153) (leaf 85221748859011))) (.fork (.fork (leaf 95117487743109) (leaf 96216999387271)) (.fork (leaf 96217938927759) (.fork (leaf 113811198713999) (leaf 985462536780692576485103419406))))) (.fork (.fork (.fork (leaf 131405532487823) (leaf 4407695)) (.fork (leaf 4456847) (.fork (leaf 4538767) (leaf 114908697059469)))) (.fork (.fork (leaf 88520417992841) (leaf 114909770817679)) (.fork (leaf 88520417943569) (.fork (leaf 990414902064898750246514917392) (leaf 990405230067978467210733617168)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 104] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 104] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4424081) (leaf 4456849)) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 85222151577731)))) (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 117110136348821) (leaf 117110136283269))))) (.fork (.fork (.fork (leaf 1005271995260933923337441165334) (leaf 1005262323854377006304043515926)) (.fork (leaf 4407703) (.fork (leaf 4522391) (leaf 1015176725534081272640691126410)))) (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4571547)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 103914654638235) (leaf 121506840682651)) (.fork (leaf 88521357615255) (.fork (leaf 88521357615247) (leaf 105014166282395)))) (.fork (.fork (leaf 106113677910161) (leaf 106113677893777)) (.fork (leaf 1030033818471898054197563752480) (.fork (leaf 4538785) (leaf 124805644050563))))) (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 99517413531813) (leaf 95119098552453)))) (.fork (.fork (leaf 125905692598437) (leaf 99517413499013)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 94] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (.fork (leaf 100617059360903) (leaf 1044890913106887354177939357734)))) (.fork (.fork (leaf 1044890913106860332580175134758) (leaf 101717107876007)) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4555175))))) (.fork (.fork (.fork (leaf 128104447402121) (leaf 128104447385737)) (.fork (leaf 128105521160329) (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792)))) (.fork (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072)) (.fork (leaf 1049843277800734667185996464168) (.fork (leaf 1049828770395719859609753681960) (leaf 136904835539113)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [82, 68, 116] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [92, 68, 116] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [84, 92, 116, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4424105) (leaf 4473257)) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4571561)))) (.fork (.fork (leaf 129204361732267) (leaf 97318390292525)) (.fork (leaf 95119232770093) (.fork (leaf 103915460059181) (leaf 95119232573485))))) (.fork (.fork (.fork (leaf 130303739125805) (leaf 97318390243373)) (.fork (leaf 103915728511021) (.fork (leaf 97318390046765) (leaf 103915460010029)))) (.fork (.fork (leaf 95118829920301) (leaf 103915459813421)) (.fork (leaf 130304812884013) (.fork (leaf 130303738880045) (leaf 96218744414351)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)) (.fork (leaf 1064700371882249584611865772078) (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)))) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 140203773124783)) (.fork (leaf 4407727) (.fork (leaf 4489647) (leaf 4506031))))) (.fork (.fork (.fork (leaf 97318524526761) (leaf 106114751783085)) (.fork (leaf 97318524526737) (.fork (leaf 106114751766697) (leaf 97318390276241)))) (.fork (.fork (leaf 106114751766673) (leaf 133602945179827)) (.fork (leaf 134702322573365) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [87, 95, 119, 127] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)) (.fork (leaf 1079557465668652625655670014004) (.fork (leaf 1079540540559590555808458506292) (leaf 136905640845493)))) (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (.fork (leaf 4522421) (leaf 1084509830362490931463398277174))))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 1084509830362490931464203714614)) (.fork (leaf 4407735) (.fork (leaf 106115288719541) (leaf 101717107974313)))) (.fork (.fork (leaf 136901614297269) (leaf 106115288719529)) (.fork (leaf 136902151184567) (.fork (leaf 136901614297257) (leaf 106115288703145)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 136901614280873)) (.fork (leaf 136902151184553) (.fork (leaf 141303955857593) (leaf 106115557187757)))) (.fork (.fork (leaf 106115557138605) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 140200686117051) (leaf 106115691372719))))) (.fork (.fork (.fork (leaf 140200686117047) (leaf 140200686117039)) (.fork (leaf 140200686117023) (.fork (leaf 140200551833775) (leaf 140200551768223)))) (.fork (.fork (leaf 141304358510783) (leaf 106115557171361)) (.fork (leaf 1109271653573446052925511303232) (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [92, 96, 124, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 80] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760)) (.fork (leaf 1109252612881106658073752371264) (leaf 4424129))) (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4571585))))) (.fork (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 125908377215173) (leaf 117111478853765)))) (.fork (.fork (leaf 119311307448517) (leaf 127008023060679)) (.fork (leaf 118210990497927) (.fork (leaf 1124119076801887445271303995462) (leaf 114912858284231)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 119311441666247) (leaf 4407751)) (.fork (leaf 110514274869385) (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)))) (.fork (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800)) (.fork (leaf 1129071441495734758279361364040) (.fork (leaf 136904835801289) (leaf 4473289))))) (.fork (.fork (.fork (leaf 4506057) (leaf 4587977)) (.fork (leaf 1148880900271092483464258256976) (.fork (leaf 1148880900271092483464258715728) (leaf 4506065)))) (.fork (.fork (leaf 120410953392339) (leaf 1158785629363652716748094996564)) (.fork (leaf 1158785629363639204299945443412) (.fork (leaf 1158785629363652716749034520660) (leaf 1158778375661147563935220793428)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 68] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112, 120, 72, 40] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 120, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 1 3 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136905641107669) (leaf 4440533)) (.fork (leaf 4473301) (.fork (leaf 135804116164759) (leaf 1163737994057486516208356474966)))) (.fork (.fork (leaf 1163737994057491022556762914902) (leaf 1163737993836125587323841855574)) (.fork (leaf 1163737994057491022557568221270) (.fork (leaf 1163737994057491022557568614486) (leaf 136905775325399))))) (.fork (.fork (.fork (leaf 4407767) (leaf 119311441764553)) (.fork (leaf 136903762043093) (.fork (leaf 136903762043081) (leaf 136903762026697)))) (.fork (.fork (leaf 138003407855771) (leaf 140202699612375)) (.fork (leaf 140202699579599) (.fork (leaf 140202699579551) (leaf 4563499)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [105, 123, 75] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 127008962797667) (leaf 133606166782051)) (.fork (leaf 127008828317795) (.fork (leaf 127008828055651) (leaf 1193447346517305449837751713954)))) (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4588003))))) (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 4424165)) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631)))) (.fork (.fork (leaf 136904835915977) (leaf 136904835915945)) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 136904835670185)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138004750229731) (leaf 140203773485231)) (.fork (leaf 140203773452463) (.fork (leaf 140203773255855) (leaf 4530727)))) (.fork (.fork (leaf 135806129692899) (leaf 138005152948451)) (.fork (leaf 136905641320629) (.fork (leaf 139104933028053) (leaf 139104933028021))))) (.fork (.fork (.fork (leaf 136905641205973) (leaf 136905641074869)) (.fork (leaf 1238016210652010589123188785268) (.fork (leaf 4588021) (leaf 140204444672231)))) (.fork (.fork (leaf 140204444672215) (leaf 140204444672183)) (.fork (leaf 136905775308983) (.fork (leaf 140204310421687) (leaf 141304358969591)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 127, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 114, 106, 90, 58] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 91] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [123, 124, 127, 128] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 141303956283609) (leaf 136905641107641)) (.fork (leaf 1247920940039696207939779362936) (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)))) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)) (.fork (leaf 1247920940039705221737177874552) (.fork (leaf 4424185) (leaf 4456953))))) (.fork (.fork (.fork (leaf 4473337) (leaf 4497955)) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4588025)))) (.fork (.fork (leaf 140204578857179) (leaf 140204578857147)) (.fork (leaf 140204578857083) (.fork (leaf 140204578791643) (leaf 140204578791611)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 108, 92] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 93] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140204578791547) (leaf 140204578660475)) (.fork (leaf 140204578398331) (.fork (leaf 4465183) (leaf 141304358985967)))) (.fork (.fork (leaf 141304358985919) (leaf 140204578889919)) (.fork (leaf 1262776220732490710621275799678) (.fork (leaf 4407807) (leaf 4432411))))) (.fork (.fork (.fork (leaf 4489727) (leaf 4522495)) (.fork (leaf 141304358969537) (.fork (leaf 1089541) (leaf 1105927)))) (.fork (.fork (leaf 1122313) (leaf 1138699)) (.fork (leaf 1155085) (.fork (leaf 1171471) (leaf 1220629)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)),⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 4 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 5 (by decide)),⟨(Wedge.Fifth.gone h fit 6 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1237015) (leaf 1286173)) (.fork (leaf 1318945) (.fork (leaf 1335331) (leaf 1351717)))) (.fork (.fork (leaf 1368103) (leaf 1384489)) (.fork (leaf 1400875) (.fork (leaf 1450033) (leaf 1515577))))) (.fork (.fork (.fork (leaf 1548349) (leaf 1564735)) (.fork (leaf 1581121) (.fork (leaf 1613893) (leaf 1630279)))) (.fork (.fork (leaf 1646665) (leaf 1679437)) (.fork (leaf 1695823) (.fork (leaf 1712209) (leaf 1728595)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 13 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 15 (by decide)),⟨(Wedge.Fifth.gone h fit 16 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 19 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 20 (by decide)),⟨(Wedge.Fifth.gone h fit 23 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 29 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 31 (by decide)),⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 35 (by decide)),(Wedge.Fifth.gone h fit 37 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 38 (by decide)),⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1777753) (leaf 1794139)) (.fork (leaf 1810525) (leaf 1826911))) (.fork (.fork (leaf 1876069) (leaf 1892455)) (.fork (leaf 1908841) (.fork (leaf 1925227) (leaf 1957999))))) (.fork (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2072701) (.fork (leaf 2089087) (leaf 2105473)))) (.fork (.fork (leaf 137998441078801) (leaf 138000454344751)) (.fork (leaf 138000856997941) (.fork (leaf 138000991215671) (leaf 9663807499)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 44 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 50 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 51 (by decide)),⟨(Wedge.Fifth.gone h fit 52 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 61 (by decide)),⟨(Wedge.Fifth.gone h fit 62 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),(uniqueC h sub rfl (by decide) 22 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 25 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 26 60 (by decide)),(jointC h 4 0 7 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 9664815120) (leaf 1204235)) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 11274616843)))) (.fork (.fork (leaf 11275427880) (leaf 11677319179)) (.fork (leaf 11678081070) (.fork (leaf 12885426187) (leaf 12886040640))))) (.fork (.fork (.fork (leaf 1597451) (leaf 13422362635)) (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 9866182672)))) (.fork (.fork (leaf 9663963152) (leaf 92368640737296)) (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 100065222246416)))))) :=
  ⟨⟨⟨⟨(jointC h 4 1 7 0 (by decide)),(jointC h 4 0 8 1 (by decide))⟩,⟨(jointC h 4 0 16 1 (by decide)),⟨(jointC h 4 1 16 0 (by decide)),(jointC h 4 0 19 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 19 0 (by decide)),(jointC h 4 0 22 0 (by decide))⟩,⟨(jointC h 4 1 22 0 (by decide)),⟨(jointC h 4 0 31 0 (by decide)),(jointC h 4 1 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 0 32 1 (by decide)),(jointC h 4 0 35 0 (by decide))⟩,⟨(jointC h 4 0 59 0 (by decide)),⟨(jointC h 4 1 59 0 (by decide)),(jointC h 7 0 8 1 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 16 0 (by decide)),(jointC h 7 0 19 0 (by decide))⟩,⟨(jointC h 7 0 22 0 (by decide)),⟨(jointC h 7 0 25 0 (by decide)),(jointC h 7 0 26 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 105562780467216) (leaf 9664225296)) (.fork (leaf 109960827043856) (.fork (leaf 116557896908816) (leaf 117657408552976)))) (.fork (.fork (leaf 136349106503696) (leaf 1204259)) (.fork (leaf 11275493416) (.fork (leaf 11678146606) (leaf 12080799796))))) (.fork (.fork (.fork (leaf 12215017526) (leaf 12886106176)) (.fork (leaf 1204291) (.fork (leaf 13422977096) (leaf 14228283476)))) (.fork (.fork (leaf 14362501206) (leaf 16644202616)) (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11677319203)))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 31 0 (by decide)),(jointC h 7 0 32 0 (by decide))⟩,⟨(jointC h 7 0 35 0 (by decide)),⟨(jointC h 7 0 41 0 (by decide)),(jointC h 7 0 42 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 59 0 (by decide)),(jointC h 8 1 16 0 (by decide))⟩,⟨(jointC h 8 1 19 0 (by decide)),⟨(jointC h 8 1 22 0 (by decide)),(jointC h 8 1 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 8 1 26 0 (by decide)),(jointC h 8 1 31 0 (by decide))⟩,⟨(jointC h 8 1 32 0 (by decide)),⟨(jointC h 8 1 35 0 (by decide)),(jointC h 8 1 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 42 0 (by decide)),(jointC h 8 1 59 0 (by decide))⟩,⟨(jointC h 16 0 19 0 (by decide)),⟨(jointC h 16 1 19 0 (by decide)),(jointC h 16 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 12885426211)))) (.fork (.fork (leaf 12886237248) (leaf 1597475)) (.fork (leaf 13422362659) (.fork (leaf 14227767331) (leaf 14362001443))))) (.fork (.fork (.fork (leaf 16643981347) (leaf 16644333688)) (.fork (leaf 95668786282536) (.fork (leaf 98967321215016) (leaf 100066832859176)))) (.fork (.fork (leaf 105564391079976) (leaf 13087604776)) (.fork (leaf 109962437656616) (.fork (leaf 116559507521576) (leaf 117659019165736)))))) :=
  ⟨⟨⟨⟨(jointC h 16 1 22 0 (by decide)),(jointC h 16 0 25 0 (by decide))⟩,⟨(jointC h 16 0 26 0 (by decide)),⟨(jointC h 16 1 26 0 (by decide)),(jointC h 16 0 31 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 1 31 0 (by decide)),(jointC h 16 0 32 1 (by decide))⟩,⟨(jointC h 16 0 35 0 (by decide)),⟨(jointC h 16 0 41 0 (by decide)),(jointC h 16 0 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 16 0 59 0 (by decide)),(jointC h 16 1 59 0 (by decide))⟩,⟨(jointC h 19 0 22 0 (by decide)),⟨(jointC h 19 0 25 0 (by decide)),(jointC h 19 0 26 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 19 0 31 0 (by decide)),(jointC h 19 0 32 1 (by decide))⟩,⟨(jointC h 19 0 35 0 (by decide)),⟨(jointC h 19 0 41 0 (by decide)),(jointC h 19 0 42 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136350717116456) (leaf 98967723868206)) (.fork (leaf 100067235512366) (.fork (leaf 105564793733166) (leaf 11677491246)))) (.fork (.fork (leaf 13087653934) (leaf 109962840309806)) (.fork (leaf 116559910174766) (.fork (leaf 117659421818926) (leaf 136351119769646))))) (.fork (.fork (.fork (leaf 100067638165556) (leaf 105565196386356)) (.fork (leaf 109963242962996) (.fork (leaf 116560312827956) (leaf 117659824472116)))) (.fork (.fork (leaf 136351522422836) (leaf 105565330604086)) (.fork (leaf 109963377180726) (.fork (leaf 116560447045686) (leaf 117659958689846)))))) :=
  ⟨⟨⟨⟨(jointC h 19 0 59 0 (by decide)),(jointC h 22 0 25 0 (by decide))⟩,⟨(jointC h 22 0 26 0 (by decide)),⟨(jointC h 22 0 31 0 (by decide)),(jointC h 22 0 32 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 32 1 (by decide)),(jointC h 22 0 35 0 (by decide))⟩,⟨(jointC h 22 0 41 0 (by decide)),⟨(jointC h 22 0 42 0 (by decide)),(jointC h 22 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 25 0 26 0 (by decide)),(jointC h 25 0 31 0 (by decide))⟩,⟨(jointC h 25 0 35 0 (by decide)),⟨(jointC h 25 0 41 0 (by decide)),(jointC h 25 0 42 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 25 0 59 0 (by decide)),(jointC h 26 0 31 0 (by decide))⟩,⟨(jointC h 26 0 35 0 (by decide)),⟨(jointC h 26 0 41 0 (by decide)),(jointC h 26 0 42 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136351656640566) (leaf 12885450816)) (.fork (leaf 13087801408) (.fork (leaf 109964048269376) (leaf 116561118134336)))) (.fork (.fork (leaf 117660629778496) (leaf 136352327729216)) (.fork (leaf 13423370312) (.fork (leaf 16644595832) (leaf 116561655005256))))) (.fork (.fork (.fork (leaf 117661166649416) (leaf 136352864600136)) (.fork (leaf 117661971955796) (.fork (leaf 136353669906516) (leaf 136353804124246)))) (.fork (.fork (leaf 2236427) (leaf 2236555)) (.fork (leaf 2301963) (.fork (leaf 2433035) (leaf 2433163)))))) :=
  ⟨⟨⟨⟨(jointC h 26 0 59 0 (by decide)),(jointC h 31 0 32 0 (by decide))⟩,⟨(jointC h 31 0 32 1 (by decide)),⟨(jointC h 31 0 35 0 (by decide)),(jointC h 31 0 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 31 0 42 0 (by decide)),(jointC h 31 0 59 0 (by decide))⟩,⟨(jointC h 32 1 35 0 (by decide)),⟨(jointC h 32 1 59 0 (by decide)),(jointC h 35 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 35 0 42 0 (by decide)),(jointC h 35 0 59 0 (by decide))⟩,⟨(jointC h 41 0 42 0 (by decide)),⟨(jointC h 41 0 59 0 (by decide)),(jointC h 42 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 7 0 (by decide)),(endpointC h 4 1 7 0 (by decide))⟩,⟨(endpointC h 4 0 11 0 (by decide)),⟨(endpointC h 4 0 19 0 (by decide)),(endpointC h 4 1 19 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2482187) (leaf 2531339)) (.fork (leaf 2629643) (.fork (leaf 2695179) (leaf 2695307)))) (.fork (.fork (leaf 2727947) (leaf 2891787)) (.fork (leaf 2891915) (.fork (leaf 3022859) (leaf 3022987))))) (.fork (.fork (.fork (leaf 3285003) (leaf 3285131)) (.fork (leaf 3481611) (.fork (leaf 3481739) (leaf 3530891)))) (.fork (.fork (leaf 3580043) (leaf 3678219)) (.fork (leaf 3678347) (.fork (leaf 4136971) (leaf 4137099)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 0 22 0 (by decide)),(endpointC h 4 0 25 0 (by decide))⟩,⟨(endpointC h 4 0 31 0 (by decide)),⟨(endpointC h 4 0 35 0 (by decide)),(endpointC h 4 1 35 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 37 0 (by decide)),(endpointC h 4 0 47 0 (by decide))⟩,⟨(endpointC h 4 1 47 0 (by decide)),⟨(endpointC h 4 0 55 0 (by decide)),(endpointC h 4 1 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 0 7 1 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩,⟨(endpointC h 4 0 19 1 (by decide)),⟨(endpointC h 4 1 19 1 (by decide)),(endpointC h 4 1 22 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 25 1 (by decide)),(endpointC h 4 0 31 1 (by decide))⟩,⟨(endpointC h 4 1 31 1 (by decide)),⟨(endpointC h 4 0 59 1 (by decide)),(endpointC h 4 1 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18858770448) (leaf 19932512272)) (.fork (leaf 20737818640) (.fork (leaf 21543125008) (leaf 23690608656)))) (.fork (.fork (leaf 24764350480) (leaf 25569656848)) (.fork (leaf 28522446864) (.fork (leaf 28925100048) (leaf 30133059600))))) (.fork (.fork (.fork (leaf 33891155984) (leaf 34293809168)) (.fork (leaf 2302099) (.fork (leaf 2433171) (leaf 2465939)))) (.fork (.fork (leaf 2531475) (leaf 2547859)) (.fork (leaf 2629779) (.fork (leaf 2695315) (leaf 2891923)))))) :=
  ⟨⟨⟨⟨(endpointC h 7 0 11 0 (by decide)),(endpointC h 7 0 19 0 (by decide))⟩,⟨(endpointC h 7 0 25 0 (by decide)),⟨(endpointC h 7 0 31 0 (by decide)),(endpointC h 7 0 47 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 55 0 (by decide)),(endpointC h 7 0 61 0 (by decide))⟩,⟨(endpointC h 7 0 19 1 (by decide)),⟨(endpointC h 7 0 22 1 (by decide)),(endpointC h 7 0 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 59 1 (by decide)),(endpointC h 7 0 62 1 (by decide))⟩,⟨(endpointC h 8 1 11 0 (by decide)),⟨(endpointC h 8 1 19 0 (by decide)),(endpointC h 8 1 21 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 25 0 (by decide)),(endpointC h 8 1 26 0 (by decide))⟩,⟨(endpointC h 8 1 31 0 (by decide)),⟨(endpointC h 8 1 35 0 (by decide)),(endpointC h 8 1 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3022995) (leaf 3121299)) (.fork (leaf 3285139) (leaf 3481747))) (.fork (.fork (leaf 3530899) (leaf 3580051)) (.fork (leaf 3596435) (.fork (leaf 3678355) (leaf 3842195))))) (.fork (.fork (.fork (leaf 3858579) (leaf 4137107)) (.fork (leaf 2236451) (.fork (leaf 2236579) (leaf 2301987)))) (.fork (.fork (leaf 2433059) (leaf 2433187)) (.fork (leaf 2465827) (.fork (leaf 2482211) (leaf 2531363)))))) :=
  ⟨⟨⟨⟨(endpointC h 8 1 55 0 (by decide)),(endpointC h 8 1 61 0 (by decide))⟩,⟨(endpointC h 8 1 7 1 (by decide)),(endpointC h 8 1 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 22 1 (by decide)),(endpointC h 8 1 25 1 (by decide))⟩,⟨(endpointC h 8 1 26 1 (by decide)),⟨(endpointC h 8 1 31 1 (by decide)),(endpointC h 8 1 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 42 1 (by decide)),(endpointC h 8 1 59 1 (by decide))⟩,⟨(endpointC h 16 0 7 0 (by decide)),⟨(endpointC h 16 1 7 0 (by decide)),(endpointC h 16 0 11 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 19 0 (by decide)),(endpointC h 16 1 19 0 (by decide))⟩,⟨(endpointC h 16 0 21 0 (by decide)),⟨(endpointC h 16 0 22 0 (by decide)),(endpointC h 16 0 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2629667) (leaf 2695203)) (.fork (leaf 2695331) (.fork (leaf 2727971) (leaf 2891811)))) (.fork (.fork (leaf 2891939) (leaf 3022883)) (.fork (leaf 3023011) (.fork (leaf 3285027) (leaf 3285155))))) (.fork (.fork (.fork (leaf 3481635) (leaf 3481763)) (.fork (leaf 3530915) (.fork (leaf 3580067) (leaf 3596451)))) (.fork (.fork (leaf 3678243) (leaf 3678371)) (.fork (leaf 4136995) (.fork (leaf 4137123) (leaf 18322096168)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 0 35 0 (by decide))⟩,⟨(endpointC h 16 1 35 0 (by decide)),⟨(endpointC h 16 0 37 0 (by decide)),(endpointC h 16 0 47 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 47 0 (by decide)),(endpointC h 16 0 55 0 (by decide))⟩,⟨(endpointC h 16 1 55 0 (by decide)),⟨(endpointC h 16 0 7 1 (by decide)),(endpointC h 16 1 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 19 1 (by decide)),(endpointC h 16 1 19 1 (by decide))⟩,⟨(endpointC h 16 1 22 1 (by decide)),⟨(endpointC h 16 1 25 1 (by decide)),(endpointC h 16 1 26 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 31 1 (by decide)),(endpointC h 16 1 31 1 (by decide))⟩,⟨(endpointC h 16 0 59 1 (by decide)),⟨(endpointC h 16 1 59 1 (by decide)),(endpointC h 19 0 7 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18858967080) (leaf 19932708904)) (.fork (leaf 21543321640) (.fork (leaf 22080192552) (leaf 22348628008)))) (.fork (.fork (leaf 23690805288) (leaf 24764547112)) (.fork (leaf 25569853480) (.fork (leaf 26912030760) (leaf 30133256232))))) (.fork (.fork (.fork (leaf 33891352616) (leaf 18322145326)) (.fork (leaf 18859016238) (.fork (leaf 19932758062) (leaf 20738064430)))) (.fork (.fork (leaf 20872282158) (leaf 21543370798)) (.fork (leaf 22080241710) (.fork (leaf 23690854446) (leaf 24764596270)))))) :=
  ⟨⟨⟨⟨(endpointC h 19 0 11 0 (by decide)),(endpointC h 19 0 19 0 (by decide))⟩,⟨(endpointC h 19 0 31 0 (by decide)),⟨(endpointC h 19 0 35 0 (by decide)),(endpointC h 19 0 37 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 19 0 47 0 (by decide)),(endpointC h 19 0 55 0 (by decide))⟩,⟨(endpointC h 19 0 61 0 (by decide)),⟨(endpointC h 19 0 7 1 (by decide)),(endpointC h 19 0 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 19 0 59 1 (by decide)),(endpointC h 22 0 7 0 (by decide))⟩,⟨(endpointC h 22 0 11 0 (by decide)),⟨(endpointC h 22 0 19 0 (by decide)),(endpointC h 22 0 25 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 26 0 (by decide)),(endpointC h 22 0 31 0 (by decide))⟩,⟨(endpointC h 22 0 35 0 (by decide)),⟨(endpointC h 22 0 47 0 (by decide)),(endpointC h 22 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25569902638) (leaf 26912079918)) (.fork (leaf 28522692654) (.fork (leaf 30133305390) (leaf 30670176302)))) (.fork (.fork (leaf 31609700398) (leaf 33891401774)) (.fork (leaf 18322194484) (.fork (leaf 19932807220) (leaf 21543419956))))) (.fork (.fork (.fork (leaf 22080290868) (leaf 23690903604)) (.fork (leaf 24764645428) (.fork (leaf 25569951796) (leaf 26912129076)))) (.fork (.fork (leaf 28522741812) (leaf 28925394996)) (.fork (leaf 30133354548) (.fork (leaf 33891450932) (leaf 34294104116)))))) :=
  ⟨⟨⟨⟨(endpointC h 22 0 61 0 (by decide)),(endpointC h 22 0 7 1 (by decide))⟩,⟨(endpointC h 22 0 19 1 (by decide)),⟨(endpointC h 22 0 31 1 (by decide)),(endpointC h 22 0 35 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 42 1 (by decide)),(endpointC h 22 0 59 1 (by decide))⟩,⟨(endpointC h 25 0 7 0 (by decide)),⟨(endpointC h 25 0 19 0 (by decide)),(endpointC h 25 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 35 0 (by decide)),(endpointC h 25 0 47 0 (by decide))⟩,⟨(endpointC h 25 0 55 0 (by decide)),⟨(endpointC h 25 0 61 0 (by decide)),(endpointC h 25 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 19 1 (by decide)),(endpointC h 25 0 22 1 (by decide))⟩,⟨(endpointC h 25 0 31 1 (by decide)),⟨(endpointC h 25 0 59 1 (by decide)),(endpointC h 25 0 62 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18322210870) (leaf 19932823606)) (.fork (leaf 22080307254) (.fork (leaf 22348742710) (leaf 23690919990)))) (.fork (.fork (leaf 24764661814) (leaf 25569968182)) (.fork (leaf 26912145462) (.fork (leaf 28522758198) (leaf 30133370934))))) (.fork (.fork (.fork (leaf 33891467318) (leaf 34294120502)) (.fork (leaf 17516986432) (.fork (leaf 18322292800) (leaf 18859163712)))) (.fork (.fork (leaf 19932905536) (leaf 20872429632)) (.fork (leaf 21543518272) (.fork (leaf 22080389184) (leaf 22348824640)))))) :=
  ⟨⟨⟨⟨(endpointC h 26 0 7 0 (by decide)),(endpointC h 26 0 19 0 (by decide))⟩,⟨(endpointC h 26 0 35 0 (by decide)),⟨(endpointC h 26 0 37 0 (by decide)),(endpointC h 26 0 47 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 55 0 (by decide)),(endpointC h 26 0 61 0 (by decide))⟩,⟨(endpointC h 26 0 7 1 (by decide)),⟨(endpointC h 26 0 19 1 (by decide)),(endpointC h 26 0 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 26 0 59 1 (by decide)),(endpointC h 26 0 62 1 (by decide))⟩,⟨(endpointC h 31 0 1 0 (by decide)),⟨(endpointC h 31 0 7 0 (by decide)),(endpointC h 31 0 11 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 19 0 (by decide)),(endpointC h 31 0 26 0 (by decide))⟩,⟨(endpointC h 31 0 31 0 (by decide)),⟨(endpointC h 31 0 35 0 (by decide)),(endpointC h 31 0 37 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 23691001920) (leaf 24764743744)) (.fork (leaf 25570050112) (.fork (leaf 26912227392) (leaf 28522840128)))) (.fork (.fork (leaf 28925493312) (leaf 29328146496)) (.fork (leaf 29462364224) (.fork (leaf 30133452864) (leaf 30670323776))))) (.fork (.fork (.fork (leaf 32549371968) (leaf 33891549248)) (.fork (leaf 2236483) (.fork (leaf 2236611) (leaf 2302019)))) (.fork (.fork (leaf 2433091) (leaf 2433219)) (.fork (leaf 2482243) (.fork (leaf 2531395) (leaf 2629699)))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 47 0 (by decide)),(endpointC h 31 0 55 0 (by decide))⟩,⟨(endpointC h 31 0 61 0 (by decide)),⟨(endpointC h 31 0 7 1 (by decide)),(endpointC h 31 0 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 22 1 (by decide)),(endpointC h 31 0 25 1 (by decide))⟩,⟨(endpointC h 31 0 26 1 (by decide)),⟨(endpointC h 31 0 31 1 (by decide)),(endpointC h 31 0 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 49 1 (by decide)),(endpointC h 31 0 59 1 (by decide))⟩,⟨(endpointC h 32 0 7 0 (by decide)),⟨(endpointC h 32 1 7 0 (by decide)),(endpointC h 32 0 11 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 19 0 (by decide)),(endpointC h 32 1 19 0 (by decide))⟩,⟨(endpointC h 32 0 22 0 (by decide)),⟨(endpointC h 32 0 25 0 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2695235) (leaf 2695363)) (.fork (leaf 2728003) (.fork (leaf 2891843) (leaf 2891971)))) (.fork (.fork (leaf 3022915) (leaf 3023043)) (.fork (leaf 3285187) (.fork (leaf 3481795) (leaf 3530947))))) (.fork (.fork (.fork (leaf 3580099) (leaf 3678275)) (.fork (leaf 3678403) (.fork (leaf 3743939) (leaf 4137155)))) (.fork (.fork (leaf 18322358344) (leaf 18859229256)) (.fork (leaf 19932971080) (.fork (leaf 20738277448) (leaf 21543583816)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 35 0 (by decide)),(endpointC h 32 1 35 0 (by decide))⟩,⟨(endpointC h 32 0 37 0 (by decide)),⟨(endpointC h 32 0 47 0 (by decide)),(endpointC h 32 1 47 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 55 0 (by decide)),(endpointC h 32 1 55 0 (by decide))⟩,⟨(endpointC h 32 1 7 1 (by decide)),⟨(endpointC h 32 1 19 1 (by decide)),(endpointC h 32 1 22 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 25 1 (by decide)),(endpointC h 32 0 31 1 (by decide))⟩,⟨(endpointC h 32 1 31 1 (by decide)),⟨(endpointC h 32 1 35 1 (by decide)),(endpointC h 32 1 59 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 7 0 (by decide)),(endpointC h 35 0 11 0 (by decide))⟩,⟨(endpointC h 35 0 19 0 (by decide)),⟨(endpointC h 35 0 25 0 (by decide)),(endpointC h 35 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 22080454728) (leaf 23691067464)) (.fork (leaf 24764809288) (.fork (leaf 25570115656) (leaf 26912292936)))) (.fork (.fork (leaf 30133518408) (leaf 33891614792)) (.fork (leaf 18322456660) (.fork (leaf 19933069396) (leaf 22080553044))))) (.fork (.fork (.fork (leaf 23691165780) (leaf 24764907604)) (.fork (leaf 25570213972) (.fork (leaf 26912391252) (leaf 28523003988)))) (.fork (.fork (leaf 30133616724) (leaf 33891713108)) (.fork (leaf 18322473046) (.fork (leaf 19933085782) (leaf 21543698518)))))) :=
  ⟨⟨⟨⟨(endpointC h 35 0 35 0 (by decide)),(endpointC h 35 0 47 0 (by decide))⟩,⟨(endpointC h 35 0 55 0 (by decide)),⟨(endpointC h 35 0 61 0 (by decide)),(endpointC h 35 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 31 1 (by decide)),(endpointC h 35 0 59 1 (by decide))⟩,⟨(endpointC h 41 0 7 0 (by decide)),⟨(endpointC h 41 0 19 0 (by decide)),(endpointC h 41 0 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 47 0 (by decide)),(endpointC h 41 0 55 0 (by decide))⟩,⟨(endpointC h 41 0 61 0 (by decide)),⟨(endpointC h 41 0 7 1 (by decide)),(endpointC h 41 0 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 31 1 (by decide)),(endpointC h 41 0 59 1 (by decide))⟩,⟨(endpointC h 42 0 7 0 (by decide)),⟨(endpointC h 42 0 19 0 (by decide)),(endpointC h 42 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 22080569430) (leaf 24764923990)) (.fork (leaf 25570230358) (leaf 26912407638))) (.fork (.fork (leaf 30133633110) (leaf 33891729494)) (.fork (leaf 18322751608) (.fork (leaf 19128057976) (leaf 19933364344))))) (.fork (.fork (.fork (leaf 20336017528) (leaf 20872888440)) (.fork (leaf 21543977080) (.fork (leaf 22080847992) (leaf 22349283448)))) (.fork (.fork (leaf 23691460728) (leaf 24765202552)) (.fork (leaf 25570508920) (.fork (leaf 26912686200) (leaf 28523298936)))))) :=
  ⟨⟨⟨⟨(endpointC h 42 0 35 0 (by decide)),(endpointC h 42 0 55 0 (by decide))⟩,⟨(endpointC h 42 0 61 0 (by decide)),(endpointC h 42 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 42 0 31 1 (by decide)),(endpointC h 42 0 59 1 (by decide))⟩,⟨(endpointC h 59 0 7 0 (by decide)),⟨(endpointC h 59 0 13 0 (by decide)),(endpointC h 59 0 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 59 0 22 0 (by decide)),(endpointC h 59 0 26 0 (by decide))⟩,⟨(endpointC h 59 0 31 0 (by decide)),⟨(endpointC h 59 0 35 0 (by decide)),(endpointC h 59 0 37 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 47 0 (by decide)),(endpointC h 59 0 55 0 (by decide))⟩,⟨(endpointC h 59 0 61 0 (by decide)),⟨(endpointC h 59 0 7 1 (by decide)),(endpointC h 59 0 19 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 28925952120) (leaf 30133911672)) (.fork (leaf 30670782584) (.fork (leaf 32549830776) (leaf 46574649350)))) (.fork (.fork (leaf 7586487) (leaf 46708883464)) (.fork (leaf 64700539577) (.fork (leaf 46843117578) (leaf 67250987707))))) (.fork (.fork (.fork (leaf 46977351692) (leaf 69801435837)) (.fork (leaf 8815633) (.fork (leaf 9110581) (leaf 47380054034)))) (.fork (.fork (leaf 77184312003) (leaf 9716863)) (.fork (leaf 10011811) (.fork (leaf 10306759) (leaf 10601707)))))) :=
  ⟨⟨⟨⟨(endpointC h 59 0 22 1 (by decide)),(endpointC h 59 0 31 1 (by decide))⟩,⟨(endpointC h 59 0 35 1 (by decide)),⟨(endpointC h 59 0 49 1 (by decide)),(missingC h 2 (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.firstC (counters (t:=t) (p:=p) (d:=d)) 2 (by decide)),(missingC h 3 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 3 2 (by decide)),⟨(missingC h 4 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 4 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(missingC h 5 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 5 4 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 6 4 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 7 4 (by decide) (by decide)),(missingC h 8 (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 8 5 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 9 5 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 10 5 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 11 5 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 12 5 (by decide) (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 10896655) (leaf 48185458718)) (.fork (leaf 91815830223) (.fork (leaf 48319692832) (leaf 11502937)))) (.fork (.fork (leaf 94366278353) (leaf 48453926946)) (.fork (leaf 96782492371) (.fork (leaf 96916726483) (leaf 48588161060))))) (.fork (.fork (.fork (leaf 99332940501) (leaf 99467174613)) (.fork (leaf 12420553) (.fork (leaf 12436939) (leaf 12715501)))) (.fork (.fork (leaf 12731887) (leaf 48990863402)) (.fork (leaf 106715816667) (.fork (leaf 106850050779) (leaf 13321783)))))) :=
  ⟨⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 13 5 (by decide) (by decide)),(missingC h 14 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 14 6 (by decide)),⟨(missingC h 15 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 15 6 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 15 7 (by decide)),(missingC h 16 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 16 7 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 16 8 (by decide)),(missingC h 17 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 17 8 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 17 9 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 18 8 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 18 9 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 19 8 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 19 9 (by decide) (by decide)),(missingC h 20 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 20 9 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 20 10 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 21 9 (by decide) (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13338169) (leaf 13616731)) (.fork (leaf 13633117) (.fork (leaf 13911679) (leaf 13928065)))) (.fork (.fork (leaf 14206627) (leaf 14223013)) (.fork (leaf 14501575) (.fork (leaf 14517961) (leaf 14796523))))) (.fork (.fork (.fork (leaf 14812909) (leaf 15091471)) (.fork (leaf 15107857) (.fork (leaf 50064736314) (leaf 126179762923)))) (.fork (.fork (leaf 126313997035) (leaf 50198970428)) (.fork (leaf 15714139) (.fork (leaf 128730211053) (leaf 128864445165)))))) :=
  ⟨⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 21 10 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 22 9 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 22 10 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 23 9 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 23 10 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 24 9 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 24 10 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 25 9 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 25 10 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 26 9 (by decide) (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 26 10 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 27 9 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 27 10 (by decide) (by decide)),⟨(missingC h 28 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 28 10 (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 28 11 (by decide)),(missingC h 29 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 29 11 (by decide) (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 29 11 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 29 12 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 50333204542) (leaf 16009087)) (.fork (leaf 131280659183) (.fork (leaf 131414893295) (leaf 50467438656)))) (.fork (.fork (leaf 16320421) (leaf 133696873201)) (.fork (leaf 16336807) (.fork (leaf 50601672770) (leaf 136247321331))))) (.fork (.fork (.fork (leaf 136381555443) (leaf 16926703)) (.fork (leaf 16943089) (.fork (leaf 17221651) (leaf 17238037)))) (.fork (.fork (leaf 17516599) (leaf 17532985)) (.fork (leaf 17811547) (.fork (leaf 17827933) (leaf 18106495)))))) :=
  ⟨⟨⟨⟨(missingC h 30 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 30 11 (by decide) (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 30 12 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 30 13 (by decide)),(missingC h 31 (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 31 12 (by decide) (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 31 12 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 31 13 (by decide) (by decide)),⟨(missingC h 32 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 32 13 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 32 14 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 33 13 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 33 14 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 34 13 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 34 14 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 35 13 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 35 14 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 36 13 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 36 14 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 37 13 (by decide) (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18122881) (leaf 18401443)) (.fork (leaf 18417829) (.fork (leaf 18696391) (leaf 18712777)))) (.fork (.fork (leaf 18991339) (leaf 19007725)) (.fork (leaf 19286287) (.fork (leaf 19302673) (leaf 19581235))))) (.fork (.fork (.fork (leaf 19597621) (leaf 52078248024)) (.fork (leaf 19876183) (.fork (leaf 19892569) (leaf 162959909641)))) (.fork (.fork (leaf 52212482138) (leaf 165376123659)) (.fork (leaf 165510357771) (.fork (leaf 20482465) (leaf 20498851)))))) :=
  ⟨⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 37 14 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 38 13 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 38 14 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 39 13 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 39 14 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 40 13 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 40 14 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 41 13 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 41 14 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 42 13 (by decide) (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 42 14 (by decide) (by decide)),(missingC h 43 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 43 13 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 43 14 (by decide) (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 43 14 (by decide))⟩⟩⟩,⟨⟨(missingC h 44 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 44 14 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 44 15 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 45 14 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 45 15 (by decide) (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 20777413) (leaf 20793799)) (.fork (leaf 21072361) (.fork (leaf 21088747) (leaf 21367309)))) (.fork (.fork (leaf 21383695) (leaf 21662257)) (.fork (leaf 21678643) (.fork (leaf 21957205) (leaf 21973591))))) (.fork (.fork (.fork (leaf 22252153) (leaf 22268539)) (.fork (leaf 53286355050) (.fork (leaf 184840069915) (leaf 184974304027)))) (.fork (.fork (leaf 22858435) (leaf 22874821)) (.fork (leaf 53554823278) (.fork (leaf 23169769) (leaf 189806732063)))))) :=
  ⟨⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 46 14 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 46 15 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 47 14 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 47 15 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 48 14 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 48 15 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 49 14 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 49 15 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 50 14 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 50 15 (by decide) (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 51 14 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 51 15 (by decide) (by decide))⟩,⟨(missingC h 52 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 52 15 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 52 16 (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 53 15 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 53 16 (by decide) (by decide))⟩,⟨(missingC h 54 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 54 16 (by decide) (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 54 16 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 189940966175) (leaf 23464717)) (.fork (leaf 23481103) (.fork (leaf 53823291506) (leaf 194773394211)))) (.fork (.fork (leaf 194907628323) (leaf 24070999)) (.fork (leaf 24087385) (.fork (leaf 54091759734) (leaf 24365947))))) (.fork (.fork (.fork (leaf 24382333) (leaf 199740056359)) (.fork (leaf 54225993848) (.fork (leaf 24677281) (leaf 202156270377)))) (.fork (.fork (leaf 24972229) (leaf 25267177)) (.fork (leaf 25562125) (.fork (leaf 25857073) (leaf 3157)))))) :=
  ⟨⟨⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 54 17 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 55 16 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 55 17 (by decide) (by decide)),⟨(missingC h 56 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 56 17 (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 56 18 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 57 17 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 57 18 (by decide) (by decide)),⟨(missingC h 58 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 58 17 (by decide) (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 58 18 (by decide) (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 58 18 (by decide))⟩,⟨(missingC h 59 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 59 18 (by decide) (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 59 18 (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 60 18 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 61 18 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 62 18 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 63 18 (by decide) (by decide)),(Wedge.Glued.capC h.sh (counters (t:=t) (p:=p) (d:=d)))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (leaf 4268551))) (.fork (.fork (leaf 4276483) (leaf 4309251)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))))) (.fork (.fork (.fork (leaf 4374787) (leaf 4399639)) (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 37934560485379)))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4243717)) (.fork (leaf 4276485) (.fork (leaf 4374789) (leaf 8246941245443)))))) (.fork (.fork (.fork (.fork (leaf 39033266823171) (leaf 12645390409731)) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851)))) (.fork (.fork (leaf 39034206347267) (leaf 13745036271623)) (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 22541666164743))))) (.fork (.fork (.fork (leaf 40133852209159) (leaf 13745036271621)) (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666164741)))) (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 22541666230281) (.fork (leaf 40133852274697) (leaf 40134926016521))))))) (.fork (.fork (.fork (.fork (.fork (leaf 40134926082057) (leaf 18143619719177)) (.fork (leaf 57729259741193) (.fork (leaf 14844279480323) (leaf 14844413698051)))) (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 42334217707533))))) (.fork (.fork (.fork (leaf 42334217674757) (leaf 25839664226311)) (.fork (leaf 43431850270727) (.fork (leaf 43433863553039) (leaf 44535522664463)))) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)) (.fork (leaf 673482905652448238364382052364) (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)))))) (.fork (.fork (.fork (.fork (leaf 673482904471784551806394269704) (leaf 4227345)) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265)))) (.fork (.fork (leaf 4342033) (leaf 4374801)) (.fork (leaf 29139004497941) (.fork (leaf 29138736029701) (leaf 46730922074117))))) (.fork (.fork (.fork (leaf 46732801155093) (leaf 683387635040142859982180859908)) (.fork (leaf 31339638366229) (.fork (leaf 48933971894293) (leaf 64327134912533)))) (.fork (.fork (leaf 4342037) (leaf 30238650343447)) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 688339999733990172990103502854) (leaf 31339772583959)) (.fork (leaf 48934106112023) (leaf 4342039))) (.fork (.fork (leaf 13745439023113) (leaf 48929945346057)) (.fork (leaf 18143619751945) (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568))))) (.fork (.fork (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580)) (.fork (leaf 693292364427729395758477246472) (.fork (leaf 693292363247137775041065943048) (leaf 35737953378329)))) (.fork (.fork (leaf 53332286906393) (leaf 4227353)) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041)))))) (.fork (.fork (.fork (.fork (leaf 4374809) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891)))) (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4374811) (.fork (leaf 703197093815532109814848192524) (leaf 52228882915351))))) (.fork (.fork (.fork (leaf 52231030431771) (leaf 53328528793625)) (.fork (leaf 53330676293663) (.fork (leaf 53328528777241) (leaf 53330676293661)))) (.fork (.fork (leaf 35736342700049) (leaf 53328528744465)) (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 54428308889603))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 54429248413699) (.fork (leaf 29140078370853) (leaf 24741763391493)))) (.fork (.fork (leaf 29140078338053) (leaf 30239724216359)) (.fork (leaf 25841275035655) (.fork (leaf 30239321546759) (leaf 56628540153895))))) (.fork (.fork (.fork (leaf 56627600613383) (leaf 30239724199943)) (.fork (leaf 727958917284696619459446849542) (.fork (leaf 31339772715047) (leaf 4210983)))) (.fork (.fork (leaf 4260135) (leaf 4358439)) (.fork (leaf 732911281978543932467369508872) (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064)))))) (.fork (.fork (.fork (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)) (.fork (leaf 732911280207620468745741565960) (.fork (leaf 4227369) (leaf 4260137)))) (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (.fork (leaf 4374825) (leaf 737863646672391243276268879882))))) (.fork (.fork (.fork (leaf 4243755) (leaf 4309291)) (.fork (leaf 95111044505643) (.fork (leaf 95110776053797) (leaf 95110776053773)))) (.fork (.fork (leaf 95111044505637) (leaf 95111849844781)) (.fork (leaf 95111044505613) (.fork (leaf 95115071070253) (leaf 95111849812005))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95110776004621) (leaf 95115071037477)) (.fork (leaf 95111849811981) (leaf 95115071168557))) (.fork (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052)) (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4358445))))) (.fork (.fork (.fork (leaf 61026049810471) (leaf 96211495673899)) (.fork (leaf 61027123585063) (.fork (leaf 61026049777679) (leaf 61027123585039)))) (.fork (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)) (.fork (leaf 4210991) (.fork (leaf 4358447) (leaf 26941189365801)))))) (.fork (.fork (.fork (.fork (leaf 35737416622125) (leaf 26941189365777)) (.fork (leaf 62125695688749) (.fork (leaf 35737416605737) (leaf 26941055115281)))) (.fork (.fork (leaf 62125695672361) (leaf 35737416605713)) (.fork (leaf 62126769446957) (.fork (leaf 62125695672337) (leaf 32439284441139))))) (.fork (.fork (.fork (leaf 63225610018867) (leaf 757673105447744466510940487698)) (.fork (leaf 757673105447744465411428859922) (.fork (leaf 31339772813363) (leaf 4325683)))) (.fork (.fork (leaf 29140480991253) (leaf 64324987412501)) (.fork (leaf 762625470141591779518863147028) (.fork (leaf 762625470141591777869394378772) (leaf 762625470141591779518863261732))))))) (.fork (.fork (.fork (.fork (.fork (leaf 762625468075538427215415115796) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4358453) (leaf 4374837)))) (.fork (.fork (leaf 30239992635415) (leaf 100609005248535)) (.fork (leaf 767577834835439091427274178582) (.fork (leaf 767577834835412069279418597398) (leaf 767577832769376733023948816406))))) (.fork (.fork (.fork (leaf 35738356228151) (leaf 4210999)) (.fork (leaf 31339772813353) (.fork (leaf 31339772813337) (leaf 35737953558553)))) (.fork (.fork (leaf 31339772715033) (leaf 35737953542185)) (.fork (leaf 35737953542169) (.fork (leaf 31339638497305) (leaf 35737953443865)))))) (.fork (.fork (.fork (.fork (leaf 34638576115739) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 35738222026797) (leaf 68723570860077)))) (.fork (.fork (leaf 35738221977645) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 68723570810925) (leaf 68723570745373))))) (.fork (.fork (.fork (leaf 35738356244527) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 35738356146207) (leaf 787387293610796814962434359326)))) (.fork (.fork (leaf 787387293610801321311109234718) (leaf 4211007)) (.fork (leaf 4358463) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)) (.fork (leaf 792339658304644129070137147440) (.fork (leaf 4227393) (leaf 4260161)))) (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4358465) (.fork (leaf 4374849) (leaf 4399639))))) (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430859288579)) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701)))) (.fork (.fork (leaf 46734412128261) (leaf 802244386511814691661852196868)) (.fork (leaf 51132995575877) (.fork (leaf 4227397) (leaf 4342085)))))) (.fork (.fork (.fork (.fork (leaf 4391237) (leaf 43435608825863)) (.fork (leaf 47833655336967) (.fork (leaf 44535523123271) (leaf 52232641437767)))) (.fork (.fork (leaf 57730333745221) (leaf 812149115899509319876720754696)) (.fork (leaf 812149115899509319876720771080) (.fork (leaf 812149115899509316028228730888) (leaf 812149115309177476872504115208))))) (.fork (.fork (.fork (leaf 812149115899509319876720771140) (leaf 62129454063689)) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553)))) (.fork (.fork (leaf 4309321) (leaf 4342089)) (.fork (leaf 4391241) (.fork (leaf 58829174317131) (leaf 44535523156043))))))) (.fork (.fork (.fork (.fork (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203942044074016780)) (.fork (leaf 822053845287203943693542834188) (.fork (leaf 822053845287149898848545570828) (leaf 822053844696854088489839919116)))) (.fork (.fork (leaf 822053845287203943693542834244) (leaf 53332555735117)) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4309325))))) (.fork (.fork (.fork (leaf 4342093) (leaf 4391245)) (.fork (leaf 61029271330891) (.fork (leaf 61028197556239) (leaf 61029271330887)))) (.fork (.fork (leaf 61029271330831) (leaf 53332689952847)) (.fork (leaf 62129856716879) (.fork (leaf 44535523156041) (leaf 53331750412365)))))) (.fork (.fork (.fork (.fork (leaf 62127843434573) (leaf 44535523155985)) (.fork (leaf 53331750412361) (.fork (leaf 62127843434569) (leaf 62128917192783)))) (.fork (.fork (leaf 53331750412305) (leaf 62127843434513)) (.fork (leaf 53331750395977) (.fork (leaf 62127843418185) (leaf 44535388905489))))) (.fork (.fork (.fork (leaf 62128917192781) (leaf 53331750395921)) (.fork (leaf 62127843418129) (.fork (leaf 62128917192777) (leaf 53331750363153)))) (.fork (.fork (leaf 62128917192721) (leaf 63227757764691)) (.fork (leaf 841863304062557166928214392852) (.fork (leaf 4227413) (leaf 4325717)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 846815668756377456688769843222) (leaf 846815668756404478836625522710)) (.fork (leaf 53332690018391) (leaf 4211031))) (.fork (.fork (leaf 4342103) (leaf 53332287348821)) (.fork (leaf 53332287348809) (.fork (leaf 53332287348761) (leaf 48934106505241))))) (.fork (.fork (.fork (leaf 53332287332425) (leaf 53332287332377)) (.fork (leaf 48933972287513) (.fork (leaf 53332287234073) (leaf 52233044189211)))) (.fork (.fork (leaf 52232909840411) (leaf 67626341195803)) (.fork (leaf 53332555817037) (.fork (leaf 68725987057755) (leaf 53332555767885)))))) (.fork (.fork (.fork (.fork (leaf 68725987057749) (leaf 68725987057741)) (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 68725718556749)))) (.fork (.fork (leaf 70926889394269) (leaf 53332690034775)) (.fork (leaf 53332690001999) (.fork (leaf 53332690001951) (leaf 53332689936415))))) (.fork (.fork (.fork (leaf 53332690051105) (leaf 871577492225609515379708264480)) (.fork (leaf 871577492225609516479219892256) (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248)))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296)) (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325729) (leaf 4342113)) (.fork (leaf 4366867) (.fork (leaf 4391265) (leaf 124801751228515)))) (.fork (.fork (leaf 124801751244899) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))))) (.fork (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4391267) (.fork (leaf 59930430972003) (leaf 64328477483107)))) (.fork (.fork (leaf 57731139264581) (leaf 64328209031237)) (.fork (leaf 61029942616163) (.fork (leaf 65427989127267) (leaf 57731273482279)))))) (.fork (.fork (.fork (.fork (leaf 61029808365607) (leaf 62129454243913)) (.fork (leaf 62129454243881) (.fork (leaf 62129454227529) (leaf 62129454227497)))) (.fork (.fork (leaf 62129453998121) (leaf 891386950410702958152473182248)) (.fork (leaf 4260201) (.fork (leaf 4276585) (leaf 4358505))))) (.fork (.fork (.fork (leaf 4391273) (leaf 67627415068771)) (.fork (leaf 61030076801099) (.fork (leaf 61030076801067) (leaf 67627146567755)))) (.fork (.fork (leaf 62129722712109) (leaf 59930564993069)) (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 68726792429613)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68726792233005) (leaf 62129856929871)) (.fork (leaf 62129856929839) (.fork (leaf 62129856897103) (leaf 62129856897071)))) (.fork (.fork (leaf 62129856700463) (leaf 62129856913489)) (.fork (leaf 62129856913457) (.fork (leaf 62129856716849) (leaf 70926084186193))))) (.fork (.fork (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112)) (.fork (leaf 911196409186092210184163819568) (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176)))) (.fork (.fork (leaf 911196409186092210184164016208) (leaf 4227441)) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361)))))) (.fork (.fork (.fork (.fork (leaf 4334095) (leaf 4358513)) (.fork (leaf 4391281) (.fork (leaf 67627817787491) (leaf 64329148555315)))) (.fork (.fork (leaf 68727329415221) (leaf 68727329300565)) (.fork (leaf 68727329300533) (.fork (leaf 68727329169461) (leaf 921101138131064978430174593076))))) (.fork (.fork (.fork (leaf 4325749) (leaf 4391285)) (.fork (leaf 65428660084791) (.fork (leaf 4301323) (leaf 68727732068443)))) (.fork (.fork (leaf 68727732068411) (leaf 137997098901619)) (.fork (leaf 68727732002907) (.fork (leaf 68727732002875) (leaf 137997098901611))))))) (.fork (.fork (.fork (.fork (.fork (leaf 137997098901595) (leaf 137997098901563)) (.fork (leaf 940910596906454227163330347068) (.fork (leaf 4227453) (leaf 4243837)))) (.fork (.fork (leaf 4268551) (leaf 4325757)) (.fork (leaf 4358525) (.fork (leaf 4391293) (leaf 4235779))))) (.fork (.fork (.fork (leaf 70926889525345) (leaf 70926889525313)) (.fork (leaf 70926889394241) (.fork (leaf 70926084087873) (leaf 74225961426947)))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4473219)))))) (.fork (.fork (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4538755) (.fork (leaf 4571523) (leaf 960700713901814876047806603268)))) (.fork (.fork (leaf 4440453) (leaf 4538757)) (.fork (leaf 78624276406403) (.fork (leaf 91818415939715) (leaf 91818818592899))))) (.fork (.fork (.fork (leaf 109411004637315) (leaf 91819355463811)) (.fork (leaf 109412615250051) (.fork (leaf 965653078595662189055595044870) (leaf 4473223)))) (.fork (.fork (leaf 92918464454791) (leaf 110510650499207)) (.fork (leaf 110512261111943) (.fork (leaf 92918464454789) (leaf 110510650499205))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110512261111941) (leaf 110512261177481)) (.fork (leaf 128106594902153) (leaf 85221748859011))) (.fork (.fork (leaf 95117487743109) (leaf 96216999387271)) (.fork (leaf 96217938927759) (.fork (leaf 113811198713999) (leaf 985462536780692576485103419406))))) (.fork (.fork (.fork (leaf 131405532487823) (leaf 4407695)) (.fork (leaf 4456847) (.fork (leaf 4538767) (leaf 114908697059469)))) (.fork (.fork (leaf 88520417992841) (leaf 114909770817679)) (.fork (leaf 88520417943569) (.fork (leaf 990414902064898750246514917392) (leaf 990405230067978467210733617168)))))) (.fork (.fork (.fork (.fork (leaf 4424081) (leaf 4456849)) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 85222151577731)))) (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 117110136348821) (leaf 117110136283269))))) (.fork (.fork (.fork (leaf 1005271995260933923337441165334) (leaf 1005262323854377006304043515926)) (.fork (leaf 4407703) (.fork (leaf 4522391) (leaf 1015176725534081272640691126410)))) (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4571547))))))) (.fork (.fork (.fork (.fork (.fork (leaf 103914654638235) (leaf 121506840682651)) (.fork (leaf 88521357615255) (.fork (leaf 88521357615247) (leaf 105014166282395)))) (.fork (.fork (leaf 106113677910161) (leaf 106113677893777)) (.fork (leaf 1030033818471898054197563752480) (.fork (leaf 4538785) (leaf 124805644050563))))) (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 99517413531813) (leaf 95119098552453)))) (.fork (.fork (leaf 125905692598437) (leaf 99517413499013)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943)))))) (.fork (.fork (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (.fork (leaf 100617059360903) (leaf 1044890913106887354177939357734)))) (.fork (.fork (leaf 1044890913106860332580175134758) (leaf 101717107876007)) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4555175))))) (.fork (.fork (.fork (leaf 128104447402121) (leaf 128104447385737)) (.fork (leaf 128105521160329) (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792)))) (.fork (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072)) (.fork (leaf 1049843277800734667185996464168) (.fork (leaf 1049828770395719859609753681960) (leaf 136904835539113)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424105) (leaf 4473257)) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4571561)))) (.fork (.fork (leaf 129204361732267) (leaf 97318390292525)) (.fork (leaf 95119232770093) (.fork (leaf 103915460059181) (leaf 95119232573485))))) (.fork (.fork (.fork (leaf 130303739125805) (leaf 97318390243373)) (.fork (leaf 103915728511021) (.fork (leaf 97318390046765) (leaf 103915460010029)))) (.fork (.fork (leaf 95118829920301) (leaf 103915459813421)) (.fork (leaf 130304812884013) (.fork (leaf 130303738880045) (leaf 96218744414351)))))) (.fork (.fork (.fork (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)) (.fork (leaf 1064700371882249584611865772078) (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)))) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 140203773124783)) (.fork (leaf 4407727) (.fork (leaf 4489647) (leaf 4506031))))) (.fork (.fork (.fork (leaf 97318524526761) (leaf 106114751783085)) (.fork (leaf 97318524526737) (.fork (leaf 106114751766697) (leaf 97318390276241)))) (.fork (.fork (leaf 106114751766673) (leaf 133602945179827)) (.fork (leaf 134702322573365) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)) (.fork (leaf 1079557465668652625655670014004) (.fork (leaf 1079540540559590555808458506292) (leaf 136905640845493)))) (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (.fork (leaf 4522421) (leaf 1084509830362490931463398277174))))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 1084509830362490931464203714614)) (.fork (leaf 4407735) (.fork (leaf 106115288719541) (leaf 101717107974313)))) (.fork (.fork (leaf 136901614297269) (leaf 106115288719529)) (.fork (leaf 136902151184567) (.fork (leaf 136901614297257) (leaf 106115288703145)))))) (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 136901614280873)) (.fork (leaf 136902151184553) (.fork (leaf 141303955857593) (leaf 106115557187757)))) (.fork (.fork (leaf 106115557138605) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 140200686117051) (leaf 106115691372719))))) (.fork (.fork (.fork (leaf 140200686117047) (leaf 140200686117039)) (.fork (leaf 140200686117023) (.fork (leaf 140200551833775) (leaf 140200551768223)))) (.fork (.fork (leaf 141304358510783) (leaf 106115557171361)) (.fork (leaf 1109271653573446052925511303232) (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760)) (.fork (leaf 1109252612881106658073752371264) (leaf 4424129))) (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4571585))))) (.fork (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 125908377215173) (leaf 117111478853765)))) (.fork (.fork (leaf 119311307448517) (leaf 127008023060679)) (.fork (leaf 118210990497927) (.fork (leaf 1124119076801887445271303995462) (leaf 114912858284231)))))) (.fork (.fork (.fork (.fork (leaf 119311441666247) (leaf 4407751)) (.fork (leaf 110514274869385) (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)))) (.fork (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800)) (.fork (leaf 1129071441495734758279361364040) (.fork (leaf 136904835801289) (leaf 4473289))))) (.fork (.fork (.fork (leaf 4506057) (leaf 4587977)) (.fork (leaf 1148880900271092483464258256976) (.fork (leaf 1148880900271092483464258715728) (leaf 4506065)))) (.fork (.fork (leaf 120410953392339) (leaf 1158785629363652716748094996564)) (.fork (leaf 1158785629363639204299945443412) (.fork (leaf 1158785629363652716749034520660) (leaf 1158778375661147563935220793428))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905641107669) (leaf 4440533)) (.fork (leaf 4473301) (.fork (leaf 135804116164759) (leaf 1163737994057486516208356474966)))) (.fork (.fork (leaf 1163737994057491022556762914902) (leaf 1163737993836125587323841855574)) (.fork (leaf 1163737994057491022557568221270) (.fork (leaf 1163737994057491022557568614486) (leaf 136905775325399))))) (.fork (.fork (.fork (leaf 4407767) (leaf 119311441764553)) (.fork (leaf 136903762043093) (.fork (leaf 136903762043081) (leaf 136903762026697)))) (.fork (.fork (leaf 138003407855771) (leaf 140202699612375)) (.fork (leaf 140202699579599) (.fork (leaf 140202699579551) (leaf 4563499)))))) (.fork (.fork (.fork (.fork (leaf 127008962797667) (leaf 133606166782051)) (.fork (leaf 127008828317795) (.fork (leaf 127008828055651) (leaf 1193447346517305449837751713954)))) (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4588003))))) (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 4424165)) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631)))) (.fork (.fork (leaf 136904835915977) (leaf 136904835915945)) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 136904835670185)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138004750229731) (leaf 140203773485231)) (.fork (leaf 140203773452463) (.fork (leaf 140203773255855) (leaf 4530727)))) (.fork (.fork (leaf 135806129692899) (leaf 138005152948451)) (.fork (leaf 136905641320629) (.fork (leaf 139104933028053) (leaf 139104933028021))))) (.fork (.fork (.fork (leaf 136905641205973) (leaf 136905641074869)) (.fork (leaf 1238016210652010589123188785268) (.fork (leaf 4588021) (leaf 140204444672231)))) (.fork (.fork (leaf 140204444672215) (leaf 140204444672183)) (.fork (leaf 136905775308983) (.fork (leaf 140204310421687) (leaf 141304358969591)))))) (.fork (.fork (.fork (.fork (leaf 141303956283609) (leaf 136905641107641)) (.fork (leaf 1247920940039696207939779362936) (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)))) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)) (.fork (leaf 1247920940039705221737177874552) (.fork (leaf 4424185) (leaf 4456953))))) (.fork (.fork (.fork (leaf 4473337) (leaf 4497955)) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4588025)))) (.fork (.fork (leaf 140204578857179) (leaf 140204578857147)) (.fork (leaf 140204578857083) (.fork (leaf 140204578791643) (leaf 140204578791611))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140204578791547) (leaf 140204578660475)) (.fork (leaf 140204578398331) (.fork (leaf 4465183) (leaf 141304358985967)))) (.fork (.fork (leaf 141304358985919) (leaf 140204578889919)) (.fork (leaf 1262776220732490710621275799678) (.fork (leaf 4407807) (leaf 4432411))))) (.fork (.fork (.fork (leaf 4489727) (leaf 4522495)) (.fork (leaf 141304358969537) (.fork (leaf 1089541) (leaf 1105927)))) (.fork (.fork (leaf 1122313) (leaf 1138699)) (.fork (leaf 1155085) (.fork (leaf 1171471) (leaf 1220629)))))) (.fork (.fork (.fork (.fork (leaf 1237015) (leaf 1286173)) (.fork (leaf 1318945) (.fork (leaf 1335331) (leaf 1351717)))) (.fork (.fork (leaf 1368103) (leaf 1384489)) (.fork (leaf 1400875) (.fork (leaf 1450033) (leaf 1515577))))) (.fork (.fork (.fork (leaf 1548349) (leaf 1564735)) (.fork (leaf 1581121) (.fork (leaf 1613893) (leaf 1630279)))) (.fork (.fork (leaf 1646665) (leaf 1679437)) (.fork (leaf 1695823) (.fork (leaf 1712209) (leaf 1728595))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1777753) (leaf 1794139)) (.fork (leaf 1810525) (leaf 1826911))) (.fork (.fork (leaf 1876069) (leaf 1892455)) (.fork (leaf 1908841) (.fork (leaf 1925227) (leaf 1957999))))) (.fork (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2072701) (.fork (leaf 2089087) (leaf 2105473)))) (.fork (.fork (leaf 137998441078801) (leaf 138000454344751)) (.fork (leaf 138000856997941) (.fork (leaf 138000991215671) (leaf 9663807499)))))) (.fork (.fork (.fork (.fork (leaf 9664815120) (leaf 1204235)) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 11274616843)))) (.fork (.fork (leaf 11275427880) (leaf 11677319179)) (.fork (leaf 11678081070) (.fork (leaf 12885426187) (leaf 12886040640))))) (.fork (.fork (.fork (leaf 1597451) (leaf 13422362635)) (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 9866182672)))) (.fork (.fork (leaf 9663963152) (leaf 92368640737296)) (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 100065222246416))))))) (.fork (.fork (.fork (.fork (.fork (leaf 105562780467216) (leaf 9664225296)) (.fork (leaf 109960827043856) (.fork (leaf 116557896908816) (leaf 117657408552976)))) (.fork (.fork (leaf 136349106503696) (leaf 1204259)) (.fork (leaf 11275493416) (.fork (leaf 11678146606) (leaf 12080799796))))) (.fork (.fork (.fork (leaf 12215017526) (leaf 12886106176)) (.fork (leaf 1204291) (.fork (leaf 13422977096) (leaf 14228283476)))) (.fork (.fork (leaf 14362501206) (leaf 16644202616)) (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11677319203)))))) (.fork (.fork (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 12885426211)))) (.fork (.fork (leaf 12886237248) (leaf 1597475)) (.fork (leaf 13422362659) (.fork (leaf 14227767331) (leaf 14362001443))))) (.fork (.fork (.fork (leaf 16643981347) (leaf 16644333688)) (.fork (leaf 95668786282536) (.fork (leaf 98967321215016) (leaf 100066832859176)))) (.fork (.fork (leaf 105564391079976) (leaf 13087604776)) (.fork (leaf 109962437656616) (.fork (leaf 116559507521576) (leaf 117659019165736)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136350717116456) (leaf 98967723868206)) (.fork (leaf 100067235512366) (.fork (leaf 105564793733166) (leaf 11677491246)))) (.fork (.fork (leaf 13087653934) (leaf 109962840309806)) (.fork (leaf 116559910174766) (.fork (leaf 117659421818926) (leaf 136351119769646))))) (.fork (.fork (.fork (leaf 100067638165556) (leaf 105565196386356)) (.fork (leaf 109963242962996) (.fork (leaf 116560312827956) (leaf 117659824472116)))) (.fork (.fork (leaf 136351522422836) (leaf 105565330604086)) (.fork (leaf 109963377180726) (.fork (leaf 116560447045686) (leaf 117659958689846)))))) (.fork (.fork (.fork (.fork (leaf 136351656640566) (leaf 12885450816)) (.fork (leaf 13087801408) (.fork (leaf 109964048269376) (leaf 116561118134336)))) (.fork (.fork (leaf 117660629778496) (leaf 136352327729216)) (.fork (leaf 13423370312) (.fork (leaf 16644595832) (leaf 116561655005256))))) (.fork (.fork (.fork (leaf 117661166649416) (leaf 136352864600136)) (.fork (leaf 117661971955796) (.fork (leaf 136353669906516) (leaf 136353804124246)))) (.fork (.fork (leaf 2236427) (leaf 2236555)) (.fork (leaf 2301963) (.fork (leaf 2433035) (leaf 2433163))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2482187) (leaf 2531339)) (.fork (leaf 2629643) (.fork (leaf 2695179) (leaf 2695307)))) (.fork (.fork (leaf 2727947) (leaf 2891787)) (.fork (leaf 2891915) (.fork (leaf 3022859) (leaf 3022987))))) (.fork (.fork (.fork (leaf 3285003) (leaf 3285131)) (.fork (leaf 3481611) (.fork (leaf 3481739) (leaf 3530891)))) (.fork (.fork (leaf 3580043) (leaf 3678219)) (.fork (leaf 3678347) (.fork (leaf 4136971) (leaf 4137099)))))) (.fork (.fork (.fork (.fork (leaf 18858770448) (leaf 19932512272)) (.fork (leaf 20737818640) (.fork (leaf 21543125008) (leaf 23690608656)))) (.fork (.fork (leaf 24764350480) (leaf 25569656848)) (.fork (leaf 28522446864) (.fork (leaf 28925100048) (leaf 30133059600))))) (.fork (.fork (.fork (leaf 33891155984) (leaf 34293809168)) (.fork (leaf 2302099) (.fork (leaf 2433171) (leaf 2465939)))) (.fork (.fork (leaf 2531475) (leaf 2547859)) (.fork (leaf 2629779) (.fork (leaf 2695315) (leaf 2891923)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3022995) (leaf 3121299)) (.fork (leaf 3285139) (leaf 3481747))) (.fork (.fork (leaf 3530899) (leaf 3580051)) (.fork (leaf 3596435) (.fork (leaf 3678355) (leaf 3842195))))) (.fork (.fork (.fork (leaf 3858579) (leaf 4137107)) (.fork (leaf 2236451) (.fork (leaf 2236579) (leaf 2301987)))) (.fork (.fork (leaf 2433059) (leaf 2433187)) (.fork (leaf 2465827) (.fork (leaf 2482211) (leaf 2531363)))))) (.fork (.fork (.fork (.fork (leaf 2629667) (leaf 2695203)) (.fork (leaf 2695331) (.fork (leaf 2727971) (leaf 2891811)))) (.fork (.fork (leaf 2891939) (leaf 3022883)) (.fork (leaf 3023011) (.fork (leaf 3285027) (leaf 3285155))))) (.fork (.fork (.fork (leaf 3481635) (leaf 3481763)) (.fork (leaf 3530915) (.fork (leaf 3580067) (leaf 3596451)))) (.fork (.fork (leaf 3678243) (leaf 3678371)) (.fork (leaf 4136995) (.fork (leaf 4137123) (leaf 18322096168))))))) (.fork (.fork (.fork (.fork (.fork (leaf 18858967080) (leaf 19932708904)) (.fork (leaf 21543321640) (.fork (leaf 22080192552) (leaf 22348628008)))) (.fork (.fork (leaf 23690805288) (leaf 24764547112)) (.fork (leaf 25569853480) (.fork (leaf 26912030760) (leaf 30133256232))))) (.fork (.fork (.fork (leaf 33891352616) (leaf 18322145326)) (.fork (leaf 18859016238) (.fork (leaf 19932758062) (leaf 20738064430)))) (.fork (.fork (leaf 20872282158) (leaf 21543370798)) (.fork (leaf 22080241710) (.fork (leaf 23690854446) (leaf 24764596270)))))) (.fork (.fork (.fork (.fork (leaf 25569902638) (leaf 26912079918)) (.fork (leaf 28522692654) (.fork (leaf 30133305390) (leaf 30670176302)))) (.fork (.fork (leaf 31609700398) (leaf 33891401774)) (.fork (leaf 18322194484) (.fork (leaf 19932807220) (leaf 21543419956))))) (.fork (.fork (.fork (leaf 22080290868) (leaf 23690903604)) (.fork (leaf 24764645428) (.fork (leaf 25569951796) (leaf 26912129076)))) (.fork (.fork (leaf 28522741812) (leaf 28925394996)) (.fork (leaf 30133354548) (.fork (leaf 33891450932) (leaf 34294104116)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 18322210870) (leaf 19932823606)) (.fork (leaf 22080307254) (.fork (leaf 22348742710) (leaf 23690919990)))) (.fork (.fork (leaf 24764661814) (leaf 25569968182)) (.fork (leaf 26912145462) (.fork (leaf 28522758198) (leaf 30133370934))))) (.fork (.fork (.fork (leaf 33891467318) (leaf 34294120502)) (.fork (leaf 17516986432) (.fork (leaf 18322292800) (leaf 18859163712)))) (.fork (.fork (leaf 19932905536) (leaf 20872429632)) (.fork (leaf 21543518272) (.fork (leaf 22080389184) (leaf 22348824640)))))) (.fork (.fork (.fork (.fork (leaf 23691001920) (leaf 24764743744)) (.fork (leaf 25570050112) (.fork (leaf 26912227392) (leaf 28522840128)))) (.fork (.fork (leaf 28925493312) (leaf 29328146496)) (.fork (leaf 29462364224) (.fork (leaf 30133452864) (leaf 30670323776))))) (.fork (.fork (.fork (leaf 32549371968) (leaf 33891549248)) (.fork (leaf 2236483) (.fork (leaf 2236611) (leaf 2302019)))) (.fork (.fork (leaf 2433091) (leaf 2433219)) (.fork (leaf 2482243) (.fork (leaf 2531395) (leaf 2629699))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2695235) (leaf 2695363)) (.fork (leaf 2728003) (.fork (leaf 2891843) (leaf 2891971)))) (.fork (.fork (leaf 3022915) (leaf 3023043)) (.fork (leaf 3285187) (.fork (leaf 3481795) (leaf 3530947))))) (.fork (.fork (.fork (leaf 3580099) (leaf 3678275)) (.fork (leaf 3678403) (.fork (leaf 3743939) (leaf 4137155)))) (.fork (.fork (leaf 18322358344) (leaf 18859229256)) (.fork (leaf 19932971080) (.fork (leaf 20738277448) (leaf 21543583816)))))) (.fork (.fork (.fork (.fork (leaf 22080454728) (leaf 23691067464)) (.fork (leaf 24764809288) (.fork (leaf 25570115656) (leaf 26912292936)))) (.fork (.fork (leaf 30133518408) (leaf 33891614792)) (.fork (leaf 18322456660) (.fork (leaf 19933069396) (leaf 22080553044))))) (.fork (.fork (.fork (leaf 23691165780) (leaf 24764907604)) (.fork (leaf 25570213972) (.fork (leaf 26912391252) (leaf 28523003988)))) (.fork (.fork (leaf 30133616724) (leaf 33891713108)) (.fork (leaf 18322473046) (.fork (leaf 19933085782) (leaf 21543698518))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 22080569430) (leaf 24764923990)) (.fork (leaf 25570230358) (leaf 26912407638))) (.fork (.fork (leaf 30133633110) (leaf 33891729494)) (.fork (leaf 18322751608) (.fork (leaf 19128057976) (leaf 19933364344))))) (.fork (.fork (.fork (leaf 20336017528) (leaf 20872888440)) (.fork (leaf 21543977080) (.fork (leaf 22080847992) (leaf 22349283448)))) (.fork (.fork (leaf 23691460728) (leaf 24765202552)) (.fork (leaf 25570508920) (.fork (leaf 26912686200) (leaf 28523298936)))))) (.fork (.fork (.fork (.fork (leaf 28925952120) (leaf 30133911672)) (.fork (leaf 30670782584) (.fork (leaf 32549830776) (leaf 46574649350)))) (.fork (.fork (leaf 7586487) (leaf 46708883464)) (.fork (leaf 64700539577) (.fork (leaf 46843117578) (leaf 67250987707))))) (.fork (.fork (.fork (leaf 46977351692) (leaf 69801435837)) (.fork (leaf 8815633) (.fork (leaf 9110581) (leaf 47380054034)))) (.fork (.fork (leaf 77184312003) (leaf 9716863)) (.fork (leaf 10011811) (.fork (leaf 10306759) (leaf 10601707))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10896655) (leaf 48185458718)) (.fork (leaf 91815830223) (.fork (leaf 48319692832) (leaf 11502937)))) (.fork (.fork (leaf 94366278353) (leaf 48453926946)) (.fork (leaf 96782492371) (.fork (leaf 96916726483) (leaf 48588161060))))) (.fork (.fork (.fork (leaf 99332940501) (leaf 99467174613)) (.fork (leaf 12420553) (.fork (leaf 12436939) (leaf 12715501)))) (.fork (.fork (leaf 12731887) (leaf 48990863402)) (.fork (leaf 106715816667) (.fork (leaf 106850050779) (leaf 13321783)))))) (.fork (.fork (.fork (.fork (leaf 13338169) (leaf 13616731)) (.fork (leaf 13633117) (.fork (leaf 13911679) (leaf 13928065)))) (.fork (.fork (leaf 14206627) (leaf 14223013)) (.fork (leaf 14501575) (.fork (leaf 14517961) (leaf 14796523))))) (.fork (.fork (.fork (leaf 14812909) (leaf 15091471)) (.fork (leaf 15107857) (.fork (leaf 50064736314) (leaf 126179762923)))) (.fork (.fork (leaf 126313997035) (leaf 50198970428)) (.fork (leaf 15714139) (.fork (leaf 128730211053) (leaf 128864445165)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 50333204542) (leaf 16009087)) (.fork (leaf 131280659183) (.fork (leaf 131414893295) (leaf 50467438656)))) (.fork (.fork (leaf 16320421) (leaf 133696873201)) (.fork (leaf 16336807) (.fork (leaf 50601672770) (leaf 136247321331))))) (.fork (.fork (.fork (leaf 136381555443) (leaf 16926703)) (.fork (leaf 16943089) (.fork (leaf 17221651) (leaf 17238037)))) (.fork (.fork (leaf 17516599) (leaf 17532985)) (.fork (leaf 17811547) (.fork (leaf 17827933) (leaf 18106495)))))) (.fork (.fork (.fork (.fork (leaf 18122881) (leaf 18401443)) (.fork (leaf 18417829) (.fork (leaf 18696391) (leaf 18712777)))) (.fork (.fork (leaf 18991339) (leaf 19007725)) (.fork (leaf 19286287) (.fork (leaf 19302673) (leaf 19581235))))) (.fork (.fork (.fork (leaf 19597621) (leaf 52078248024)) (.fork (leaf 19876183) (.fork (leaf 19892569) (leaf 162959909641)))) (.fork (.fork (leaf 52212482138) (leaf 165376123659)) (.fork (leaf 165510357771) (.fork (leaf 20482465) (leaf 20498851))))))) (.fork (.fork (.fork (.fork (.fork (leaf 20777413) (leaf 20793799)) (.fork (leaf 21072361) (.fork (leaf 21088747) (leaf 21367309)))) (.fork (.fork (leaf 21383695) (leaf 21662257)) (.fork (leaf 21678643) (.fork (leaf 21957205) (leaf 21973591))))) (.fork (.fork (.fork (leaf 22252153) (leaf 22268539)) (.fork (leaf 53286355050) (.fork (leaf 184840069915) (leaf 184974304027)))) (.fork (.fork (leaf 22858435) (leaf 22874821)) (.fork (leaf 53554823278) (.fork (leaf 23169769) (leaf 189806732063)))))) (.fork (.fork (.fork (.fork (leaf 189940966175) (leaf 23464717)) (.fork (leaf 23481103) (.fork (leaf 53823291506) (leaf 194773394211)))) (.fork (.fork (leaf 194907628323) (leaf 24070999)) (.fork (leaf 24087385) (.fork (leaf 54091759734) (leaf 24365947))))) (.fork (.fork (.fork (leaf 24382333) (leaf 199740056359)) (.fork (leaf 54225993848) (.fork (leaf 24677281) (leaf 202156270377)))) (.fork (.fork (leaf 24972229) (leaf 25267177)) (.fork (leaf 25562125) (.fork (leaf 25857073) (leaf 3157))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348552,244597423605445758851319034609527066633,1862084285640941804983915515917,244597423575720689470342858365197520910,2416681423240792168138723168318,312389269533495926504506357522828562511,15659842670925289361162544214577233,26611551472501694385986224773140563,291121621571191648023484479724003725396,186104251986542214890497141950568992860,186104251986539797038821883895200616541,43974660955555465882030788471492737,769630769282,788958253187,798621995140,204715715923834479875035254791665913991,252573765106094788093570493781053444234,180786690887054981592196098807461843119,22717804197570936019325552790081719,2795589178279578608743152335584827031729545696354209435835,43567507215594198805125342282715325,42512821916204311943080085215842494,180786690887057399296261342489443832000,225985959915699185630443369616426799297,3763488851832612090560235606223,2341300876828104719811335405163223560130768,180786690887057399296261375476134842578,32886730854116157514563312765433374896712696565974,244597423605445758850886686846007808220,252573765135816229811517976824885186782,244597423605431251298329449129104019679,22068687851214777970012097658523875,281815159094122286975633414628268478705,334986226591506927531424742891830644978,28162360657137350792230622554460159880778453636934550594095129037772722498,43567269502090665129625028923593029,8511587909534767712510386925163117355920355222318220583895602051491983238717776022266261190840759,252573765581478272060221599536183153093,51227256293527449033841169615957322219661630160498260326519253,15482421504071934854913382841954739213230613876956518268538501381224656213900423631328,196739373710084838569004015051107209697,233962301535226727747133575536386150883,180786691055414826934773596026428461540,180786691055414826935007800800579949030,180786691055417244786286724495748370920,11927294927238540269061495019966956,19878217380197241678708862342304237,281811994949073091083036218040371122670,34400878286054996355003299541553649,139864740338,145237709299,143085244916,281815159004971260743622292214492959222,24989711405599679413259709092336120,147387617785,42269670743487100654289191162679803,244597423605445758851427121000583959036,2308629782568823610469485178274284269998589,2951377208353343733151826252286,149531234815]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 17728664959445721812509880062770934506013680561991107727670203575869856972461141575400117474272220995714315354994721703722667498639430650588139936562633655447259533059039197166945299980248261054549159140416382222376090069982625296163450933868762111329005072129781438489651399163689364664522051315388435406529392662307599394197429371720493682064241686424834893214249924393343758980753592622199620212345693368593500084434569616867322446790966152608361201646554964534062669724223594641537161617794944605983546676962558626994231405405077611179325933563696458501895284064571307462815441482633535308352325417060920851611831644006119493073364484870029660852171581447251955103169697595620105300169914110124934874152522159956987160704656228178293012188131978006361922818251413544162851644809387085543376737665905948080833640437144547282527581952050409617804689767874646556561530400796987439637942980388553597047400495164960162511753798779748371945619694489670842549341647616875285585296167680142110277593417160953339458516318373792000179808709562302904151299249764623192230991095408672566313462514648416334436122963185380125037283712555783309246994941532739346267652661373321984085735669825109410415198921706785230990949571159541800356910570051771915814157694778448931593650500127230156373686745634260300871243682052320939461128011128499649694464603695945753210279459421552930150223412422708503132038434219089696249564255866058520500424804551353488097862510538904944260869770982837306535218102429247923354367771945323127751558326961947707323413372658012623826449363956416924836849014442188081529617193924005841410057483044518632953824787915391915991915048777802177418550738640834813903223413595485495033450588742932510301383853847902939085811700397482126875773120789898875298721212420259503927149261632297238391821085717939704570018238205993829407260802449458187880345551166330533191472612799992024021879091464825359072005018132537903636407244999209077344149216125307787979105206568322329311810131368752465936414862604044306465094070727615927495031655335816798508508611702545604772186344974873269945530228647981987603504041646829457672252087651799028866193956226329308058255447578469997337364544726499792645004911146478605362945100763091763302190736112577581354846184176925337583050123921161284319406052830064329512854258586540379193354813443848293592338652514719018204820210520958275541132252422219795919790837840706984395946371562248425525978209780177267078908774887269131215053009127216930105627826278279163030303691498442473194914745554102422684386330335987556729330047781142501901833184207245719603057483923109397573713635650486990421254608624756739023850227977824914473164510928179944786323631381419200603330802018071161231522664675996711843695392384689946012866872141955663348590893947748670327187293540961664707427809015034013462651066421897480571477367519976760345954263196643581542373026564753184748671809562730386648004362903300638082381880234564694917957668576164776609209707495747012358391599102)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [139865002497,146311647749,146312696326,281811264772426257750606996552715342344,142013272585,285803329829589708031888176537700602381,1287211731688800043706501192404475069912759643485245967,3288099320137791868688260272656,3288099321908733349556975440401,28337441763843861025299,212692057929625910616795628322530791967,233962301564951795799709967101868380705,3169281252668872079474821173799,26611640623527778859129845882032680,196739374274607258476056057037340283441,25962752094399687139706233443357237,212692057335377215059369014069516309048,24015492156778941549673108508283450,225985960004859882678661500509356692095,24015492156778941693797094019338880,1644360053834124851057981014944967000494721,24016036828635119678110564402598534,34401264525765547754731697400451775,26936109646286007343011323707790017,186104252075671479867369263687937561282,43162096766047774152942870219264707,24989711368122979023220606944547525,2308641084901010426155525582032168899842758,244597423605431251298635693903765213920,2341300877964058310528334680080217579885298,220668398865760987745790957904384791438,43242750948432238402841872903017360,180786690857339584946068513693184037777,66265298808847388578719,4199373111202938668743448073120,7449854708278009963935896029885151469382265122247086429371861706185267800341522735051841768267821606076781473,351125687408345549553992285172219576424767267773887431313375917870616352552084928876090275,7523246663989692252309432380800857984745492554837835374671132144555397191845175926856783357443483408680457124,7082894929719598522068218221938264600856284785392523740156488841734579855846896790090981128913211016591020965,63885037550866439296964381965146513670134384405363757766810380866972482184569878188205130842088416762309699015590,204715715329584574506237204186199102376,244597423575720690355786573903255999401,297767842154862020708585894520412967851,244597423575720689470342787995647120300,25962722349988821341376621411570607,1414231471250302126568359887894363933478003391298019748403628837707261319493623579212784889694520421641204634538928283785491399152561,244597423605431250413191978365706736564,2911758290802637286683556647861,21073691118513079383497832535123287628247181853351323602767050017307939946805442595087926223686387933037824649507052846158776,285803329829589708179498160130666992569,244597423575720689470342842972034732986,180786691213871151963536491380830639035,40891863459700451058728490971698109,36348603640774365979220955191317439,34887794776707811614253449079100353,244597423605431251003163465779297948611,285803329997958016003047179914728379333,42594189297145527381072347183256519,244597423605431251298329449129104020424,334986145461851585601670849906387719113,10220401036394016349951821206711519535865985690574732317429510374015890350335944007530766509567862955797746634,44542568424457712653901311507502028,196739374274643526250824648695112405967,41945152189828673927506035142104016,220668399459952862018772237913366631378,10544766670265815057580245487241964792448763014180277588948,909406092319093013173825889443364049906407823523729023741289930341766683762625474583894124067799284421589,220668399459952862018772224714126824407,24016036850396227171037260188619737,204715715923870748239973569215937516507,30830530399281991810323858977592286,30830976061325863755319076650914785,2693952182760441666778899551204,4199313873395037688543783949287,10073617124970651773208728669412185971655005531267962325510304688295127286266280979814285322168814911858250729,291121621541477460303176515840265360363,244597423605431250412831681599424074732,21073691116048950745409669662705136916421971119743404211571641743563568907562297378267941073856767571036632672654513666102256,220668398984575424452448907742681633777,297767842768886324675532517439380132851,9871789246763525480198912977590195012121175103746155245378423116087606216959784370320482355828252111712392180,26936099741556029352577140663915511,676029001627726473839623415891965035950437049098544658358889003047240078064345600822682107783394994770873622242366456,265862475865002157194043504385235358714,1644360053834124834132871930343372253205499,180786690887057403723516010550748517372,10000225169258969484849118947727111880805782743139578988307728091093273898020739519572403394802419150159451134,281815158995077412869076046160164295679]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 63967497145806176638368723366177925558037171689448055769172748430193132999481007966891830286931179151580454195605672011716773958113929172805518437342306281803128015950639179734164661392789780688062452279615773559143409808583753970238978222707818484594624244739877293381172801691470974989590708501076532770296548869172732609623137234237488604929320452612017149459305032838405465564503272488629451105989330291843283145693463903459092182886354981052743895975220590823523951291503302350734475106665062660571971063370769319637584254798042605734987928403892730256631491731777904520859214508104065285273392132324880384999795273197288367803586723559769564760272602295700965948984634059689215123173958995171598429019506989088113570150267568348326556592453555494299136104968504377698405312315792785928480416105513213850747534038212690733238037734717726631316845319317594724557709782689604502380359427037864733651731081122213605306323507114511534997220245968184041562748259890757698070601286390326303407472005889928182771313738044426516091409260055933685704446531100004827206462725301521103647287987999176184341360595165148696847188289345281057188760644338144587346289258338153939142548774946096751356223950044229068727735488141626443593006294108108067158652983549415154377175024362511279611005479565208013916495479658434346340648187101867198081292992340105227013235952938545928612050042756267618539084302048575070683425577209987195561346241578225613049694514990845078521008016967132933493044293294974709979244675098517750920137690402834497748406904043397682352867748701094917605862485319128759899172138740087680745382206760718710540232103603025304773694127539578457512787312128073547102893531715159408420156180515267898828274208167326195050243903709679776302463812386619538776617737690351253779894278367565135009743056032262382988660954361935884552879248374970129104703376106790724827214658818647967612291791962734618522971950841644462646709620976877546601980801636322742065552003559530910406803345115196734295836037740507532491603222425723509576262357812654181763106929867446437989821511851549836494287352076650457582802909503695808474789804048376239819185977100031200750171162952034560502753231903425582379465500503979308926734991381424308442434677048847095456947713267247678623863673812923403313218009374880924364773349504793687640753304755840514648296085982835995647162876800669946409200299831991663679701917239450450286271809574152643595942110047806407219945255322523938404919424897931592292814639328727625267078753747834563725280958503528416711029745672435588223921522072577885606024972684535264113399403800088617969602897864100923255302771938886961411858575872354889583479610891859090156387006028109097108589923855345017778391974258923214358734330336899270207848501823614532648095668628792350897241943221285711000269139122080708130966033417720954927180928369881033860206719722787391606633814835207572734870387338256847902243425076987684920039887073664809198503606355749820370605755351881846275274847133426709353506823113163483911541118805083267136626697115659472725230623307497440403195690473204314773593361592777111981472725842960532073263800651039385707363154051443470915337171751694211668204415194434802369483487768267383652603387002895681223231068096381958543389232837)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [4199373112531194322840518398978,298534343691,347394380813,455856722965,456393659414,475723371543,484851291160,524584588315,564317885473,583647597602,584184534051,603514246180,612642165797,631971877926,632508814375,651301590056,651838526506,700161627181,700698563630,719492518959,720029455408,759225816116,798422176824,42837340469862738669863241236419648,43486615319706200879726026239841349,10128661091754413489499324917864028749490390382533002731237033066098941579081694668824324433776586188606510155,45434994447018386152554990564086861,6542160761197646,6383830549861455,6225499801588816,52284005576271795281,50950777357775344722,50986810552840819795,142263740549316615541844,49617549139278894165,49653582334344369238,138791064663,138791326808,138792375385,138790802522,138791588955,41944676733798531495709248820712540,41944914447302065171209562179834973,139867362398,139865789536,42269195287456958222492404841288801,42269433000960491897992718200411234,5159862238438462143571863868515,145238496356,145237447781,145239020646,145240331367,145236661352,145236923497,145237972074,9926833213547287196465636132112852407444025371961192333591099002574364222196617952097804134769766867918754923,9926833213547287196477572679077445098700292663486193992348125248232892365985908005714162801102895128189703276,10000225169258969484837182400762519189549515451614577329550701845434745754231449465956044728469290889888502894,44218049870799285927118155486925935,1257425263785782639191200881,43744138338774029426,45041333361668068467,45077366556733543540,140937827446,140938351735,140939400312,140940448889,42593713841115384949275560861865082,142011307131,142012093564,142013142141,142014452862,42918232394773811676058716882441343,5239090400952726481165407818880,42918707850803954107855503203832961,143087670402,143085311107,143087342724,143086883973,143085048966,143085180039,143086752904,143087015049,43242988661935772078342186262140042,144159052939,144159970444,144158790797,144159577231,144160363664,147385390225,147386438802,147384997011,147386045588,148457952406,148458738839,148459787416,148458935449,148460049562,149532218524,150607008927,150606222496,10293792992105698638323367475361186317971475770228117313389113216876271882370775521389007103267386977767494817,10293792992105698638335304022325779009227743061753118972146139462534800026160065575005365769600515238038443170,4832402872110028125341664405767212973672428682696749194461236790625058575306470853079736620195,27313001374957048996,27349034570022524069,36573532514838189222,37258163221082215591,42269848960903835281478738002482345,42594367514562262008261894023058602,43567923175537542188611362084787371,127616597381139409817474135336864093356,164836928889455914626799908256729142445,43162037289307330768059620097660078,42513000181990477314493308056507567,8762595218031459531729811590747312,42269611266746657269405941041075377,44217594224227918884573400583509170,45191149885203199064922868645237939,44542132587345121000604190248211636,43812421488185027889804267282896053,164844069446614031029320726785882723510,24646544938501084344,25979773156997534906,1745890915183304206669845691,29294747940331787452,29330781135397262525,33871042882779813054,33907076077845288127,34591785949463450816,35924935002585765058,2364936493194184996876588227,2454407924390225583064224964,34401264526974030852492955592594629,25963197756440607443559670334100678,909406092319093013175768558335589778977327285430552542647932337180818823283877286993633028353004492920007,26936753373896771997326899487872200,30830976061325863755319075576124617,2931508511770125558515583161546,2931578632419250345192301827275,29858083932583091976360202806531276,26936753373896771997313700248065229,3169281252668908119266956416206,3169281252668872081673844430031,4437086614293784211702045218000,4437010451524426632295009490129,4437086614293820249297304687826,30830500677841897104213320446416083,3763492480381300689683561190612,4516285764802221305012859180245,4516285765982939033117443495126,4516285765982939033116906624215,3941850147122770305940413682904,2753282622960706511864854680793,2733473164185317259833700914394,4952064842608042356492755145947,2931567749578026538715247285468,2931509719957967308410813945053,3248480404358026903089242707166,3248480404358026903088705836255,3149471794041146863020470637792,3684254645279851767947855533281,5051104882929962842485103203554,3565412399737351657696087250147,4516285765982812925730270483684,4516285765982939033117445461221,3288099321908733349558586053863,3288099321908679299764377228520,4199315081582879438439014733033,4199373110022220940639400629482,4199373111202938668743985861867,4120135273887592216790255015149,4595523601084369933857033032942,4437086614293820240499064181999,4437086614293820249297305212144,4437086614293820249295157204209,4595523601084369933857034867955,2931567749577900431328611144949,2931567749578026538715785073910,2931567749578026538715784156407,2931567748397308810611199841528,3248480404358026903089244673273,4496476307207549781085215986940,34400878289681773813847194585011454,24014927634359034497631122274653439,25962603507745050016945417319617792,281816538684205374286563181400411247873,24015492156778941549673108507727106,26936159182022499016046890506032387,36348613544294680262278551577203972,34400789156790314666822143133881605,4437085405367964597072870511878,4199373111055364716153771660551,2931530272877618485211369182472,24015492193046716318264766279849225,34401264525766285732600836907078922,26936277996459205673996728802874635,28559851261624356414445016544875788,244597423605431251003163463579737822477,36348613619248818930118715507741966,40891863459698679883016460899718415,157130338340917974085266258838436898182709917422864,1287202962678927056298359362745851655836206944544625937,4549711394572603867728902718383357571207632147,26936753373896771997313703469290773,354244615838900883189965544579389297943,2341300877963929563555027906908830953805080,34401264525766285750615235419706649,220660853759855111717377115745044272410,314022468269600731415682262698011009156222100746736367588400076299716103990453058087733956779237432334442699579036958,314022468269600731415682262698011009156222100746736367588400076299716103990453058087733956779237432334442699579036960,2003742094175692808218062955834783149036833,34238985495089327314007140776121634,36347989610424589072672802137445671,26936753373896771997313699174061353,81320617685379376713475020142393030522971384842531743562210807703930770200015765302190712492475824848246763787563,366249468353115023082128180283674592743525288657275840976714264033810208624238463277200262148050510716583143066934828728596927791,233962301564917944548451073376853660976,149835186243693995492240747863272672348704018692153585228081455050745089202526587627886621775037044018,2003742097826675095729135023214598039180595,163707363415856724000925370810305104239307542402358,19983776343617473274592404213491803012799567162,36348613544294975356125141701793085,25962752094399687247816819930993982,2341268975356205881830385713793776831862079,82523071487759579326154434207949119199799044731567064856896082396893980893405187320908548699296702768658908288320,36348613619248818930129712503493955,84326752191329883245173555306283330036823568929128654517599281863030717424693206605488669530056205132587434349893,285799435537612702230394078295844394310,2880193821469335973430541766318724724397383,25962752094399687139712835882325320,1807694919825183778149272961109041494791499,41378641290188386404907991969535309,41378641290187205525041505243731278,55660805509654696436816868863805648613869297501200990381335310990289409362,30830530399283615249887734573471059,1287211731689061390534399006215223190654449637381281109,2572472060064514138823849986765058689973678073585520355598310524143660885336933289623708749254264583930616317823598826840,2572472060064569182789266316248185658742916396453052271920366423774849720161413254183098275617281197636109536515116340569,26936159168723281982628836965651804,233962301564917945138872997732151694686,334986226650931676194563843172215821664,26936109645077081523396694264649058,84326752191329883245145026358583849014568109292598779401753979332609926718000716949297716884292718119849329530212,2068999877609126981555367684919829447742821,29858083936209868948762554017289575,28559851265248772599960081387230570,26286993318060046824709804441834859,204715715923870747649659740058528388463,4516285765982921018718397142386,3288099320875715681430851163507,43486476661956663344217073532376436,34401432944849288871359028661458294,34238985495089327422093531833013623,83124298388949680632465612293027708456551759827557719627951846355185435697142037426244302997119716543896978822521,233962301564951795799709984695933474172,233962301564951795799655930503409702269,34401264526974030852426960467105150,334986226650931676194581820187061523840,233962301564937288689946671139265156481,24014927625896553688260121381279109,212690516020761455292179093841878455686,751327671079381300143742187551609514912241527158019463,36348613619248819002193903611188617,244597423605431250855607527588131935627,34401264547527393225536329593558412,180786690887019922300633359198328100238,24014927634359181999515117696554384,36348613619248819020208301852235153,36348613619248819020188510105638290,5268825141150053860269454464403,41378651200962255191273814338540950,40891873363221060705815666282468760,2931567749430452586125570872730,334986226650931676047007904981048890780,24015403004543931401038843735184797,36348603708474949747400941826479518,334986226591506925169971285479365809567,244597423456872401069542031855323682208,41378651200962255605637966211028385,233962301564917944548577176378059789730,45191318289781158529746954191279524,172635677642859146309614241887164643956761716176310596253733457025689124751530801802784172867946638815921528756005929242377426342,19179936804909312769443233098106911814829118888,297767842154857183824535649307485181353,2439425823195878592472441344927449115694509,244597423605431250855607595758121293231,2931567749430542671314674816435,297767842768954025997386648549674227124,334986226591506925170187438473491518901,36348613619257083251634114519373239,36348613611995263976402144514282939,22068687851214777970012093631698364,697754600885477211883748728502318361937412927596475701243161384382,113561277887,233962301564917945138872986736766784960,30830530399283615249898732911465921,30830530399283615051696364278158786,26611393006504373730557868005103043,334985658634503496390561780943600489924,3248480404358008888690196354502,85178064500997042872472319033092063620190626613237173457098185,159521477289350709563507209665319048651,22150768283195457215260247317845453,233962301535226727747097546739365713358,245260739499398512666779906751748642256,2814859607507293618933214021940750292456916,446096283949101959950210519,19797969284462789248712895581132248,233962301535207383458027994200604153305,52093929536524157818333,9927160217373637706243753327088326518078113203194576426559582950724705338670839497857882629427226906812585438,28559851247114885305742838762870241,41378651200962255605622572242146786,137187071459,2814898825899734948486219871193763530479076,244597423605431251003613933501154858469,289791500574969112473386972039515608552,446104400660633770826765801,29938074632308680851132003371259373,7258713083013303670230472422430194903333420135508447860208,24014917722375353907459193165092338,269408099157023010857464874322448136472502234062624244,312389269503781738784198393634795230710,285803329829580036330057194135986017784,36347989618887069809970807240136186,244597423456872401069524004262406166012,4437085413632196007489959269885,676029001627726475754469129557689120419314195018631229984272354877121224817553013241209210357815517831059199116809727]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 10515676823566903198527921205164946536427294845649894478273086682271753874228175860518617698747268092374135471829407856764829339666680089084912022524025843809858105979131198707717046282722726326316995628147934898776614362978301052984121684963050346898082888172552939909890788152740270983515111750351517857013292524182087461112422863725123975131818529851236816993426608490408989275477970559351142787052954452797028324526252316815577633084798039867099667481591610522671105022783623262163022558085173371093501409482097070710275130559449526928445571590484120291308418222993074526235578034753325348212016943609022865809446181938999625554057119358281794476611331352699001153425796513413605900645775487228970106243006799848837904467602394374673413211971997037473174066294287981044027256499089676785407723355831595057728371650075525846630273124408551517988970846690354933758696904235019489619413922620650975481142778380972140508333652681421232241770109668276430420268131041234939461294323179404288033899207815379079995851439350671828513928726610639276983613409137772734079396255303467026101256033602597281819733983338107205153068450144396809691990216416563940761047037662716227729936006731012491222340265471759486584286156963739843757424256377990018332132311526401053618064350512823667827096742842690946630642036655964802950816109887372280617074304936775087210553648712480605051839795205367916368309723306066657231087824210044638727253679899729252323739261661343680063271267731346069455950318491167646875270716426419676406543168286121925244679792865241290450144392698043387224449075951390580027129107051253402399271568094986041879403470922316890468435760178673944630021716992585158810293331389920252116883575608230485450470417611105322841571621021632247103760913355319514093214500238675161533136166959459343125659224835582312669894554314353135682439940886556342345287578411553055335353458062510415213645200642101475008743133714088529876889541015767555856899854202905548725398899739223588740296294445180219116007697996724410130824304421727609071455728664661891912496396728965737123627976954476297431736531447752152692581230790648790887534797956848632345863795966539577711397916263126386239171017552419155065415124792814273209300475698561093634978458414771045174154762724958653315139088424374210195864860923179895564226495136168327134263412128530142852093272333850055271485656494282108416763194986477319791262473237648643590135467709670299684338549219076071644129567789219854342294136138861776289315120390217283144612369761186469991004995199392616840165974781001805800018506734396159071181345706411870425284385921036154755448812647690112354768386938869342583429654861296295222765854464000454974695974529688708349337253829186622504958406023921001243678843546930681881476722661353279450686589338810790105479441937558484362436048588742291487821064573204365308260952545545735206989929072829244245120469502181791707289236929154656747859604320229744241763663439620762472820328865645056668757489388920171664034778334366947292565928198778531562283548271794585815367511864728721789508979821278576042950918749687285154386892838921092771984653340787317285918422871948509404610291756660160079207436231652502952882947190214722939194496117510178874294083988750562731965379849464487049985513189098166883537060214655848022913695583084424486778304394498358775259437506480044256409955757697671321910228437992671198014161457656093544047839748026327410865589192169727976428609859179352903351554357063911289963397567293082449101839058308990696549418410341814627841780611877150538322713273982416651618325074204906050066141728349677419957269223586229269492261514768685306555417044784366370285072219308721419288942836719576299032069072182485267185072666112645946923437720392967335543885729656514495494921901483365252345164354516986855128062038610316019544212057123072783594853447573636903342068866046988192909369894151106498242622434030621790189737085921384927644425099161102994487596403350532507812153253427161829355106201761174771316097097933299479275160551839796176067399800356119771777366556736468533464437604795884851219163478377744314205577421588749928591418540563756422505127357246213353852507003152812415055289432271174661845888108995936508321399748829772341870808311586332600940455702231646206479184239867061316290128594398442610306453765216437747274286673294638547898910940858096810927962178764978094820855765939002851756804283000719577637566053760355874309463088823204809333986094018289568738497831018188418)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [186104251986539796595883853344057595400,29858083936209869543314678160561675,334986226591506925170187458264700818956,22717804196362452921568692107744784,24015403000916416018380011912566289,2901971893925831704530549098773975979365909,1101598100833398757870815965617958307343295824754349597,3044563959822277381432376376314139365323396624910492508627440575706631055117917317019968658614100481141095369202838536847110824891935,30830530399283615249872344632399392,34401432907372293315395946845312551,24014917718748576448615305640973864,29858083936209869507277086659188266,244597423605431251003613893911219836459,24014927625896258540359344638301743,334986226650931677965451300636611843638,157130338433510667773913501818234581623533955618362,22717804197571231167230731606038076,3288119872614595078127415236161,85175122178402979966277920959755659419814730821667806757033539,24989711416483701102559725712348741,36348613611995264102518327780742727,4437086614293820233901189404236,354245183993957794326849152608494523982,180789044280397931634582743388680099408,186104251976621769467129513556234737234,24014897915335315691232747059418710,4437085413632196022885269640791,41378651200962255605622568215615064,24014917721167018437698118224189017,1611636444846032052761212015524481206031966,348267877318712142683245419468543039072,351586159847331051444157930458828609121,281815159004973679185611375051235825250,334986226650931677965451300632585311846,314022468269600731415682262698011009156222100746736367588400076299716103990453058087733956779237432334442699579037287,34401432944848993723449451261204072,4199393661761154389335370634858,186104252075673897719044521743305938539,138078713597985306398946061387249748870253659806493839664349377957737035748228373533137626893618615920,41468604950067456087669,233962301564917944991317048532981880439,220660610242190476886619678899851105913,10691527065739337668168565762784534715551985237901076338301,14385576708220513439733020028974410827913755736931557255313322873734830968204369360864118466254468,25962752021862366931282220647487115,2931567749135250637747737106061,186104252075671479424431233136794539662,186104252075673897571218367574496777871,233962301564917944548451073376585029264,204715715834672573900997489475398571665,244597423575720690355786573902449776274,36347989616469661018706706166716051,244597424051107799771622916636940867220,22068687851210498055109441380161174,186104251976621769467129513556235032216,41378651200962697913131583367779993,334986226591490000061138881075369219738,34401264547528721481181629229078171,36348613544294975410161736666748573,28559851261621995177147189905331872,334986226650931673685770576366206195361,334986226650931676194563869560494888611,180786691213873569667601768049503639204,244597424645315391850912349342062253734,40891873363221060489669272447751848,24014927624687332720740317417150122,30831689114788491990253233103574704,2177923469780758495919401224712934495098550,157130338079581116289985518898565199675111931025080,25962603507745050016945417319388857,2896650335486922270927977336381814061733562,29858083932583091976322824780814011,30830530399281401352353118770599613,3169277630613869768457377846976,172635677642859146309614244127729972250600914167686979113492279691538456857523508933984311361161240441624187239540736125451736769,34401264525766285696563237355787970,212690516020761455144461021662589785795,354244615838900884223001227105633670854,5620277838513471104152997434859958932336875209,1287211732179710479923571814735222447685150040179250890,334986226650931677965757481639330191051,334985658634503496242735626774791329485,34401264547527393171484336630306510,28559851265248772599962280142051024,82973991663652155305978473209194098786727271845838917251684722807034319551270858306676059110745641249114633115357,180786691055414826935007816193742739166,2814873565942712498890772699196012143679199,3049095516132774056459739129932759820211936,621857556063563158266072446549706311057162348586340942253971974735668777738029630265680846272491557323840698108188390,26936109651121710621469832621758185,36997581370494795833821169830860523,2177924133907869592566920800272141586536172,343610791803286033674377261040223229678,186104251956814728838563429157848749807,37971087498152025915734948577941232,22068687892318255800852101250422513,359054658098656165780100853,10000225169258969484849119372819338111370862761891476080407303094580938518087405727933421535900473391463896823,54455112777958980425464,32291636405231357677767748917237499,23853123972658047252902510973785852,36835133924361464179372770690438909,3288105366537777359709937374974,4199373111055454801342875604735,29858083936209869489209903001540355,29858083932583092084409215837705988,4437086614293658086721343985414,24016086405474351366305971874010887,3169281252668745956693143197448,2931508511770089520916028692233,29858083936209869489207703440496394,36348613619248818930112118437975819,32453915507237153225034192329905932,5199430377267353556949168985869,5348195982444461412329622476558,5397655544949697129464526444303,5516497788721093635854842369808,5318272621038750063339484911378,22068687852418981315028874801878804,36348603708474949819458535864702741,28559851265248772599960081120139030,28559851261621995051026607250609943,34401264537855839076652308011030296,2693952182761000181303219722009,2931508511032147689380639905562,4199393669877974005338281744155,34401432944849288853340232105465630,15577564092362419610404890259658528,20122567071119876834633877781485345,2439425823195492343089745482477069460215586,20121338860490201443845370439669539,2572472060064569189516703133529696893611156228504463521573131636494021983251141667994077532439814724569570805558936704804,35374988619123491063346348387079973,22068687872975737888951016173573926,21073691118513079383497832261616777826753139026044019991096720082596359753925750585719916770463257943475091500809996503979816,19983776343622017019636671540078572498660529962,44708187054823611216080100132284496184014919655181708558836335163417796944015168843741492126971052186972814936872721395586859,157130338340921962499440171194290743612240146372397,593311274800,14585825492838098759957553313927806338657759285902493452495858024468164067496304412428771161904945,14185327923602928119508486744021015317169752187960621058130787723001497868912434309299465770604338,36573528116254742323,8762981469831269181649889574098741,42269591506855611425834572349282102,42918628614172464879400884390434615,38332820833690675181505822930259948693128080408081713117545321854974745359402161744345169352629698397540110669624,28559851247114885305709853414299450,5538237673780988767112040486387421138411739067330555076666822432015802325830607144764366914901625502740462564299612723003,45369243023613859815032017355263182691729675466753106215070377392806909369892374534735088538123601929782860658054591452124988,1269252069309309763796052773776183699364047160143353661,6669938462343471475432667843990904493600036108279608350526,26611363294734209913816903898601282,26611640600556564756721445286188868,45370423192503454222473381622126346725364014086496618759179582345976246703109980074018914417513633784813679589019310423643973,233962301564937288689874613543615076166,137184646998,388070205934956382462777177,26936159162678652884555691091957595,26611551472500956498200064340236124,366249468353115023082128180285588770908281341122700068075175915357802798262961638593521624875189510239178506534051247497752450912,186104251986503528821133269484504782689,838184349303914515473806082220227423812028689044084578,34401264581377316174745946485430115,3495972896744041673226151106404,2703710616775713404783830341481,23773421985572761190621173329161529265876047723,2003742097826675095729134933127210449934188,4595523601084369933840924710766,4595523601084369933855957096303,13069576964274287034289060568319288050555597470766064572272,12176773166748799625150492976980727700895405939,34401264526974473574346326309705589,180786691213895330036846605238414874487,1481004571746467187767210688394810408146808,13202983128245516506623520665225158532456879994,4437010450491282843585693620091,26936278024267008336379222115620732,4516285765540217175348414257022,1595471651057511637145781069908116348316134054427727743,2814859607020515796908202152946818590283648,46360826976799232713441962241871648419591991000136350395320853206207897987196741662074597612128837501994297867764001037981569,24015403004543193477223899436586883,343610791872621557239770770623390914436,5159888844695209639769773315973,877108569188086326858592598543887985618277684290802119848149227400,81320617685379376713466871998487677757238888683305090828144243056434979022728875825174471340329147374295914223500,1287202231928277182200142455520274339261030427176408975,4516285765835365080527230211985,244597423605431250855589576961565300626,4437085405367838472092169279380,244597423605431251003613896115611932565,94768633750,2003742094175692808221605343241459750705047,2836646320513669412425570823782266377967512,19179936792281565749173969120292328886955841433,134829235715175826989186813722765879493314447218591,334986226650931673685770582966497187744,334986226650931677965757549813882951594,26611551472501989533882590584608683,334986226591489999765774803113902610348,25962722369331634455210688206870445,5885453406939128413520407014505542391648959612056645474222,334986145461851585159093107324897466288,29207858385902382419451273006028721,30912175020749988866352323087865779,334986226650931676194527776991533078452,1530005232583052626827539876662878144665527,2572472061417513210522999951896396929642253611641727437209960018787894049423875885481461613416810280688588880209026062265,43243523518530599723453031593023418,1921986594551649649267268345641602916652989,30912175009865967177052306467854270,42269215117469833962630544577697730,1921983935365441814893565672358310819502033,26611551472500808888218682208196563,186104251986525289929022537142123075540,110715528933511044834394358320855095165261975754713,44706482361500626073315029974812261462754194298922781890087541981229610032579574420996000875132511408757541479483802617223131,29858083932583091850219831359346653,1486468370563103889895195782924636499580895,120541452256,446097317110909466358945762,368966821544823438729231606572378347302313424045759721639514461161003049161705645842024221623700308737034736058947792117916866532,19960139378827648578792758921861095,40288013329350044784616,12132547385307178685761299984929150615064680426,281815159004983350592168292084633475051,5659072544369659131761298283081837833374088457683834466796108429050729796780448847590030445696121840403510136325552576499,34401264578959464535507890432219127,2297891170954439507351533885432,34401264525765547826800286557706233,5659073776283781516074219617553827635395637037401605882253362679814861828441691443902941365181030299791660058011844581371,46359122283476247607388555535006415526524319975643482896319885747851181520959550347755201581826909061072235075822288384399359]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 2890016960065114288909822363412517727997833479115766363092134219494202576263437542828706178678411270290532909980524815514849224001408947955017104049306523039568367136106824239290723174753604944788946255873618085821944799680464491893378905482719549974358063445572854292790183458343722738013444522529522148280899684430015783393954708623238279932364962422564534529321421187265696939773878239565092118386792718457913978675260018289640941991681356519845769110340230284421481438742274445376712672212607977868864349129140550911419101568915992760834642214140873263198266683212165690641242557689889737402205393863620267262165580885327411019751008696851160870869093944756804462111565506194159071922211884531069414556340927227784498839890774018244150862217665903255140398574909967320216675906220515261214883114245412030370180255102208931269689954993249788607421308622379033649916051409904182026299005695482448012263207289563078738409903255638821401516058579398163294409795324641988146636747727710605271444706659380715536348067350062893318322506268812428097295707583492411115177474066070266753916033727480040772535201214904644719376253361653446022805470188448613271646937256292184350359095570902090115692702397321113040052434697194614918077943566391047535510976252224624211200838886196534065503693814423777276781374358092514613750870918097943847897082392776916162450718511129844152948033335099133143918534218273276202326815185028026384460962638987205591385429817579377862674400584058644719222528058381021987256129035239691852153707847710969359336623257154764834914532903097523490350943495562742126839468950944024364985617695927409269091266834848672614145396818206960662380607336807693643619851893667692301961432103291389204948360187979333929417236354943612645450058995558828800688290095649477867102652239150079782790476383843730370050049572328470308809652672987383863949632695755142949715687793093487128678242533179011940359998299063502383040204258564300976329638714549746550993044136464285434801387252448455107741727751040671507318744225956300032288851919211443432583442835449067842240454118772758144531808762258834128394658450192970324208648648227264453696484532088098634495112453211490976410747335265758206995087651972174108809449598851205234712429756192364047028527748821210329039369957949734262130591450441295788613154856382227431194146034756075717177858628837992983753283468783351366532163614570206328565727065010291335565979053155565437138907482557144327359626397827304965263039017021619785203076257626811539270047802146909501253191233540590136896717851618155741236140897051360953108915864244259556398265742158862989446839902821567373997148857881075899648710816048030674651689537324685437201819117979361951382395359517727657467350258043932075806368578396904268953458425015912607465179870372589102493784824845464821239485170944108117174132667017768904844534413728233587740177557140128091925886600189879832561875139180872787227366902725984771413460627673010893238571201526532185178673918805415694697288199238264893385761207845508659724249704245558558446119155325321298745547340844538763205833338862063383101211424677965338441462563462033772350854283378154172678166718678118506836961899143217257779518872658315773894789884059127338208465504079626342528407102534253032367447444496620841809698466675349037680843997920203806324158454323378534928092274712219872692376433917674785399017432814007167522721293268694252922580034681078141484900998472188528918338182496958566244882049930449879187691296891952085066958427082802404792330909565507044384335639049973553534812783035461889818149341131088329792637234901305397299216059763591314835343143997820493878309185368547344037202221298056405480356576488295100095182870375466576128432645484698598406361610009511319684184527140251565025938360920764570597064318389543007648519752601019866578850696746091903742479656679142311173637371128477243814383021745533752295991957497325457675009018609219606101295447978388891156762800413101697)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [299838397850439439918340100,36348603708474949729382141777057800,17201266187924727652883608269264909,163707363415893943764100342857590378020980091426833,22717804193944601282339434295203859,45600675622578395650072,281815159173344405156019659441247262745,42269215117471162128203851665414172,10691527065739337668168565762784533509282550813081605511209,44708187054823611381229918441740731780927890459303148603574588753181176777537929781958458377877603677121318760410802043328556,36347989616469513300632329734068275,104350065222234654166435269919503739733488586816570500456821058434402253542215998476032465939265236059709855359822187588103593210860558528937416594659383,2384862342304061599511407313988076168714296,289791500822561956476607513468725762105,47371563053654512605247,350926332983410195683655685715863607363,13732465152881297704364014811889153839608921599601142274124,14767376979867085314798589668497493,164843743858344761848064648225750521942,135573837911,29938936276057447151195979118975064,20122448164794624274388827678316637,45700951176898578687099157585598967842191187232100199413560160333376829432250896685148475273640042917385979018569902750537822,20121952922279871530287079330158688,157799550364095836626872052242728485175520032875199144616756694626749337384354849672811820876891167599262545621373878190766352440152561916001,4199393665450719392253900003428,186104251986539797038605711113086736486,338973910638288843731310175021873174631,25963316598693233331240442138237035,281815158925743098524559968990955739251,115709614196,159524560245321026150682770965377063029,2099763927886437872923593250937,3773497558581160744200061098106,5437253912680417963442908174459,14986323062073269400406619883834597360145766383844365846860928325934830266080174515558076553205887,2341312180296284739086411122333524329666688,330042799611146500409759873,180786690877116401986188172019386980483,42270255077785405874425325301438596,186104251986539796595883853344057890949,1306811905006323076987107808373175211169926,2703769857682865580741826779272,426754503997075399563647113,13167656678890239139108759512824135390689579517708918167700,15745153735371900048732533245992720180065704089,87700089654342960473470415625929112378066974283931,19262640425304667556991217314786207718974673187734370842326551846516477037619696102398281307280447369901856104645818809261109302192609436,4529338222706636623786012424995534747405480053522083570635252063892484278951664460984822289337312614560386099654753884318,426767639664309891006306469,233962301564917944548577174166419577002,25111423198109535113332885581654124277511383157483258131880109,2436540451517046901664355391664,373574903601266207319234737,446118420186129790085994674,2297891170954313393351990286515,186768216868048416360783676347496110261,676029001627746635918039553228265782038284033784595817744156830601940027973087572711115352638063120657740920518711478,3248457433439234608620227500215,75910346199165424593026421697962188761466608772108238396642931999354758803188430523674917757323084354602290747576,4516306319640423952865722374329,3248491284247627533779473307834,244597423605431251003487779927513929915,718439136589249073916065309387883592730574894490261692,34401264547526065005911029542262973,16458891953818143886143477998843851591206934718,14318020414761881342623731065165569923802568895,5538029581334335291622270797474679147166649985962435954728162489747809397196338221044228218296824417419544933053306607808,1486422505706640579242003248976725815695553,1219691643706588112381437673259745670076613,30831689114788491792050864470268102,621851393487825959727415441733174900864991930568873686379596501385947372458343015249582992275163013503602603960932551,10705348682626933329824150425925132235467397320,110356576607101797107680383093341082296983585298634,366249468353115023082128187011111576939768403202045303025769675823453164670957233220985724723182711926986824882017767784917866699,44708187054823611381229918441740731780430627931296244015452672738218944172403306206374831039797178819365963604157181330561228,1101598100833398757870815965617958307325277028198357197,2009110178921453277723011679075405555898575,16458891953820091007365321505732923084446472400,234622372461494951896500310352523794641,13515079215516484965133611183680736567083768018,24578763327041956166441971717909844023742767322088134755460397790064080609767195612297750297743967003887186949679258907734248909248239828,14604483842678171126063670352779479,102317425452138002376975518778592140233540389443800,218677477687625390891567740690240018650,188907204782359148681864558178832001623620879849695,37971087502988172222296006550788320,285804709508811731431063030512051755233,552923134173985605361060412072746115595862182500206437548372230824572232561970964907255623204391742114266171628951781,20690355645787014686121191260035303,8762912169371864912962428359252201,44217594235110612588481478073161962,8032388858218151860399957738625260,343613469487408930241038062815040084206,36541956938209240966662420811063165305217582471407,128626952999588363535025632936630347485101756389617,26936278010966315509361283783071986,30830500677841897104213321788594419,220660853759855111717377115745044273396,1053711998972627876073664464152439728554591058529753333,26286993318060046824709805784013046,1053711998972627876073664464152440909164230584576645367,66263839466624786077944,372204042496676520563914927684375877881,24015393153007870083274670648596731,30921872737681517312216408271469517117265674722441001374629289798364403966,22068687872975442687037827812202753,30831689114788491990253233103575298,285804709201811064316636008327815829763,3288099321908715335158465960197,5051103673118555361937637218573,1306799941954361012744251547973658212735283,22342886072019090701120872376674187463290312107376903758983187647006999258578366339401,571203542257730897065634285184233246237381069614556073733834505961390766565792847484521772515597828069726,314022468434755028940882598279733407419647488152891330654090256582461935037320452354908140237015499626843664491321819,11374735900374206362995266634387424910862719471,2572472061417513197083710245148317290674511965988712983733675830318337503485499522933365174429172043315230081821890943485,233962302367136941256636407228344048127]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 5861295915363001282136770860923860399236251050352731931660152361778074906646079567743149596522664505196825118473719410906759198962321065437664408904041489684119782435358809552969865330448038276890246521067924629970558960401403852959958241193702133197167495200151490386224871456626274629365334855409548079457954270100618597307951526250849579935856987831090340762796070975055681157393008516449104225341782901564162333034585543947768013753096942376288987073744370527515854663338824839571802496211443376625798380501909767520790807317890137981206746610033127084990972455678630626155340865226193666891938184448765177689517444522259075970630109007618806451349020060032804557458371871267676719791523815410421467607401601000293557760104964794962070285746633862499013887119637543398897156963087660629166510615817202205573158271241524986016275714516439906922024609513137905672081555139157676482670923437658176718116860587164695234393302011990656382575392558125246143723591981597547625264818645606380095097872122406340849898913589671231664583709465763832918643724834569798908974369825695172362784066593965638810641771484230173279438725990336220513895678433203384416124708225188543529744138383400613877906378417999936309837619091854916430774048446124804597205889464735501155899809131155048675611654074885087601179270124520573920728703926487210530399118732115577075572742113606165389129510579483387629603473996847954980095532442482981512529099231817453979829947254611513575818840861394302831780943037327651191797936650178250863937752637034245708287256052167477402561414882534727974522228704985693678083990119273840370450125361932903567888833941384480037171864846800323801570547997360766390734744675475590606853143548381366807557709926114911809421655512651927120933311921176980636104226712537803860617503513771112526885421559745531324874253428376712621569922089497369090844552580843569825025446521937633827160927820569333235234920963394402899656982891671369955414651780612763683644535601393638919908236147737742775966546864994457888898901382349680484184316377672701259206616347369718545381838334437102546026653236692866716200737436278440887789319425775251630420842960677586665971791586569271672693497863131469603590352215326757307543111675834315032019747669209159336695029046613045584545172762701111815103062476950922424859757146938268036220218066221039137086153722973266874059105630792928553057217234029153102303989695881275991234528608556195821145130769302198801802610230904624253647843816423834506716890692733822797564065165138621116751429889827103776425352915888552154423471073470495565793067041384156562032090907427019569505628504081956690835773954698745655844147884088710235214082861253490277772862747639033761750773785267687747240270572327523871226272481653607888230250474004885500466071255891116552373830627965895187953587289829160180036749280450889146909599291851494105677744649702721363177535897448249612490840103642714806548652335002890238720258818365137471373419226681592519877479467248706844626900983397116040754560027534586880708664975301969614613626611731608259229233604166537667704667706591856629951923747336638252682596551168926321846617412935255152168851269762224278640516136072100166388019005071465170866816008037845809070033393770761663988197180910298893132780596770977376672280113965717226333551720428097021510335965346145592239882782191643036675682787533470813917612478963110)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [25962722369331634527283676212894324,353584626953448140462850116347560532597,233962301535226727747097546726480321142,233962301535226727747025482535372626551,69726994904505182023793107245628114573645396030449278116516043083726702086382807103904737009701329605,546329209269126762632302446688593689638892361587204096438724303561,27748455833808976500777612638624459,289791906777763158809924318839562705613,36348613611995264138558119378983633,2341268976410901087159471533793017685514962,5538029581334500441440580020045948810730649980769727532380546583865914782792686887201641558644293021802388808275595467475,30830530399282434243902862874024661,1607513326817116816081049305043037523398722384944011990,22068687851214777970012095779478234,3763492480381030438511077399261,25962752060549764190503218990455519,4437086614293820216304707607266,40891863459700450500231559374445285,21073691118513079383497832261616700405459287801532468607366910992078441371822498130958253737904126999916430024363150086871782,233962301535207383605547890398465104615,152538011224159364992726946825771756,157130338433474777887761520900474791404150870940398,22068687848796336359231651895089903,186104252075673900227801761947293620976,921570136329438242433468261916099306944085352131808833627187747571,34400779250852296318503275804760820,285804709508811731578673014105018145525,1287211732447286754534100815122849225521768033678695159,244597423456872401069524013058767690488,13070103765463135331502226614322835946057890073998031690490,28559851265248772509883690526350076,30921872737681517483879854822070529824324481022484722605762145268655037181,233962301564937288689856581540302854910,9024327559893448817486802430699192372755724919511063108353,909406092319093013173825889451506012505172833381537280441391701286302896798590220650830987334471957715714,332934946894930164532674389519950816254400453669990413931778572437278433581832,180786691055414826935007816193742936842,34401432941222658986463332766325515,334986145461851585454241032296264899340,22068687892321207279888501615794958,343615579333458902830439810956124035855,109644454175806151381896016725667347305379646061396863521325008793527775389699701795821176395862743825,30830530399281401442425111318010642,108522206243236855642816376481875316316218940889882,374372524097609599218956645104093048530735840594215162702601663124258254489010797881941930028144757792765311888832082757151726363,889054837731340359655772232948947024046461638204103478,898207368608203992120492272769094288991952020373117108958008671263109334557197783518060611265579035237176,252563705030939839641123597313348868993,108524213413721979672592350404514196166714771741619,93547479525077501550490223402885361119782365830108,81210194753626996365201717932502087479013180981852887904189146286159536625089664780369417809204190179,975656959562903070600263699628353824107973259635356642836526079345556780016016982818467836893412386729867200353647697278727261336134147870137343]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 2102492742982949683088451271674256609447481907366760793208342541397425448837893293436055005001755677265830606658053144910636195882186411110040886182447476798454067926461544082608060653249835068209484181562112314608068132312487147863993875137380111871237276530164381320297927809811532271051570346037037346179543370407487532290564790146074842042003913881726988101271083654834625825284127578007342399116563099003232642978137747281455425397759679333373903832601488089138640158149637814862028803404620647412283020412636836489441959622049665600297962379024405855020294905512916535974869802900744940389177206753079448945867212417601800321716126276889359593053619377633003574515803224513691821045848577264192977469079692593895007835926489338999152079101169008691376928412778704218312765420548174582736728551200089558327352065557402753493131427449616748494759711514646896255441980697430088234031052011507435805805014640526171035155462143096633949198755947075823522995307675792581419751716633379673113336025047822252325681982627808562178866731789373235974193709877243562534306840082601092357153449500715751040593695655751412864805690854951122721498072800013486944130174755945758980082809390637750414672884613359352861597461576036749200256266188345910650778610487616231625171721677026189840635307851513427967857714113185714758031441411723127519695866869086024408886339723876965857777840146615177967196277064498508658244343203092989716774253967272638554038058965886520844034380620647387935314485297576295710806310347238773352594218064435618455475310588825019697097998694844502432118865790031891334625174936555867285683519441336920394201835567732316530048287831568952896520497430570396490119961468672523018565158917978002404715985589708020409715021842227848452391316350947227595795239703998572038108059722294705790945227627030108477636647128049977356254347877248806550409212979675068623373177782984280642311871213294554281503671180749459776376601392996715998022064209908881124096798516535765820716674341534007073937930928701829037541443277615492490948957917792150241358186705518663363005183230089607750024828890643974240560353721102015809408049857152600533071558881182866007185429772643380120780222350843337575256168842787089960482860728668780951447791946674468677170740991603250777064478670581305700599114686047294515325113797376464748609290651880606260570817294987208790430650107250630246679180319311392211628561457318417494609416113280185801670069712157802837033798475773840353580239811326516216637491605750768544289989377284173224417016747474524264688049309410532629596917962856708257455250494679417974094732674934167256595043114369792198647329268474451444031330243502767539766061282165276846248198313007221223754920794196334041016991478213339182658343600008616777181265832904410403552243253509470238299394202659422051305326422627979651151047328305013830140289797795115934152482046516324578915378618135990012779613964839830984533257601515669712125370071810600341399643744479579564405529756873444576241107055274197738090915614640176794933820985184076)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [282480259840117746647797676485285157945,244597423605431250855913840532782488680,233962301564917945138836955728106527861,1655299685651887890159782656728240904864029639753342074,180786690887019920381739585985157635195,334986226650931676194527796782742379644,5516518345920857878089835912320,204715715834672573900997509266607873153,30831689114788491792050864470269058,204715715280074227375363577874783804547,353595011656118440685056017081438379140,22717804208451710991607597218667654,571203542257694203558416455434080108255673120330325779891128149464591052769353047935747909188195954302088,348267877170094058631378020885573541002,4679299418175030915550547602915984246830474201745024403496725095737212785402350281669683724619846528715037835,4679299418175030915550547602915984246830474201746028788868121800413886348143574288566323560119949992594087052,4679299418175030915550547602915984246830474201745024403496725095737250898356997970826726865055595700634623117,571203542257694203558416455434080108255673120330203174254971325157792787954613678528069332626013371341966,571203542257694203558416455434080108255673120330203174254971325255796103307538736424230981643432380963983,8511596057678672724342591396481992427344219689521240804418494183656485519789830567982703080217744,4679299418175030915550547602915984246830474201745024403496725096495481680289523890549233816612109188572748946,571203542257694203558416455434080108255673120330301259962474295242857320028254644842911417332815364201619,571203542257694203558416455434080108255673120330325779891128149464590388804451692379769216169525618252948,571203542257694203558416455434080108255673120330203174254971325157787470555783377690108547854500410530965,69726994904503686957814508719980481964803847696572971178116229182689256366620500754150874740733090966,38332820833689853260190085963087742950035244660695239913690377264801691712714551660613080876004914231754593770647,571203542257694203558416455434080108255673120330203174254971325157788800108327426825351027571311874514072,571203542257694203558416455434080108255673120330203174254971325146900428980855290870311131266283781332121,571203542257694203558416455434080108255673120330203174254971325157792787792314770692342088452661932301466,571203542257694203558416455434080108255673120330203174254971325163233982593060337116553112423007850175643,571203542257694203558416455434080108255673120330203174254971325157789464722325319283287479474841746250908,69726994904503686957814508719980481964803847696572971178116229182689094107343671540787483165407157405,571203542257694203558416455434080108255673120330203174254971325163233317979062442240765021290219897461918,3046561925523919564137898632505697074545315491012222381314532578046260817279871983680300129257199020638378544470121618591,571203542257694203558416455434080108255673120330325779891128149464591053012781580886274343670746506697888,4679299418175030915550547602915984246830474201745827921612589426629487161019164065305924775627098753840815265,571203542257694203558416455434080108255673120330325779891128149464589059170787903512464987960156891487394,30411318518869371161751891491104905248303447314019162142364693756458301588123656177933730597891450046701035236225797641575587,2727435647953161917722189108288072576664870941702240734435776223696526824920161449,4199393669582826097960979569837,26936109651122743585088175274859696,244597423575720690355786571704232746268,4679299420636222197724619482163052716140440404298103356672588581078816014349413873180605713553454369381391709,186104252075671479867153090905823681886,40891804034951787901631410705538400,36348603708474949729399737456827752,1219667717602663983895577830777868434021740,25962603507745049890820435007544686,233962301535226727746971428355734248815,29858083918074653525007402957970800,244597423575720689470342842971766300017,5376638963953903486834957940768605431265766952700729682353579681271445394346698677165093800400402594647756681749131795830,233962301564951798161055375507745414520,5376638963953903486834957940768605431265766952700729749756740973922359661497148477898986962309554880611171761170541550970,25962752060549764136460023461879163,334986226650931677965757479436548840828,19983776343622016633375197667468509182659304831,244597423605431251298311434730594540928,244597423605431246723482811881663929729,40891863459700450770427728895450498,8141586158628819130934744450660123121291832237798641999235,69726994904505182023785680267660377551346994577502119270944010729586757690579598978353351932061523335,3169277632975053031883506982281,69726994904505182023785685695745952236369035219505800625381094127306917729573313691969961505790729674,315254382392009685630476080893893740563907325926890958234697331761357755450423952673453016144217625378886644494605781,11107077948026000572277312442585583069119913433,314022468434755028940882679774600795295821345528427109421915716510905031316820605761912671471441808995572830194212320,314022468434755031948452595564310342163735512069302916521977078977067733961012143755340165439336179711243711489875455]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 111499764419624045262769419674116061890304165178653911884816841951685919935363307552364253835684611780720988987774321166777369484647149990421183614059135634103280371619554971734102876310961760436537047577871070839400094284183472864037989357925007978753608714458486760738026745100090086629688208764415913114004738436920457955636490775067266588194450526472923912882876181499537001796155073632469535615669825889089048629293737983966415514433956314307380818788165957338181461660400220158879114345919794795009827214882861659116688688281215528350405443709430956896666402014677996027677593073490239224343331232722156663644120559758205417800071680130470446503575323678306926582797286508842139799235248351756426216340693185732239419003081188392368134216849950980796713947443732735732163897766432041388091757506897548314500325149573800788807468130797953098259105127007977904357813236552699615369415137729230041204728168277179188262122436383897728011168710641804007605473825892960856531960254779041171552811802579304613503186974687798025027461144792401871830215122740665392233098121456402390644533058237391039661468120498228849732012766482453991804067041530213885951744250764284563128870209393522909148497243006716133148568357699807912102720698451338694566156207702902082287442692919582440316558440401569471700377775190522817635949097996255908362722786366251961925872118593713094560927137728838087137837498296737654393700756861024486102296727593084162316645035634260613255134308468237882629941695065511817207309797063814484120978944636669896082855922030277439849897483681013839648136661800633429392147729922408787742492170226134803224993020265937909905020340132304057877793042083611578003258450937163974629605050964975892236993917242140009731994553557392810290797913563453028559915503351979608434612252125816992814322745313195571008368904886154326317043068307168294580652180593240769109009867155831324420464852592957069705038566868185267724012634586838932758463532712187999122778893507299831688240748807066822804642637711405622795019509420780259654463657884767971400777919881500213559791680026104379908169365937372096551243899918191501924614289652240623349470976681472632847470630487150233836651154896608461684941199636964313999157863300836806821747183173337783939560226211637535987864128992442270957015211036754072979874105703439090513386675444736857980239338918079847516559398730996184486435112023518283634600032373612436793438276950367694275281528960018903953493405332731093370539572231288532782136646798516100588448688025201364212507053634681391843573242612929435386279560402322307879775811396351778777687581317813439455026276960590980741549625538090993046018121535845215429904463352404806782362592861769224221096795042741859348889116510377663483787785778539940876864991851024377214363513551056538006527478089335233905418781804880913140107905608260133087582724156537973137274033203644994781229896879171566663662866877850688256262014377485310381091795060180216608192318865723304843960636841543908281963308797027442693641629030012663646301729171474692082582643984498821552)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [3169263123504034410500541161000,8511596057678855227512900423298385931560912424011489168816407559764008507148763882031828216946247,25962603507745050016921226989837898,289791906470754029510015992413751483979,980516218044207988565208047181,36997412993724048609446432386326094,69726994904503686957814508719980481964803847696558004669796304352514172767033535832959391000636268112,4446855936462437481309920534097,36429733279186757736288703329312344,454392716773007529091774081038411474062372053594069339290052600991517567615019844239051503106763783046783616256417418,34400779250852296318503267751665294,2874765256281948949407918106289586020097680,552897732263993728489603716462555171158075838928353052571102914323379376333338350370562616488118517034543209393528480,4529338222706636605861765440795260499226903811590416657661815463901761543951906509705607868581727639994298119332147863230,656357158107653551426190423415960684013110619754132803399154925099675324525475682253548791884054862742779627365834505,656357158107653551426290641525850531452547172757581208131733871104425442111273232914438192445474972943995908558790438,4446988934242293590981405941547,1595389806252153703421801825166832420255186735115378476,26611551472500956390102677898501940,13384332785132586838610353604207433274193737992076876269400647120068165471744694103040854988005175,8511596057678855227512900423298385931560912424011489168816407559926287629706888406366743097876280,109644454175806151381896029390758580199212692097559708129686711338503285666248200848990088891732172601,1782773906576925186282236256058,1069691426925276478632840240955,40888108580345063962347807706891008876431163809871942636454386793200405700093862619422031253034635027912341954364,609280296867267250453648085994884504026638922242402175612067979472880975718694345862244654990144477175613,74375036238680084283892588622422424807939321562793234327645017025498165981288350661487899910244245310,3763492480380742175149576855359,74375036238680084283892588622422424807939321562793234327645017025498165981285932219552860293189181248,609280296867267250453648085994884504026638922242402175612067979472880975718971684328252994645291687845697,74375036238680084283892588622422424807939321562793234327645017025498165981285930153481479844047986498,100895451276674103866909178126223583862846500912373435119307485628218846096602544395326060506793484099,334955385490186763979553240734851144715724093930470954077834336609897723495168924573202008521643882510588526234541892,492563410275764680828669543738389006309727945801024136106320484559576037726094482098360961261036879934404614774955845,334955385490186763979553240734851144715724093930470954077834336609897723495168924573202008521643882510592925354794822,492563410275764680828669413366593761947095414454286772509914906553439441575793254800922285110554809664290691538329415,609280296867267250453648085994884504026638922242402175612067979472880975718724072139223159106921327337288,4991224191936653315716285120470093856986226051009758622614060887841840953087706469332146437094304830843887433,609280296867267250453648085994884504026638922242402175612067979472880975718724072139223159106921058901834,4991224191936653315716285120470093856986226051009758622614060887841840953087787598970561043776000619849031499,492563410275764680828669409292522477159490507487324694416145716333559390240967267192727861507839595411734756807778124,609280296867267250453648085994884504026638922242402175612067979472880975718694339817320282897835544911693,4991224191936653315716285120470093856986226051009758622614060887841840953087787598970561043776000619043725134,334955385490186763979553240734851144715724093930470954077834336609897723495168924573202008521643882510588525966106447,4991224191936653315716285120470093856986226051009758622614060887841840953087787598970561043776000621459644240,28559851261624356414445013590613841,45191318283739038639238790670098258,4991224191936653315716285120470093856986226051009758622614060887841840953087787598964516119403912708963278675,2572472060365366135680887727248132373713291967959733385743920215747451218404329195865938305352314771973788934501132509012,2341300879505531342716954443364465496203093,4460688102808745235149595802857950492928089942,291109219548633835585170917626517246757852640416045175230798915393204370930081018643358492390695140739788806187410682868062592856,157130338433506683903088477199329891199830707314521,656327998529529234232782951753980155183809442468350799530852169668256794616345683385616533122143525886791420529975130,128626952999588363778523494159233509417262179032923,287039593912251325518767197303360416338834492652192966861153369811891227999099741887305770021779639806360967170433869381869084509,29858083932583091850206636682813280,656327998529529234232782951753980155183809442468350791302927207186455736480750101236918881693303700687101479297851233,2743954517935609970520500148099900577511211777478418055805619889893650554055524570231941903534512158708455205778793537378,112496354532402129203304231190930091179697918961329848215576419,23238318483541280446175275881047904752504315751,2902226445225170931660717053682197175836523,45039895208108329922992945573352499276258626506733761193004790933312285243172279702474911479158797100756172808397561396305773,20028078284501796783158196755610343333957836722,1005715116232738595722315517885656958959562340020899980223684289216218840879167064171968742076473665495009,1005715116232775268835091611973293635111343680541482676067413567720290339210351089971924123362352663994342,1921986594145951935965295767297415696195563,2009098880077712182611919666799948358328302,36429673882246341224712476596772848,2744335439307214615851258381086792381767666,8238818232178594576157208722519301807796734689451212637992421697259264744482136817499498189698896990895710206,348932328968190054280144287619586531327]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 848074725428885175113811304846480870694957314753556542076889630352579909311634934539129102436819947335395935565412380271897062809521713683434516187974302521187464491694239036709168061195585491780208357348606108190384203195715713491000634287934797229462524174934360901538212243365376677500700826290583888367355562160831320799679125340869015146094803874590272553565302673603590557066603070615399999268627738395211928808287203130928717067994458213921989411624220210645973490643356263067041711396340978155129673837402637218011656768177621596412046088366840899960832993411713910601193494610259681614784719535695295593757055032035598843800709876102075078218657234506915901924798431911559065743867412135524885666242277631039659301597982819260270035224123600134525777888539531719028939141123559942441579530820188358543265011216809264596370130902175063531956024686891423971572811821635077764929324536899439083836946903183102705876903081972716579996815066303239711007665560744909520472707508623432479507573783143328424556507716906174185209937196977483102396144952067176656034915484216969555969371690916944576746165558079903335659741598624199136674830783910625966063466197399914258388702570187823073989917385718207156764470302284787832664013829776630874943447345032541298174364607765400625936721885281733595236871611783001916253209757248369815608267860652758223597585134130553086107058901236017905687105762084312305361702316427796187413774223881769775765745689704356812121791476912561724270155034853048200725848914252428212407103339936704358777155868964069654768495778669754468800247174517820501138728160335994713150163163696528903476478450343675787842866732969001162418119002993293214301205455843889709991793833075247039070475136048931169029954764422061508659748697987811310135972358530336649858175377841506895088260795851777173102405771660330462186479555276281141226699156267572252115044857466927886284705282829391491442233235558387194720386353457549650274436336398557263046988047835782970942980092328715733270553999339875895802638467781063997711219165283877515464065062626747855287490708224699461497033011674449963615078499689426696849451466219629021217714307998901325756011380397975500911048678503996024417996349018311117653795699380363967764034212995046015796470234031862758022420993264662907427040549066001808069400840351442869501970281570143952648105270162234420852176128624885640630320476723509213316826416896431260151150756472658932496960765158807388467270469178807737637799163654870704747965208333134912051052257976469410054527018590706232831927392457925734600174928939282804001186412938738457751207378732254078705946226477315986379470993042734050084009703333200268771902174962129732591763831316811934441455524148530313231613739495978631923283636187202587792324677533288849518738149566225909602676552026913641006034071518036849353472831881225665227456865769080399028786934570864733154004396619161289011505513277138573817009614473525395891659718645658897467879452094872294782316483992266896797158354951047480346881368212911687404140616575595408437552833240596)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [1486422505625510940827396693403717146353707,80719390784189275507353398628438164860722739839357047643650041670386670766037621820566366265640312231333959147601,66264181898541711237204,67492398958007046934753836560897332580891953566392300515870661803900490090911889358741733935185159123023735922912,122767958524504223110634218491901484247993449709582517117148961085964213974507698263179778085506621666,233962301564951795799655930492403622129,40891863459698679468663288036630774,81850871797710759822896945315560113454752911696124,8656052692076145239731948247483249339450774459603698688363,122767958524504223110634218491901484247993449709582517117148961085964213974473845683863377663989227903,122767958524504223110634218492785150424843378261587675176864761155010238639578822023760077665775755726,22717804208451268557986801947681233,90192046176697575214679487013896476012105922215159144971870674,90195282891102119600575277421038987918325452781204797239960035,2490030020998114413211984234094231793994722768552794070081409349774489673747027189219648506123802973826355537871174822962786197414399]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 9069019162609863882986232797625903534780596872497359908824000342397483726229316544891910907979761566550015583254635992548720252525917717198727353309953368282190905759041564156049139930517579630619568864541511544979443620329878056197142369675977532628300268910210008998255583634786786129211367755478785356272151150971912776576077945917227504576736594323072062580634591223243514951907627935560090293459576796751757471470272901458803083817191549196148255930283107820784966714969285007693526082313152038538258891105937051232499500043154021387427010214168405634459783005064396921155376708150384828562862441008746738060648273000491935123586419770959680168838787874427487362982775698929610364509984852263516123507604888315393493063722732437807022465778227119915438706205105832580857221861616053488857540036567315745312408794869612147626377419941948521977797144069832092757406498887452303957766791005437771102425792828058073488562028488053680700943922072315638328089143116171305938155088806265023039580683690116736439444105658342869508404140694189258432808594449649242391102369696078509136084674108287148983806768470948791421387798767760167012991330905693582710481713056025640818120187888480915551677233087659772913986276382373850960860683850208483093966945998756540400681765357425684626632113899367884526835092696416039099723357865788424142345176522696812551989269494430307913036744537934826520541631992257206547313024572395532095944468692093984390810088911143577454843456877813179075426282030943088184837113012993538357410383173946327510248276794148751510010717130216969029754596095408335450264980663950883416721002887604394950076903322766290577816042468512525161696646713370203623012405988687593490451279343665892584788991597016227852756404452834366613329708384358724457070510391350188416614869035778421246489759160508428669746964768448724366507691676420317463349515566472156436629048552364638987512638805334025730009084666594082765966476803817150907949852305449730911515172119143947778299209683418839613466601284386699127145574649892062426716744428728322569568079639808944385463884112989945672705827277904699770665164984728210296483665347413663058161211716128457297844881248938220349094838753651576513642888600325969834674120349497614277353644078287777052892073373001791045923836755870423618748681631097087904741433230630219583031733992898260428091317750035704653229791811250469953463918104792763371999191607195487796014329183477119198927741773670848733800705400178236840193706728719365295269561822799596466071496054542194696911736825440923336170954955286615150156012449472738951563581792677332481090162474302470722012767074173647818814179440907826591519859096847334077827748238807414518693861994420552445106673326628325167782627122150884103511879789421956811445463391745685848416)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [14986323062073269422684841124499692901366387904001772109026972788813990963680889365705978718298694,25962752094399687247799226938991177,67492398958007046934766078669077659968913591844664821624043347570350023299196651254979294085164371007982450877026,4679299418175030915550547602915984246830474201745024403496725096138626198975901498217326653527517035822686819,122767958524504223110634200397399797518024905129285519098697169782736755381094285588604773394288845621,14986323062073269422684838915698217468453204859059412244161434210119900090787048298840269789438805,122767958524504223110634200397399797516378195221305559483565191692318781756609924399371131170532205493,546372598263712831927605633552774076610211836936829411340528493494,2608864557851391399871092730549031603258666630362436671193058738701885348803355575,122767958524504223110634200397399797494985430723547847360823434220192327596378322529727173828792132571,1005715116232738598209114054874741378672204000673603142860271949731771466024771747387757992593975006045182,9854063961008886508028536793587508875862079525502392499326630709020468596935797357664860754837207520420930559]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 240336232117297428541128735582456927649039594146428694113815205239179576417616875556648391053647532076954069610997774261759776748628277444134320019137940234595363423294644506804526680984995287209561375448163647561566185447285154707177733886782080853505580982715478527575706571544013078768570270071694208230883691312587496163443243196153771982951209173344333910867763870100343618864835564955436499299601338184427197471568697358019305922331572446485738818315229065446267751890529055151937703185724045301722418337941866868395948438336476031495099536692883203353667898136909662087266250607246340964904978941080679040153671735993399982642828069814190083148122482433180121453599094977780534337825389427538861586288295795429315119715581707892367505766577611231739346470317327174282853171501503819176039726156173190108209745299469567220974134393853088270776944885239129236372512932078416753985812323068000798574518615653849767155845094052198507599397923155485742599227154353413066096414411664108971633307220153819399482138197068149274948315991015727321992931874941667163355518088182524827093588793738852622690561456007289589017485347091831211816213629227381592425620711459677108869265551535111351916273279904172026121673313188276455173327437927181524826670073315520349602820828778560350499829081449379400399938805509971323580904651566091626323834343669182035682302974324833161002452553684466730933248217396262973724612987959308187701238121960753677809053070356509624175807908516243964284439879203063025849556664337827889398483282908592249050091971648002795264727465220683735941036660254023010281202098417308247273217745079392105973340983774672928221785455676461744925205102718846691769042336458360819077888713261804534964875650706019142385893743783538231118096676900027929054642315817166614165357278307484042401958936496815371372959804440018419595247503160031357243389824922721348927967885061595576320921349295428260059820973588753588235635077998092677447976721684756023575235516749612693016849666336004156277316293121047582738402787232448496814407791152125940811624855066582776876064407032739566790878972923365703657778614099422955091868278955567014703578007176248661125108151434952647453454839307981062729732208942077527931595381106490819935956786543282444870589827638322665316440382580286484940439745149193694309906112431196527843926932366499982237800026805944106192316548771244694744043718415577923567078078104115501828873616387297382319702739804593064128807405840335452824864239505927232011328806036225507863768705473326761884679942988280300735633587131638893929116496800095624627279123149831834292788602773421861832579041522540248094198940237002776134576373626189984402985993989555054993078036812611515434670301456458643246480101863811101480015576220182394830858378957886)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [12359181533758600569914420111623316561777439782639687345344,5094205383538313027591554200106790507885907317143520952320548561515584469028786689276308116918832913690813456604440143044,45700951176898578521949339276142732245278216427978759368821906743613449598728135746931509022733491427237475195031822102799557,29208918073456638319475421128959175,233962301564917944105729211209777718479,13070103765463135331502226938910752933639117512372444570832,60277676143725831258677351669812271767131654001476479439837668689733840647475460683658019347467987472226107630803,69726994904503686957814508719980481964803847696572971178116229182689094107343671540787483162991240404,42269215117471162128214846781695189,28559851261624356414425221307573464,28559851261624356414445013590385935,15700944274854521820200323359706878728221795616,1307903929471612458239110779218641752739768025715000158220695026432124481253546115448656995680,23773422006842843012329847644470115439185372514,41731730501944507414725148378777018247725912175949388928054691208900177336796267740585207703181683237936740568981019595744613,38332820833690675181481382477979825304509194927322063468900907097815230180681363456396111365446220074559761130854,4697656369089924162230101260298887600761633937366022724089190576357420733540054821844655198756846306647450983,38483200975584658736988989524368516878166799726389586254840739756618605426743552578352838247317434598603253458280,38483200975584658736988989524368516870929462689993024757326597659958623823064861504878200069782966669772473869673,4679299418175131247739426450572565867326988800617192309710226605350291030283643106323303496728695710737868138,4697656369089924162230101260247002793458935683761122627277949834336345011063669671450101320704773994211026283,522115065303202434221434270316426826379015567853805152551047290039518313873465474659856174778568806290426810316465516,35534340886376417371849114812628931660271970966158770484137282882289247570338167557054450883589099193978447958568651007829357,4697656369089924162230101260247010031237683846517216223815870869503678318711614120307183594703104375313769838,4679299420636222197724619482229750770780339671694753200699627576595302236603971193493158809395699722297124207,4679299420636222197724619482259393545625213937483189550740927682573630941016406545037161383477890449731069296,4679299420636222197724619482259400782962129014284684887003948340987343031369448652525437485369654314264536433,4697656369089924162230101260284058071707982965556814918173195100783681242457056026795445603642457869661611378,4697656369089924162230101260284066213560288587102440158364656047343132617580666958195803511490161374681736563,522115065303202434221601156541241632958138762365226007174082443579522376670354751857203400101129131191271349928699252,38483200975587119827938974717278705376117455353442618965986481557462374421980964661114758879047578985938450228597,571203542558132592495681089136659996294764106123782673769911563054345607423738297115376294696217122809206,4697656369089924162230101260232181406036559210746905541196837782131126453026467679253050749951761113617114487,4277166614963834361303246771597097178941056764879844018916593274606190289752525636442102256914307148742396678080739517816,571203542257706451140066653507351285194112930265799782255839066708402797250792325652753182223707553244537,4679299418175131247739426147008318471297559593397166992765408983792114487659284722115132060633006764711847290,35534340886376417537010132666816101728841574820670634160963460478314168081549750455309035449825455702232745810540022527534459,571203542558132592495681089138469026657974421042755613833149120684110873120010382729609333118392137262460,38332820833690675181481381483029743771567920951832044349108346277988820463932892229732505538122816170231236502909,38483200975587119827938974717278772083216364534889336266011505482263357158324531163850598386747692209609224856958,4697656369089924162230101260298877648112050635922506562022537481003696763743729596396593223797612132517913983,4277166614963834361303246604710872363527297269322866379509205251277067715429910727388586080929318427735364456344616805760,4679299420636222197724619482222345504823455754144307315428069834306265167953932766445974306169608619174241665,9318686389029642881836388223280478967820598665241574385026,1595407344271823421087794068708629183072281105015088515,233962301564951795799511799911164978564,28559851261621994870869425868547462,42270492671591704640658542677894535,34401264526974473646414918148334985,34482631928467132635701941041374623,49455591922304007577688642871536056506104072077672231646879197663372167120673636016278262229195580290650939172288,49455591922304007577688642871536056506104072077672231646879197663372167120673636016278252555132656182810231547365,49455591922304007577688642871536056506104072077672231646879197663372167120677623862564532065801179564790056592888,49455591922304007577688642872143229468677232232379343006902038984074235078296115002070760923985658558435794462205,111088616361571842857421309880674280885977661107760889800861183]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1425192692802973571696699099809100376436758422475840610150212301110109319920173733434168304869296936538220981498988775068842873363696154619078057190566981981418489534833437478044774856901542533461780642611654936385354651810438425657731783971102004481590266702485232445953912961511481153601262830867920603591257105383238298492744662548112972844690609911374012898986687271907454602571937313141380495294677710094217942636149031927128863634743032319786146524924945130451612535088203761553280380769027045831618727859969622430093264453511433339284061810330933281610862731101209518246416878758899598747074898001945673738485711058889614061177773420460634864853763065633322261362611993575248427236933458047244952866986091548529055368506007868161683358017156740857827446735524389573724448840170339770861826631377883107214165594720901799564972711040592570752283645057992691582191111791883982502920804531574670201640305478127504922480689519080931488952112001925241969891175569806781113633129049267155514974242388306495859694630593363796900232336210841371918628943899178895533368601675499272574110514569287619851998481643664996624778980999919400978596924663837620616423957113849235862047349277369407332544063735662453277076507903349644782139543989631771225615189612346215521113388952511853740026163093421593223811063345145324774515302054908847988792028082583669336604692894057819176616030004034444872448271432570375967631307454328411374472752689448342377234957833198727790657679195054518592850192757931613795605932716136414988207765135676813372873825729129092234343818761028273526892799110691706151559080221969835898887317944789701956199444829931682331415145135197937842190633174897432106934737558380354339575665226998469959152804532596793485261683223129860983570689031473992028437876235510999097784310248659612890908945330293007464796328361565093021773189060823531407986932304198360601333811644509055279574754134731743900004463052995150044193698273389329102667131415206858548177992670895014985106182400367050596469655283459112604926803633814856339217977228967679889195040559562488021847480942851107456366765016484539255148432206279684493344135215765404302048074893994686323346575071800432465881430557607033154229822074581455969001078450054731806469458145942297024748594825139262965634772844343141635485900358927946007930730428643588262312582671684648892696741812494630286504338555877534071443523313211716178658252963505488622492051501705083656382367431274101194305341679125342973796080410073178124867005918014526134018513613321333126171704328112782813241133034755289932184616835042773515418434840406195508854250843567536311863083998403518134095322957649815220423317095891147874290236419863499989847396610186440917343875358953103195675075763734695051754604706568874231487262013845775047747186478859413802900576797575660055481586314520055799834688134540996970711010362268859459256370274321048168285914432139972800447735522572754846645064147037689407987763907338669860354174187446370425377526558893769919431849)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [303082807244572898360213390717087917630,233962301564937288689874595938543904468,7552976174660364961548448344402592498519480381782005819118,4679299420636222197724619482163052717686539443870626737642158205737528889136180853753713384951990085658715887,334986226591489999765774822905111914247,157130338400843564443795387540773098955725361030930,233962301564951795799655928293380368188,34400779250852296318503270167586624,4679299418175131247729477982229892114485340696807748237772161965764483088881401217056851318389726428526651203,69726994904503686957910850454422088194647831768618072637131781318559911182770498075643553609236457286,96520949827108080018164173671988341132140162050587010246455944415398940098183240809945585456777373517,157130338400843564443726053226871340547427756582739,60127369418428305765218450163377564246792962133907496091828386729971059349843313946110433223479836426370350688085,1604378042972228042581206238733214829042679740347590487,3971523233579271012425745966938,244597423605431250413191978370270144347,38332820833690675181399883630427276204578008976083209532543201619242516004057690614404999954631809699093067966300,4952056379684330959547406395229,38332820833690675181399883630427276201863910988249073563829550823542645464116438770377335769065742055352777680734,571203542257706451138852292752672377256511315528289564839663794987646603763725603192487076413879336675167,38332820833690675181399883630427276204578008976083209532543201619242516004056360980761022965725497413087761901408,103852613432080440331179915476391378495983469710814055214720865,104656082454209935468950896522561959797244571207705451632371554,107669091287195542235592075445701639676973701821048188198561635,106865622265066047097821094399531058375712600324156791780910948,106263020498468925744492858614903122399766774201488244467672933,107869958542727550020155606473832202903005167335948651402995558,106263020498468559744613644381491040300482964342165858567694183,107066489520598054882384625427661621601744065839057254985344872,755685327529770401184192191162868583201889243473769,741799367118491735133898428537475173239683429803882,227080155707886729701939050562216821575304944104738798842691395533274523740011,877088682152739265596494851503406275900321064824697288012935047020,571203542257706451138852292752672377296954527140903614946353459644951164782847489614264233123217838024557,30411147036411500065926920909627638002447318878138702834455062337857448492279334363106952815453317849980018567578414013851502,4679299418175131247729477982229892114816651486338282413640527541411439941900843275737131418482318395255662447,69726994904505182023785680267660202301820228946324409770466771849077954561001660545867818677580179312,8511596057678855227512900423298364538796414666299366427058932110483148731986171788081149346162545,69726994904505182023785680267660202301820228946324409770466804517515380651272509494282265965552052082,32601694535191962521689424226361349659879161144873641763198360766053225750293391714163,571203542257706451139580926982460023205523430185615702701963993993715774143128902934829597890589327730548,1282163103831870947658948821955793633026608637298437238630667923197007175763470197,877088682152739265596494851503404004230831374580477637124019038070,32358860923663746387824491488008391836885811543230026381221733554241144532095176124279,76559549826683000134122317656188892774665072817273340963988258112201397206955937399600274152179738488,106867534963176524258849081666448643828827475662141711594923897,103852613432083728709842130607165251473063356995917722557720442,183035107967281331319539729467415628978591530610547676430324655412631066860277335651886971,69726994904505182023785680267660202301820228946324409770466771849077954560988361771556247397952759676,69726994904505182023785680267660202301820228946324409770466771849077954511470758871975463094900074365,80118163882999174100681512665280780662086113582562353458355977742707128189171286059409313639686598371262207207294,80118163882999174100681512665280780662086113582562352453970606346002317667579216519201880325017491572044555462527,8511596057678855227512900423298364538796414666299366427058932110483148741658168640808541449463680,996783948155094653276139097200819202055698735790401409,656327998529529235054704161551647494717061271134678345136577591565291345901964530685139002042389900792424850031486850,291097320541195611110187948545056208128355410533420874949217394832308387450739517885503033576748030863349959409665862367612872579,60277676143725831258677352167560489232793856776145941873057863939353543965759812220421250612147149667309631678343,285799435537612702230394084892914165640,7358114763638707541842495729326166324502182169515586106128100576179571666512214531096120873324745397173856139,99757478178645828038646971660450570450421823383438,898207368608240666728516737446159518885959683994904394446496311569610915040142120760102072195975118694290,607225934752061474683079905563998521413662692616570539534847158163,13384332785132586838610353604207433273992723610985172214605465566752604558893802804670455252887445,69726994904503686957814508719980481964803847696558004669796304352514172767033535832959391000904705942,8028948911314118386525519375315583318717245336,109644454175806151564399204224570058889341656377574922118220057343832740778960685652331303985949550489,81849801361930595798773918930388716300809611093984,69726994904505182023933914045968615031995353582000597259519928686637754736177916395512258839529498593,109644454175806151564399196082938784390546665657740038694851536410786943976108526627969928429557622762,109644454175806151564399187034694069302866414138188572742268810578409377312828866837631016741170685935,7358114763638707541840009113129296002322997129099934656471035906313620333231296315585919146167883962689628145,7358114763638707541840009113129296002322997129099934656471035906536638686215558545382308969153768689848395772,172635677622665609114512556789151137832531772165452792250674074896536547340419163257943433082102395140067572342771217610659964927]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 144585764158934467124062709331469486867836588900080696501678184373370804859545401294439129040834432871322228704601953957609558811733644359753974159192138285222552488453104144947900707651441453692139472324568107929533326994306677937143233923054991571609035307434016053987762025394630799994938154621809972457565598392951882311279963729458946534081095822042271711329449242731371032030331581295803455596692902280367831063568676862118944208173088157042303903018062887022790878878388036694750668669087099835345599693616421226558709368765072382366287325585816242500956841733067393396932249247324071059110271228204115287110391362739040274608711180220534400494788255240240021431567976954231028691641514673835082748974086103650300117572163975876888861144505210973649022135711469722984320318920977754817643591225142236700849808205673259666338245940052004966650285737630105471790899057049071291199411943312356582753509583168904247936335948197685629147512843899672378187536447476558555432454446280045832868565684820536502531718222267420696932898623234402677211068108227780989451013044772936455010351493695415941180695767785212043614245443872279776040201517442221746450918046494185329605581875221752962665696197174482732788336471579035406802924080586979379627177039770303272168505773083881009123585215747379204910880680656322701034938177435703651176004901653215101069724597446769458603647723922610886049935542830894262427851324262175596068761831702229395967341724617382292907920600010321295501336738301994191947509628280890832152166833233677797197487413999583812750860381431778259034165663343566580163667515007941548487989193065201181280429353008653507621567942286058879941346688404678008373472736647925390245197771336056147556103764225823421958582198895869399727909701281171098305077240563484711372158802720941814821853328318367933456551858806162881572081397380961147930906362059113473473557493341979444826563183934606307360785900807884576954645065398810149818560438126188641657651970446701777533549746397671326347941744882726029287412819110800453017325029245653846017810809108521318442475587111019719146370755663771430177579616722087762878133548185647349388961112710512376889767358178123660508597274166136542734798099823063894442849690306579409275370282206443718252479881074467195289240517704040169021449352583499069157431390286864661343599506990513186083589244942812225292905895801043816214029026682374196979013608486481284204547592945708474060972042328211701766123324927587833792175563015874708073021073928665194536218852738547361937197332901441211889158506363666811463513324429375742400063344197569282732370505228182900906409409069158850488220482294897284687269604098415589791097152312531392213168865747337958130307481194827177907311611543099652409354053453095716274265427797354510332659885635934022489128676215497453693492130279923411840051389500347863666488371848538092874334003374001932110009836934978314413070798111424745472601698246579343536410164441152628857013897507969351799373038404176645419474477151730520051538440715540177704706505286666049333119248248711222788055926742790872136675451217739090692608665191568)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [13384332785132586860888572636071053381697560319603097258577735666309738407656916536664550317074655,4679299418175131247729477982229892114485340696807748237772161965764483088881401217056851318389726429063522541,36997412993724048609442018233657582,13384332785132586860888572636071053382902910978356670235586643527338525947082118634768746433063240,13384332785132586860888572857169580939731988731024594195783361277027942184274081066381780698900871,60277676143728292182753354654330234030855614314732772510721699914525568164590111547277952166557524198203234298367]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 414321006778480656235985014802075287345391001407382641044710195924640194410710043907489195951047205553185183287836678271191540068037786939952319545092297272267855348569045057480255925684210658604215256053634022988529098966888038705010817847680076273505666127068571894478594576296626890477894541100933616353125813906258719269139435008700746495065859116679063496125018351582376542347693728029231653977781945169036511388717257200665830910712648740297532744123344531961568399036162485981688534417050076056642101637958616476076441426354260528251193914392756935987134465489126581532924301319275099901909015264672737848851270943484071687389902094804052388801452805323571659038595341423006822147674867102623419258075912843356076513983591278340772073072214887733929742207065931796568122194612158328740362201064145589397218500564059764256031424902000860984711930996353270205747441501041415172822134420094105015770370910393795996462541375286324529365544902624178103855185684799703445747728244653478626358609397830844379756111505988000027718842209735859421694961849328563087858340564633661773339259183028557436727388465282322438210550298474421186393357017222057040718315866731448380998293563518867094826313200085275838074586575286964387678474383128325196743288005009656774243736239189266965009856244086928545549899190095034061661486171191645079869073147114764063489334986439356095414943044029391461404925829205325860553435866588943189003693066411962561167381834150923136628712448012415154034065311810280176329309580646133816105365129446808961001531759534237162222552203233182196958041069488822910012327261820491083792707619501715896144943962613514997508837827461793178917175056381758097544487554764273057677529384845149076069623724966351135744582120578580571653632343463397939385415186189094939304041862426089831139589069091190887747067752906249765726317498864918990277446299546259268866728577499957906163935584313443271264024755229122856021975458235599221444605239995339583143772156297431333247740123514056737571606510700864755572770237325840073855929472881473204822835034569704628440789159814015291836479738825290525450862288806617208722923647091391843518475179849461621924149074270576972311586125393531215307246388607670135464150174699566139490428563454435201853836391393586604251015527729987367626202655447530301839441108722515854805727265313606043937867628987058856196362130600597977521880266464379451407096461920533217414981831242180479335352628809261161498337108886166556408195588294891970498048275374071263620514263808807743487227817791755632909904744006402582352893355148764207591087591943230961620189055953678032033197227775976857643842593071849580671913213896914449930024268414925088530171482624685523628863839405429574042597757094210498382165633408784)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [1633829685685130232042062089364142258508002968701549958322477498328825489215679988438000577123,22942267015099160023377935985925461274742148617771289894938675068997859477518289012957404249839103115861743467754523933233903305123539657,74648442579277960774439169495313814210223722229931843515782007744945247992121427952262488190999440119,330042799737249488999394041,2703812178204326575246585277179,74648442579277960774439151402358159113373591214569611533110676042553273011540213531092292820755655581,42593822820947485648512517830519711,611520588555670265895805795945897378509062040254237303506138700495192575033060097095623144957304549518244,74648442579277961138711846912168191879660234534561238381143801118101622424931755424177895320833862569,611520041609481727777164125522541154988243747141770471952609061193433963516387070744754744766756814957559,74648442579277960774439151400812127457215703243897173759456480875850129246420361548643195707361176569,6694479346007177087212147344236716138202728138986892733439]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 46134332797130818549689424469563429898133239009682968887047859803730295854386341532969179969373973034590518582707503558210122574143520862795471536752176943577129657007365780793126805574245276331644450499103845806797334769560255609206662735020610994499798802872081949635615263360792056066148059180745879950873624487637571016485936688690443416796336288233683248177748657676348215129183952207758813343656554039274980401649792574289584569559401120904093881950677404136338048892688569184533871327184576943329718401076479442517040899841893305668358860532565891610980150310614896741339521191984822495479004285631188083907289916165358890160768640197742467441499743162442902593762764234926326449015442984330327169435529043061934873889411106687397484395048461691574878598186831228428735687650926111641588341874614297591621614381382098594529678247057942268320123423509170423343560289397781167764070204608047780577973367200841253129559054742926682878518607911333622431295387872108696634912574262390878540459439812154837783282238603077984965941483247508586861878384418122199987814547320409677884984961313530515750280993069554765850042644601221112927331507037176131712212625096329273964659445361722449035408795795312057774400226355377772874762181411812208276501944449682016041991246294006016169304157532718063259539260017596819242921433907836892355614714181506701075619802894493848780267487573017767479098893189936085760513801035057106035977962998652884832305314488301234357061186353092479044333698771571141249076415086318885434973290547528570215958605254013317816648791402500844604210730927647356151549546693582717252266028180918292643662078533722421864083984083356381270631209046056895276153677861701584344007642548242740788799909953120852924442892799481133948858530027135359964439937585730214794187733277321392249422465503317819752387160066045439193370641565151931329979625541303109363444815320235858609465510211985926608754352853249075234637921193174611514130692065288878153705077243997802321788576935383902794748096788406153196854782848486293395300679719161690827422639749832012633363086291760141147108446350932306033934930150018616427204717009503772543609647605476611222713388224914026975881940939542416345488343743420382407696288143452720960487395768975546730929462681929140453209279647322647169397263313940394545219067943999353917158968730249454079139954761706725495152799481614001785969771829757241713746496291426916745291133249918066763805767248614626722480150254318994521236911729679727034531022316871943614073822674245784195360485999905256342430600136265663659994374598988889373383786612339630883188776053572400460853336333947618843737214316322095836114863557112003055042567016303443470989351788845897844943348205487527968721921785476981802166178258615456887444497092141872874105980921784205053725)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [299840168737747357309644077,38332820833690675181412114798589383598673573468689160561239000367919432078122158243956924493364154207841659497776,69726994904505182023785680267660377551346994577502119270944010729586757720294995624480937044191849777,571203542257706451138852292752673812900634579578897361067573335896774719244656604155747836279215020420402,69726994904505182023785680267660377551346994577502119270944010729586757690568718645976820267341688116,35039012907808699664033581674545077757398215920807082790415778801647216206523955430831021026586787983282985635612338530921781,571203542257706451138852292752673812900634579578897361067573335896774719163526971786065526671336901029174,38332820833690675181408040727304595993766606506611066792048780487868097252134550049533321778149901651906928946487,69726994904505182023785680267660377551346994577502119270944010729586757690562673721604727958409424184,571203542257706451138852292752673812900634579578897361067573335896774719244656610200672208367125100866873,8511596057678855227512900423298385931560912424011489168816407559764008509569271888451891460418874,8511596057678855227512900423298385931560912424011489168816407559764008507150829953412274405354811,38332820833690675181399883630427372546310131514657400273842673809088437442634376180745355122099563732188048502076,8511596057678855227512900423298385931560912424011489168816407559764008507148763882031825264160061,571203542257706451138852292752673812900634579578897361067573335896774719244656610200672208367127516785982,69726994904505182023785680267660377561221227174011389098600983927134585213550855303928733653339843904,2384782972653897370262386159115259268743469751561974543914914722004429241358690555927616134371805213506487651345981033194932049915207,19105719082066425995351237307188343484891700360124442498902670523043523913,281816538684227137607647391347250867531,1306811905006323084240662708046551749930316,27436395176855381370643311594237521445172844460041242201667524882209981071450203898334765780200101915131046393304999325183311,2297891170954205177217217211728,3654448565618719865005741813073,850760609235629905956892770550691661232835918635035326595471617365,28559851261624356414425208422182233,571203542257706451138852292752672377296954527140903614946353459644951164782817779053321383996620259044699,8511596057678855227512900423298364538796414666299366427058932110483148745284946099652428973583708,571203542257706451140066705392158587824961727765988538652607341508941740731867491787169599286020824739167,15745153735370926483165619799890099252045655394,69726994904505182023785680267660202301820228946324409770466771849077954580795401071956758489251032421,138078713597985306398738552010907777764972903005822298807974893761691819472185071044218642017925836136,1508732997163863097923444534693267451703691783807184233,165507709651093318032273053469594234219,41731730501944507414718420941792850522120146730980257440861904128923804838105636257682114220950762486314132195148195816385904,138078713597985306398738558343287657935638652889943067893004966853512841828471417311154422436549733745,35534330794535926909638875932625392010338900483214169218560308439504718232210489324277799320533560045733274506686299962977652,571203542257706451138852292752673812900634579578897361067573335896774721272897564520914878680538292530549,14808636787196887631603854861369389037431205239,571203542257706451138852292752673812900634579578897361067573335902220568696146924555552875070975358643577,244597424645315391850912364735225048442,244597423605445758850868602078216367483,12506265188183129950561015759279833491386017931776851619222,40891863459698679828973265371278743,8511596057678855227537327304865283276252627239211785372546526907888296659861554277111828662300131,299840464750482204119576037,29089035098831002868023090293562095929255893732979903622343367948865526753632989272070161250630299550498319835113439845527015,35534330794535926909638875933226207630378287885602814090031565238625944766650874753514290846779559579814176627676990417251817,19262640425304667556991217314786192038027347763085833083100182449554362485195464456183345201500278989914542122261096406522167001106984427,30831689188533410014848156450598380,10705337823499795370139760834711918791802400239,38332820833690675181513970079458075761387131160734720077363925173496654107215487968266116603717393234921579982335]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 43019797666847970936189928156807386491003623555768417579718764686997755513044891657237960410359632238931384723773329282856094694566674362427206705271744484777398348032122988263612759553033531823094595516356943409026962363977726010255944453875670592900611323671576309583408834454679959967896700996564224019383251333428931790994695172579707000956420844446676016996121483349174209752430587541024897820442774335552544315612210618287837209874929414782328439701804980861959944895340625209532534615982670847041339840998514875372050426243083528860286537775322378317672709304779432837349139392029115455090527485352308463467001526366138941917520053726912140165924243880957551252235719985873799304377715327165098179292038239303780914892792204828621063928840409592953953605976848211159813403702715304350725967995474615418969793322259792880081864331081152941492432102402627370709772008524013862475521747262799795063964454747176195768998128498542131502326488107010675513868851122442014386004875259562269582542175716496702103529408588014323697660885347250642055200035650004961233700793145701782929708013327138764041832441982219036473940592591832669051696825306278292737199627036864294670531619375911635317542750536519741121818794852552221987747126239695078133096364761646896401200836700496998846749946013913982914110674210190544363399793272605301831279499600302466463489235491741832854304192020443756654596066646209368277556281258642534994837410088855762574117583386815879711921216686829294719091235297649502445359134179402992432077894241568403308282221347928089843671481859032855062561149048325052611395653044814553326826586398742218295360399014364912854565363088520890819269698144704744750895454596542414466360043572808205689602794269961505543787748770428497497540279564124529375141435468712775521326280868531168472552439141859806407161935145072529914683790571114507332622377297082887665400969213563979123649393049711363171062929240337886692493628668674407974778392202655934179018140568032213660068559234572750079637392391869776019337488795672544680974711132078767642461577306740036709985271073214739553066804261788509304038015688655589580802574261870358679759836334786332306769593094556225702923667741241412852637333881391191508200366690816305523203859632001061516454371184966806968098732879416271383287002297052591706655314558689223798552635750597378773253952601480635521320969715146232994318419517543243103848942083101742688682414056504475774049865600969612208749307422543212439390856419832898834167033126306994055724275541968207841387948467125461984161811699797433470734861310946455372949852842143128092402309037418989577090211989404169339931138612913501563069465318330230690123051096014610335029082612910759273780537530322952109208602806070749138909594473894045257288897562814320704587748643775999025759856916327489313042815789376336319020239162981843607381766561568366281663485756372939323381426090140616139189286590213698717367179242874351540598530955911118767186344232958003241590417947960697104206574911587147059024)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [571203542257706451138852396505100530239717040952707672338491908481837782012974967002669137923065465908855,69726994904505182023785680267660377551346994577502119270944010729586757967883003481556992025090436743,8511596057678855227519234790921952620717694272804177886944453472784290297551872637318008741670571,38483200975584658736988989523822037492563154851159068362228847115836301329384978665977063694751866981889073065660,571203542257706451141523907176292231928366466652421074136324771211770828500510234210136569076669401378493,148890899073123130838171497722517925569,80118163882999174201013691595660094569953768449057415177804881782872478742352557201124091227522054472632316833474,18824175879755517186165341242535620,466895132277761221217749327761935393662602660804565108931803285931165827014714812604639599598501102519892436499841350422556544002408059998020483187584717,73927291370647132712851892823771977016121036871717054269796083,8511596061658230350306879294840108600794389695928465347253998757020312900953024717306181391068954,63734730825571374694206670093229096967992088520848168080295547614556652987089644942946237674945875725420096237343,1310985411994691956722069113837708358611769093293705507413207134552851764621623829893490352682013811807569295079454052729405120199520950654447392,522114914923080701494941041403732944516655275260780061788653644226268430090343905405160196512299617407862438350663457,27018546640057439409997312358264612,19105719082066425995366203449463825734691019382581879725730592355302616869,66692171116684922386783635362690333341736643175319798485724968,55317554208909956405450771635003905492675610936499743648349474158198272185241382855427648474669876420960015462254,620619930414066899525805527884876303594514202049512006567160688260716844737534248197622347918516763785366523579838326,55317554208909956405450771633850408777211022782126515384484620464205835837329707968101356977494420468923367534482,6752631129017028236633395568158442883984002815894197018683725699117502617203870881257089812675380116564586387,16855311718504065722502263876732955460423132840906437020564589732779272526138234996828168379281300,689911107585668202033716059986488070297335732499754868574446492059700933076101335704710399303455013449621,4199373111202884625542819262358,4199313873395001650944229486487,29858083936209868984800147666284440,4679299420636222197724619482155642022429252146398230315874320432234449259881531908369403895084958046971080601,379282642461130553093367189374968379369114363778387390533635305561385223607373582611489008088388324573004931472142234,46299150691055975719405174484249069747206343234666429508549485273125489830143341115568020762342171488452463407003,285799435537611493009426565084386635677,5659072544369659113834316567971488448484363881823657130394720136465582704378486253767751189894475818318494566114077552543,36774836781736527150140028494167878783675323671975946859590752713146740640,379111964865851286549142397426639243051078115925440184328102597289796505793096163225213436893311461020748516895207971758469656481,2351396536292073676390529457371361332767010223991356397907123434949181714729896605830196097255246180242585692459935342985182210797474,2800569703991596682541251951406916112034208623588176768730548010373087904953685938889467778577840276038485586847524099952991522631587,2816220124302290610656028342634238659309187497259671451462213170153370059681148836,30411923733684547780959325275711505938592172652932322952398304024267962912509410548149019068051249277933361966773248007974821,603511893926,612638633895,621851243107684067110991790023339547546508113728503686372666164741158068870406543862027080999042893056870259687010216,69726994937104223029713972373206159244182882628432337500656004582933766958712925964887791833048002473,334986226650931673685770582950122532778,1536643414204466131293324433031608509478167883256747843503811899611832527457092486127692338362486383682395992445442298730569536501346752885010348,164834007945135733327088342015156826029,826535536858514257382654112380210360715081836311354296450733110036957760376652255823157581576043392774065,86047119859259160998998138858967481422672258087557043696342940355385086125970602443517877,2003742103181231245600728031878654002114487,571203542257706451138852396505100530131873963274990470747739538195394144617416423840775580838924327694274,571203542257706451138852396505100530131870672265875828335655228257029029916406458369044313679197630476227,571203542558132595479802862528293389775162000078822682698040257191158685146738072038810237033875717074884,561516921119455020817289756500377873082392003479748452235606424339980345076041889844562044656678299936588692321316805,561516921119455020817289756500377265998363182939413789903760541990322019323904686050961653465300256528999565693661126,571203542558132592495681267022256866023241767550279981945213065434733939295851058756512622540878573055943,571203542257706451141402371763241729219572806216118821088621514941755675068057335052776852067017675616200,571203542558132595480045718418039091740995820352966204393223139888793474776073225305094641118550469750729,571203542558132595479924301612274983674063353983789734461557989461352716055994987029485959600725144219594,571203542257722748921729251101851924433952659535836574460345337668410320892966397212827878869442135961547,571203542257706451141280940136090198776164034620741627632819849357391764444976934254866150376585058955212,690804753951374404365448407203736588362207722762184632606797200544624222891950443993706665736582474849424001634250701,620620080794188634713222840923832811401932400437054680402600444427977651955564061841894301130416354891856813140062158,21073691118513079383497832261616777824762388997211740591248683330709664317573423690274680450991541737553512616831039291109327,522114914923060541605010716384317972872857292071121743433935892043925135750149120348636452846887147877207826944339920,522114914923060541605010716384317790718001347935782585788118909789674137602300515465582409303670189639988378844901329,561516921119455020817289756499880549845982216837593069987459603499879888925244542127121580679785140439576158945783762,5659072544369659131761298283053318831653609118935047343978503240550675571241150679002298352333624925471043584316770725843,46359122283476247607388555534772751199772175699525563761819650524395121093464383296917250347929901240175876713486398630506452,522114914923060541605010716384317912164454410017088280491760418451371387484873765083977423693221074803608640978792405,522114914923060541605010716379841881590313268156384129099751949016709610695432560435113183684273097831076944979013590,620620080794188634713356372708640288007841335759004892980157592652455046414460386837732991486088526169144831204503511,75759268849373400954552964923812398115916640568410103451241748996328097547071975093227364980546300253930875105240,620619930414066899525805527884876425078018923435364567195836992040613885934285511139016991994239615642567497041948633,5084119701865993295570721512848038390883280122098637889808815146491142822581588016304240860019601241875392042940674191322,4599946617810575530535237685247023950954468369266773206255093029457083410099704310676400317494322879599471559507309604827,522114914923080701494941041409700641198716770831305486184084840089604779287155925459340205743592976234053800711794652,20716744867737370224397956175080380490887956033951262012694692605990754188618890227918890493798804460747849132757015045412304712957538269,38332820833690675181436559230851773057647612280632955548158443365466040464978686458015609078397362250858763497438,571203542524757795059416861689448475721511916035401225973588004612384180336140361772605475567195677372384,69726994904505182023852392796090616056542807518966418981911944166550034260077062271667669199461920742,31403870935208533053751075433892931057266505997899607233213830922632974353601668198208488017973639886296301472165521772359676,141430461441796299194101546021431767198060863692267916417710312793646081778480959879035752847396633344381659043400024108521679741793054339071]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 197626359018562994593647094122155797516185437568312835845720506977675114175744283797893265214492901823045339477154062787300860376328578765569131070441479346175971609957711046659279835702159289841443778343527119935191320835865515025665838733907555121895469373907188585693725962696509780824674250825952364768024163988019881011182950059172656408193107087310571521447806155985624699871235507928398096698035052239817092986812758662803674867540443518681755229150558402455684038112221222335641323277326782626414289167531070440680890451014180332306597279370614228922384160711687464986428257659990676648310642427859416519457938945700571999625294470583443759107596072525204144419746864363928614665941490501404809274070563927326825679919114906221019736700857735148129509692537405397207005441722798683161783582329894927452440894059146899982248971671547786647131282353464031031545492559725237104416469143379857975796729895679817940335994986646970779259340697860466222616046278673408380543880833307708052888856613191252036667011721085093524953836018369077232332165431024339485489251373567907206209178677660675236877732490801242841168084439227692650755888637079884320845726442028922147747864161611352232828073072121541391039222682593302922598329912425840806623709248327759673492816208415794211361089305924021883154801430384973480026679054844374612741452959404438028057303375737539879175337251646582254834753791680191164831383398340514863036993984062348119297717031290494545167791309640849518670321638878335292698442855106800103175301686064101184080225904738685215292486798712398972239581501755556291078286648911373567510349354053622268067411039823281412700836707950667094016950246499956310110039242342589184730466142161217929470032244361755022804652505718766758852873415897360282173458963103432633027216577284117979397930577309963846967959004532737466277983570440859215629255360098252347738906685273503724880045059806546611158105288085442071024057139573268451314745516748826748853296360208095052499734887323489968035440355148144133714344106644991511492013035758764020614125866472222572304408237913738640611517038869702707070824594086873166091540411898650793846673076665341324283480636120975826631105994002026011684960488087108564858570757589797024764537995505174557133406950094443996460981528941527644550484489360436955924338886030773823708323341630363648835504907947074832677300305109136015644415572479131937695697714874463724749038311816855323736479047084443645441828146019403580632583893894995851664004809760915970387503585295238323093216951202101418121952555564697881646406766139375437358815130103102802967264700143051510792445915046917342122421199468430663081416521442201334345302027899114440150412265607422703989503771104274022795353345072464772960748027868679101459544919518181120009153675511010540576557958256922613463846070037251614496132980171790462159316733371560427363742654879521607351679906099977635395672399125978635991792936739172241161933080850337304836087360568714587576539020068390734792874165484932540773701400919713711290000655502463069828917018921198918468516549232109020687772612067141166082124841433191816605122199767364057028160901745211292173917009315686369898535352317885)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [1282202003289150610551210326844008747177207334844329010654488851353907255367020582,571203542257706451139398801785574326735221717464427983217987543339035887289916084673678841778776462962964,4679299418175131247733954984234835578326124545975702581562309981135991267697593561769483529987726616664584469,9547158016656833319026779992408,343794429332117706126204222860122921514741712123580101767180127999025647563186,189005172988546961290934846549933187980847581056830221897155446599387328343075001655734707,31403870935196959362486569525617297127424853709892846082884133979476955522925914835300033826677124910355023950407368915923422,339095620627044686098988103744035080722950006670240770855716450688478540847781324533626640973469907266853011770055025644738034693368199801198986770768746305962234720766,123168349230970940578480052730081791]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 5159281152307417227603945216914193765871019861902686242630533486652313993474645077461486098272912101543672252781043280109574707447513820405740925655729763991724321181112339181080999396773492387038952279472619630780650867469820848746999159570988918721905505606668792604133092672914469719745538794796155198404492136962124894111858429687798685493378469935687214860914273232531565336462280851367943540245871300101608220410586300015281057236018213225926007721904505311643462334841733536819255825540038692408651988551333828527093973931036400800848636404746084036439443901444536592673393149198989956447343602151687742869326787064666404425200050779468411376422039050117471139162804041571742553188279631687438586288812445479943786169804328636538110002758414355659985939566079739741157089241097550326858063057704371946668347940524039259338694383787495356418021974768857152780886416139569892311661396267142502988829743633984619288645736668999893003835790108466429603960808427257177920718416235005330298688804389249219670625420429249260802035665830088665913537255704777370887026488321504159538486136269129420025178213914469324918654125064942696519183978699578173707093429783956652609769263565835232145007349347251403269880311322502481054671982484024234110396299692738019949118348805437749560360908579580819544211754090749524102034352787756162073817365677789692455242770238159429034600895844250210188879827047352276331980080665079384281635891584432753878609633108678702496522758346856774958545445917684271130030578338476410278892339005452236495691579620067904931760738046871834435601845147911001248385434604090306342228913017155354573478772901228820155110842254882033745930385023453814137457296729011135200546198691790639910061948928038044755792519641547215630461034495904142450134025853062195353502390470653063914653265501444426151274282990388260044115575174923866799231165062958687183641366791750977548223116359676091159705251723121172053579929443156010969966623060840719853995257972406401019532174238001500296024559218575670662992773659715414834326336972989324514863057815243155992672039865572002190248064729936969474426076361877712993637133299771745162437474742871019757270853495973868495979687687224166857630563766974092533704631740373216564825471542200345351797742765790477922349742199240304031813372291531198635554451923316826376378533173360314580129515451148577047138393290816467694622453122285280758685642153112807112462663804157551900792540517989864958730458440654707561427796958798845893861334201075626735077761904125122513422760154971207866905697228050060657442824473318357998456429433463704662760070035950044358331735240193905534131791092865267069306380007082926455294504615008819476212528679951905535093693529423743797)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [69726994904505182023852392794655012364971837623971855466950908065092739603278299478637385866278974396,23139531379718765477455854435712299335982885248875341263140348363057245038700140976993216076328769068340896124648597932323784,334986145461866095073085847430458258388,6770979117944948808726282256774726954357838131824492664463054558350896270660284704350054763649798079716111318,571203542257706451139398801773813861293849293815577439985262106489083104153274417262971116860560669520888,1053711998972627885378503932506862597527874999836619770,27436395176855381370643302023480168323219497804799437347674147697444271391502529949673669107372686412513611731495386609726463]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 359848395394269113401964373753546316027736271217391935146824656441630749430209498049755031116940287013305751521088889259897848117678466721865716003413875505576730118378458506397119541130916817425145519489341850728103348041870519384391319000496282425305292523798160678431357677695257745769995305235795143686123272156077467883304821026432442120019454194867829921662124076789521513656016640891880209545079424472205238507730035155015685325494845181746824486636322084270384874428615065250888833726932589166480851828680817628506022259537275002768974582322656919569995457560878959426115915781888782988885018213715334831556237799971384035462819321009961238792940260330074796172028101075815847022654052784750364383768534162202514691920949699391754333749719809570436476320593389801584757563951425406148154154303819745868510546910664218896735985564447837886526656892162916171305739522717424571676633979715545690315648891364992338533359177661890146732439061151633509311599777348345180478199679386135744365470732464474023678778780927868663228853199273325685146067322583469040458329875521235727495032795030818682208063719211385242675822027741770158541353592529234779334969554518786837207854614400344094082317374735677674686408114423433831176226178786164336653951610685996352634944740595111061187945812126879079892326383506895947392987391343811186382139439694206035538751696170684721304910545951162962060913867967823216667755039822029155811607582608295324078371761158510282468740519127220545863258912920398687351447652306055721265415353980010556198528454221279447471601788036804642238712284288151909589219621227253407150600776026745894075763694063426855268439367994686866414157685082219530628687997859186697221994273438995097919254092029804822838285232974178068122718574799438983077504623057740163298358382439239892270187056492626749470437056764258563379818316869167025001690369132447239147464242750356382240646149972336724576549966231663586013724070483434106944602546113667624619338225433775758318057823193160039746889524315402057407496378269203336842462957447236106539815468284742628006590914132132325073001294381726351764023137576204288754814997844950827608007144284191697021275673090469575068508512205354548288276122684507066000744865539158347943061502753187744114577163189573873757039446279864244555143806634532125607673801186589748166420409601589893684630693677674217171192758314677169546836859390479420183192641482024726025655666353002808531511764118422932177579341451967148535448782775666542655130705022627311625917410301157678189627062937710981361376483569730042527072318101086169430985611322080925130468861451303595886444052559268673796666018469036399834554002235108416256208560527471056885282478679034744775424723233422673966875361301236)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [8511596057678855227521044042316285689083476272457501888055530769664641064849323220842358407017647,1219691643706588112380994861253014789600435,1039013190634625882265752446571812217562400826348259110779377541051598013049298346871938462920,11374735894397386297235991329865087251144684751,2572472061417513197083711012809408494087709817620588972617297938399121712916690691156599094206206020987367129138499531993,4679299420636222197724618875071613201888917484066384433524662106482312056087931616213228994507790912273364187,172635677622682856211004492585981802064933058765924565550777817456544702637881489264193806836619993226472321581621766352992842987,343798406881518460597170639333697784460076097867412885214280838699460558173474,2572472061417513197083709911355525648843952883624874013614873470357425118374858443618826823662582155896641154048331986218,4679299420636222197724619482222345504823267029579717518197162422244649266036367274209601997641941360125785390,249128116522294092308358659108199267961414966461571983098564631663277956713830900460701106877500781148329162180187481993686136116,100622044936076227376362615347833881192177354733511783564754264302417601971711084885660423763888551237,69726994904505182023926507875385912628152128772201643135288719925977929741686896148387496467552646608,69726994904505182023852392796090616056542807518966418981911944166550034260052883017405613667585734098,656327998529529235054704161551647494717061271134678345135573206193891352712617358702441649594855817969534169178551763,571203542458008200186888406795025876354173597122597325691983611175639359716011571048154798913462135272916,571203542558132592495681089130327395316070818652127724105752005887994294419132303361820043778541872068053,38332820851612187668468503402614472641610695553775952056136579690339779816358769718956361432766969350988895466966,38332820851612187868717288020199792866143980507171462800140128661275976998893920452289460724702020915641591117278,1039013190634625882264758352453413639989796712194746878303092298642972163103835446904088540657,9266305612142146633729215700657994903723781425374871322811386835383810089599561425510680161115178916894586356,69726994904508166145707309298085982623578450037014228406648391540013216740964441639608408629636609528,4679299418175331508761676003491187668192089401801698300262129642493187540283409060482006240460256337134204411,63734730825568913770142909714821834409372975992550597808524197387649228179217991488122902467580124735646787024383]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 98830805488110159981105549425762028405074318323648845985529007648422587066454145283813909299767210843091000022007334350162789212841936128649506253167281294084840376725469300645737652106131569999318588987708173782399345855640143856940029164900302561476504218820690754411073471221279829965710887885393069395918420868142897653049521160200893482475207076099033843729119300149490448383525321869452163113584666666848725221349548677999731933039206863124752861248355448612362092488366213467797582495362700863550836258179193895500688137499031384030176370753901970776255709762205483957595183138460958105109650658008022200825137752000439918743521452218938603290957936894863571745987916352940385047077492774433451101940589691313015638883690969706923113231412743583037638758455714236437911536210897392987504233483792915343168812747108059969346125538672207194882847317889926670177435730482662226075000634052756251990836401022306116771839163236594421215267345704020915748074214675940179213479346838723825103637837595436980866000890700226891034427072326830033553143849326924827689242210247756406623700202856579087905349062999118885832647408719590679150325878988891312486927333216743335316263612430184299562431741746411753121828884462571366070159436886194164685597757519337466816541040706592428069144105024358120299526670298966562840742631923120705517602245557108496250734923252436774870120202844070626307263771683387402438245461830515780124362971965212424512148622826239874965546985884118653995558140230306271375105874209820225731077599122707313522998270882739421062443487836795497424710980539733072086338375526368131374647544358680282698681870639525455305678915148466331542786274670079216032595009909582226628804579347618511271369321842367783037158493425325750152333935730549702629800692718156805253693332516812342695400010134773977331481042465014990712364314625634884792327948565401893428159604220242804850256174161747281648696980982218259010889215390426250399378718019529790640755029459113812362184341938440517463654016774998480040923103857688996912318580769943339977129127909376708908632840207336894687805378896754023227057389534965023961944539270042946864791560342748643898345907935026901172553112894043239225626951338443276731986198791455194600376540778523741375882418198335341274006194886906759690737780286930134836714120448035826675223746573620623452549737940261795757776604274579788213181349621585207329082400570585050463598294298223956626485675242995716062387453087565662429086919838673242156974488095791991699789795466407867448153029142561040941983380333947861178526834402246784930878938268392080707021815192977579863701264240216982047747014151997411740333834963188267310696695485074428695213161149800009288234098016990163751081671292663847523440685446886317784126335953681964641549654919706015562526476250109628398880544155521045947111616819918562688268859581308072107836469326208866535475853632670233032297963020128367706245830313740868610866264945226537021910013207551937800)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [126832664872390854768647259820973344725316981469085312292857946611686805483950078915884983]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 440 s19 13824 (Replay.Compact.unpack 440 13824 2581757152717048844109629576962011186908620779287651014177481488967869966148780593395119312388593488002675943440838350040377390452629860980108903278401651552178688475450313636619600334127222578971095161390328156035949014910528098462806411729747182462885958700569177170254149864758898472010122028634498115894616357544448057926952150284761127228767491750641974112870236836565767609712291739803343198059116159022458223306568608513781240900786313481630734680995760435795277207590615204237426662446703235769732923462023473941348833556616931188542701930048283044263185348724233399946664357916022218419366435405335947065214661029137890973267732431020798145672986730997759797267795450176455270282007504695687438588678695238307951848108943850311843847512699981940719846892770657950999975296608505878060805360094319346012359354765336298017426969838527213540830937922520765339155255392784137778404839329458412064853771591224281728924971523933323742871607749929131613740098599193227297057709674467111475213893331365809969150108379500860427489690252488642884158050964556975550954061437252263746743453138043234884837567944898377599052024449289851648631735434894572096837178225412655545830944502145349498286767166329235177839343779804796254429969210848456316354194029775267714798850080097071440638053222300526645546791338822014408396690733326152737185023211479378401011285561197884129917621394096437997766213959496271836374950662556336289702613421679681495316036614319999784989406017046032810851434992423069392520136097322128717359941308002600369720870466271387617874897225529221868245203543128318955153596221691723747248516830753150509414901449515617756955973574364933272837513816382052674015210992281878742715083141591350483927136941730644527867675119066375548308925356202713988241279214215542843709300687334992497591774114600262063215074292522429417611489386277236109300301029751310662958465908975041517294076455993270993391870362276685168517980967267956041750760094951882650521846652170070009950272583531306115329750716631304701553411259422364117927847695622577972525303125086662044031053655342602292890678636613858578673051508196462707399299013347489885482125394075559422033702774513986626290491247037241936048804393229756235997537841349982283289942771506831690755027781136276680563303347302323557850271039977304860704611128241454564570073875179301954475265949389044251073472774269764751085541505025462984829784584595272945155730)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 61516314497028527207457439208042123683213071049137661683348384966828317999112 := by
  have h := step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))))) 14263
  rw [show get s20 14263 = 61516314497028527207457439208042123683213071049137661683348384966828317999112 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 61516314497028527207457439208042123683213071049137661683348384966828317999112)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b12 : f 12 = true)
    (b13 : f 13 = true)
    (b22 : f 22 = true)
    (b38 : f 38 = true)
    (b39 : f 39 = true)
    (b48 : f 48 = true)
    (b49 : f 49 = true)
    (b56 : f 56 = true)
    (b60 : f 60 = false)
    (b61 : f 61 = true)
    (b62 : f 62 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b120 : f 120 = false)
    (b125 : f 125 = true)
    (b127 : f 127 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 256 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 61516314497028527207457439208042123683213071049137661683348384966828317999112 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (61516314497028527207457439208042123683213071049137661683348384966828317999112 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=25 ∨ z.val=27 ∨ z.val=45 ∨ z.val=77 ∨ z.val=79 ∨ z.val=97 ∨ z.val=99 ∨ z.val=113 ∨ z.val=120 ∨ z.val=123 ∨ z.val=125 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=173 ∨ z.val=224 ∨ z.val=227 ∨ z.val=240 ∨ z.val=251 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b12,b13,b22,b38,b39,b48,b49,b56,b60,b61,b62,b65,b76,b77,b86,b112,b113,b120,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1.H4 := by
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
    exact Bool.eq_false_iff.mpr (fun z => j5.mp (eq.mp z))
  have b12 : total t p u 12 = true := by
    have eq : total t p u 12 = true ↔ (∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 11 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 11 (by decide)]
    exact eq.mpr (j8.mpr trivial)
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
    exact eq.mpr (j6.mpr trivial)
  have b39 : total t p u 39 = true := by
    have eq : total t p u 39 = true ↔ (∃ i, q i = (fun h : Fin 6 => (38 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 38 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 38 (by decide)]
    exact eq.mpr (j10.mpr trivial)
  have b48 : total t p u 48 = true := by
    have eq : total t p u 48 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j9.mpr trivial)
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b56 : total t p u 56 = true := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact eq.mpr (j11.mpr trivial)
  have b60 : total t p u 60 = false := by
    have eq : total t p u 60 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j4.mp (eq.mp z))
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
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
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
    exact Bool.eq_false_iff.mpr (fun z => j7.mp (eq.mp z))
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = true := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact eq.mpr (j0.mpr trivial)
  exact block27 (total t p u) result b1 b9 b12 b13 b22 b38 b39 b48 b49 b56 b60 b61 b62 b65 b76 b77 b86 b112 b113 b120 b125 b127
