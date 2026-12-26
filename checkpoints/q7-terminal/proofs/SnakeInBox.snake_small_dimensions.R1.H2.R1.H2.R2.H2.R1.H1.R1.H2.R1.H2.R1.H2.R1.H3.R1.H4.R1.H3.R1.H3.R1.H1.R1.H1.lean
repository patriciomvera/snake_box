import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72020360470531)) (.fork (leaf 72022507954179) (leaf 72020360486915))) (.fork (.fork (leaf 72022507970563) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (.fork (leaf 4243715) (leaf 4268551))))) (.fork (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019)))) (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (.fork (leaf 11545476112387) (leaf 37934560485379)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 17, 65] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 37935634227203) (leaf 643768717489364360317315907589)) (.fork (leaf 4243717) (leaf 4342021))) (.fork (.fork (leaf 8246941245443) (leaf 21441080778755)) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 21442020302851))))) (.fork (.fork (.fork (leaf 648721082183211673325238550535) (leaf 4260103)) (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 22541666164743)))) (.fork (.fork (leaf 13745036271621) (leaf 22541129293829)) (.fork (leaf 22541666164741) (.fork (leaf 22541666230281) (leaf 653673446877058981934644903940)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 18, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 8, 20, 36, 68] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18143619719177) (leaf 4227337)) (.fork (leaf 14844279480323) (leaf 14844413698051))) (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 42334217707533))))) (.fork (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 43432789811215)))) (.fork (.fork (leaf 43433863553039) (leaf 43433863536647)) (.fork (leaf 43433863667727) (.fork (leaf 668530540958600925356459376646) (leaf 668530539777937239348428750854)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 44535522664463) (leaf 61028197326863)) (.fork (leaf 4210959) (leaf 4260111))) (.fork (.fork (leaf 4292879) (leaf 18143082831881)) (.fork (leaf 79716807745551) (.fork (leaf 79716807745545) (leaf 79720029102097))))) (.fork (.fork (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)) (.fork (leaf 673482905652448238364382052364) (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)))) (.fork (.fork (leaf 673482904471784551806394269704) (leaf 673463561658670717739598970888)) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [16, 40, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4309265) (leaf 4342033)) (.fork (leaf 4374801) (leaf 29139004497941))) (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (.fork (leaf 46732801187861) (leaf 683387635040142859982180859908))))) (.fork (.fork (.fork (leaf 683387635040034771392100712452) (leaf 31339638366229)) (.fork (leaf 48933971894293) (.fork (leaf 64327134912533) (leaf 4325653)))) (.fork (.fork (leaf 4342037) (leaf 47830836387863)) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 47832446984199) (leaf 48934106112023)) (.fork (leaf 18143619768341) (leaf 18143619768329))) (.fork (.fork (leaf 18143619751945) (leaf 48930482233365)) (.fork (leaf 48930482233353) (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568))))) (.fork (.fork (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580)) (.fork (leaf 693292364427729395758477246472) (.fork (leaf 693292363247137775041065943048) (leaf 35737953378329)))) (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (.fork (leaf 4342041) (leaf 85218258296859)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [3, 27, 43] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 44] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 44] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 85216110829595) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (leaf 4243739))) (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 4374811) (leaf 18143888236565))))) (.fork (.fork (.fork (leaf 51129505521691) (leaf 51129237069845)) (.fork (leaf 703197093815532109814848192524) (.fork (leaf 4243741) (leaf 4325661)))) (.fork (.fork (leaf 34636831121435) (leaf 34636696870927)) (.fork (leaf 708149458509379421723259224078) (.fork (leaf 4325663) (leaf 18144022437905)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 14 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35736342749209) (leaf 35736342749201)) (.fork (leaf 18143888220177) (.fork (leaf 35736342732825) (leaf 35736342732817)))) (.fork (.fork (leaf 35736342700049) (leaf 53330676293657)) (.fork (leaf 713101823203226734181224775704) (.fork (leaf 713101823203087120943374598160) (leaf 4227361))))) (.fork (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 29140078370853)))) (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 30239724216359)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25841275035655) (leaf 30239321546759)) (.fork (leaf 56628540153895) (leaf 56627600613383))) (.fork (.fork (leaf 30239724199943) (leaf 727958917284696619459446849542)) (.fork (leaf 31339772715047) (.fork (leaf 34638307647527) (leaf 4260135))))) (.fork (.fork (.fork (leaf 57727112241161) (leaf 57727112224777)) (.fork (leaf 57728185999369) (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256)))) (.fork (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)) (.fork (leaf 732911281978543932467369525284) (.fork (leaf 732911280207620468745741565960) (leaf 4227369)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 4, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [18, 4, 52] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [28, 4, 52] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4309289) (leaf 4358441))) (.fork (.fork (leaf 737863646672391243276268879882) (leaf 4210987)) (.fork (leaf 4243755) (.fork (leaf 4292907) (leaf 4309291))))) (.fork (.fork (.fork (leaf 4358443) (leaf 95111044505643)) (.fork (leaf 95110776053797) (.fork (leaf 95111849812011) (leaf 95110776053773)))) (.fork (.fork (leaf 95111044505637) (leaf 95111849844781)) (.fork (leaf 95111044505613) (.fork (leaf 95111849812005) (leaf 95110776004621)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 95111849811981)) (.fork (leaf 95115071168557) (leaf 95115071037453))) (.fork (.fork (leaf 742796666782183246296282071052) (leaf 4309293)) (.fork (leaf 34637770743847) (.fork (leaf 25841409253391) (leaf 61026049810471))))) (.fork (.fork (.fork (leaf 61027123585063) (leaf 96211495673871)) (.fork (leaf 747768376060085867642511212558) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)))) (.fork (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)) (.fork (leaf 747768374289135386171611070478) (.fork (leaf 4210991) (leaf 4358447)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26941189365801) (leaf 35737416622125)) (.fork (leaf 26941189365777) (leaf 62125695688749))) (.fork (.fork (leaf 35737416605737) (leaf 26941055115281)) (.fork (leaf 62125695672361) (.fork (leaf 35737416605713) (leaf 62126769446957))))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 32439284441139)) (.fork (leaf 63225610018867) (.fork (leaf 757673105447744465411428859922) (leaf 31339772813363)))) (.fork (.fork (leaf 4358451) (leaf 762625470141591779518863147028)) (.fork (leaf 762625470141591777869394378772) (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [26, 29, 17, 9, 57, 89] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)) (.fork (leaf 762606125262424593148619816980) (leaf 4243765))) (.fork (.fork (leaf 4358453) (leaf 4374837)) (.fork (leaf 34638307680295) (.fork (leaf 34638307680279) (leaf 65425170161715))))) (.fork (.fork (.fork (leaf 34638307581975) (leaf 65424633159703)) (.fork (leaf 767577834835439090877182820374) (.fork (leaf 767577834835439091427274178582) (leaf 767577834835412069279418597398)))) (.fork (.fork (leaf 767577834835439091427274276902) (leaf 767577832769376733023948816406)) (.fork (leaf 35738356228151) (.fork (leaf 4210999) (leaf 35737953558581)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [19, 11, 59] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 31339772813353) (leaf 31339772813337)) (.fork (leaf 35737953558569) (leaf 35737953558553))) (.fork (.fork (leaf 31339772715033) (leaf 35737953542185)) (.fork (leaf 35737953542169) (.fork (leaf 31339638497305) (leaf 35737953443865))))) (.fork (.fork (.fork (leaf 34638576050203) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 35738222026797)))) (.fork (.fork (leaf 33539064504365) (leaf 35738221977645)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723570810925)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 21, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68723570745373) (leaf 35738356244535)) (.fork (leaf 35738356244527) (leaf 35738356211759))) (.fork (.fork (leaf 35738356211743) (leaf 35738356146207)) (.fork (leaf 34638576148527) (.fork (leaf 34638307647519) (leaf 787387293610796814962434359326))))) (.fork (.fork (.fork (leaf 4211007) (leaf 4292927)) (.fork (leaf 4358463) (.fork (leaf 35738356260897) (leaf 70922862583841)))) (.fork (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)) (.fork (leaf 792339658304644129070137081888) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697)))) (.fork (.fork (leaf 4358465) (leaf 4399639)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))))) (.fork (.fork (.fork (leaf 54431396159491) (leaf 46734412128261)) (.fork (leaf 802244386511814691661852196868) (.fork (leaf 51132995575877) (leaf 4227397)))) (.fork (.fork (leaf 4342085) (leaf 4391237)) (.fork (leaf 47834057990151) (.fork (leaf 52232641437767) (leaf 50033081294923)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 3] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 39, 43, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 58829174317131) (leaf 817101480593356630685620125706)) (.fork (leaf 44535523156043) (leaf 4211019))) (.fork (.fork (leaf 4391243) (leaf 822053845287203943693542785036)) (.fork (leaf 822053845287203942044074016780) (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828))))) (.fork (.fork (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244)) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4292941)))) (.fork (.fork (leaf 4309325) (leaf 4342093)) (.fork (leaf 4391245) (.fork (leaf 61028331806791) (leaf 61028197556295)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 43435743043599) (leaf 52232104534031)) (.fork (leaf 61028197556239) (leaf 827006209981051255051862458382))) (.fork (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358)) (.fork (leaf 827006209980988204657079271438) (.fork (leaf 62129856716879) (leaf 4211023))))) (.fork (.fork (.fork (leaf 62127843434573) (leaf 44535523155985)) (.fork (leaf 62127843434513) (.fork (leaf 62127843418129) (leaf 50033618231379)))) (.fork (.fork (leaf 63227757764691) (leaf 836910939368709852820780105746)) (.fork (leaf 48934106603603) (.fork (leaf 4391251) (leaf 46734814781461)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 55, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 45] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 57] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 34, 10] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 841863304062557166928214392852) (leaf 4325717)) (.fork (leaf 4342101) (leaf 4391253))) (.fork (.fork (leaf 846815668756404478286534066198) (leaf 846815668756404478836625424406)) (.fork (leaf 846815668756377456688769843222) (.fork (leaf 846815668756404478836625522710) (leaf 846815668756404478836625522758))))) (.fork (.fork (.fork (leaf 4260183) (leaf 48934106603545)) (.fork (leaf 851768033450251791294591041608) (.fork (leaf 4342105) (leaf 51133398212635)))) (.fork (.fork (leaf 67626206978075) (leaf 67626072694811)) (.fork (leaf 67626072629275) (.fork (leaf 51133398294605) (leaf 68725718605901)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 60, 108] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 38, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68725987057741) (leaf 68725718556749)) (.fork (leaf 51132995575837) (leaf 68725718491165))) (.fork (.fork (leaf 52232909938767) (leaf 52232641437727)) (.fork (leaf 4366867) (.fork (leaf 124801482793059) (leaf 124801751228515))))) (.fork (.fork (.fork (leaf 124801348558915) (leaf 124801751244899)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 4211043) (leaf 4243811)))) (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 59930430972003)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 33, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 64328477483107) (leaf 57731139264581)) (.fork (leaf 57731139264549) (leaf 64328209031237))) (.fork (.fork (leaf 55531981545509) (leaf 61029942616163)) (.fork (leaf 65427989127267) (.fork (leaf 57731273482279) (leaf 61029808365607))))) (.fork (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 62129454243881) (.fork (leaf 62129454227497) (leaf 891386950410734484999132217384)))) (.fork (.fork (leaf 891386950410734484999266435112) (leaf 891386950410702958152473182248)) (.fork (leaf 891386950410734484999266664520) (.fork (leaf 4227433) (leaf 4260201)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 18] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 34, 18] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60, 36, 20, 116] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60, 36, 20, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 60, 36, 20, 116] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4276585) (leaf 4309353)) (.fork (leaf 4391273) (leaf 67627415068771))) (.fork (.fork (leaf 61030076801099) (leaf 61030076801067)) (.fork (leaf 67627146567755) (.fork (leaf 62129722712109) (leaf 59930564993069))))) (.fork (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 68726792429613) (.fork (leaf 68726792233005) (leaf 62129856929871)))) (.fork (.fork (leaf 62129856929839) (leaf 62129856897103)) (.fork (leaf 62129856897071) (.fork (leaf 69826572574799) (leaf 62129856700463)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 21] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 39] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 906244044492244896076461097006) (leaf 4211055)) (.fork (leaf 4260207) (leaf 70926084202601))) (.fork (.fork (leaf 70926084153425) (leaf 911196409186092209084383756336)) (.fork (leaf 911196409186092210184163819568) (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176))))) (.fork (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4334095)))) (.fork (.fork (leaf 4358513) (leaf 67627817787491)) (.fork (leaf 67627683438675) (.fork (leaf 68727329415221) (leaf 68727329300565)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 55 [53, 51, 63, 39, 23, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 40] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 68727329169461)) (.fork (leaf 921101138131064978430174593076) (.fork (leaf 4325749) (leaf 65428660084791)))) (.fork (.fork (leaf 4301323) (leaf 137997233135739)) (.fork (leaf 68727732068443) (.fork (leaf 68727732068411) (leaf 137997098901619))))) (.fork (.fork (.fork (leaf 68727732002907) (leaf 68727732002875)) (.fork (leaf 137997098901611) (.fork (leaf 137997098901595) (leaf 137997098901563)))) (.fork (.fork (leaf 70926889558109) (leaf 940910596906454227163330347068)) (.fork (leaf 4243837) (.fork (leaf 4268551) (leaf 4325757)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 50, 42, 26, 122] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 43, 27] (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 46] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358525) (leaf 4235779)) (.fork (leaf 70927023743041) (leaf 70926889525313))) (.fork (.fork (leaf 70926889394241) (leaf 950815326183454877938036244544)) (.fork (leaf 4358529) (.fork (leaf 74225961426947) (leaf 955748349207967563039883952259))))) (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4473219) (leaf 4497955)))) (.fork (.fork (leaf 4505987) (leaf 4538755)) (.fork (leaf 4563499) (.fork (leaf 4571523) (leaf 108311358775427)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56, 48, 32, 128] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 70, 98] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 960700713901814876047806603268) (leaf 4440453)) (.fork (leaf 4571525) (leaf 78624276406403))) (.fork (.fork (leaf 91818415939715) (leaf 91818818592899)) (.fork (leaf 109411004637315) (.fork (leaf 109412615250051) (leaf 92918464454791))))) (.fork (.fork (.fork (leaf 110510650499207) (leaf 110512261111943)) (.fork (leaf 92918464454789) (.fork (leaf 110510650499205) (leaf 110512261111941)))) (.fork (.fork (leaf 110512261177481) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 111610833232003) (leaf 95117487743109)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95118293082253) (leaf 112711552868493)) (.fork (leaf 96216999387271) (leaf 113809185431687))) (.fork (.fork (leaf 96217938927759) (leaf 113811198713999)) (.fork (leaf 113811198697607) (.fork (leaf 985462537371051437238592258062) (leaf 4407695))))) (.fork (.fork (.fork (leaf 4456847) (leaf 4489615)) (.fork (leaf 114908697059465) (.fork (leaf 79724190703633) (leaf 990414902064898750246514917392)))) (.fork (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)) (.fork (leaf 990414902064831194602836918288) (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 104] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 990414902064898750246649168008) (leaf 4424081)) (.fork (leaf 4456849) (leaf 4489617))) (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4571537) (.fork (leaf 85222151577731) (leaf 85222285795459))))) (.fork (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 87421711769627)))) (.fork (.fork (leaf 120407194820635) (leaf 1015176725534081272640691126410)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 1020129090227928585098253926428)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 122606218076303) (leaf 124805644050563)) (.fork (leaf 124805778268291) (leaf 99517413531813))) (.fork (.fork (leaf 95119098552453) (leaf 99517413499013)) (.fork (leaf 125906229502117) (.fork (leaf 96218610196615) (leaf 127005338443943))))) (.fork (.fork (.fork (leaf 1044890913106887354177939357734) (leaf 1044890913106860332580175134758)) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4555175)))) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792)) (.fork (leaf 1049843277800703140339202981928) (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 4 (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1049828770395719859609753681960) (leaf 136904835539113)) (.fork (leaf 4424105) (leaf 4473257))) (.fork (.fork (leaf 4506025) (leaf 4555177)) (.fork (leaf 4571561) (.fork (leaf 102816082665643) (leaf 129204361732267))))) (.fork (.fork (.fork (leaf 97318390292525) (leaf 95119232770093)) (.fork (leaf 103915460059181) (.fork (leaf 95119232573485) (leaf 130303739125805)))) (.fork (.fork (leaf 97318390243373) (leaf 103915728511021)) (.fork (leaf 97318390046765) (.fork (leaf 130304007577645) (leaf 103915460010029)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [84, 92, 116, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95118829920301) (leaf 130303739076653)) (.fork (leaf 103915459813421) (leaf 130304812884013))) (.fork (.fork (leaf 130303738880045) (leaf 97318524280879)) (.fork (leaf 131403384938639) (.fork (leaf 131403384741935) (leaf 1064700371882245078263190896686))))) (.fork (.fork (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)) (.fork (leaf 1064700371365736244199323451438) (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)))) (.fork (.fork (leaf 140203773124783) (leaf 4407727)) (.fork (leaf 4489647) (.fork (leaf 97318524526761) (leaf 97318524526737)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [88, 71, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [87, 95, 119, 127] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132503030849709) (leaf 97318390276241)) (.fork (leaf 132503030833321) (.fork (leaf 132503030833297) (leaf 1079557465668652625654730358836)))) (.fork (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756)) (.fork (leaf 1079557465668652625655669882932) (.fork (leaf 1079540540559590555808458506292) (leaf 1079557465668652625655670014100))))) (.fork (.fork (.fork (leaf 136905640845493) (leaf 4440501)) (.fork (leaf 136901614280873) (.fork (leaf 1089445269836591205483652775992) (leaf 4522425)))) (.fork (.fork (leaf 103915996946589) (leaf 139100905971885)) (.fork (leaf 140200551866543) (.fork (leaf 4596271) (leaf 124807791796355)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96, 84, 76, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 27 1 3 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 87, 127] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 117111747322053) (leaf 125908377215173))) (.fork (.fork (leaf 117111478853765) (leaf 125907571875973)) (.fork (leaf 1119166712108040132263515553860) (.fork (leaf 119311307448517) (leaf 4473285))))) (.fork (.fork (.fork (leaf 4506053) (leaf 4587973)) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823)))) (.fork (.fork (leaf 127008023060679) (leaf 118210990497927)) (.fork (leaf 127007083520135) (.fork (leaf 1124119076801887445271303995462) (leaf 114912858284231)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 114, 66] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 119311441666247) (leaf 4407751)) (.fork (leaf 4456903) (leaf 4587975))) (.fork (.fork (leaf 114912455614661) (leaf 110514274869385)) (.fork (leaf 1129071441495734758279226654792) (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656))))) (.fork (.fork (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096)) (.fork (leaf 1129071441495734758279361364040) (.fork (leaf 4424137) (leaf 4456905)))) (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4538825) (.fork (leaf 4587977) (leaf 1134023806189555049689116655690)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 68] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4538827) (leaf 131406606491847)) (.fork (leaf 122609439662223) (leaf 131406606491791))) (.fork (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806)) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 123709085573321))))) (.fork (.fork (.fork (leaf 132505178595529) (leaf 114912858284177)) (.fork (leaf 132506252353743) (.fork (leaf 123709085573265) (leaf 132505178595473)))) (.fork (.fork (leaf 132506252353737) (leaf 123709085524113)) (.fork (leaf 132505178546321) (.fork (leaf 132506252353681) (leaf 134705007206597)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [111, 119, 71] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 122] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 121510330671189) (leaf 1158785629363652716749034520660)) (.fork (leaf 1158778375661147563935220793428) (leaf 123709890961621))) (.fork (.fork (leaf 135804653068487) (leaf 135804653068375)) (.fork (leaf 1163737994057491022557568221270) (.fork (leaf 123709622509781) (leaf 119311441764553))))) (.fork (.fork (.fork (leaf 123709622509769) (leaf 136904298930391)) (.fork (leaf 136903762043081) (.fork (leaf 123709622493385) (leaf 136904298930389)))) (.fork (.fork (leaf 136903762026697) (leaf 136904298930377)) (.fork (leaf 122610379350171) (.fork (leaf 138003542139035) (leaf 123709890928845)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103322218701) (leaf 1178595087880760525202285363292))) (.fork (.fork (leaf 4424157) (leaf 4440541)) (.fork (leaf 4489693) (.fork (leaf 4587997) (leaf 140202833862875))))) (.fork (.fork (.fork (leaf 140202833862871) (leaf 140202833862863)) (.fork (leaf 140202833862815) (.fork (leaf 141304358772959) (leaf 1188499817268446144018875940960)))) (.fork (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504)) (.fork (leaf 1188499817268455153417690808416) (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [111, 112, 127, 128] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4424161) (leaf 4489697)) (.fork (leaf 4522465) (leaf 4538849))) (.fork (.fork (leaf 4563499) (leaf 4588001)) (.fork (leaf 127008962797667) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779))))) (.fork (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4555235) (.fork (leaf 4588003) (leaf 134705544192197)))) (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 4440549)) (.fork (leaf 128108608643271) (.fork (leaf 135805726941411) (leaf 135805190037703)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 127008828350631) (leaf 132506789404873)) (.fork (leaf 132506789404841) (leaf 136904835915977))) (.fork (.fork (leaf 128108608430249) (leaf 132506789388489)) (.fork (leaf 132506789388457) (.fork (leaf 136904835899593) (leaf 136905372803273))))) (.fork (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 136904835670185) (.fork (leaf 141303956250857) (leaf 138004750229731)))) (.fork (.fork (leaf 138004481728715) (leaf 132507057873069)) (.fork (leaf 132507057823917) (.fork (leaf 139104396091565) (leaf 132507057627309)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140203907735787) (leaf 132507192090799)) (.fork (leaf 140203907735783) (.fork (leaf 140203907735759) (leaf 140203907735727)))) (.fork (.fork (leaf 132507191861423) (leaf 140203773485231)) (.fork (leaf 140203773452495) (.fork (leaf 140203773452463) (leaf 140203773255855))))) (.fork (.fork (.fork (leaf 141304358904047) (leaf 132507192107241)) (.fork (leaf 141303419363565) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)))) (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)) (.fork (leaf 1228113899115955198964373258352) (.fork (leaf 1228113899115955198964373520496) (leaf 4424177)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 127, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [119, 120, 127, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (leaf 4530727))) (.fork (.fork (leaf 4555249) (leaf 4588017)) (.fork (leaf 135806129692899) (.fork (leaf 138005152948451) (leaf 136905641320661))))) (.fork (.fork (.fork (leaf 136905641320629) (leaf 139104933028053)) (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641074869)))) (.fork (.fork (leaf 134705544077493) (leaf 1238016210652010589123188785268)) (.fork (leaf 4424181) (.fork (leaf 140204444672243) (leaf 136905775538391)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 114, 106, 90, 58] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140204444672231) (leaf 140204444672215)) (.fork (leaf 141304358969591) (leaf 136905775554793))) (.fork (.fork (leaf 136905775456441) (leaf 1247920940039696207939779362936)) (.fork (leaf 1247920940039705215139034103928) (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584))))) (.fork (.fork (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552)) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337)))) (.fork (.fork (leaf 4497955) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4588025) (leaf 140204578857083)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [123, 124, 127, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 92] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140204578791547) (leaf 140204578660475)) (.fork (leaf 140204578398331) (leaf 139105067245789))) (.fork (.fork (leaf 4465183) (leaf 140204578889951)) (.fork (leaf 140204578824415) (.fork (leaf 140204578693311) (leaf 140204310388959))))) (.fork (.fork (.fork (leaf 140204310388927) (leaf 140204310257855)) (.fork (leaf 1262776220732490710621275799678) (.fork (leaf 4407807) (leaf 4432411)))) (.fork (.fork (leaf 141304358969585) (leaf 141304358969569)) (.fork (leaf 141304358904033) (.fork (leaf 141303956250849) (leaf 1089541)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 119, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 119, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 111, 95] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1155085) (leaf 1171471))) (.fork (.fork (leaf 1220629) (leaf 1286173)) (.fork (leaf 1302559) (.fork (leaf 1351717) (leaf 1368103))))) (.fork (.fork (.fork (leaf 1384489) (leaf 1400875)) (.fork (leaf 1450033) (.fork (leaf 1515577) (leaf 1548349)))) (.fork (.fork (leaf 1564735) (leaf 1613893)) (.fork (leaf 1630279) (.fork (leaf 1663051) (leaf 1679437)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 13 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 14 (by decide)),⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 19 (by decide)),(Wedge.Fifth.gone h fit 20 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 23 (by decide)),⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 34 (by decide)),⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 37 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1695823) (leaf 1712209)) (.fork (leaf 1728595) (leaf 1777753))) (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1843297) (.fork (leaf 1876069) (leaf 1892455))))) (.fork (.fork (.fork (leaf 1908841) (leaf 1925227)) (.fork (leaf 1941613) (.fork (leaf 1957999) (leaf 1974385)))) (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2072701) (.fork (leaf 2089087) (leaf 2105473)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 38 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 40 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 47 (by decide)),⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 50 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 52 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 53 (by decide)),⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 55 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 61 (by decide)),⟨(Wedge.Fifth.gone h fit 62 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 96216998600721) (leaf 99515533533201)) (.fork (leaf 137998441078801) (leaf 98418035154991))) (.fork (.fork (leaf 138000454344751) (leaf 138000856997941)) (.fork (leaf 138003004481621) (.fork (leaf 138003138699351) (leaf 9663807499))))) (.fork (.fork (.fork (leaf 9664815120) (leaf 1204235)) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 11678081070)))) (.fork (.fork (leaf 12080734260) (leaf 12885426187)) (.fork (leaf 12886040640) (.fork (leaf 548875) (leaf 13422362635)))))) :=
  ⟨⟨⟨⟨(uniqueC h sub rfl (by decide) 7 22 (by decide)),(uniqueC h sub rfl (by decide) 7 25 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),(uniqueC h sub rfl (by decide) 22 24 (by decide))⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 22 60 (by decide)),(uniqueC h sub rfl (by decide) 25 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 41 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 42 60 (by decide)),(jointC h 4 0 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 1 7 0 (by decide)),(jointC h 4 0 8 1 (by decide))⟩,⟨(jointC h 4 0 11 0 (by decide)),⟨(jointC h 4 1 11 0 (by decide)),(jointC h 4 1 22 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 25 0 (by decide)),(jointC h 4 0 31 0 (by decide))⟩,⟨(jointC h 4 1 31 0 (by decide)),⟨(jointC h 4 0 32 0 (by decide)),(jointC h 4 0 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13422911560) (leaf 13825064971)) (.fork (leaf 13825564750) (leaf 16107044875))) (.fork (.fork (leaf 16107266160) (leaf 9866182672)) (.fork (leaf 83572547584016) (.fork (leaf 9663963152) (leaf 92368640737296))))) (.fork (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 100065222246416) (.fork (leaf 105562780467216) (leaf 9664225296)))) (.fork (.fork (leaf 109960827043856) (leaf 113259361976336)) (.fork (leaf 116557896908816) (.fork (leaf 117657408552976) (leaf 131951059927056)))))) :=
  ⟨⟨⟨⟨(jointC h 4 1 35 0 (by decide)),(jointC h 4 0 38 0 (by decide))⟩,⟨(jointC h 4 1 38 0 (by decide)),(jointC h 4 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 55 0 (by decide)),(jointC h 7 0 8 1 (by decide))⟩,⟨(jointC h 7 0 11 0 (by decide)),⟨(jointC h 7 0 16 0 (by decide)),(jointC h 7 0 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 7 0 22 0 (by decide)),(jointC h 7 0 25 0 (by decide))⟩,⟨(jointC h 7 0 26 0 (by decide)),⟨(jointC h 7 0 31 0 (by decide)),(jointC h 7 0 32 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 35 0 (by decide)),(jointC h 7 0 38 0 (by decide))⟩,⟨(jointC h 7 0 41 0 (by decide)),⟨(jointC h 7 0 42 0 (by decide)),(jointC h 7 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 10201751576) (leaf 1204259)) (.fork (leaf 11275493416) (.fork (leaf 11678146606) (leaf 12080799796)))) (.fork (.fork (leaf 12215017526) (leaf 12886106176)) (.fork (leaf 1204291) (.fork (leaf 13422977096) (leaf 13825630286))))) (.fork (.fork (.fork (leaf 14228283476) (leaf 14362501206)) (.fork (leaf 16107331696) (.fork (leaf 10200834072) (leaf 10939990040)))) (.fork (.fork (leaf 92369177608216) (leaf 95667712540696)) (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 105563317338136)))))) :=
  ⟨⟨⟨⟨(jointC h 8 1 11 0 (by decide)),(jointC h 8 1 16 0 (by decide))⟩,⟨(jointC h 8 1 19 0 (by decide)),⟨(jointC h 8 1 22 0 (by decide)),(jointC h 8 1 25 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 26 0 (by decide)),(jointC h 8 1 31 0 (by decide))⟩,⟨(jointC h 8 1 32 0 (by decide)),⟨(jointC h 8 1 35 0 (by decide)),(jointC h 8 1 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 8 1 41 0 (by decide)),(jointC h 8 1 42 0 (by decide))⟩,⟨(jointC h 8 1 55 0 (by decide)),⟨(jointC h 11 0 16 0 (by decide)),(jointC h 11 0 16 1 (by decide))⟩⟩⟩,⟨⟨(jointC h 11 0 19 0 (by decide)),(jointC h 11 0 22 0 (by decide))⟩,⟨(jointC h 11 0 25 0 (by decide)),⟨(jointC h 11 0 26 0 (by decide)),(jointC h 11 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 10201096216) (leaf 13087473688)) (.fork (leaf 109961363914776) (leaf 113259898847256))) (.fork (.fork (leaf 116558433779736) (leaf 117657945423896)) (.fork (leaf 131951596797976) (.fork (leaf 11274616867) (leaf 11275624488))))) (.fork (.fork (.fork (leaf 11677319203) (leaf 11678277678)) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598)))) (.fork (.fork (leaf 12885426211) (leaf 12886237248)) (.fork (leaf 548899) (.fork (leaf 13422362659) (leaf 13423108168)))))) :=
  ⟨⟨⟨⟨(jointC h 11 0 32 0 (by decide)),(jointC h 11 0 32 1 (by decide))⟩,⟨(jointC h 11 0 35 0 (by decide)),(jointC h 11 0 38 0 (by decide))⟩⟩,⟨⟨(jointC h 11 0 41 0 (by decide)),(jointC h 11 0 42 0 (by decide))⟩,⟨(jointC h 11 0 55 0 (by decide)),⟨(jointC h 16 0 19 0 (by decide)),(jointC h 16 1 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 16 0 22 0 (by decide)),(jointC h 16 1 22 0 (by decide))⟩,⟨(jointC h 16 1 25 0 (by decide)),⟨(jointC h 16 0 26 0 (by decide)),(jointC h 16 1 26 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 0 31 0 (by decide)),(jointC h 16 1 31 0 (by decide))⟩,⟨(jointC h 16 0 32 0 (by decide)),⟨(jointC h 16 0 35 0 (by decide)),(jointC h 16 1 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13825064995) (leaf 13825761358)) (.fork (leaf 16107044899) (leaf 16107462768))) (.fork (.fork (leaf 95668786282536) (leaf 98967321215016)) (.fork (leaf 100066832859176) (.fork (leaf 105564391079976) (leaf 13087604776))))) (.fork (.fork (.fork (leaf 109962437656616) (leaf 113260972589096)) (.fork (leaf 131952670539816) (.fork (leaf 98967723868206) (leaf 100067235512366)))) (.fork (.fork (leaf 105564793733166) (leaf 13087653934)) (.fork (leaf 109962840309806) (.fork (leaf 113261375242286) (leaf 117659421818926)))))) :=
  ⟨⟨⟨⟨(jointC h 16 0 38 0 (by decide)),(jointC h 16 1 38 0 (by decide))⟩,⟨(jointC h 16 0 55 0 (by decide)),(jointC h 16 1 55 0 (by decide))⟩⟩,⟨⟨(jointC h 19 0 22 0 (by decide)),(jointC h 19 0 25 0 (by decide))⟩,⟨(jointC h 19 0 26 0 (by decide)),⟨(jointC h 19 0 31 0 (by decide)),(jointC h 19 0 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 19 0 35 0 (by decide)),(jointC h 19 0 38 0 (by decide))⟩,⟨(jointC h 19 0 55 0 (by decide)),⟨(jointC h 22 0 25 0 (by decide)),(jointC h 22 0 26 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 31 0 (by decide)),(jointC h 22 0 32 1 (by decide))⟩,⟨(jointC h 22 0 35 0 (by decide)),⟨(jointC h 22 0 38 0 (by decide)),(jointC h 22 0 42 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131953073193006) (leaf 100067638165556)) (.fork (leaf 105565196386356) (leaf 13087703092))) (.fork (.fork (leaf 109963242962996) (leaf 113261777895476)) (.fork (leaf 131953475846196) (.fork (leaf 105565330604086) (leaf 109963377180726))))) (.fork (.fork (.fork (leaf 113261912113206) (leaf 116560447045686)) (.fork (leaf 131953610063926) (.fork (leaf 13087801408) (leaf 109964048269376)))) (.fork (.fork (leaf 113262583201856) (leaf 116561118134336)) (.fork (leaf 117660629778496) (.fork (leaf 131954281152576) (leaf 13422362691)))))) :=
  ⟨⟨⟨⟨(jointC h 22 0 55 0 (by decide)),(jointC h 25 0 26 0 (by decide))⟩,⟨(jointC h 25 0 31 0 (by decide)),(jointC h 25 0 32 1 (by decide))⟩⟩,⟨⟨(jointC h 25 0 35 0 (by decide)),(jointC h 25 0 38 0 (by decide))⟩,⟨(jointC h 25 0 55 0 (by decide)),⟨(jointC h 26 0 31 0 (by decide)),(jointC h 26 0 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 26 0 38 0 (by decide)),(jointC h 26 0 41 0 (by decide))⟩,⟨(jointC h 26 0 55 0 (by decide)),⟨(jointC h 31 0 32 1 (by decide)),(jointC h 31 0 35 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 31 0 38 0 (by decide)),(jointC h 31 0 41 0 (by decide))⟩,⟨(jointC h 31 0 42 0 (by decide)),⟨(jointC h 31 0 55 0 (by decide)),(jointC h 32 0 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13423370312) (leaf 13825065027)) (.fork (leaf 13826023502) (leaf 16107044931))) (.fork (.fork (leaf 16107724912) (leaf 113263120072776)) (.fork (leaf 116561655005256) (.fork (leaf 117661166649416) (leaf 131954818023496))))) (.fork (.fork (.fork (leaf 131955220676686) (leaf 131955623329876)) (.fork (leaf 131955757547606) (.fork (leaf 2236427) (leaf 2236555)))) (.fork (.fork (leaf 2301963) (leaf 2433035)) (.fork (leaf 2433163) (.fork (leaf 2465803) (leaf 2482187)))))) :=
  ⟨⟨⟨⟨(jointC h 32 1 35 0 (by decide)),(jointC h 32 0 38 0 (by decide))⟩,⟨(jointC h 32 1 38 0 (by decide)),(jointC h 32 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 32 1 55 0 (by decide)),(jointC h 35 0 38 0 (by decide))⟩,⟨(jointC h 35 0 41 0 (by decide)),⟨(jointC h 35 0 42 0 (by decide)),(jointC h 35 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 38 0 55 0 (by decide)),(jointC h 41 0 55 0 (by decide))⟩,⟨(jointC h 42 0 55 0 (by decide)),⟨(endpointC h 4 0 7 0 (by decide)),(endpointC h 4 1 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 11 0 (by decide)),(endpointC h 4 0 19 0 (by decide))⟩,⟨(endpointC h 4 1 19 0 (by decide)),⟨(endpointC h 4 0 21 0 (by decide)),(endpointC h 4 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2629643) (leaf 2629771)) (.fork (leaf 2727947) (leaf 3022859))) (.fork (.fork (leaf 3285003) (leaf 3285131)) (.fork (leaf 3481739) (.fork (leaf 3530891) (leaf 3743883))))) (.fork (.fork (.fork (leaf 3940491) (leaf 4071563)) (.fork (leaf 4137099) (.fork (leaf 18858770448) (leaf 19932512272)))) (.fork (.fork (leaf 20335165456) (leaf 20737818640)) (.fork (leaf 20872036368) (.fork (leaf 21543125008) (leaf 23019520016)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 0 31 0 (by decide)),(endpointC h 4 1 31 0 (by decide))⟩,⟨(endpointC h 4 0 37 0 (by decide)),(endpointC h 4 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 7 1 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩,⟨(endpointC h 4 1 19 1 (by decide)),⟨(endpointC h 4 1 22 1 (by decide)),(endpointC h 4 1 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 47 1 (by decide)),(endpointC h 4 1 55 1 (by decide))⟩,⟨(endpointC h 4 1 59 1 (by decide)),⟨(endpointC h 7 0 11 0 (by decide)),(endpointC h 7 0 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 22 0 (by decide)),(endpointC h 7 0 25 0 (by decide))⟩,⟨(endpointC h 7 0 26 0 (by decide)),⟨(endpointC h 7 0 31 0 (by decide)),(endpointC h 7 0 42 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 24764350480) (leaf 25569656848)) (.fork (leaf 32280543248) (leaf 33354285072))) (.fork (.fork (leaf 33891155984) (leaf 2236563)) (.fork (leaf 2302099) (.fork (leaf 2433171) (leaf 2465939))))) (.fork (.fork (.fork (leaf 2482323) (leaf 2629779)) (.fork (leaf 2728083) (.fork (leaf 2810003) (leaf 3022995)))) (.fork (.fork (leaf 3121299) (leaf 3285139)) (.fork (leaf 3481747) (.fork (leaf 3530899) (leaf 3580051)))))) :=
  ⟨⟨⟨⟨(endpointC h 7 0 55 0 (by decide)),(endpointC h 7 0 61 0 (by decide))⟩,⟨(endpointC h 7 0 47 1 (by decide)),(endpointC h 7 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 59 1 (by decide)),(endpointC h 8 1 7 0 (by decide))⟩,⟨(endpointC h 8 1 11 0 (by decide)),⟨(endpointC h 8 1 19 0 (by decide)),(endpointC h 8 1 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 22 0 (by decide)),(endpointC h 8 1 31 0 (by decide))⟩,⟨(endpointC h 8 1 37 0 (by decide)),⟨(endpointC h 8 1 42 0 (by decide)),(endpointC h 8 1 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 61 0 (by decide)),(endpointC h 8 1 7 1 (by decide))⟩,⟨(endpointC h 8 1 19 1 (by decide)),⟨(endpointC h 8 1 22 1 (by decide)),(endpointC h 8 1 25 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3743891) (leaf 3842195)) (.fork (leaf 3858579) (leaf 3940499))) (.fork (.fork (leaf 4071571) (leaf 4137107)) (.fork (leaf 17650876440) (.fork (leaf 18321965080) (leaf 20201013272))))) (.fork (.fork (.fork (leaf 21543190552) (leaf 22348496920)) (.fork (leaf 22482714648) (.fork (leaf 24764416024) (leaf 25569722392)))) (.fork (.fork (leaf 26911899672) (leaf 28522512408)) (.fork (leaf 30669996056) (.fork (leaf 32280608792) (leaf 33354350616)))))) :=
  ⟨⟨⟨⟨(endpointC h 8 1 35 1 (by decide)),(endpointC h 8 1 41 1 (by decide))⟩,⟨(endpointC h 8 1 42 1 (by decide)),(endpointC h 8 1 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 55 1 (by decide)),(endpointC h 8 1 59 1 (by decide))⟩,⟨(endpointC h 11 0 2 0 (by decide)),⟨(endpointC h 11 0 7 0 (by decide)),(endpointC h 11 0 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 11 0 31 0 (by decide)),(endpointC h 11 0 37 0 (by decide))⟩,⟨(endpointC h 11 0 38 0 (by decide)),⟨(endpointC h 11 0 55 0 (by decide)),(endpointC h 11 0 61 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 11 0 7 1 (by decide)),(endpointC h 11 0 19 1 (by decide))⟩,⟨(endpointC h 11 0 35 1 (by decide)),⟨(endpointC h 11 0 47 1 (by decide)),(endpointC h 11 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33891221528) (leaf 2236451)) (.fork (leaf 2236579) (.fork (leaf 2301987) (leaf 2433059)))) (.fork (.fork (leaf 2433187) (leaf 2465827)) (.fork (leaf 2482211) (.fork (leaf 2629667) (leaf 2629795))))) (.fork (.fork (.fork (leaf 2727971) (leaf 2728099)) (.fork (leaf 3022883) (.fork (leaf 3285027) (leaf 3285155)))) (.fork (.fork (leaf 3481763) (leaf 3530915)) (.fork (leaf 3743907) (.fork (leaf 3940515) (leaf 4071587)))))) :=
  ⟨⟨⟨⟨(endpointC h 11 0 59 1 (by decide)),(endpointC h 16 0 7 0 (by decide))⟩,⟨(endpointC h 16 1 7 0 (by decide)),⟨(endpointC h 16 0 11 0 (by decide)),(endpointC h 16 0 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 19 0 (by decide)),(endpointC h 16 0 21 0 (by decide))⟩,⟨(endpointC h 16 0 22 0 (by decide)),⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 1 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 37 0 (by decide)),(endpointC h 16 1 37 0 (by decide))⟩,⟨(endpointC h 16 0 55 0 (by decide)),⟨(endpointC h 16 0 7 1 (by decide)),(endpointC h 16 1 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 19 1 (by decide)),(endpointC h 16 1 22 1 (by decide))⟩,⟨(endpointC h 16 1 35 1 (by decide)),⟨(endpointC h 16 1 47 1 (by decide)),(endpointC h 16 1 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4137123) (leaf 18322096168)) (.fork (leaf 19932708904) (leaf 21543321640))) (.fork (.fork (leaf 22348628008) (leaf 22482845736)) (.fork (leaf 24764547112) (.fork (leaf 25569853480) (leaf 26912030760))))) (.fork (.fork (.fork (leaf 28925296680) (leaf 30670127144)) (.fork (leaf 32280739880) (.fork (leaf 33354481704) (leaf 33891352616)))) (.fork (.fork (leaf 18322145326) (leaf 19932758062)) (.fork (leaf 20201193518) (.fork (leaf 21543370798) (leaf 22348677166)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 59 1 (by decide)),(endpointC h 19 0 7 0 (by decide))⟩,⟨(endpointC h 19 0 19 0 (by decide)),(endpointC h 19 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 19 0 37 0 (by decide)),(endpointC h 19 0 38 0 (by decide))⟩,⟨(endpointC h 19 0 55 0 (by decide)),⟨(endpointC h 19 0 61 0 (by decide)),(endpointC h 19 0 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 19 0 22 1 (by decide)),(endpointC h 19 0 35 1 (by decide))⟩,⟨(endpointC h 19 0 47 1 (by decide)),⟨(endpointC h 19 0 55 1 (by decide)),(endpointC h 19 0 59 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 7 0 (by decide)),(endpointC h 22 0 19 0 (by decide))⟩,⟨(endpointC h 22 0 21 0 (by decide)),⟨(endpointC h 22 0 31 0 (by decide)),(endpointC h 22 0 37 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 23019765806) (leaf 24764596270)) (.fork (leaf 25569902638) (leaf 26912079918))) (.fork (.fork (leaf 28522692654) (leaf 30670176302)) (.fork (leaf 32280789038) (.fork (leaf 33354530862) (leaf 33891401774))))) (.fork (.fork (.fork (leaf 18322194484) (leaf 19932807220)) (.fork (leaf 21543419956) (.fork (leaf 22348726324) (leaf 22482944052)))) (.fork (.fork (leaf 24764645428) (leaf 25569951796)) (.fork (leaf 26912129076) (.fork (leaf 30670225460) (leaf 32280838196)))))) :=
  ⟨⟨⟨⟨(endpointC h 22 0 42 0 (by decide)),(endpointC h 22 0 55 0 (by decide))⟩,⟨(endpointC h 22 0 61 0 (by decide)),(endpointC h 22 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 19 1 (by decide)),(endpointC h 22 0 35 1 (by decide))⟩,⟨(endpointC h 22 0 47 1 (by decide)),⟨(endpointC h 22 0 55 1 (by decide)),(endpointC h 22 0 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 7 0 (by decide)),(endpointC h 25 0 19 0 (by decide))⟩,⟨(endpointC h 25 0 31 0 (by decide)),⟨(endpointC h 25 0 37 0 (by decide)),(endpointC h 25 0 38 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 55 0 (by decide)),(endpointC h 25 0 61 0 (by decide))⟩,⟨(endpointC h 25 0 7 1 (by decide)),⟨(endpointC h 25 0 35 1 (by decide)),(endpointC h 25 0 47 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33354580020) (leaf 33891450932)) (.fork (leaf 18322210870) (leaf 19932823606))) (.fork (.fork (leaf 21543436342) (leaf 22348742710)) (.fork (leaf 22482960438) (.fork (leaf 24764661814) (leaf 25569968182))))) (.fork (.fork (.fork (leaf 26912145462) (leaf 28522758198)) (.fork (leaf 30670241846) (.fork (leaf 32280854582) (leaf 33354596406)))) (.fork (.fork (leaf 33891467318) (leaf 17516986432)) (.fork (leaf 18322292800) (.fork (leaf 18859163712) (leaf 19932905536)))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 55 1 (by decide)),(endpointC h 25 0 59 1 (by decide))⟩,⟨(endpointC h 26 0 7 0 (by decide)),(endpointC h 26 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 31 0 (by decide)),(endpointC h 26 0 37 0 (by decide))⟩,⟨(endpointC h 26 0 38 0 (by decide)),⟨(endpointC h 26 0 55 0 (by decide)),(endpointC h 26 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 26 0 7 1 (by decide)),(endpointC h 26 0 19 1 (by decide))⟩,⟨(endpointC h 26 0 35 1 (by decide)),⟨(endpointC h 26 0 47 1 (by decide)),(endpointC h 26 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 59 1 (by decide)),(endpointC h 31 0 1 0 (by decide))⟩,⟨(endpointC h 31 0 7 0 (by decide)),⟨(endpointC h 31 0 11 0 (by decide)),(endpointC h 31 0 19 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 20201340992) (leaf 20335558720)) (.fork (leaf 20738211904) (.fork (leaf 20872429632) (leaf 21543518272)))) (.fork (.fork (leaf 22348824640) (leaf 22483042368)) (.fork (leaf 23019913280) (.fork (leaf 24764743744) (leaf 25570050112))))) (.fork (.fork (.fork (leaf 26912227392) (leaf 28522840128)) (.fork (leaf 28925493312) (.fork (leaf 30670323776) (leaf 32280936512)))) (.fork (.fork (leaf 33354678336) (leaf 33891549248)) (.fork (leaf 2236483) (.fork (leaf 2236611) (leaf 2302019)))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 21 0 (by decide)),(endpointC h 31 0 22 0 (by decide))⟩,⟨(endpointC h 31 0 25 0 (by decide)),⟨(endpointC h 31 0 26 0 (by decide)),(endpointC h 31 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 37 0 (by decide)),(endpointC h 31 0 38 0 (by decide))⟩,⟨(endpointC h 31 0 42 0 (by decide)),⟨(endpointC h 31 0 55 0 (by decide)),(endpointC h 31 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 7 1 (by decide)),(endpointC h 31 0 19 1 (by decide))⟩,⟨(endpointC h 31 0 22 1 (by decide)),⟨(endpointC h 31 0 35 1 (by decide)),(endpointC h 31 0 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 55 1 (by decide)),(endpointC h 31 0 59 1 (by decide))⟩,⟨(endpointC h 32 0 7 0 (by decide)),⟨(endpointC h 32 1 7 0 (by decide)),(endpointC h 32 0 11 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2433091) (leaf 2433219)) (.fork (leaf 2482243) (leaf 2629699))) (.fork (.fork (leaf 2629827) (leaf 2728003)) (.fork (leaf 2744387) (.fork (leaf 3022915) (leaf 3285059))))) (.fork (.fork (.fork (leaf 3285187) (leaf 3481795)) (.fork (leaf 3530947) (.fork (leaf 3743939) (leaf 3940419)))) (.fork (.fork (leaf 3940547) (leaf 4071491)) (.fork (leaf 4071619) (.fork (leaf 4137155) (leaf 18322358344)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 19 0 (by decide)),(endpointC h 32 1 19 0 (by decide))⟩,⟨(endpointC h 32 0 22 0 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 31 0 (by decide)),(endpointC h 32 0 37 0 (by decide))⟩,⟨(endpointC h 32 0 38 0 (by decide)),⟨(endpointC h 32 0 55 0 (by decide)),(endpointC h 32 0 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 7 1 (by decide)),(endpointC h 32 1 19 1 (by decide))⟩,⟨(endpointC h 32 1 22 1 (by decide)),⟨(endpointC h 32 1 35 1 (by decide)),(endpointC h 32 0 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 47 1 (by decide)),(endpointC h 32 0 55 1 (by decide))⟩,⟨(endpointC h 32 1 55 1 (by decide)),⟨(endpointC h 32 1 59 1 (by decide)),(endpointC h 35 0 7 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 19932971080) (leaf 20738277448)) (.fork (leaf 21543583816) (leaf 23019978824))) (.fork (.fork (leaf 24764809288) (leaf 25570115656)) (.fork (leaf 26912292936) (.fork (leaf 28522905672) (leaf 28925558856))))) (.fork (.fork (.fork (leaf 32281002056) (leaf 33354743880)) (.fork (leaf 33891614792) (.fork (leaf 18322407502) (leaf 19933020238)))) (.fork (.fork (leaf 20335673422) (leaf 20738326606)) (.fork (leaf 21543632974) (.fork (leaf 24764858446) (leaf 25570164814)))))) :=
  ⟨⟨⟨⟨(endpointC h 35 0 19 0 (by decide)),(endpointC h 35 0 25 0 (by decide))⟩,⟨(endpointC h 35 0 31 0 (by decide)),(endpointC h 35 0 42 0 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 55 0 (by decide)),(endpointC h 35 0 61 0 (by decide))⟩,⟨(endpointC h 35 0 7 1 (by decide)),⟨(endpointC h 35 0 19 1 (by decide)),(endpointC h 35 0 22 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 35 0 47 1 (by decide)),(endpointC h 35 0 55 1 (by decide))⟩,⟨(endpointC h 35 0 59 1 (by decide)),⟨(endpointC h 38 0 7 0 (by decide)),(endpointC h 38 0 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 22 0 (by decide)),(endpointC h 38 0 25 0 (by decide))⟩,⟨(endpointC h 38 0 31 0 (by decide)),⟨(endpointC h 38 0 55 0 (by decide)),(endpointC h 38 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26912342094) (leaf 28522954830)) (.fork (leaf 28925608014) (leaf 30670438478))) (.fork (.fork (leaf 32281051214) (leaf 33354793038)) (.fork (leaf 33891663950) (.fork (leaf 18322456660) (leaf 19933069396))))) (.fork (.fork (.fork (leaf 21543682132) (leaf 26912391252)) (.fork (leaf 33354842196) (.fork (leaf 18322473046) (leaf 19933085782)))) (.fork (.fork (leaf 21543698518) (leaf 26912407638)) (.fork (leaf 33354858582) (.fork (leaf 18322686064) (leaf 18859556976)))))) :=
  ⟨⟨⟨⟨(endpointC h 38 0 7 1 (by decide)),(endpointC h 38 0 19 1 (by decide))⟩,⟨(endpointC h 38 0 22 1 (by decide)),(endpointC h 38 0 35 1 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 47 1 (by decide)),(endpointC h 38 0 55 1 (by decide))⟩,⟨(endpointC h 38 0 59 1 (by decide)),⟨(endpointC h 41 0 7 0 (by decide)),(endpointC h 41 0 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 31 0 (by decide)),(endpointC h 41 0 7 1 (by decide))⟩,⟨(endpointC h 41 0 55 1 (by decide)),⟨(endpointC h 42 0 7 0 (by decide)),(endpointC h 42 0 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 31 0 (by decide)),(endpointC h 42 0 7 1 (by decide))⟩,⟨(endpointC h 42 0 55 1 (by decide)),⟨(endpointC h 55 0 7 0 (by decide)),(endpointC h 55 0 11 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 19127992432) (leaf 19933298800)) (.fork (leaf 20201734256) (.fork (leaf 20335951984) (leaf 20738605168)))) (.fork (.fork (leaf 20872822896) (leaf 21543911536)) (.fork (leaf 22349217904) (.fork (leaf 22483435632) (leaf 23020306544))))) (.fork (.fork (.fork (leaf 26912620656) (leaf 27717927024)) (.fork (leaf 28523233392) (.fork (leaf 28925886576) (leaf 30670717040)))) (.fork (.fork (leaf 31073370224) (leaf 32281329776)) (.fork (leaf 33355071600) (.fork (leaf 33891942512) (leaf 34294595696)))))) :=
  ⟨⟨⟨⟨(endpointC h 55 0 13 0 (by decide)),(endpointC h 55 0 19 0 (by decide))⟩,⟨(endpointC h 55 0 21 0 (by decide)),⟨(endpointC h 55 0 22 0 (by decide)),(endpointC h 55 0 25 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 26 0 (by decide)),(endpointC h 55 0 31 0 (by decide))⟩,⟨(endpointC h 55 0 37 0 (by decide)),⟨(endpointC h 55 0 38 0 (by decide)),(endpointC h 55 0 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 7 1 (by decide)),(endpointC h 55 0 13 1 (by decide))⟩,⟨(endpointC h 55 0 19 1 (by decide)),⟨(endpointC h 55 0 22 1 (by decide)),(endpointC h 55 0 35 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 38 1 (by decide)),(endpointC h 55 0 47 1 (by decide))⟩,⟨(endpointC h 55 0 55 1 (by decide)),⟨(endpointC h 55 0 59 1 (by decide)),(endpointC h 55 0 62 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72020360470531)) (.fork (leaf 72022507954179) (leaf 72020360486915))) (.fork (.fork (leaf 72022507970563) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (.fork (leaf 4243715) (leaf 4268551))))) (.fork (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019)))) (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (.fork (leaf 11545476112387) (leaf 37934560485379)))))) (.fork (.fork (.fork (.fork (leaf 37935634227203) (leaf 643768717489364360317315907589)) (.fork (leaf 4243717) (leaf 4342021))) (.fork (.fork (leaf 8246941245443) (leaf 21441080778755)) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 21442020302851))))) (.fork (.fork (.fork (leaf 648721082183211673325238550535) (leaf 4260103)) (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 22541666164743)))) (.fork (.fork (leaf 13745036271621) (leaf 22541129293829)) (.fork (leaf 22541666164741) (.fork (leaf 22541666230281) (leaf 653673446877058981934644903940))))))) (.fork (.fork (.fork (.fork (.fork (leaf 18143619719177) (leaf 4227337)) (.fork (leaf 14844279480323) (leaf 14844413698051))) (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 42334217707533))))) (.fork (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 43432789811215)))) (.fork (.fork (leaf 43433863553039) (leaf 43433863536647)) (.fork (leaf 43433863667727) (.fork (leaf 668530540958600925356459376646) (leaf 668530539777937239348428750854)))))) (.fork (.fork (.fork (.fork (leaf 44535522664463) (leaf 61028197326863)) (.fork (leaf 4210959) (leaf 4260111))) (.fork (.fork (leaf 4292879) (leaf 18143082831881)) (.fork (leaf 79716807745551) (.fork (leaf 79716807745545) (leaf 79720029102097))))) (.fork (.fork (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)) (.fork (leaf 673482905652448238364382052364) (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)))) (.fork (.fork (leaf 673482904471784551806394269704) (leaf 673463561658670717739598970888)) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309265) (leaf 4342033)) (.fork (leaf 4374801) (leaf 29139004497941))) (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (.fork (leaf 46732801187861) (leaf 683387635040142859982180859908))))) (.fork (.fork (.fork (leaf 683387635040034771392100712452) (leaf 31339638366229)) (.fork (leaf 48933971894293) (.fork (leaf 64327134912533) (leaf 4325653)))) (.fork (.fork (leaf 4342037) (leaf 47830836387863)) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599)))))) (.fork (.fork (.fork (.fork (leaf 47832446984199) (leaf 48934106112023)) (.fork (leaf 18143619768341) (leaf 18143619768329))) (.fork (.fork (leaf 18143619751945) (leaf 48930482233365)) (.fork (leaf 48930482233353) (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568))))) (.fork (.fork (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580)) (.fork (leaf 693292364427729395758477246472) (.fork (leaf 693292363247137775041065943048) (leaf 35737953378329)))) (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (.fork (leaf 4342041) (leaf 85218258296859))))))) (.fork (.fork (.fork (.fork (.fork (leaf 85216110829595) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (leaf 4243739))) (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 4374811) (leaf 18143888236565))))) (.fork (.fork (.fork (leaf 51129505521691) (leaf 51129237069845)) (.fork (leaf 703197093815532109814848192524) (.fork (leaf 4243741) (leaf 4325661)))) (.fork (.fork (leaf 34636831121435) (leaf 34636696870927)) (.fork (leaf 708149458509379421723259224078) (.fork (leaf 4325663) (leaf 18144022437905)))))) (.fork (.fork (.fork (.fork (leaf 35736342749209) (leaf 35736342749201)) (.fork (leaf 18143888220177) (.fork (leaf 35736342732825) (leaf 35736342732817)))) (.fork (.fork (leaf 35736342700049) (leaf 53330676293657)) (.fork (leaf 713101823203226734181224775704) (.fork (leaf 713101823203087120943374598160) (leaf 4227361))))) (.fork (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 29140078370853)))) (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 30239724216359))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 25841275035655) (leaf 30239321546759)) (.fork (leaf 56628540153895) (leaf 56627600613383))) (.fork (.fork (leaf 30239724199943) (leaf 727958917284696619459446849542)) (.fork (leaf 31339772715047) (.fork (leaf 34638307647527) (leaf 4260135))))) (.fork (.fork (.fork (leaf 57727112241161) (leaf 57727112224777)) (.fork (leaf 57728185999369) (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256)))) (.fork (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)) (.fork (leaf 732911281978543932467369525284) (.fork (leaf 732911280207620468745741565960) (leaf 4227369)))))) (.fork (.fork (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4309289) (leaf 4358441))) (.fork (.fork (leaf 737863646672391243276268879882) (leaf 4210987)) (.fork (leaf 4243755) (.fork (leaf 4292907) (leaf 4309291))))) (.fork (.fork (.fork (leaf 4358443) (leaf 95111044505643)) (.fork (leaf 95110776053797) (.fork (leaf 95111849812011) (leaf 95110776053773)))) (.fork (.fork (leaf 95111044505637) (leaf 95111849844781)) (.fork (leaf 95111044505613) (.fork (leaf 95111849812005) (leaf 95110776004621))))))) (.fork (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 95111849811981)) (.fork (leaf 95115071168557) (leaf 95115071037453))) (.fork (.fork (leaf 742796666782183246296282071052) (leaf 4309293)) (.fork (leaf 34637770743847) (.fork (leaf 25841409253391) (leaf 61026049810471))))) (.fork (.fork (.fork (leaf 61027123585063) (leaf 96211495673871)) (.fork (leaf 747768376060085867642511212558) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)))) (.fork (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)) (.fork (leaf 747768374289135386171611070478) (.fork (leaf 4210991) (leaf 4358447)))))) (.fork (.fork (.fork (.fork (leaf 26941189365801) (leaf 35737416622125)) (.fork (leaf 26941189365777) (leaf 62125695688749))) (.fork (.fork (leaf 35737416605737) (leaf 26941055115281)) (.fork (leaf 62125695672361) (.fork (leaf 35737416605713) (leaf 62126769446957))))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 32439284441139)) (.fork (leaf 63225610018867) (.fork (leaf 757673105447744465411428859922) (leaf 31339772813363)))) (.fork (.fork (leaf 4358451) (leaf 762625470141591779518863147028)) (.fork (leaf 762625470141591777869394378772) (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)) (.fork (leaf 762606125262424593148619816980) (leaf 4243765))) (.fork (.fork (leaf 4358453) (leaf 4374837)) (.fork (leaf 34638307680295) (.fork (leaf 34638307680279) (leaf 65425170161715))))) (.fork (.fork (.fork (leaf 34638307581975) (leaf 65424633159703)) (.fork (leaf 767577834835439090877182820374) (.fork (leaf 767577834835439091427274178582) (leaf 767577834835412069279418597398)))) (.fork (.fork (leaf 767577834835439091427274276902) (leaf 767577832769376733023948816406)) (.fork (leaf 35738356228151) (.fork (leaf 4210999) (leaf 35737953558581)))))) (.fork (.fork (.fork (.fork (leaf 31339772813353) (leaf 31339772813337)) (.fork (leaf 35737953558569) (leaf 35737953558553))) (.fork (.fork (leaf 31339772715033) (leaf 35737953542185)) (.fork (leaf 35737953542169) (.fork (leaf 31339638497305) (leaf 35737953443865))))) (.fork (.fork (.fork (leaf 34638576050203) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 35738222026797)))) (.fork (.fork (leaf 33539064504365) (leaf 35738221977645)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723570810925))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68723570745373) (leaf 35738356244535)) (.fork (leaf 35738356244527) (leaf 35738356211759))) (.fork (.fork (leaf 35738356211743) (leaf 35738356146207)) (.fork (leaf 34638576148527) (.fork (leaf 34638307647519) (leaf 787387293610796814962434359326))))) (.fork (.fork (.fork (leaf 4211007) (leaf 4292927)) (.fork (leaf 4358463) (.fork (leaf 35738356260897) (leaf 70922862583841)))) (.fork (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)) (.fork (leaf 792339658304644129070137081888) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)))))) (.fork (.fork (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697)))) (.fork (.fork (leaf 4358465) (leaf 4399639)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))))) (.fork (.fork (.fork (leaf 54431396159491) (leaf 46734412128261)) (.fork (leaf 802244386511814691661852196868) (.fork (leaf 51132995575877) (leaf 4227397)))) (.fork (.fork (leaf 4342085) (leaf 4391237)) (.fork (leaf 47834057990151) (.fork (leaf 52232641437767) (leaf 50033081294923)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 58829174317131) (leaf 817101480593356630685620125706)) (.fork (leaf 44535523156043) (leaf 4211019))) (.fork (.fork (leaf 4391243) (leaf 822053845287203943693542785036)) (.fork (leaf 822053845287203942044074016780) (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828))))) (.fork (.fork (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244)) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4292941)))) (.fork (.fork (leaf 4309325) (leaf 4342093)) (.fork (leaf 4391245) (.fork (leaf 61028331806791) (leaf 61028197556295)))))) (.fork (.fork (.fork (.fork (leaf 43435743043599) (leaf 52232104534031)) (.fork (leaf 61028197556239) (leaf 827006209981051255051862458382))) (.fork (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358)) (.fork (leaf 827006209980988204657079271438) (.fork (leaf 62129856716879) (leaf 4211023))))) (.fork (.fork (.fork (leaf 62127843434573) (leaf 44535523155985)) (.fork (leaf 62127843434513) (.fork (leaf 62127843418129) (leaf 50033618231379)))) (.fork (.fork (leaf 63227757764691) (leaf 836910939368709852820780105746)) (.fork (leaf 48934106603603) (.fork (leaf 4391251) (leaf 46734814781461))))))) (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557166928214392852) (leaf 4325717)) (.fork (leaf 4342101) (leaf 4391253))) (.fork (.fork (leaf 846815668756404478286534066198) (leaf 846815668756404478836625424406)) (.fork (leaf 846815668756377456688769843222) (.fork (leaf 846815668756404478836625522710) (leaf 846815668756404478836625522758))))) (.fork (.fork (.fork (leaf 4260183) (leaf 48934106603545)) (.fork (leaf 851768033450251791294591041608) (.fork (leaf 4342105) (leaf 51133398212635)))) (.fork (.fork (leaf 67626206978075) (leaf 67626072694811)) (.fork (leaf 67626072629275) (.fork (leaf 51133398294605) (leaf 68725718605901)))))) (.fork (.fork (.fork (.fork (leaf 68725987057741) (leaf 68725718556749)) (.fork (leaf 51132995575837) (leaf 68725718491165))) (.fork (.fork (leaf 52232909938767) (leaf 52232641437727)) (.fork (leaf 4366867) (.fork (leaf 124801482793059) (leaf 124801751228515))))) (.fork (.fork (.fork (leaf 124801348558915) (leaf 124801751244899)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 4211043) (leaf 4243811)))) (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 59930430972003)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 64328477483107) (leaf 57731139264581)) (.fork (leaf 57731139264549) (leaf 64328209031237))) (.fork (.fork (leaf 55531981545509) (leaf 61029942616163)) (.fork (leaf 65427989127267) (.fork (leaf 57731273482279) (leaf 61029808365607))))) (.fork (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 62129454243881) (.fork (leaf 62129454227497) (leaf 891386950410734484999132217384)))) (.fork (.fork (leaf 891386950410734484999266435112) (leaf 891386950410702958152473182248)) (.fork (leaf 891386950410734484999266664520) (.fork (leaf 4227433) (leaf 4260201)))))) (.fork (.fork (.fork (.fork (leaf 4276585) (leaf 4309353)) (.fork (leaf 4391273) (leaf 67627415068771))) (.fork (.fork (leaf 61030076801099) (leaf 61030076801067)) (.fork (leaf 67627146567755) (.fork (leaf 62129722712109) (leaf 59930564993069))))) (.fork (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 68726792429613) (.fork (leaf 68726792233005) (leaf 62129856929871)))) (.fork (.fork (leaf 62129856929839) (leaf 62129856897103)) (.fork (leaf 62129856897071) (.fork (leaf 69826572574799) (leaf 62129856700463))))))) (.fork (.fork (.fork (.fork (.fork (leaf 906244044492244896076461097006) (leaf 4211055)) (.fork (leaf 4260207) (leaf 70926084202601))) (.fork (.fork (leaf 70926084153425) (leaf 911196409186092209084383756336)) (.fork (leaf 911196409186092210184163819568) (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176))))) (.fork (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4334095)))) (.fork (.fork (leaf 4358513) (leaf 67627817787491)) (.fork (leaf 67627683438675) (.fork (leaf 68727329415221) (leaf 68727329300565)))))) (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 68727329169461)) (.fork (leaf 921101138131064978430174593076) (.fork (leaf 4325749) (leaf 65428660084791)))) (.fork (.fork (leaf 4301323) (leaf 137997233135739)) (.fork (leaf 68727732068443) (.fork (leaf 68727732068411) (leaf 137997098901619))))) (.fork (.fork (.fork (leaf 68727732002907) (leaf 68727732002875)) (.fork (leaf 137997098901611) (.fork (leaf 137997098901595) (leaf 137997098901563)))) (.fork (.fork (leaf 70926889558109) (leaf 940910596906454227163330347068)) (.fork (leaf 4243837) (.fork (leaf 4268551) (leaf 4325757))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4358525) (leaf 4235779)) (.fork (leaf 70927023743041) (leaf 70926889525313))) (.fork (.fork (leaf 70926889394241) (leaf 950815326183454877938036244544)) (.fork (leaf 4358529) (.fork (leaf 74225961426947) (leaf 955748349207967563039883952259))))) (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4473219) (leaf 4497955)))) (.fork (.fork (leaf 4505987) (leaf 4538755)) (.fork (leaf 4563499) (.fork (leaf 4571523) (leaf 108311358775427)))))) (.fork (.fork (.fork (.fork (leaf 960700713901814876047806603268) (leaf 4440453)) (.fork (leaf 4571525) (leaf 78624276406403))) (.fork (.fork (leaf 91818415939715) (leaf 91818818592899)) (.fork (leaf 109411004637315) (.fork (leaf 109412615250051) (leaf 92918464454791))))) (.fork (.fork (.fork (leaf 110510650499207) (leaf 110512261111943)) (.fork (leaf 92918464454789) (.fork (leaf 110510650499205) (leaf 110512261111941)))) (.fork (.fork (leaf 110512261177481) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 111610833232003) (leaf 95117487743109))))))) (.fork (.fork (.fork (.fork (.fork (leaf 95118293082253) (leaf 112711552868493)) (.fork (leaf 96216999387271) (leaf 113809185431687))) (.fork (.fork (leaf 96217938927759) (leaf 113811198713999)) (.fork (leaf 113811198697607) (.fork (leaf 985462537371051437238592258062) (leaf 4407695))))) (.fork (.fork (.fork (leaf 4456847) (leaf 4489615)) (.fork (leaf 114908697059465) (.fork (leaf 79724190703633) (leaf 990414902064898750246514917392)))) (.fork (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)) (.fork (leaf 990414902064831194602836918288) (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)))))) (.fork (.fork (.fork (.fork (leaf 990414902064898750246649168008) (leaf 4424081)) (.fork (leaf 4456849) (leaf 4489617))) (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4571537) (.fork (leaf 85222151577731) (leaf 85222285795459))))) (.fork (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 87421711769627)))) (.fork (.fork (leaf 120407194820635) (leaf 1015176725534081272640691126410)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 1020129090227928585098253926428)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122606218076303) (leaf 124805644050563)) (.fork (leaf 124805778268291) (leaf 99517413531813))) (.fork (.fork (leaf 95119098552453) (leaf 99517413499013)) (.fork (leaf 125906229502117) (.fork (leaf 96218610196615) (leaf 127005338443943))))) (.fork (.fork (.fork (leaf 1044890913106887354177939357734) (leaf 1044890913106860332580175134758)) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4555175)))) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792)) (.fork (leaf 1049843277800703140339202981928) (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168)))))) (.fork (.fork (.fork (.fork (leaf 1049828770395719859609753681960) (leaf 136904835539113)) (.fork (leaf 4424105) (leaf 4473257))) (.fork (.fork (leaf 4506025) (leaf 4555177)) (.fork (leaf 4571561) (.fork (leaf 102816082665643) (leaf 129204361732267))))) (.fork (.fork (.fork (leaf 97318390292525) (leaf 95119232770093)) (.fork (leaf 103915460059181) (.fork (leaf 95119232573485) (leaf 130303739125805)))) (.fork (.fork (leaf 97318390243373) (leaf 103915728511021)) (.fork (leaf 97318390046765) (.fork (leaf 130304007577645) (leaf 103915460010029))))))) (.fork (.fork (.fork (.fork (.fork (leaf 95118829920301) (leaf 130303739076653)) (.fork (leaf 103915459813421) (leaf 130304812884013))) (.fork (.fork (leaf 130303738880045) (leaf 97318524280879)) (.fork (leaf 131403384938639) (.fork (leaf 131403384741935) (leaf 1064700371882245078263190896686))))) (.fork (.fork (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)) (.fork (leaf 1064700371365736244199323451438) (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)))) (.fork (.fork (leaf 140203773124783) (leaf 4407727)) (.fork (leaf 4489647) (.fork (leaf 97318524526761) (leaf 97318524526737)))))) (.fork (.fork (.fork (.fork (leaf 132503030849709) (leaf 97318390276241)) (.fork (leaf 132503030833321) (.fork (leaf 132503030833297) (leaf 1079557465668652625654730358836)))) (.fork (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756)) (.fork (leaf 1079557465668652625655669882932) (.fork (leaf 1079540540559590555808458506292) (leaf 1079557465668652625655670014100))))) (.fork (.fork (.fork (leaf 136905640845493) (leaf 4440501)) (.fork (leaf 136901614280873) (.fork (leaf 1089445269836591205483652775992) (leaf 4522425)))) (.fork (.fork (leaf 103915996946589) (leaf 139100905971885)) (.fork (leaf 140200551866543) (.fork (leaf 4596271) (leaf 124807791796355))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 117111747322053) (leaf 125908377215173))) (.fork (.fork (leaf 117111478853765) (leaf 125907571875973)) (.fork (leaf 1119166712108040132263515553860) (.fork (leaf 119311307448517) (leaf 4473285))))) (.fork (.fork (.fork (leaf 4506053) (leaf 4587973)) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823)))) (.fork (.fork (leaf 127008023060679) (leaf 118210990497927)) (.fork (leaf 127007083520135) (.fork (leaf 1124119076801887445271303995462) (leaf 114912858284231)))))) (.fork (.fork (.fork (.fork (leaf 119311441666247) (leaf 4407751)) (.fork (leaf 4456903) (leaf 4587975))) (.fork (.fork (leaf 114912455614661) (leaf 110514274869385)) (.fork (leaf 1129071441495734758279226654792) (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656))))) (.fork (.fork (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096)) (.fork (leaf 1129071441495734758279361364040) (.fork (leaf 4424137) (leaf 4456905)))) (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4538825) (.fork (leaf 4587977) (leaf 1134023806189555049689116655690))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538827) (leaf 131406606491847)) (.fork (leaf 122609439662223) (leaf 131406606491791))) (.fork (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806)) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 123709085573321))))) (.fork (.fork (.fork (leaf 132505178595529) (leaf 114912858284177)) (.fork (leaf 132506252353743) (.fork (leaf 123709085573265) (leaf 132505178595473)))) (.fork (.fork (leaf 132506252353737) (leaf 123709085524113)) (.fork (leaf 132505178546321) (.fork (leaf 132506252353681) (leaf 134705007206597)))))) (.fork (.fork (.fork (.fork (leaf 121510330671189) (leaf 1158785629363652716749034520660)) (.fork (leaf 1158778375661147563935220793428) (leaf 123709890961621))) (.fork (.fork (leaf 135804653068487) (leaf 135804653068375)) (.fork (leaf 1163737994057491022557568221270) (.fork (leaf 123709622509781) (leaf 119311441764553))))) (.fork (.fork (.fork (leaf 123709622509769) (leaf 136904298930391)) (.fork (leaf 136903762043081) (.fork (leaf 123709622493385) (leaf 136904298930389)))) (.fork (.fork (leaf 136903762026697) (leaf 136904298930377)) (.fork (leaf 122610379350171) (.fork (leaf 138003542139035) (leaf 123709890928845)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103322218701) (leaf 1178595087880760525202285363292))) (.fork (.fork (leaf 4424157) (leaf 4440541)) (.fork (leaf 4489693) (.fork (leaf 4587997) (leaf 140202833862875))))) (.fork (.fork (.fork (leaf 140202833862871) (leaf 140202833862863)) (.fork (leaf 140202833862815) (.fork (leaf 141304358772959) (leaf 1188499817268446144018875940960)))) (.fork (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504)) (.fork (leaf 1188499817268455153417690808416) (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632)))))) (.fork (.fork (.fork (.fork (leaf 4424161) (leaf 4489697)) (.fork (leaf 4522465) (leaf 4538849))) (.fork (.fork (leaf 4563499) (leaf 4588001)) (.fork (leaf 127008962797667) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779))))) (.fork (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4555235) (.fork (leaf 4588003) (leaf 134705544192197)))) (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 4440549)) (.fork (leaf 128108608643271) (.fork (leaf 135805726941411) (leaf 135805190037703))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127008828350631) (leaf 132506789404873)) (.fork (leaf 132506789404841) (leaf 136904835915977))) (.fork (.fork (leaf 128108608430249) (leaf 132506789388489)) (.fork (leaf 132506789388457) (.fork (leaf 136904835899593) (leaf 136905372803273))))) (.fork (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 136904835670185) (.fork (leaf 141303956250857) (leaf 138004750229731)))) (.fork (.fork (leaf 138004481728715) (leaf 132507057873069)) (.fork (leaf 132507057823917) (.fork (leaf 139104396091565) (leaf 132507057627309)))))) (.fork (.fork (.fork (.fork (leaf 140203907735787) (leaf 132507192090799)) (.fork (leaf 140203907735783) (.fork (leaf 140203907735759) (leaf 140203907735727)))) (.fork (.fork (leaf 132507191861423) (leaf 140203773485231)) (.fork (leaf 140203773452495) (.fork (leaf 140203773452463) (leaf 140203773255855))))) (.fork (.fork (.fork (leaf 141304358904047) (leaf 132507192107241)) (.fork (leaf 141303419363565) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)))) (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)) (.fork (leaf 1228113899115955198964373258352) (.fork (leaf 1228113899115955198964373520496) (leaf 4424177))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (leaf 4530727))) (.fork (.fork (leaf 4555249) (leaf 4588017)) (.fork (leaf 135806129692899) (.fork (leaf 138005152948451) (leaf 136905641320661))))) (.fork (.fork (.fork (leaf 136905641320629) (leaf 139104933028053)) (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641074869)))) (.fork (.fork (leaf 134705544077493) (leaf 1238016210652010589123188785268)) (.fork (leaf 4424181) (.fork (leaf 140204444672243) (leaf 136905775538391)))))) (.fork (.fork (.fork (.fork (leaf 140204444672231) (leaf 140204444672215)) (.fork (leaf 141304358969591) (leaf 136905775554793))) (.fork (.fork (leaf 136905775456441) (leaf 1247920940039696207939779362936)) (.fork (leaf 1247920940039705215139034103928) (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584))))) (.fork (.fork (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552)) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337)))) (.fork (.fork (leaf 4497955) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4588025) (leaf 140204578857083))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140204578791547) (leaf 140204578660475)) (.fork (leaf 140204578398331) (leaf 139105067245789))) (.fork (.fork (leaf 4465183) (leaf 140204578889951)) (.fork (leaf 140204578824415) (.fork (leaf 140204578693311) (leaf 140204310388959))))) (.fork (.fork (.fork (leaf 140204310388927) (leaf 140204310257855)) (.fork (leaf 1262776220732490710621275799678) (.fork (leaf 4407807) (leaf 4432411)))) (.fork (.fork (leaf 141304358969585) (leaf 141304358969569)) (.fork (leaf 141304358904033) (.fork (leaf 141303956250849) (leaf 1089541)))))) (.fork (.fork (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1155085) (leaf 1171471))) (.fork (.fork (leaf 1220629) (leaf 1286173)) (.fork (leaf 1302559) (.fork (leaf 1351717) (leaf 1368103))))) (.fork (.fork (.fork (leaf 1384489) (leaf 1400875)) (.fork (leaf 1450033) (.fork (leaf 1515577) (leaf 1548349)))) (.fork (.fork (leaf 1564735) (leaf 1613893)) (.fork (leaf 1630279) (.fork (leaf 1663051) (leaf 1679437)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1695823) (leaf 1712209)) (.fork (leaf 1728595) (leaf 1777753))) (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1843297) (.fork (leaf 1876069) (leaf 1892455))))) (.fork (.fork (.fork (leaf 1908841) (leaf 1925227)) (.fork (leaf 1941613) (.fork (leaf 1957999) (leaf 1974385)))) (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2072701) (.fork (leaf 2089087) (leaf 2105473)))))) (.fork (.fork (.fork (.fork (leaf 96216998600721) (leaf 99515533533201)) (.fork (leaf 137998441078801) (leaf 98418035154991))) (.fork (.fork (leaf 138000454344751) (leaf 138000856997941)) (.fork (leaf 138003004481621) (.fork (leaf 138003138699351) (leaf 9663807499))))) (.fork (.fork (.fork (leaf 9664815120) (leaf 1204235)) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 11678081070)))) (.fork (.fork (leaf 12080734260) (leaf 12885426187)) (.fork (leaf 12886040640) (.fork (leaf 548875) (leaf 13422362635))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422911560) (leaf 13825064971)) (.fork (leaf 13825564750) (leaf 16107044875))) (.fork (.fork (leaf 16107266160) (leaf 9866182672)) (.fork (leaf 83572547584016) (.fork (leaf 9663963152) (leaf 92368640737296))))) (.fork (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 100065222246416) (.fork (leaf 105562780467216) (leaf 9664225296)))) (.fork (.fork (leaf 109960827043856) (leaf 113259361976336)) (.fork (leaf 116557896908816) (.fork (leaf 117657408552976) (leaf 131951059927056)))))) (.fork (.fork (.fork (.fork (leaf 10201751576) (leaf 1204259)) (.fork (leaf 11275493416) (.fork (leaf 11678146606) (leaf 12080799796)))) (.fork (.fork (leaf 12215017526) (leaf 12886106176)) (.fork (leaf 1204291) (.fork (leaf 13422977096) (leaf 13825630286))))) (.fork (.fork (.fork (leaf 14228283476) (leaf 14362501206)) (.fork (leaf 16107331696) (.fork (leaf 10200834072) (leaf 10939990040)))) (.fork (.fork (leaf 92369177608216) (leaf 95667712540696)) (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 105563317338136)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10201096216) (leaf 13087473688)) (.fork (leaf 109961363914776) (leaf 113259898847256))) (.fork (.fork (leaf 116558433779736) (leaf 117657945423896)) (.fork (leaf 131951596797976) (.fork (leaf 11274616867) (leaf 11275624488))))) (.fork (.fork (.fork (leaf 11677319203) (leaf 11678277678)) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598)))) (.fork (.fork (leaf 12885426211) (leaf 12886237248)) (.fork (leaf 548899) (.fork (leaf 13422362659) (leaf 13423108168)))))) (.fork (.fork (.fork (.fork (leaf 13825064995) (leaf 13825761358)) (.fork (leaf 16107044899) (leaf 16107462768))) (.fork (.fork (leaf 95668786282536) (leaf 98967321215016)) (.fork (leaf 100066832859176) (.fork (leaf 105564391079976) (leaf 13087604776))))) (.fork (.fork (.fork (leaf 109962437656616) (leaf 113260972589096)) (.fork (leaf 131952670539816) (.fork (leaf 98967723868206) (leaf 100067235512366)))) (.fork (.fork (leaf 105564793733166) (leaf 13087653934)) (.fork (leaf 109962840309806) (.fork (leaf 113261375242286) (leaf 117659421818926))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131953073193006) (leaf 100067638165556)) (.fork (leaf 105565196386356) (leaf 13087703092))) (.fork (.fork (leaf 109963242962996) (leaf 113261777895476)) (.fork (leaf 131953475846196) (.fork (leaf 105565330604086) (leaf 109963377180726))))) (.fork (.fork (.fork (leaf 113261912113206) (leaf 116560447045686)) (.fork (leaf 131953610063926) (.fork (leaf 13087801408) (leaf 109964048269376)))) (.fork (.fork (leaf 113262583201856) (leaf 116561118134336)) (.fork (leaf 117660629778496) (.fork (leaf 131954281152576) (leaf 13422362691)))))) (.fork (.fork (.fork (.fork (leaf 13423370312) (leaf 13825065027)) (.fork (leaf 13826023502) (leaf 16107044931))) (.fork (.fork (leaf 16107724912) (leaf 113263120072776)) (.fork (leaf 116561655005256) (.fork (leaf 117661166649416) (leaf 131954818023496))))) (.fork (.fork (.fork (leaf 131955220676686) (leaf 131955623329876)) (.fork (leaf 131955757547606) (.fork (leaf 2236427) (leaf 2236555)))) (.fork (.fork (leaf 2301963) (leaf 2433035)) (.fork (leaf 2433163) (.fork (leaf 2465803) (leaf 2482187)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2629643) (leaf 2629771)) (.fork (leaf 2727947) (leaf 3022859))) (.fork (.fork (leaf 3285003) (leaf 3285131)) (.fork (leaf 3481739) (.fork (leaf 3530891) (leaf 3743883))))) (.fork (.fork (.fork (leaf 3940491) (leaf 4071563)) (.fork (leaf 4137099) (.fork (leaf 18858770448) (leaf 19932512272)))) (.fork (.fork (leaf 20335165456) (leaf 20737818640)) (.fork (leaf 20872036368) (.fork (leaf 21543125008) (leaf 23019520016)))))) (.fork (.fork (.fork (.fork (leaf 24764350480) (leaf 25569656848)) (.fork (leaf 32280543248) (leaf 33354285072))) (.fork (.fork (leaf 33891155984) (leaf 2236563)) (.fork (leaf 2302099) (.fork (leaf 2433171) (leaf 2465939))))) (.fork (.fork (.fork (leaf 2482323) (leaf 2629779)) (.fork (leaf 2728083) (.fork (leaf 2810003) (leaf 3022995)))) (.fork (.fork (leaf 3121299) (leaf 3285139)) (.fork (leaf 3481747) (.fork (leaf 3530899) (leaf 3580051))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3743891) (leaf 3842195)) (.fork (leaf 3858579) (leaf 3940499))) (.fork (.fork (leaf 4071571) (leaf 4137107)) (.fork (leaf 17650876440) (.fork (leaf 18321965080) (leaf 20201013272))))) (.fork (.fork (.fork (leaf 21543190552) (leaf 22348496920)) (.fork (leaf 22482714648) (.fork (leaf 24764416024) (leaf 25569722392)))) (.fork (.fork (leaf 26911899672) (leaf 28522512408)) (.fork (leaf 30669996056) (.fork (leaf 32280608792) (leaf 33354350616)))))) (.fork (.fork (.fork (.fork (leaf 33891221528) (leaf 2236451)) (.fork (leaf 2236579) (.fork (leaf 2301987) (leaf 2433059)))) (.fork (.fork (leaf 2433187) (leaf 2465827)) (.fork (leaf 2482211) (.fork (leaf 2629667) (leaf 2629795))))) (.fork (.fork (.fork (leaf 2727971) (leaf 2728099)) (.fork (leaf 3022883) (.fork (leaf 3285027) (leaf 3285155)))) (.fork (.fork (leaf 3481763) (leaf 3530915)) (.fork (leaf 3743907) (.fork (leaf 3940515) (leaf 4071587))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4137123) (leaf 18322096168)) (.fork (leaf 19932708904) (leaf 21543321640))) (.fork (.fork (leaf 22348628008) (leaf 22482845736)) (.fork (leaf 24764547112) (.fork (leaf 25569853480) (leaf 26912030760))))) (.fork (.fork (.fork (leaf 28925296680) (leaf 30670127144)) (.fork (leaf 32280739880) (.fork (leaf 33354481704) (leaf 33891352616)))) (.fork (.fork (leaf 18322145326) (leaf 19932758062)) (.fork (leaf 20201193518) (.fork (leaf 21543370798) (leaf 22348677166)))))) (.fork (.fork (.fork (.fork (leaf 23019765806) (leaf 24764596270)) (.fork (leaf 25569902638) (leaf 26912079918))) (.fork (.fork (leaf 28522692654) (leaf 30670176302)) (.fork (leaf 32280789038) (.fork (leaf 33354530862) (leaf 33891401774))))) (.fork (.fork (.fork (leaf 18322194484) (leaf 19932807220)) (.fork (leaf 21543419956) (.fork (leaf 22348726324) (leaf 22482944052)))) (.fork (.fork (leaf 24764645428) (leaf 25569951796)) (.fork (leaf 26912129076) (.fork (leaf 30670225460) (leaf 32280838196))))))) (.fork (.fork (.fork (.fork (.fork (leaf 33354580020) (leaf 33891450932)) (.fork (leaf 18322210870) (leaf 19932823606))) (.fork (.fork (leaf 21543436342) (leaf 22348742710)) (.fork (leaf 22482960438) (.fork (leaf 24764661814) (leaf 25569968182))))) (.fork (.fork (.fork (leaf 26912145462) (leaf 28522758198)) (.fork (leaf 30670241846) (.fork (leaf 32280854582) (leaf 33354596406)))) (.fork (.fork (leaf 33891467318) (leaf 17516986432)) (.fork (leaf 18322292800) (.fork (leaf 18859163712) (leaf 19932905536)))))) (.fork (.fork (.fork (.fork (leaf 20201340992) (leaf 20335558720)) (.fork (leaf 20738211904) (.fork (leaf 20872429632) (leaf 21543518272)))) (.fork (.fork (leaf 22348824640) (leaf 22483042368)) (.fork (leaf 23019913280) (.fork (leaf 24764743744) (leaf 25570050112))))) (.fork (.fork (.fork (leaf 26912227392) (leaf 28522840128)) (.fork (leaf 28925493312) (.fork (leaf 30670323776) (leaf 32280936512)))) (.fork (.fork (leaf 33354678336) (leaf 33891549248)) (.fork (leaf 2236483) (.fork (leaf 2236611) (leaf 2302019)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2433091) (leaf 2433219)) (.fork (leaf 2482243) (leaf 2629699))) (.fork (.fork (leaf 2629827) (leaf 2728003)) (.fork (leaf 2744387) (.fork (leaf 3022915) (leaf 3285059))))) (.fork (.fork (.fork (leaf 3285187) (leaf 3481795)) (.fork (leaf 3530947) (.fork (leaf 3743939) (leaf 3940419)))) (.fork (.fork (leaf 3940547) (leaf 4071491)) (.fork (leaf 4071619) (.fork (leaf 4137155) (leaf 18322358344)))))) (.fork (.fork (.fork (.fork (leaf 19932971080) (leaf 20738277448)) (.fork (leaf 21543583816) (leaf 23019978824))) (.fork (.fork (leaf 24764809288) (leaf 25570115656)) (.fork (leaf 26912292936) (.fork (leaf 28522905672) (leaf 28925558856))))) (.fork (.fork (.fork (leaf 32281002056) (leaf 33354743880)) (.fork (leaf 33891614792) (.fork (leaf 18322407502) (leaf 19933020238)))) (.fork (.fork (leaf 20335673422) (leaf 20738326606)) (.fork (leaf 21543632974) (.fork (leaf 24764858446) (leaf 25570164814))))))) (.fork (.fork (.fork (.fork (.fork (leaf 26912342094) (leaf 28522954830)) (.fork (leaf 28925608014) (leaf 30670438478))) (.fork (.fork (leaf 32281051214) (leaf 33354793038)) (.fork (leaf 33891663950) (.fork (leaf 18322456660) (leaf 19933069396))))) (.fork (.fork (.fork (leaf 21543682132) (leaf 26912391252)) (.fork (leaf 33354842196) (.fork (leaf 18322473046) (leaf 19933085782)))) (.fork (.fork (leaf 21543698518) (leaf 26912407638)) (.fork (leaf 33354858582) (.fork (leaf 18322686064) (leaf 18859556976)))))) (.fork (.fork (.fork (.fork (leaf 19127992432) (leaf 19933298800)) (.fork (leaf 20201734256) (.fork (leaf 20335951984) (leaf 20738605168)))) (.fork (.fork (leaf 20872822896) (leaf 21543911536)) (.fork (leaf 22349217904) (.fork (leaf 22483435632) (leaf 23020306544))))) (.fork (.fork (.fork (leaf 26912620656) (leaf 27717927024)) (.fork (leaf 28523233392) (.fork (leaf 28925886576) (leaf 30670717040)))) (.fork (.fork (leaf 31073370224) (leaf 32281329776)) (.fork (leaf 33355071600) (.fork (leaf 33891942512) (leaf 34294595696))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348545,29856974738307892275596510602104835,20690524044323148489539790337413141,20771693305280312827445610525757467,2535586541190792238241093783580,43974660955555465882030788471492638,204715715923834479875035254791665913889,180786690887054981592196098807461842978,22717804197570936019325552790081575,2228539930171862519384753442860,2795589178279578608743152335584827031729545696354209435696,43567507215594198805125342282715186,42512821916204311943080085215842355,180786690887057399296261342489443831861,32886730854116157514563312765433374896712696565817,29856974738307891843248747082846269,25151990491887668129870123727786047,22717804196366732980586534314741830,22068687851214777970012097658523723,20771524945437478772865064742686797,204715716399240931661029344854877540431,180781498580256658232740009300354928721,43567269502090665129625028923592787,1481004571746774251303190768474697601945685,20771653696034759424101890259423320,18905008394421788279857775110262877,186104251986542214742670987781759832159,196739373710084838569004015051107209312,4753999269073820604872522731617,22717804196366732980586532435136611,145237708900,110339657830,281815159004971260743622292214492958825,3644650234838908665822849798250,319035490701483669729178003869753413739,24989711405599679413259709092335725,147387617390,42269670743487100654289191162679409,29856974738307892383682901658996850,2951377208353343733151826251891,149531234420,129667010677,139865002102,149533528183,146311647352,139864215673,159520016827088088620920342422063812730,142013272187,25963385923326578785330459764068477,3644632100508856551023087980670,42918648374063510722972253082226816,159516447083345077272912675471578501249,101030090274871637800221066389944144002,3288099320137791868688260272259,24177731657999892822884622046400644,3288099321908733349556975440005,1484759985806680735895459857299617038740705919328587911,3268289863133344097525284802696,232140323415797669238149258,28337441763843861024908,2341300881777161219535163002824500014649485,212692057929625910616795628322530791567,162180745131974368052331511499049046164,40648345780556591932503439260586134,28336847139157318602905,20202993461656632660168403024515233,206045106109543777467506054760994902180,212692057483891333409445140783845380261,212692057483891333409445134186775613606,212692057483963869696491774885640048807,127617814890256184926303713363908923565,19229546761166655046053559698624687,3624840776063483376198047174832,36749967911721569095858,265862476112590165051119559366939250868,180786690887016294932716542378822078646,196739374185455023761037313553412001976,24016036828635119678110564402598074,212692056859957463318255550433474908400,6106135764924380318694622358748637938071666103584741036290,1043089252426653173898624286076141053217494652290152751301934158500825253065364779161698439436,20528264767484932970889857001066779,329669314667782341296265542130132848972,25963385847162776283964542435725661,2177964678688214697677821434983189379027311,225277420910215921474229998499474147802009645884714014418359436570406309859704,15482503044321934251022250383706032213286237955411055450393403787302361257840765833693,165508114913033589042080036710906237411,15482488201219850885666798618854605487873802712118471246984847007122996047346388963827,225276647469769504069501031044916336005637208005410945086116662491371684663803,27499806507572680029882160848259125284868876500183484818248691184334967295]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 2240575657571473257007697305086446161257029235548636052819020579390565066853360381811111180308965689410521139560208873323347463389471785250241307893817676133179221745050863762248116816214009995371085406473578845323931013849014296331301309588350937192119718905099671590815119952686207189608706386182852170508439612767401162088757246689692385079966470804197671252350559228849654990804303009498352008327027370252097638990309307080192636940398579731365737468070047192156024596306466605850469571027393848274590104135561088226106095617503480707519120422509266642233935885645541251919917499845618627848007229163947280396035335864091676373492866828483633310898118118542110763171080839195309815439576409494055284510349961601214380425495813175985304361698377983427172342014243986769581877195903363673106284835089887362140108319097072142235523097167526463988587279648328035759460971790650606922423414546292072422762992458115037971554360725305735671934489324693956726407705952362763602303325605112458619965796153560562704545728136517618725290217798189128276419931079026398333037610439095407821945773852139353025640716182986669493879566051559692616523116319739922979009579709265259744467059389773236812305700580300845907088710645029983263846883736205288479722346442873469161712997002655991389692454678239091360633188728558210267359932474744877456632099439120335017879049737317099914408816651817076640219519430737791672799631432529073812857309764634335133404831033531079682098093026713014726589308076758632930398393858936530968222283859411364823367529325752437197454335871988598671704100101102672066714652576157287452298964820320735411950349664353388064897007886659968528801010533040941697115940806020398159560462777634506011711113359398363056565393348200608266065062651270895098248937268069608289261277178094072835311970092765694499447553445437348953361754295879785310469519341065923851383002717992760199554519195864224868911330567808541162706069570497709755188031140485763495360159858125602926464420057158453928675227225511511999220146675443700569513634045236652565027955352962926066151163525542002227341172845007338983143792785295341837587050772204904384395540710955010979916070289562533404995462786219324188049811074758363867515823767581920339938690038686480554954461005773602085771301806664207732580683173032303333358370861506376818731662682503678055392025276743812056778878163762389831717843236744283423662100558679948545900421710615240241126873037461943991742931787043146582817965091344884258033664449062826332023218064312678235068868767277200393631753947293850239279615222409184740033388668556350526791983622348694459798045081728180454420998752529117349915734245412545344827059006395024812662295483217706482778523827880232014100800733508812089738426610819661882396427484468366933185946311528199107081993290109826424926389116682526278316909840236452590979932567595484743463879904932013957466889542606937554435030661089244902567204056086141678427075235315272042830594069842959818817836744132052971799230121812616559198137009175169512128363540111233484503760602962874688667707021209878625649677605462001954311333203761867576721728113582616616792990046828089395911254138026701152718502)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [265862476172014914599720371987679810314,69726994941170833008731430549025833231567435811116171073640263795115146837522090732147059449491723055,26936109646286007343011323707790128,220668399459944399538034935507264639795,2341300876828104719811334990829858818790196,43162096766047774152942870219264821,24990355211806855621439434022065105,69726994941170833008731430549025833231567435811116171073640263795115146837540228456724353982782346238,220668398865760987745790957896868434943]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1493680041043304553943537645442894018445387209433679268301572665328418803665239224929901929046584082976425732952608522258991849758240705020759848518195669394388698438917148224641727801912358905077023064195018851041762295403671073041220466561952681521848957338502053196995924168450345717653338076866452316430297813642027299163380496390069766688874421296790208483813372396650813374379005659666154301000558432359322260688675156262791305945659035980140018066676079354676738295549475647098487537783213190178461285220867002694333492129616811900342764781047170601123042348984685214409565082984085200762860446111282581717325616393268851968170859608553758950903677414989674205148746428008918059442249915530423976381271382482616698006586875396405092800752536577833949952833727509880735192889136989939529576091935116076066492693064841209087668363059839428474213101062516446751234774590923694359467168303263163310400116685648418586645365756949498789136085611730303289891195363777164824058215662206883545412679036949311318302342640775298833562877800275879136047245239693914021410326310282262193081665241061280683938508778202649631088548666923160965978860773324879800776943388051152535849320538495401670552663406400751166892966124279327758862387510035598538465477900820755975456317077258803497756505045292454925626918634466192397242391107625832277465821549447732508861394904545885760691848938740946344125060313622766136009578721202435573469149253703910072958004441817078259854749046174663280576975337620879756236963885911765038058069775543000111133545486320833680579234220262030009228227391707308493814980075998069346771234724907473927309261408926284771238386288041371493654678867529574456236127584982194016138974533997859376197707894678302838149653148310016660588258450880332001110145636172107197412153362415396117147958723060345092443373366053534494349849599226941283987726410654547285453781062943822577662641269253262191288315559238460366533553378634001535312163920497162972856898058896413545841063512162853235317608613590208487580380700173302887923037153837900974560817853507819410868706500860538532230181232087485621027220329075381547285486067194642737250768231497499789202331806493581100566934521665734232005011065009816395931293502670259955661838679691165597983694399788612934105502660292502386085972390413818731659405090633402615964532782730959569200991636875581162785345781199168295632855365873558931136066555868511114818130545251249876281192673784965700628587584828039345256034365738284929248618942642779784363779841433318603382883796625630748178108908940681831751608391668382751080391414108384708058508845955266268257822083072666454101727232101339805162586728893142540267972380582369672803146935029258171372035315239335545496577204239960167682195196484707103562707732099407195828535540537099766)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [43242750948432238402841872903017474,33207904783999414309956,4199373111202938668743448073285,204715715329584574506237204186199102537,38944762048520955705410162441327693,2341300877963929563555027474510490168104016,21073691127132568852409719913462501577743092685209110809964599181722962260122425507208895712838123390474986846510548913329234,172635677713470004038940425531084812924871415277233040278579405617241682520200299053954909447617694167315739042253816358234068051,38944752137747086612768778280244309,2572472061417237957083886533382104488660714907521627069670129761537306072678998989598764536680717804985303355054977291351,180786691213871151963536491380830639193,34888101785837554388561591848637530,40891863459700451058728490971698268,2341300881777161219535163002771723456517214,149533594719,41657524977320113908159717963498964063937754141798,32453915510862602248077773164221544,221997789507062443235937984336842134633,285803329997958016003047179914728379498,42594189297145527381072347183256686,421299791034519531908506520822429292625654658916289633915377554552,159519692466975041696094689461447201919,4912455596463820795857493038208,29856974723800339286011030179058820,212692057454238801643915383324452230279,1508725689655709113839715823289162686991541515308504202,10220401036394316727202820690968713425947832756281706205350860653463514893060068108540413705795392992947836043,44542568424457712653901311507502222,41945152189828673927506035142104216,30830530399281991810323858977592478,4912454387537965143628763894945,200727545010068633427437175704557556900,10073617124970952150459728153669379861736852596974936213431654967742751828990405080823932518396344949008340134,38944762048520955687408959950427304,24502874109260193320881697697502379,24502874146735860711267074377716908,2572472061417329712706739331470898129002092843273112248469740508332420432828097702919861936064365449559436870151632426160,200734117808355358642840545602935657653,26936099741556029352577140663915704,265862475865002157194043504385235358906,180786690887057403723516010550748517567,32453915510862602248077773164025025,42837340469862738669863241236419784,5268800961895575607762986800331,5189572799381311270169442849996,43486615319706200879726026239841488,10128661091754713866750323612860115745418434137466380337027806332782359255706347242345365765531092349033223382,45110475893359959425771834543510743,45434994447018386152554990564087000,138791064793,138791326938,138790016219,138791589084,138791982301,138792113374,138793161951,41944676733798531495709248820712672,41944914447302065171209562179835105,5120248157181329974775091893474,139867362531,139865789669,42269195287456958222492404841288934,42269433000960491897992718200411367,5159862238438462143571863868648,145238496489,145237447914,145240331499,145236661484,145238758637,9926833213547587573716635616370046297525872437668166221512449282021988764920742053107451330997296905068844270,146312959216,10000225169259269862088181885019713079631362517321551217472052124882370296955573566965691924696820927038592242,44218049870799285927118155486926067,140937827572,140938351861,140940449014,42593713841115384949275560861865207,142011307256,142012093689,142014190842,142014452987,42918232394773811676058716882441468,5239090400952726481165407819005,42918707850803954107855503203833086,143085311231,143085049088,143085180162,143086753027,143087015172,143087277317,143087408390,43242988661935772078342186262140167,144159970568,144158790921,147384997130,147386045707,147385914636,148457952525,148461098254,148458738959,148459787536,148459656465,10147009080682634438831274422319046643842342676628321209391257810603133361025236594682173112095868970978088210,149531694355,149534315796,150605436181,150606222614,10293792992105999015574366959618380208053322835935091201310463496323896425094899622398654299494917014917584152,42269848960903835281478738002482457,43243404621879115461828206064211226,127616597381139409817474135336864093467,42188739131948003989034980151104796,101032199744493528359166091868059702557,42837994143311386508185462827783454,42270086674409139736314939791775007,42838013952770161861408697499456800,8762595218031459531729805416699169,8762595218031459531729811590747426,115651598228505712549790953035593553187,127614650230198544068040666104337929508,44217594224227918884573400583509285,45515668438861625791706024665814310,159525209876696388606557190382930498855,44218069680258061298283212308616488,34401264526974030852492955592594729,40242836246231619887554211526120746,26936753373896771997326899487872299,2931508511770125558515583161644,26936753365434291260024493385880877,2931520601028285667213412930862,37159692081219339868212979138925871,32291636424574613711617968346076464,3763492480381300689683561190705,2614616411532981747643557483826,3644650234838872628229737813299,2674044787859293618926168249652,4753961791930654664802058638645,4753999269073784576075503768886,4912455596463784758257938601271,3307908780684068547398021354808,3307908778618033211142551573817,3307908780684086572792720856378,2733473164185317259833700914491,4952064842608042356492755146044,4357781079346364821934611109181,2931567749578026538715247285566,2931509719957967308410813945151,3347527697054273456135469602112,3684254645279851767947855533377,5051104882929962842485103203650,3565412399737351657696087250243,215350837716757361801984392577199215940,3565412400770423373424914339141,3288099321908733349558586053958,3288099321908679299764377228615,3565412400770423369019350586696,4753999269073820613670764811593,4753999269073820613670763238730,4575714142308998702820921644363,4575714142308998702819847902540,4753999269073820613668615755085,4199315081582879438439014733134,4199373110022220940639400629583,4199373111202938668743985861968,4912455596463820795851050587473,4912437462133768681051288769874,4714380351523042100809141458259,3565412400770423373417397097812,3406956073380423191238185063765,3803107770711898492090389108054,3644650234838908665829292250455,3307908780684086572791647114584,3149471793893482829642153792857,2674006099871630507778622297434,2931567749577900431328611145051,2931567749578026538715785074012,2931567749578026538715784156509,2931567748397308810611199841630,4496476307207549781085215987039,4476666848432160529054062220640,24014927634359034497631122274653538,26936159182022499016046890506032483,4753998063689829875798022034788,29856974740725743464459209144702309,40242836246231324739633639013782886,24015403004544226530929624579446119,24015492193046716318264766279849320,26936278003712760627722096963097961,38944762048520955777487549300512106,40891863459700451058748290502497643,2572472061417237930206949627232153695574840373717010910160211939715710094964797050002165606607375371044140545932980753772,181245115454917082018488752111769658049384592708973,58465641185927091345972810622146091599188801688942,265862475865004575045682733644121642352,4549711394572603867728902718383357571207632242,26936753373896771997313703469290876,2341300877963929563555027906856054395671933,354244615838900883189965544579389298047,1484759992229295328477018051158059450253077572833777024,2341300877963929563555027906908830953805185,863956583244505290817320506776095881596278152891905689750813644167,34238985495089327314007140776121736,285803330275256584802972368094839117193,1481023850745019859579198114395175669470603,203386082170886125924148074849304647052,26936753373896771997313699174061454,252563705030931376126233574522846287248,81320617685381837403915198468225725629128807203249520269365151725256860931826206272152848314128040242242845250962,366249468353115024434888710201147541216645870145312877338913204878171443578600271869948124791298649658470320655496450663008802198,149835186243698471462217663718512755161662573675147376402233989625043130834477429583565464422901192088,372203474579307724337596985681841821082,3479275619725248328983523385117586881175983516,40242836263157024156074383848740253,40242836246231324307301269732038046,329669314667782341296265539930570528159,4753999269073712500876392699296,2874788520043643710325391624171279861749153,58464347726363382975652953351218050100584639698338,3746884554131760994724474461358798584930211236,212692057483963869696599885472127686053,212692057483963869696599885471321462182,329669314667782341296265610299314705831,329669314667782341296247582706665690536,82523071487762040016594612533781866187144383645731564707312440087448654112529874349862510441746701784829900461481,38944762048520955687397962955101610,2880193821793923874703267948386641013478827,2572472061417329717194704479175380291964949340620076659485525637574403525421468052208489525030322949540764569611708503469,84326752191332343935613733632116077024168907843293154368015639553585390643817893634442631272506204148758426523055,101033011130056508903720690379796518321,212692057483963869696491781488079017396,3763633938869511260075741550015,175397146440018657051985400766827420561547909273024,301055737132834089115325891,24709541579446216627731611522738312573252985689795654830069189,3644650234838800511252675728855,265862394982955378107502585576793052632,1889953984902782118533616584778842886775794001421520024782504009315512797692171750,101033011466776199589308067765889013224,230707052368247775249723343040656805020110292078519622526319465659763534861813,41378651200962255605644567039120886,41378641290188386404914592797890039,763345603592897380508211488425966171303448264135415291,697774284895650402632066362629167317268966800951795551572268422655]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 19227881459782226425511299782453486887484696585662506541796404343157073169085548663563342702599690592601504831595636571209892864160758377170047440459037558585579943642809982220247798363890895647704311359090571727619140770522702051410119580427135387957539445421218850036679353427843619335246993264613591208373196015733084391641339901367328104706737816929922989377457358720600189527018545240542496926428322960278414933019645149267741211014329610004658740088674885822529835635612194244821795876909612707104384158147006553832964545402643802260220030802677178882739613137470063920370186665049971355944279513836757709873339977385599954545557397827275927347848744519400863433913109149433420786372819632394842257414997236291921753244523710497310175870741413695285293133886491095567483752797412237100253276786921602218046819106995060703263000296314252891612405358864730056422072643092602197421632112641813021494516507093691898417212018810875156121809576521424505747063743641140229193629771072149178017357237208944752067657111830336676654178442154218812266555894890716837159049559205193067952639605670429223304063408380667188434521113559426423012508911230612250010103230324584251089755423798596479327011843034219422668057802321418062433969833537546699025460425383428505625725191624701024219583553302433890228723924678678107520965538286624532839188274863975352607352754568444316324818244213889062057554649814988278852459200500056970754247886930941677627132485571200452502372935123450233501520304271940709506573949144059389497540085345544759139516666454037217761976814571833831963048186597107444971228589364480194043300609129566898125849258568493412646086860481725260264594522201204069795927427674291441150578026236435034386935131366077261197860794174193962743389418734522158264973730280645281622588387931813917005441970083145569286012278578889167179611747977448031958274636268962659167427812693566555010693770811548142157072806112782996027408500390974635031144573951449860086026697655256523022470474602459157506217606701273804187360101773621047775314081178046279810903851704364083437606028250644969506392068664461389387312982631561109351866843337211345073114504675348179832858604641930590148816488169993852164390441565156854324078356487252200670178740256041111560994890728200757531367408703473416971973289499265342727597557844779983866283619723757973249557444302432092291408063253150964101713838504715903157370407747880661156895962751781563707501749252862065139643575193312382795544315035269794587885839816996214581057206465572640904312120410001978692345304956695410426575771100453207780272481547320835180470437406233874798797900616409774232303435783772592559903243564222059095866480775689255920088247743581566348635937006346993940717464286184445761389317808117493591043534364774584734958131095412908353304075143802618043072492324846257781228689836466776218096437714991552014780890720317741655637189241367832047384113872506478431164225485771587022157216155719879844483888867839882468072160955066436173147736428286597429485052316798417105135952218448210235665996570614704295719083489859841399432406167770078340756181964817019268013003783760964000496239352793696684696085247847080727675754274089789068309626066211004738392956965642433628377808807241017743899849714900320414948050752651082684800134100021940194626624321516074228763377028983414383447724518505669216583583524596858857780321581028383163133562379605635325347946235517132591191329148799775367062582160056081458916405377491885336141564672603932006421812143835801709410578453925683948598644500057247689390154705191103187486465932865956297417014611323475542514370761398344711897359667516620596714326766833691374914163339848813703273404008359956858287479584748214353932667220818433290683411083349990021153551174199477738957286320031016646412461338385077369480445618438079455255314621755149849427018335875449775163520902505965096526613337573802472077791713721362919429089273596323656722273640029041642153712219001731024679679852936394196589937434176)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [30830530399283615249887734573471239,314022468434725911711587239776360891412977582215464683947005069703511178266320743802737711191543984523325928588285483,314022468434732630945646891048693619262950786532362335018278870646047416116711145375959708992232110541899254391215660,2572472061417293016733805205016164394776580192396338588116025187674022749094943288399192891463016048370924830570691270190,38944762048524497642419495325668912,334986226650931676194563843172215821874,41378651200962698327502338215843380,334986226650931676194744017943636219446,38944762048524497642430492320994872,84326752191332343935585214133193770670705421475433899850362930851079593200483904757066370416145677762468522333754,5620408538847735341439116704470729969573631548,371667483073319901951898608071799606218257924759992611850423304982191007644341832841323776639599016752031086688104676859094079099,4728248030571272513877362856824835262816523929,26286993318060046824709804441835225,204715715834672574343773432228915320541,36997412994932236559161740448995039,24015403003335005581424214561461991,34238985495089327314007143192041194,38944752137747086612753374111110903,8141586134879372922817173994998779313848241154857617168124,36997412994932088985341109347817389,3288099320875715681430851164078,43486476661956663344217073532377007,15482503044323591115001056980697859056760432928512692720787094278770244265757548582834,83124298388952141322905800067637630112689072010392840076560797873655102179625225234012956528972676186516171626420,2572472061417329712712207925599288937325776170533672839049331266508448050845542727664407601711528968492651005918230714294,212692057483891333409445156183183169467,24014927625896553688260121381279676,265862475855098635551324661907001448381,751327671079381300143742187551609514912241527158020030,34401264547527393225536329593558975,4753999269073712500858944395203,180786690887019922300633359198328100805,5268825141150053860269454464966,11240909647793338245559957897831933917141211079,212692057454238801643789262742871119818,341258444614200906683808091031364788934652587824748492,2931567749430452586125570873294,24015403004543931401038843735185359,29856826164950110498593756398720977,3044700021336636636789953397324182374340238074611208141364064456846947354483917202906595575645957808200241675057144685090424429320146,24942182689189759611727714383747641438936863532606063795980832314693230344944393242174486123051397092503798888598643752570669430890141652,676029001627746631816143314661358633125311324110786373593047635347987100954418789808434769818262257343571967722231765,172635677713470004038940423290792857596823207581563690563516001823843293842245836803351269427283984370680376780629043938800539607,212692057483891333261871203593506691033,29856974723799896564157659196331995,329669314608361220295993045049566205917,2931567749430542671314674816990,3049099504547007381474554782094345973372895,2931567750906282192812317612000,24015403015424558925480083706877922,15482503044322818119410216437553666364103857901662018196582211195476066063044483061732,8511596062155432206965277109061790716650937194283639823633889030273478643337680811764708624406508,31167254009715957096909731941313799628523241045557945027872009586435843523130797199612480082087298871386525782400297273813696220537777873471904063332949385743802570070258980863]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 290600424792694820855220106821681621752317602091042600843486887692790087023828359561286258448417859744626029931867637027547712338596385969009329461694790379109950996763348117502227884551862428615283833865218046358443685005056749534575886010888500376436331222653947204670051877651447893960522432469886754956335292136994593011598651755613884336613262880796661530191541696925507194705157857790446015865103993971330455892594405100024391847099755431979974554388629440533093151404684005618763174170176124966113400948919264307610847772068752657715936502005143386116336569686729552895239467691894443391987135430848956995484852265091507408594802390184896345902834373685438016926231758492924733999646779286892678645164772298751935527473827568614341042589585712265312688953037361158393735621245294298764200314480067718390226717386344467359282850452777087585500019118302066950334575779425977936095913153163190746076358266785000377038859047704620328689866761981735768824749419725570469313281390093553393510117912315311829520508685235777526203695451087750647367348638670714460831965228181928551711924985717123893206551980682060595511252201244454142797383977278835880986163556093187629542510105022739705782315984278071343940694322398571099660411832356593315838717618429654891236260004267839175165812557562894841899337220018240162669841176372674132916366641652723390943898468272652850475870589192057929279799917329992027450327849375674749293616666075921569747305251776659077100378151053015080798524311892474013274550579118366740830724787568044770500312800962574850655117714405548409066058691959550052512950050727848670852352621943238440753877348435684648527860401486619343433746855931379187134497481863807588115934731936786228635837729636405769604252479136670114041430604332450068374185806705655089169315769705829960428203739447057767729574196922989448249587112655669480780750933852399995410655240129165425528511864087189401544014477681996979565240894884891259760076412863053626973468706482299365208285643818527811439200395976448227225639892162299045532163460140526689330758882604771774669169309668118740574664873531527797930772474671349070699286977975554621377612638057418212156576483404846686497699547684087913743568058232421842700592232834923686511671237301561270669656233022301226107916451374412831740844721952240394735646838567352731914985149921428685538361007175889614379127819205056151212520515316317454266496230772871673577751723102034118099190379931353944817972976490976568201408485368229704869632714112532086145274826080390411183864011755157733598562923539205803088092516287188026703044260421735408073546486571696678939821384428294175547894728763974808247038327863005651657398124539605918674670066652869901791601306217538501105767334662211889625187671640789330112475712956656206895996290157736910658964070678602799381346514047128444126647341949016090512968257643272424117895556961797289199982166057640431558542016154718279318361342054774409116791639028406867319509600730359074521220153620268741327776425923419168190857096714075680548299125315565)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [22068687851214777970012093631698966,1039013191181001509109968845699310837545417549720673025065615551225349234384297576664798435450,40242836246231324307301269463537788,3049094187148236516265884678856758157973629,1030085803425866628615685380227,9927160217373637742910899377953370775169816572433631706821071580682333436564551252865585878787809797229090951,138253991962742876746046859520825104521,172635677713449069317580377960171110171475073454011527226879198404727557947463868765113630632347902250679465125326957043666491530,180786690877151461277913056608269047948,269408099157023010857464874322448136472502234062624910,362234832558000212017263669949102102672,212692056859965925798992848436161452178,285803329829580036330057194135986018452,303083537579696609788990885333387450517,269415772397458143863466829732639541073837354066745495,121319087369427989526499044688662689905019254315161,1390248558780097765702048638909442155055942971076563366100711331372214177919826014703817564848300994924640209263980566552959234687149060539914396,200727545634048443732645679314963470495,993845963730354090201080174089524756296421469681981601,265862394982954168886535065768265521314,206045106109543777319787973784808134820,42090562382727727232096686183595511774431814088377640587085029988177750364702474849048862120296668223470460573863,24015403000916416018380011912566952,22068687852419423748623281525495980,24014917728420868575359661779753133,27098388731365660535821866189133998,2901971893925831704530549098773975979366575,1644360053833817841928238240636792017688756,42090562382727727232096686183595511774431814088377640587085029988177794966192871910295145191733249548990491498679,24016086405474498940258565040117945,24015403015424706445376282910922938,30830530399283615249872344632400064,329669314529122173022133540928552868033,42090562382727727232096686183595511774431814088377640587085029988177794966192872640461901803525725313959507105991,34401432907372293315395946845313227,3644650234838872628229469378765,24014927625896258540359344638302417,40242836263157024156127160138373331,4152127990820226573958276153550868164364326363594021326639509989857493,252563705030939839788697532302248220886,40242836263157024156133766066608345,24989711416483701102559725712349403,24015403004542750683297541253535966,180789044280397931634582743388680100064,24014897915335315691232747059419362,24014917721167018437698118224189667,212692057483949362586764518720271718628,348267877318712142683245419468543039718,29856826167367962137818616701556967,34401432944848993723449451261204713,206045106079863439670147300489048037610,4199393661761154389335370635501,180781498580257865239828013289903986927,41468604950067456088308,212692056859962299464381969707792603382,24015403004542750683273349849848056,2693930422095688636439908980987,14385576708221059822786843096547551597709369273970950866943994216693281290715313791634604009036031,334986226650931677965757552016664303872,212692057483891332376283350872844179716,196739779833645886687998519554443843847,42090562382727727232096686183595511774431814088377640587085029988177750408261942183091722960239374293406356445448,2931567749135250637747737106697,204715715834672573900997489475398572298,40242836246231324739686423089125644,22068687851210498055109441380161806,265862475865002155865823887885035116815,334986226591490000208712833665045633296,303082807254490927555939795688977864977,200391847895579231454959323301154603531318509674228411044616642515660122255075963918811290328726391860871227104742362566528964883,329669314608361220295884897078341966100,285803330275256584802972368088396667157,314022468434721427027215530667987511666850631557252308369166496547327892451757452392842481275314376348161687735605532,2901971893439053865579837921443282954590494,329669314529129429971270148265547831585,334986226591490001536878406972133349666,24014927624687332720740317417150756,303082807343626238195071916825347627303,4912455596463658604682418624809,2341300881777161219535163002560616954566954,40242687687381390667784777257949483,27748455833809861944499745350949165,34888270128757788061640817137621295,40242836246231324739686415571917105,2896650335486922270927977336381814061734194,329669314667782341886867595063940651318,329669314529129429085700331937922980151,3644646608061341673967591004472,329669233478722800228498581110063012156,5051103672675887553964964518207,40242826342710420034693485685020993,4753998062509238274873430645058,1862167348761152628301430196632405077039429,30830530399281401352353118770600263,11770703287353832675223974678889524558792222358777036708175,265862475835275876673440246468148992338,372204529363633854591404245344308795731,29208918073457376189238369511020885,354244615838900884223001227105633671510,4753998060147964961446329063773,38944752108732128964152934479206750,38944752137747086234360845190076768,5620277838513471104152997434859958932336875878,1287211000938231860638403124289886978999019771121834344,41378651200962255371417799433361769,34401264547527393171484336630307178,829430722490882611887124342746459633731324248616651903312349501803,3383679019506195164679838232448158383390542095068301686511282872752494,4753999269073820598275452967282,334986226591506929155026502343768938867,212692056859963508390201584337504180596,212692056859963508242483509958655383926,204715716399240931513455381269547981178,133425568123,42269383506330724808859309045881212,180786690887054981149402183444394678653,42269383506330724898931301593291134,2814891514334511264904423498508034680887679,200727545010051708318298544116743772563,303084186587093367470663023254363707803,22068687892318255800852101250423196,27098388722901556467015580289276317,54455112777958980426142,1426203646406363384273394833824,21905774902143333542426947486849441,21905457970150020451226353882208674,36835133924361464179372770690439587,36672854840491327065958419338992036,3288105366537777359709937375654,25963385919706884966298264565881255,3644646608061449760358647896494,24016086405474351366305971874011567,3644646608061449813135206029744,3644632100508784434046025898417,42090562382727727232096686183595511774431814088377640587085029988177304322565280166389900631751870166853820193202,42090562382727727232096686183595511774431814088377640587085029988177750408261942183091722960239284201619915381171,32453915507237153225034192329906612,5159845313771883211573554452917,5229169955971864506967905409462,5397655544949697129464526444983,5556111869978225804651614345656,5229172374118651645804191095225,5149915193842761513585971796410,5397713584015876623325587446203,5159816296010221388152397011388,5278658539781617894542712936893,4753998063689829893392087128510,40891863459698680045194426265115071,5051103673118555368540612794817,4753998063689829904389082454466,24015403015424558907461287150885315,22068687852418981315028874801879492,1666138785144305195157209197622216601213381,2931508511032147689380639906246,4912447133983047440458673822151,4912454387537965128235332671945,265862475855098636879760462186579237322,15577564092362419610404890259659211,19473292221276414624823875779172812,19472222525010833725941464854567373,2572472061417329717194705146728374480235298075751530412412969222642211642119279701803499175834061527723078852503557741006,314022468434732631493494199118088414553917821895808802593553597784230603012477075256304512384905877227497129827736015,265862475855098635551324661907005348304,2572472061417293021216849238826444696020722403597691256056505142523829442565485110494452072907394665263164530383522994641,10147103151055498116387640756354933022056986649789360234690083798759447205726793946378469132157590393143269842,22124647882680307863585052748018757086106524115,41657524977319446616675792362226858838780171885013,21073691127132568852409719639989362499612207941903414272393804162878529834795354925675811005236023687645181223372319663167958,2986071227425027362331141878681698494126178468379801676342139281565801935249722098030673752257645792137719753031347706327,13471261792859105785240637401434445707944925656,181245116238927652401969836634248923741556356684249,44708187054823611381212000756976018214922591563060259942646604457248242052148536195818115958453795106435844190922306832407002,32887310717063413337113088666322112093838343510492,181245383025747839290583665398798318501103398197725,5659072544369824247978240651234088980783800214137556239335144828395353480701790545242842908432236319997802548443907987934,216639281748683726728715824850448574805035528167748637270526312040511876721768067523425067762246736490229110379001193695717464543,6794604315927633450776279633827625209982678424247710827861520495024609,14185327923603474502562309811594156086965365725000014669761459065959948191423378740069951313385954,330041766593454182076881379,27422946905149825990960749471701476,37159692092101738298115086899845605,26773830569670458164952863059581414,8762595218031459423623622881810919,8762981469831269181649889574099432,43162017529416284924488251405867497,41945072953197184699051416328706538,42269591506855611425834572349282795,42918628614172464879400884390435308,4679299420635788317197371000397850096766593933841573870740065343994314490252376511786219638821286047629023725,25963385923326578695254068902140398,4728297049178066305686955455784187424462182895,993845969037969559076463646693601009167681156938832368,360820133009094493633250073035625753020907086820653040618136297088324844237102272508926841706533160750376255424441185690747771377,371650874001753926377699706789784703411445519527283640446365070032044649545724195504401236710188466505690913861371745251021134322,3288206919405948228712668895731,137186810356,42269383506331905562609613042522613,180784175838518508550489500568850274807,26936991156309077120605513596705272,37484250253795317373506799905511930,41732154157242035508620232254676812666522739737237833083263616543598257175631718445887855897677725110481361343017757767211517,23773068111185942928962422561193472541268744703]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 105814497783252598119170132783805639418358929674948182421074696690867958175444335698860267711288851679161830872919484179123497830093341238425467123298383669651125292178347157815638572386759862602784711918139571405248306033641857267201016377332711631283991501675528883401627086919111959376387937313483199015703134580827953642583265950881393326372076619306863759634333153466241282547813074838275542677379570669038031298531294305958347389774618972614867392176861672280793917047672354779485809952944602110042652002309511620756973119799597834963209224408927762587234551403694617812074820642975263902806216740774594652029478867059516092991166202085097252743845865466487445824369433085356632432738716208229249825114602514386236707041264849709960005814117609187631843342617140566925888053976036623946238596797057028836852048400350700702171850192853589601542486888963677985939295503208657800419184208183055875869948365097487393573998562012562531393283603664928705459490590796388211980442931348806355301371023191054239329310097660557807801824996607328202562199819843452071776209390442722562101386516222834161864321221161469319945958535326863865835001292769832827856101509095975686393145065919461637920737250629785031154257014441715579561167012402257635828036591456907794618149813881901619961956540768903913596722033443031484599068679868300312142212669924941561336449271763484520669180996196080295398590558428562057872677970856420134312577826361139630829208296881272346581183722969135057189769790131314386180678023029928981593836912516988200758976650977688124709713154964706127036393225458571937231452454112190711814053394063352023962237028320188564111111749589908247115630635246429645080458494809687874489304145153368589820023326176915961075208956761684847502047688335200922207152879602517280975451988273496274532600602011421381381205373321218141454762045750374631011862206547992883642623646380306076776298359548405673436000835478062435861221637157052153699563079946895885783250076640577956127734642867621641965465197485312123848234517093246938839946343987707796026691121533761543322885337956212064709129613750380222686558488534605930295022073394643239255298864435182478077210623970464841025259186675909241317163631550303601257568184930920770257495933904848367635525728453841069899667596105643780787580927341086546680409265890139483043720856666291788698088195633697016938782972863721693264588810146111670858742868976104643708812510266595706659179462009571220840178796990549605116490656780309521142402777482354510759102225720595333180311544679433010952904238937263196843923548760087160443402129984684329989203255124921631536660589980417615598130391740183657267499976949522320396010151048866832437223816037931193182055382539438238939147682701135465099439540399126361668239463291089547747575410554944121529620889865227463019116518144368924552078378454012852415679676906924122108633014576410698566249713578252598390582118529837601889537343116424882490427547906028928161939500001239726625707043779555001627340739619103039923478031447015358665137076301921386700366968998148955968599909378839160695714192405358631598644279181190776333977650543031165526382229033639995720346404167852467496400653955479742143763312098345701755338380893771651134921052891284082655272470884388953813729273789431378840890578375051716912515971027909833746857033538441776243335847224301203635872306381991567813061518809387717067607881488812257433184709143474612131694066124227915948909239922481413578202670335220065787333617187338840728492570135748409555936329443963139602595514961701744640882188217037632295487621698425245503693854423520553027848150137416980610589590921180279722140084053847327549267625690302575983267066022602078070000616676567945937118825963061771343894815346092930787560378207650781464535705087013369211011311151900408878204772)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [365738202831140108566859293269215727290094032499424400231748096534158036500245596488468370074761868454335682116164103,336450965775610768980708120467655711082662626968801594081896090981273089973973088961901561632694507018126377003463301468036110856,24989711405600417246976269611571723,3644649025912530536666133600781,43242770778445114142980012639427090,40242836246231324613532849448196628,212692057483891333409246967007078291989,303084186547469613035870263197219166743,36997254528934768365829408539548184,180786690887057399443330880924664699417,37159692092101738279995128829876762,4714380351523042100796253968923,314022468434728152004009916845449671036219093559775099926376154217851321352816308907140290911157106444333387192834589,40242766921589124758391021220960798,2177945402042579981707936028535229224819232,2482843722555667435134981601133584575633953,329669314667792014030970073047151057442,1365044001117487929582151035854289045704156441517234737,11182440457154461119136981285411326733108397118503178574387,303082807343622610384487175481714809396,34401264526974473574346326309706294,1481004571746467187767210688394810408147511,36997413005813602061590875504646712,36997254528934768401858196700043833,3288119873500074831258585700923,36997412991305459100454209546623549,9809162813379557668365207738423880430771185112591521815102,24015403004543193477223899436587584,36997412991305459100317852924877379,329669233399483760924227053562556226116,2341268975356205881830385299460412090522183,81320617685381837403907050324320387684783512564612785458679747937667727275345554627113715295663867920073034406473,40242687687381390649757184340433483,36997412993723310739679069849524813,29856974723799896546138862640339534,29856974723800044570458016686971471,36835133924361464179372773106358864,40242836263157024156133772509059665,334986226650931677965757549813882952274,334986226591489999765774803113902611027,40242836263157024138059985339193940,32291636454800120439294718759770711,334986145461851585159093107324897466969,40891863459698679882996652778887770,1644360053834124854685791491456983064058461,43243523518530599723453031593024095,265863855375867962913309200400767261284,38944762012251852897356972601285224,315971628572131556474181719606844038374655247240072655257643096688,29207858395574822084110632958040689,301056916409315745814026867,73348740552325189606007,446097317110909466358946426,40288013329350044785277,2941563158437869562961677032070,18824324472458768444223765541558928,46359122283477600367916233536352020469203632805537956023296023068293870190448525356772116842370574396634626260968873211828884,112498021908509621698800235128068180631269600057280823090223766,44715231907040337173143,20690524044321821152675001957358232,5051103673118429267748898937498,344805887039305541485336053216014432456145421011989631689400565663152131344481830363887315257282736668788763048123035,42090562382727727232096686183595511774431814088377640587085029988177661161721680726556295977423613658821455616670,2297891166231496493352251136671,16714508108865358656111707921324707,5457542365090772873681190915774975492726186077830761655253376083893958352754528790299444963768786630714598138136544516773,232140616978426982589831858,350923493178663382704348382329758358196,2341312181026748590427299748861601165777593,37484250264677715803402317576215226,47371563053654512605883,2941594590952405942802891414206,2941454345225658593522458630848,12163321420428735275814719365679841826739547524187421055683,5051680052104832021137507619335044160780362269435690588879,285800165773683075890510620397005118169,3307948677597569298569443351258,127620654972331790884080276376581577437,2167055037397761481102588292872912767130334,172635677713451532995481720836338581841351574941258047863537837156893504648088214730728164315478579679947433773913264367308217055,1359049652062766797311001143235856405186394877626620640,122688936675,172635677713467540361314302488288869928394733098311425590943043342856539315581682546434100585342527095689130815441842346844592876,388068877769407265973050094,329669314667782341296679943664056048370,48253138119926265622078694212503326059117619244094042730231649406593401719625759486787797381774676460654878104309,36750111991715876575991,4199393665450719392253900004089,338973910638288843731310175021873175290,11463938866548280968041886031634095326540864253,47375869029320257706750,26504215880093624324621735051709884698653266616533593496583539117323819778,212692058048468163242683309094334929668,281815158925743098524559968990955739909,16714369459580958693520917608536841,2009110840776696811857920514226550019824398,2218308390974365336730546080635478905904438497696918587581600566000549192912819056607147279676151506307008842671253704876256558947091,26123742508572972948245,82523071487762040016586464389876528242799309862977927194619194354739404877396234035441676981776495011525375925016,180786690877116401986188172019386981146,35421207493800379325212,2703769857682865580741826779935,2351396536292164458612805950253708082595751664279502251550076401114359851604459066047831275641741990887664087415198573713547545647906,3000337306230703599036698770371173800858721668773522749319631450722748477067323244333256017845400199337142932845619595461346021448486,25111423198109535113332885581654124277511383157483258131880745,138253748573827632040485981406441773870,552514816676287322310941487,25963385919706884966285067473132336,1486468365370321746775119793369729260952369,36997581370494353021875997641022259,40242826342711010330433475649772340,34888131550802225155689387042216757,212692056859963508242483509961071532854,34401264547526065005911029542263607,690804753951394561520781329496348752537084987077338408121965921428991535086056415772074292843049656977155758307253049,13203522181380874157370691610346478247218813754,4549891071638355204385110300131858758770989884,63583037880682445071679369822354803458437265529661,371650874001753927430048649828790623563556512648162855650892470500621419037760524486806379411881515552582275511248683617919015742,3016268536164266604342101360234427708220789828257075796800,904041079178468957027499746278451503659484231619582785,1436853428632059652737301596544131415868191205905308482,413046755310814839438456815484394333870361783832884797891529513795,169708076022961153039800859241875263068352413461494551525965723862462565167708483051933609527831704426916900607300468297643624637591390886724,16054316580034270824657953804492514187242732182062085843465120472804390451481439221340043139455814,2060145019929749903983484869447,5397709956205057776161970887496,4415972265571236923769334239126186433024465737,24578763327041956166453053532152582210765962979924489775910560962516194364059389096069536402512548950873349302549091868725846175446571850,28337225423931683937100,204715715834671364975213941032007899981,220665883629064880959728941110247463759,37484418636612759533123763828104017,350926333013140101358080030046031256402,38944762048520955651366955906538324,265862475865002155865607695309296081749,329669233399483760923632574006180617046,26936109643867417779956117622102874,8762912169371864912962428359252828,388070943804739122054142813,287035709996602106764203490395947488576733599671470192875501516076610319021678214867952679204128069685868511474772230257439251294,37484418632985982074279877377727333,3288235946022209299714379651947,2297891165050778758643886168940,4179560028158991884237173529453,8032388858218151860399957738625904,45367538330292227469483878624395095022698914304312887030767892251722517600387810097424896012998467738002724564936277580946289,227315350190570389196951915093632981875,36541956938209240966662420811063165305217582472052,1069699889406013868998261840759,180781498580257865092398186884493482872,1486409877147907927196495103754901710281594,22068044119972070678404813124017020,36997254528934767284824751355370366,1287202962679106736687261877935975113250463131167529855,63885037550868899753785064743438316901399294958399254928886513954664535135130197045143513795246947151405780147072,219341036752613524056229324944207616897,1113222863857309863480179035793910118914130648630082939029864075221396495144320166977665683101948179487619,1677031144361581246241905444557472606067588,20690494353107971494438905981705093,24015393153007870083274670648597383,285804709479109633116561196507926567816,290172598959535249886321545,41657524960963959850114272443703956408225908235146,204710522983212065327464236343005191051,285804709201811064316636008327815830412,2078027375915739230887082817089003412489699560479644737932604086557494920685675106863570754454,40891863459698680045194425459809176,110356576607101796621070923332704526101786609884060,719027789234016330381244598827497703819355874108069185410713615594642101133650774034018887379794427747246,14318020388172696730525442357800960131483147187,13634588975388199043094391367419139333993302822670820973507,3288099321908715335158465960934,571203542558136666567694459101925722584428509156841126437799405690146691638153762875081028473192464882664,180786691213871151520742576019911252969,110166583436354460425710693195359971994477966183714641852246230587146674295924868483452222871806239324203711731427277972540958935428135754732,21905626349338176376777806958402541,29694695637511465467954251117861871,180786690877151461277913056608268852208,212692057454238801643879352328409586673,334986226591504508646497609736894815219,107065778460608850265677198616495065101089477778196250826480629,45369000937687789332467952688310670315313386678907759945935785692090680030946950608030066598943211612215288087431038013381626,27748455833808976500777612638624764,27098388731364184778277170989964285,14273783738969229671627673752956562395221728255]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 3040631827473165678073578624268492373159629455456385889068701385266699049329635712093717530941818786756163444540870209362286963048903917633487752602083062343287072731269344922230790290472403188481253064979439541641984864788756978381481388962383316073427575781897775320133592960246360048889350120112212305055887425606641501152612839530639730770814932116362798791351642667491700605631739274329674250001119424459616058665068526730756887194723980913962317600080921378648127797146359382054418719250366629450275742571384670958101159970072586583831241105322347705241910511378949516788109905845312155759788510054350453157320267652467886604654742706486074651260296815593314033345443346442077065332098833186779016647762579876332991498708873164647743421563742606277065917038719995796092164265230823897669038444521421413548614082804255068471013179109953172928728773189824796640834523489832716826000873674826678043726386512588929942292480101154031751728115704323773802618542358256017972852403976045627482851899888528654385057544667829195294083655987414108874737612397348618994035056263429070662966355072029342625732943590282477027962287476032385846412109658578367366737692016783432614691066275529415601330086020166060082348713120337148801063387101982142265336774118984748997739111848254166595936281086987984122978126062427583954546060757931259882754050574824969085393146252291868941432676412968386238643638567192151386012872859852977517855454106139909243021403853867045520897076008297418131356280343920591406149007149698366954459115424843990149853114243946062830771362822138864801887782934070431453542104012042033262135045261117358802680499173665492697447062467361674086847423174952226482863506827003980664715276525942661101278268345047237624185603259632684282102158653052211214082403426257737105470996306137184614416301715504704052943715695761323918510910566696894816098017846910665159626591893872324555664409511590296109741137446839458808200804248393247229348874941210579003832035929195185795921774839473987725329250346506434299659944210457919349261200301994785072634105409431741139365226966850664125366582227595193778794101032509026112814359806713555962947971026405752865989202783839521303773733478370960432430568649777942871464202711962772858849545535962700181153294919938070158849909761925625309182192454685446913489853245690537528842355366333200198065951049317077940624704513873922045105149111168065443490016221094692556061507983498178445972685103571596967954867751422764706793093153106089299344862179646502250705237733531497174601398809617035487689823682713258031144056151961278347294111291316324626746854682732490952140412567307861685371693683723054051378535660328439170953030552347412708643690430589018621801250849000580169160255822310558505543411213104573029042498368030622662704331967964371209322497071198394335945295787762523113433274266745954239628859664669750463747313778836761966430999269522789076737481132090974368093110917160058379013521070667427567647367531996850462589165969308043259719753863893610469012894700751531865945060638736162934342328531121921920869467007724468460174371682606479882987276087040335292477415861045793672901648589094157029218959457878055886603051790296469735648961112660014675901902944398990318890522548149786705638796995697739229293227243412762040086936578743322964183247672287004792713399295329467646086620587340554231056100580868406549775222619691107274637060244996131935956100275915586302217231244170762357414834573808905581332610699995297541490766714510645583295997358530048213390920010137795971018308917728913757937076225173479654029675961209072383771203708787254220837550247920026945618317665714139777903929547135841052769812621382469699860940560272500447384986675811509981758007872102777805581462430429)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [38332820853851932243764156372934119237706220639765362098878350901842813888337471517792776543714273963068000148580,121319087369427323371008308165183199401885728611430,290169057184637907911875687,37484418624523058615119703857110120,38332820853851932243764156372934119237706220639765362098878350901842813931896938121767923226200888974791634164845,101244698732537841961689140817086671829292559395091924025384049,265864828594789900267209424349298170995,1481058415947535167675331137665250783140982,3307908780684068553995091123319,3211666673355196745085684786210872366706302073,159525210124318249928573527304909102202,1227449845708377885680339098739044084466526457231155829168583452941338629287270093522828245991639889321083,30830530399282434243902862874025085,278644593320595867425281739901218278747926050733860478624069801983688388484223,3387302585072822131430645243010,27423036036831769076487460338375812,22068687851214777970012095779478665,3763492480381030438511077399692,21073691127130013344431198481466199972103890802491641507187402149014594476008042247163585704083930117796217715567767419198605,40891873363221060489675868712213647,334986226650931677818183599426451020944,27098319412768532356438579984407698,26936753373896624423361109497650324,314022468434755028940915969007076304795289359481133095840777081768598622720302836165937904239923120598089648979418265,1484780446829603364548063131018593270908791478887554203,40242826352383154955397185897143452,40242766921589124632175881371557021,25151990491888110851714699422801055,180786691213871154472293705198686739616,265859879706664532434231938141869579426,334986226591490001536878400371842358435,38944762048520955651369154930252964,1287211732447286754534100815122849225521768033678695590,10544838503803155858063781335659924559574975337914244177064,53011559360856856585287904925659868458708321626127177141537484621258038447,11388916193526560896631182449946151365831757045602685708746919301971886537044387140055900937750053496133529414529094288822732584779805069704995904691,4912455596463658589289255050421,329669314667782341148691644515498761398,175401428183101427229613827673078337083423846735034,1484751216796856741836021719626562350051278674062744765,24015016766041863045010915011599550,169715753279169237361576680487333813542428279110165264449897228173276358519097580336950118117407386889638199673508144495741430218992576994496,112498021908509621475820009055347863115289884623480265897680067,289791501060241607873256039778228804805,206045106079863439670147307086117805254,29856826167367962137818615896120519,20716317873896625026051059721248107292080226291558219397264440630469723741555734732286810093609515178519455486294313472143422573999398092,371664838849444740957502800406465912741292744831050832871992194152403186468034518798709851823923872145396824276987562032304856272,121319354978374359577964099074269142554329829448914,3288206918668078470170923113683,329669233399483760924100952772989852884,1484780446829679599098476485068340066614505056675208405,285804709479109633116561196501484117206,33207904660844987030744,3307912409379988781548408610009,109644454175810627351872935295226462568360767824606184157174984328540593049854828219977611793536228571,200727544703063131495139386151300013277,27098388727738292781167619959364830,2989209807806712457513357347456443642617056,2814902813746090523622507485805807757532388,82973991663654615996418655512823475942757827671007122679159204463313411408547719568558252453014081489595009178858,41945241321511058780127383565475124,252563705030939839641123597313348869429,46362087840997517501910899095471747350937465204080999087374895266743536087708198066981458983017939671105582859919342144953762,9913353851761654352623507574038777092665721091611062433560555577987246585485191039755238928129449,29856826164950110480574959574228395,5659072544369824247978240884865824152196016169817454891062435283167820119146980421063865558840327629097674625765366406572,180786690887019920381739585985157635501,379100479028485395117565730861025092318829402665852094549154969851527970611207995545875000924163107443389238323851289035582578104,3268310416200443119517873315258,5013561790582493519246620787901787028213122371267070920410704419516959062960493475780209431613786221870995840228890090949,360820133009094493633250073035625753020907086820653040618136297088326451469421597229535220694399780600151739069408647548843957705,121319355060043456867103957465123348651404796468682,80356661767205336419247791762621884832238187176470805066390988,43242859928264339102089824987946445,204715715834672573900997509266607873486,5538081297068896826519112271225646420357898978376101459448114164208581222444536240203559922354490807003089493537316773335,42270017320750506637071800070217177,303084186705946492017031807291598577115,2482865657495113662605295542835860522409437,13247323294416586439866839686248404375354580453,84776730046938696971980846140639459486599932550634,10055363206415895255924204024084043577326511908811555607537582574517684884803495426638705301896913115752275448,1436823097433034953865767490276837830260733393500511743]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 395871158527253946046499103229376132107632440981547546823852900809863013772430810848856894827947842457537757905562164772479176233416228412340008703672189251618328784228301576870823895841855360113997860334071871611836024426706460797860972363072949969695308570152236346231345139909492570058365040434140654993258942800705444632542106797415056412211878966410370854955954391716873473044475808686823003522669560890374049364715358262762577678457580885785071771510976758930432903453958569642283323894310639731251392330624229953341675082028595685851316821693308607532974731309894331963265484576215732259068120074268969651779518887320629734653448783981528571059879464277832939064391207077135740486662528927507492538529710990008700973997732105743815241535365044466412572928654551727086324589276530358412535386766578535557426023202405310868710472269071236279030035951012605879023350505540284646464180442475917797055782919324839666565688279470433341875161171590185221252422052192603246075968033021736456765908719806018029082708466803473836648061703186094423591362918295237766385843206528891798447227670955118446563804833603697607677074528145689368377866629735396058207983645392198748029463264258437029469203302766545471678230871287058501814453658215385367475454792606422516111460298303039983703962150867350124584989540086132668156919351504239693832041292133080025690003442985284971457685749816393912956473446770986073789164223790086446222870547564328368947582908020805491587195410676796001462234476473590250449183043032735257722616444115150525682483731344024359563738492384324426338319809728722513477083902779322656524574493683424282763901090234312624628797367101286128433971104808480314252570544219820788570735953306456222386554554607248173934884438718883897014810445806869086890198679777948308833075112987692520378395467812706490812971981049337519535180941274828956780687665466667477339081362158017141807851071737076676082101463125932542649662879226508240497439662376897614955971042523434798454954023103326375967473807220223714416380105793413733467982417196816094851473922711199450281909908100929401900304733274613710063514352860114892924622313776551919853143091760112210560243076549317411121945951897108023465889082288124706009937323264938832317519271768627607246163738095628856296071523688315669987542025040687327664667809506701998804787638135893500273578670665183305425502150456428465856619988209615509385314726532678714543551411843372779240916404839053890631188970886345386227774711335392212639804691803088329546685581764106076624872492643487712345940598093027626509719259556381879675138794760558080676743173785655253316331474364000183347887253240645321863662429069243439970404611514240972796625813785183326717608874371855980128467610064618379200518136852876576873139628667307174336941619303484944579921030339930290005491511292281033168202396713492780543209265261460352247357604013349178881584582891326135803242904343604877234539039992179571745148099760181900223248187722471603223959031730772056560737170412649560452608714735504700134872234841092449841494088935612869793047319433178659633197032806015899907011051942196276242251798427229868788476)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [353595011656118440685056017081438379911,379785911426032944995498605969132881981850169918599114338458214931599123484063625394898603285568543470198954314036603067853545355,204715716399240931513455381263373737869,181244044981035926398163225265158865411997170147216,329668746621660526839036609379668762513,38332820853848377894452339757811661697702395416973344852998417912452795812407881089480312635639675854033428520851,3367464108536527704703445376918,38332820853848377894452339757811661697702395416973344852998390972226758222519704937310178675409744581513044926359,38332820853848377894452339757811661697702395416973344852998375998411509854184268088053890461579189382216021024664,4679299420635788317193889130592243859582811940548504010375780147976899197084924889389849331326511322824286105,38332820853848377894452339757811661697702395416973344852998375998411509854188920548338032204382307111189308612506,4679299420635788317193889130592243859582811940548504010375778320118592510832894708204007796846567609904242587,4679299420635788317193889130592243859582811940548504010375778320118592517479034667316710386799202227191914396,38332820853848377894452339757811661697702395416973344852998417912087420403075155360028431466749435837397103386525,38332820853848377894452339757811661697702395416973344852998390972226758222519040728990193687890896683168088301470,4679299420635788317193889130592243859582811940548504010375780147976899197085655135368579451726427303142596511,4679299420635788317193889130592243859582811940548504010375780147976899197084843838986851827096730403172622240,38332820853848377894452339757811661697702395416973344852998390972226758222519040323312286217473292677982904754081,38332820853848377894452339757811661697702395416973344852998375998411509848743073449607231871767207983119046123426,38332820853848377894452339757811661697702395416973344852998390972226758222525687112328318113986575334156179447715,4679299420635788317193889130592243859582811940548504010375780147976899197084843759751433101295308250091200420,38332820853848377894452339757811661697702395416973344852998390972226758222519704693881643304375267650101693226917,38332820853848377894452339757811661697702395416973344852998375998411509848739085603320980169048902928415133376422,38332820853848377894452339757811661697702395416973344852998375998411509837850714475848844214009006623387040194471,38332820853848377894452339757811661697702395416973344852998375998411509854184268088053890460250987780111109037992,38332820853848377894452339757811661697702395416973344852998375998411509848739750217318872626985354831945005113257,38332820853848377894452339757811661697702395416973344852998390972226758222519040242182647801538409380089792929706,4679299420635788317193889130592243859582811940548504010375780147976899197084681500474603887931916674765266859,344805887039305541485336053216014432456145421011989631689400565678122292749466740146312527486424539956710437858418604,38332820853848377894452339757811661697702395416973344852998390972226758222519704693881632423747617110267957190573,26445063401436569949072460194258787183366868061860178990448751380410266827274657464542852992151097224964796277614716653772718,38332820853848377894452339757811661697702395416973344852998375998411509854183603474055995584462896647323156324271,2743954517935775102421125473820496109607939982905741472146875379971731234699319945959938180911986906039436191209149800368,24957435293893302142006753274596008722370341680181947341879099949509484551349612887615928455796483543775538372671591587880881,38332820853848377894452339757811661697702395416973344852998390972226758222519704937310178674081542979408132939698,24957435293893301885103542286660399609802220207633016006365355089134980499095998014523563043724210583371086990571922473983923,12721091906644949179571462317108804114910688830215180465827920922428903763186407521316754033943436339030056954426174357922989408327409588,38332820853848377894452339757811661697702395416973344852998387979071404968830528456163641272462120326163196911541,38332820853848377894452339757811661697702395416973344852998375998411509903189581384953170943108250581363931062198,38332820853848377894452339757811661697702395416973344852998390972226758222517711095316501300272187268818517729207,200727545010089185166370624409654501304,2700651025758472931435493548140735050981305,3644632099622890358545768161210,3046561925524084702771428501789599561743435083939577149214520884904172424206054445132270879350952357711855939609075752891,301058098604288307903340476,148112887547411795972980754703655199046873712032893758155765424067,301055737132816496929021892,360820133009094493633250073035625753020907086820653040618136297088322634574673810542019399345020860970664648765252952967507713990,360820133009094493633250073035625753020907086820653040618136297096554576563519158831330557813873812453733173151212661731928154056,2482854357758986126367738331466452502585289,4679299420635788317193889130592243859582811961941268508133495558472908900507877398873323546030268009458802652,34235115409672483733108517895562385371689488372331399348522841413100085217,12587835330101558045231497944659824399278774325929276213826687129272112149118925588433468491786273099357227331318061754480281179498662512310196740071,314022167509355022935508663660852822343668154743043282015044670105167484294318933813299135691182079595003675653808127]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 137348746588927826474486771422378795797653243118303140171288249444492632298433863324661377727681214212702796417809918424851330750399102548529698301830915172682499332176037596532746329012908196072171932914443617843575582028742787212577018759275431302293502517627364426714947258760384570756504620052653085476593181591772340321813176534164568712953970658944983788583920844083097853418811320130309999824738476330946185414203295564763180067114055252824673409930443543779586003137078983853772146349550399499502181307225961043248363789615299951023358523026093169559118552366976195251561337877103317761424989319316210209402028968371600748774267410340441268935812381849415407447367487289334338579042402483162581192177424302364356907168154139524915577999564470863461300881891229576965039360101302278248762969502547331392315597801158317582866550354886081132170979591427108936968601891894151599020374509089738712090449140992594958592116166089941511050940982984180048745548038510117312456021589093876138344250079455466603525319555754921152303322027143742501372180670178690713816848468627320766554899598526646284886521119711213586096450732697831804325270250082968487814639130588235732581557295532003004044792807893063354514242087129531734656026682423731503285670095769108038383516663233663190879688984810015894939447377545540000083681909688610851772235845305442592757629498634308207747120872464601126590380225516127332446447130030618192866518718307654366688937507527885745011640867646272675354922553455736547819983501092089012229795524714182894410442581633854703406124288680518958742397261656879661565208310653514973252241112461368429414349723672848625187697444138690198464955296129555616201764583770175640804773924776905351071079377697852931240455397740432724640053907688600134341415864386660485752719587339115292295561014844139518274781287689359588132112172340079472953058000112092138577050496490298372530506360088858672983351967206433265327273027532622847839849004898299604292588721631035734191758929087211076747126739810570571235780190308584623096606642460109113760795952283181880276860473938265070447001839182029421612145595421427814053810812172180252896173564278621575666811629466291074862096578676305092228996574706557782475951970399392876071614548231618428783636497605125015724154931123178752177462294810960874828767383387398488996254346358085746312362939050706284601543998502078186594929112776321070542558414869882353550980276745237187565583751160687713466545305405711678594648065779670938127753899735483585275615631607464303170683796395048185914485022653496336677614007939276086503801197385248586400934153421678393188973863702604456865341554545699286577421083196825820810448793321558283431979042885580230991677737365660781801852786637806802544156091784754432694871588639240211309860827197110627287105526943564675052117950783501909503420048060505857490125906131977404401794893561885336058135477859104064617123210957164309857208193518968697039973512777540)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [29856974723795764439373782738968927,21073691127130314086313233803581650882438096212065382329261842602543259189996677194702137867770344755160083433297097112265065,40242826342709977006577748664557976,329669314667782341148691582941773865370,25963385919706884966282868449878428,13732644744761057487684876910507345079902993519765057773982,8511596062154764362628864783968754381172060606224965355310806550683826390935911776914519485424064,22896839594830684622980577574443272464435513247928003054785267603220767419965376462654235665707651884035640780006239386855742758405120452,314022468434755028940915969007076304795289359481133095840777081768595699717039066719480933156924711103552168510202332,21696115886713367581569410883856090192613504910596813965337057,980516218044207988565208048098,44045426392711730179840096806106659304309947121673508918988870058556131902086511267474178278363803457747314869986240382476790,43962794396612949104971107392602562924331396536302973766578288959146831178181972349246029627058839047141365968483112462688767]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 18448291474917818057363076240251316056775692734524749682689803171032639192851055891979941977793104427978825582166762001934365031504183016466560624431340028370554021868945499902292742889093689558145345098937668033881286342990311445143518768853131476783846596549237809270722915258212136856082993777908599216718510719561334301082416444347642445069252256117075475036812753413579513379838716630067105586747851649800633521802775206033911681120352302467497628166719835582092716285302577748332923798762882645490566922735632540967038361278079943427454824294465253595583873546906132461539314289549827586215806268568676734041720337307276193514907464289529931067847382035715526572226014485774288316516532753799900750960794623427269718703803195100769450282839345452049943643092419484099910803887674919329643544130319504305708674644562994154896702755103882275350065457450055772712189367823212374205883947790218848563207188621424220671226246473214398249713804853697147435132595758787079409112933617790767009157741486892792667096367684824288332314419437455644380575953534922304981319545654523593496553197489147224470840773274620847923579843615435591316677976796730531504120895754452853104158866463403704397228321776937601287252188983063458850133287061858627642330236311344042257980670582322774185240396022079766783677853848910033759727317607711726629547978606313790877433232757181385785390957275185169205945474803939675842936050553574958646567421905843404938062141349934915167738794943211890907953100996139542437040874246409305874036551656277814747275944605937991713753352171264738262684833760563014812487039512363885600579736893024763458492902951498941445307478497470657795712133770131101260830115506316934102519070514700620914073267109844002935172469664848511150895567692938238957660105423653851453626317162600596102224329331918866653344235006821362473049028653553691044461631418080602480905106842474927509494072098808281329060374235194760608146489363619764622886153382412705101365258689540928403069000087308978373650682078562222031615229188097895611734128674148921101613910595216704581913851498365533228768572346090056815025678526508623191479513408458038633360075428926181614360324707118170512277416046591862638550357029199023991327196821512078829280118145312402322893179553867373274082908391752208806761849951763677766998686085194824499506806506677198043041036306510058949373689675198560662749858008913212271305612780277637298195076590058402301370065645315911999325892690626937291784097978071660986680293958517754023585106968606278596675795905137919570137798619153606057928686681092382215007324430333541435608655784603247042538410724956173069399391955924126122376633244945288853334381245741424248269323064797299101305738621027910530610704969204089414786005197992203273670842011616272276297339034947547585365577251235923579589626548)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [4679299420636222197725116744742934477259060136692719099533216383585242507736705066363394598261831781096465010,181446923735903322568035853023434056310,265862475855098635551324653110103122552,212692056859965926832136617351583408763,13384332785133133221664176671780574043989351529116269881031318463026615794255638533811340530786941,1069691426925276478632840241790,7339766774710786916783191543544501152110346413848578090859551384371157418558897537227838270537516192345727615,7339766774710786916783191543544501152110467741836705902301561790549679425274390269704625393529742522480435840,4991224191936953688893709975346602931691340896406002634006427579100560566252916030755287974286557241730507393,4991224191936953688893709975346602931691340896406002634006427579100484329710445782692733219437034846990475906,4991224191936953688893709975346602931691340896406002634006427579100484329710445782692733219527126633431540355,4991224191936953688893709975346602931691340896406002634006427579100484329710445782692733219437050242837619332,7339766774710786957524906748749891445682139872496572953563539323770110373165708117294593258591176898031755909,3763492480380742175149576856198,1747805223165612392653747998189517231202951,40242826352383154432911458860180104,5159836853800137316764074812041,6770979117945249181903706990101022397749475328000588786026796518464812718097580241841802806353706419631530634,334955385490206921682266293190978529004875486194548519549179123531703645261270955807242563339014128780746807461388939,60127369418430766422287905124716553440803270544392087678148389442245369917694455289629459112940409977061081457292,492563410275784838531382518781678005787060392299659982259793438916621402459469173733136150487262306022758378257883789,60127369418430766422287905124716553440803270544392087678197441272174491375918628319084418618606706650370348786318,334955385490206921682266293190978529004875486194548519549179123531703645127439246075725682326678411270237370080928399,334955385490206921682266293190978529004875486194548519549179123531703645261270955807242563339014128780751206581641872,60127369418430766422287905124716553439898644968553543029262228975889589110443319094323503693276187990938966139537,60127369418430766422287904627939766769320201786715995244160704058222769243235168677902022826659154813265545110162,40888108580347524619417272118039371216415464623357973577780654727991167628987971851828774054680504423273252102803,334955385490206921682266293190978529004875486194548519549179123531703645216669465410181317055942692235450084449428116,60127369418430766422287905124716553440803270544395379290159055554229403367235216134667484311438343248893431620245,60127369418430766422287897166937642388518875872050206874145505021572265853098581777509821715852456047694533730966,334955385490206921682266293190978529004875486194548519549179123531703645216669465410181317055942692361564067350028951,4575734696852143495494330950296,40888108580347524619417272118039371216415464623357973577780654727991792158743888124145405209742990261648852361881,334955385490206921682266293190978529004875486194548519549179123531703645261270955807242563339014128780746807192953498,334955385490206921682266293190978529004875486194548519549179123531703645261270955807242563332969204534772881355285147,329669233399475294901120409456166216348,690804753951394562068161439286520816345182197283016052856672887832992442134858111784087912119549284234905989721203357,285804709201811064169026026941120455326,200727545010089185018760643022959125151,5003631275502857037738672982580388240759162893887786814217377287106757028997042919047517990169733716783577786732064645792,4460688102808745235149595802857950492928090785,2572472061417237957083886533382104488782213232726030457420337176393383112554778379469273010963454379313333474455569146530,181247613138379316961433487673020405765277484491428,157130338433506683903088477199329891199830707315366,270801414923405202415777036700581374083844567437243149876168034867997021365049350927060769723274869810132605512182597299470443176,44045426392711730179840096806106659304309947121661748122331090954169259834413959818272206812726744321384040112870632024285866,1664287923620950975713233509933789797460869917592789675,1676260545301552901382340618968583327043327390255227564,2218308390974365339195726718947370280687029989382672583742249588042903595009890621715145580486475393967530172258468488597156306985645,2795023687351494847228519406464601812714859066870560939610886902614696562013468188245395529527222102357655449491638121029978286039727,44045426392711730179840096806106659304309947121661748122331090953164850032888378568058498619921848217791960209498392192197297,69726994941171829658781659293348909553763483192228404377081409046324640638879856622363494703989629618,1263271719916741504847717972698755879936691,13069553034742291292196923496931323401928383117491194405556,610791223431889807011183684701032709111118046849221519113220119589848826767408847346398536588714131252869242026042037,5538029581334500423520980776712976344828198741991092953710407427368037653566461788490682945050168957255602993664113091254,22124952775017104152805744060629058325168169655,44045426392711730179840096806106659304309947121661748122331090953164384103353736504592962831148259204322017840116160843063992,2528961796748179754042277939428892933464471684547741166579574604331016420830134490629811672897260236032815287532906040762684145771193,23238318483541280446175275881047904752504316605,1619390227322228322839791647250633950893445995560379073,60127369418430766422287905124716553440803270544392087678148386449090016664005278808482921709992785721711233442499,303082807254484882779267769953964794564,1365000886105453913949863205798429324221381430642942661,212692057483963869696599867879135683272,395289707478435967976068662988827247076291536847618398046057671938813146887174221716495911851669102595504225162207945,343618013054247860940617800219011162826,346271357670597051563718682635584578252,40888108580347524619417272118039371216415464623357973577780654727991167628987971851828774053942472508746173096655,610779349182234354056414455564160009531339282852806936723095642668868857348516027795807817586705822817456908801254104,5909997296551411954190862246270349770687724079980865823454,37684225300501149369656421643728872350534186792218558164679430463871957064550259721606810333881338351042896624491536071107295,395289707478435967976068573344323437643903836952273485232709316602312123278553913650686668547988391438713509329871586,30830530399283614961624373072929507,1818544079132577003963809885253118594589438,325625678535043976064479787825211252502204112959585758112464405944263992507826498773985884249233128119466866393761266877224559370,46359122283477600239437750969258875042048768450924142859832960087772443835895192611840632388041345619874062435588158043300619,29208918073456638319475421128958733,676038921945012710251451234400477102475562460876020247743437712641619307357860255778544706966499292371844541404259089,2528945550636690764892710097158281899864375068044781011537380724151806020378694940464651367380576079224797484651620821283276117353236,395289707478435967976068573344323437643903836952273485232709316644216298224105566109025577787962670334121185674109728,87771946927980508229809280727878526039177095475157460765005383104795002153803037151180883709390856997,44707944968897540733520521791310009227736776251485889190802069503203945659700386690334503063340007783595812406982892647981870,193297909203488477777967297443024712809411395035951,3000337322509912921838342338628485024061250925513232966666199857865067215023437087376917811957483090990248612444785612627819702100788,38332820853848377894452339757811661697702395416973344852998417912452795812407880846091397390196119110002474591029,388068582621497687231537998,592309658777674441925358282340291312579871355142467493319506637265209741198562828296769870097250352669648481048175530,3179123114814119026684925682605,30830500677841897014108343892353966,30831689227218593304441755211834288,180784175838539060289296848475253908427,48253138119926265788960835007617572266524233162420103781114099530957857900544423388238847572460105238297509471220,126324811096882151855863925478767292272441753798337468827514586255977181479866079597743519937908057087]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 6098098551653264614761445126647049435814666146904563482383109032735310331990941667306370169075846083734020233206526224075407484036036168223563769433848864678405646919963438660183846364897264985075526718100587874700239807687406002892375748047704441989154445005182419242540749453982018434907753260585118038377522770083919317279637161771284124380410463599668975016379795161081136917804570651575995393887388886361519603335100653655301343133268403669398104974355607765647582585296875016572177196496963976603750578120059885747259532531235052263243825735559392371164689510259222737777959854657202092079102185189913062899483876029310080464063161372137775479926061069719765463743710178796897356896393228279786129500344985422989953821508273304082712184165358115076933574471313160158138909585630518849612708510640065076450715228739154536982739474853776459253187931881578175890800554286623503784954429123473403620755470077876404826251849758428289287139517753343227071818427956619311230794775852981334166718433767568351892086354767506734878646137636731545619725514139968683270750923867055499453262708380262849321976249347587210210114225886533699409990739644224480206230724717777003263583838655426851744447953059444678011407223149867130803674450303594184276016031918304601196288755119726594318157367131126769230743689856273636298289457558468370319661645654586271604704596883786929058248406116539177970788467553414314039197004910429441965839436473132094784372676278388628719975205413693191256340132697903315637465310283902872784968148077715804837927454871341651208670514364175296808085081577232365454185618142798325738077968940760191574953034925196731674740685246825092955592611383271323247219125267421989798240728960932019543081668756603167245341388053160471541540535846586951607038079452685645111010115434945201651809812092786404072230071599109338263261988868325765089199593426683764219901548865245671857579162164088768556279483306878923375255012750377587009368250961137209143718359785571308556893981962316960084225503869419674025364307872796224671074597544816937040982828787401317880573724578270851447740161552257841267886093703077369477264267151694662467424669623797177993237060087168714803443097281090648827665193925739488869698454331818004475801389977398030635171806910217060118576514988589417536640806250568179911295837106406222656222782422380272603548728585826881645227597250033371556450151551867444619849522551475686979015497721530774517695332956030891681928209187986282128879980486811302267995499867327205671977735740898705954126318218177055910874948863524682321474734865226352406561765876871992615799928560041622529179940917021083022097713214336899513946154498158324211789332018378110609909285222536288301598909537255350374927828851152627657056690449119991063347154791700110102486498158555789357683433978547405244173918663654775865216613403267741647690801605855499359505137921751667197710762447092937844342426301174026340222079072862587654794111951706398614184528198518116766749009978217851272031363408962459534784079762807129165974247711915789615943215300792731326695510256254099236075727506677674827452772702489079684796817522146564525753341834663453426568924925246618484115416)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [10714348990231995633521640713852359135641735287494807222290696180920578982652931246013849710732573,38332820853848377894452339757811661697702395416973344852998375998411509854188920548338032203053979386304597697822,5538208132196658737326964521914529568305987590397559396494691982895288613695764926504997858060933507507987818243745228079,82524282463990809356846235401831468095778430815630298172185204131740126761550373422834374539266781631326900561347,5890275649405061721445153041322301906448777187571195013828554888036607291900309759386071957511897497280292294,5528023934987267135700178046142291616924737067378869602536589409866075568352961572096855921688454697856194299428536952281,82373975738693284030261308642908382986151087159717644565560599516257904621214596050514470515759677847631722292712,94907467507474488423020893482681347062075699626710331273902413113243846356032803088904176190371544811629114703916695094729852820980211230186,74558026023221967047845117216793469360855060977138967137135604190176696566463577338480897869181118654589467469301,41732396243168106156291554065977813318947060211757822144667321787484196290171133239420140037340821032221408143583599982126591]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 465746512151968821485647018838113980926833941376575826817937120868940504224458922112157252432454213763605716916903518124826958573506335930213271012888764127327947384090031306259858902826280776955332063665727124791565855838965893562926127857101455837908864354928689917750553529671843632868459225870323973902919647129904536215918758913739669158678770736475439869600075995013940957829834144636556618906748576337154330893780999985248851625748750720703409885522153300297325575124139325934366548121322805982802714160606762770045884191648876656972476857522594020339458051418751778906887642185103866233915061938370787094642193543072618703271881175631931877779748230142118530430060568898041344815013362063286541906912489127608491543084730555274997201435018769325702244992383850425854585463579107547191431859020862742297738541395025340016688140036370766234030432206980873113884452797656205077247035082715251623432010091443174183008670942404663784621520837169225241092963298054901061690496939596468594229229508789077237550942224081292522001678763912235456607350070961824290233558958923260343363602450057800951874960045065012777826533657861186894090252474029108505165639773827409927456223955640486635169038678532716988768018487640254503393505830804669878306016042001267105636808697851623787703366901268824318396866215645072137505760159898550204521827331708537130780404521483105315086285529588782659335738373930991277220056923176214689480653623782503298829728083542254077055523674649497408796357175969481041982946591929843993529680588208444385274687549470378830009626957871310082158557290089269190135321266042270044117245717034553886953858897669211904411705777538568645954791636419082938166823895964854823615687836949660923640826988829803209405050184497702639719186430203557041652628957127796981069575258192276305545933176218172461896028803929796770185827448055224291157929480299306790219954080725246816783014164866259851995397750098186504334141124216998935650319971596630982066828253266427606346477289109350909882629090639847219604048897087545139112008649525970648279244772660194260082186853311793058793274807513364559759293625025812837110644725296390404623705282162174419071788580018367104813972026701868241051845359393847623347116668562796903465355735872499032218503741018027668632212738532574259467678520598715280183366064759911569761627813935229002820243549545393728628107593402934509417579934415854019839409366581269332792687015324884011416406931376977411851817027223473560928583831875000879370837753226270199608210940110941342912907504114742701710696862969505647597528063333695925490201207416843980557781958601490453170423737282203026641589900344689065403260849027157938578632628909359820371212709916709548809627383700390582276026458690958336974597124653285241356388019520186158177124)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [1307903929471679154482622157452680558550016514586768459752282248508855732587025092318406485917,34401264526974473646414918148335519,38332820853848377894452339757811661697702395416973344852998390972226758222519704856180540259474735160839865739168,314022468434725911711353567295993132627578023255845641035762696178987089126934500540481393417977531997028519805822883,3111204832559437802974294851945235569068177773292842579325239739656332030188958996119725958193565393047305967663036784325566954317732,42269383506332938724436915761620901,1480962036369759653480730837909009407911846,402582038136814802204469161,4679299420635788317193889130592251097140569455030764768844179408836263641470552491461615667131979673274263468,2384766726542408392193880989222294662060612524397900205598302556353402256194430108477614078848242479285063477515347558218810362275757,4287430837577995123134490945414407855252064007385719178610188228970344441628368208180921706030914296248007744285262849967,60127369418430766422287905125263003179106623032280442213213302437083178355888504036771466547014977787737889941426,69726994941171829658863176924171980155341677165674520664210111115529251595963638008456301485054076876,7339766774710786916783191543544501152441805486375987265386998872028911753782834214269857872195271941182040020,8511596062154764362628864783968754381172060567311753421337522596855055054543737854706598482651135]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 16434286954150934706460506753414405503774205807633314831721985581966500829652453016024059874814161434171854734006462346744607274464277244379799417954862550634473971965915997808900827695611986470777589847556773430603120414028967096860886831561990806041643073144400999259247997623016821544326339968562293311914158836249521955248195251622130940602213063075175954263733758885614162802384660579067505117670695833764202086094508773373842365569495666070055803638532508407679888945782307042111510620023959003523617770668062252254646122027955621727896910652410283178190974713974325752282406306194993900830642950045872797332593112357593056812103645573495174662614942134608726732600324327965507206874327330910470152069269469388204007427188378858587270695517055188277665605391154500734425067141347848029029183189088452330255491984221797038404493332613735893675917256657715390510973603966594508624754415492218268460166711635145798124045471913515866943669500070141213967956237197186162617515885527807868532042520942938862737868170035076510570814381119219317075638318346762190726377075540677781584242743073721039299286416470521925383643464766025171594954350596520556777381811101691072913192471847159627237874998456350332398493841101658458250026375444057966301657404646922101911672957477736388214215831216794577933601212752759602166475205948407277190331316410158687694284400530060148096754517634874063441477979871695477591999180467907395600817488535760294250945605907041031071300294554987797783211603333872618875170554338714266239160872723003854227833383880224759317310014115185138205289376073271734611531184940108071173640468044994272352711730544293939290984274053566271702655294950587584230530291505301982221220558643687991325905849577454771309916920003187455579005817615561344942187336429174559833876654258702106174299190701614649935647984644787479822611960089117288617500694289751699175160470984735971901979617000995237806805732234216013316824389313884109368926766425936788945427477045111527900704101392552392904948270665407971701587471705165884808901402802275769498346759732669342503646350978668341637564459353243399128402021101213150997481822917475509096839406814280047256152702362784090487077877974267173701878632557225368586618616152866149564313450409994883311034774446031376544109529516485611289851986682958909499736044163021924145715437520226060984635551750373143322775835602978432137889171388810201143666978044447246641851665824122875109600276958383661681690716378570175160329755651263380493180881714358592435676696511748062211262977004802897048924662053996701980785696239711629511650999670017537492302227309979036212477751764143575464797846425328455124244356569197289940632300573655439446971575500426221282294629677992799862321083513187401717980506621976538614780350726402369765537113742)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [60127369418430766422287904627393317031016849420140818291530529663112201900498895597553929018863984793199034083331,12359480894966119806932607741258271276365461969278984923141,53011559360856856585287904925659868458706212235686297595240380746885801990,38332820853848377894452339757811661697702395416973344852998375998411509903194234737732664725816382383020853798919,4714342874379803979978128140296,38332820853848377894452339757811661697702395416978281768478473331548006739791907091708131667827443765549711075337,38332820853848377894452339757811661697702395416978281768478473331548006739791906929409227456073519132109134997514,4679299420635788317193889130592243859582811940548504010375778320118592517479197005828956702452379087970347019,38332820853848377894452339757811661697702395416978281768478473331548006739791906929399327565193152200992685664268,571203542558079628563707169261748518015479973211487305954075126508249901320461570166556966091573803722765,77713256278241229632724327875696175805666166990219036385973219449859775562080845275657232053181496366512621070350,78314483179431330939064034908474246084674341722739566272874285938572021072510185037183938996767997154488796424207,80569084058894210837837936281392009630954996969691553348753285271242941736620209142909090035217375109399454001168,79967857157704109531498229248613939351946822237171023461852218782530696226190869381382383091630874321423278647313,79516936981811533551743448974030386642690691187780626046676418915996512093368864560237352883940998730441147131922,78915710080621432245403741941252316363682516455260096159775352427284266582939524798710645940354497942464971778067,9853441257835905293508650273387027246180058673440147194882635728508188277300176781985895224064348729945204756,9706657346412540716765557736087693681969078514133377202963430042787425213230513754269414036665300686005708821,9633265390700858428394011467438026899863588434479992207003827199927043681195682240411173442965776664035960854,9780049302124223005137104004737360464074568593786762198923032885647806745265345268127654630364824707975456791,9486481479277493851650918930138693335652608275173222215084621514206280617126019212694692255566728620096464920,9559873434989176140022465198788360117758098354826607211044224357066662149160850726552932849266252642066212889,4679299420635788317193889130592243859582811940548504010375783436355583191617221113468912134116566917458274330,38332820853848377894452339757811661697702395416973344852998384986282408384496035986129741786708996471461360281627,38332820853848377894452339757811661697702395416978281768478473331548006739791906848279601133824446894756748961820,21073691127130314086313233803581650882438096212065382329261817916760361164492272736924061938550823251323840515046804635625501,114631144850737244061964525411637884778882709668165195217786957095500718219410324197549148505899060180281170850458009468262747496494108092447,4679299420635788317193889130592243859582811940549106661191219889104981291478504224216517738431353981111478304,38332820853848377894452339757811661697702395416978281768478473336664243730466044547908307557896044032503687784481,4679299420635788317193889130592243859582811940549106661191219889104981291478504214322671782544588370511767586,38332820853848377894452339757811661697702395416973344852998375998411509903192240571210530173266016847075219712035,2572472061417274668739408423288775742485119166511887491364968007417042263100643638961680350759168673731916467586321197092,38332820853848377894452339757811661697702395416978281768478473331548006739791906361422530392050388731131387291685,2824649826625990995847872947945590230680743288930219062799569434035177822203631535284574562485831061147796613782321604646,38332820853848377894452339757811661697702395416973344852998375998411509903192905103999552425385512413278899382311,38332820853848377894452339757811661697702395416978281768478473331548006739791906929300283896913127209401313241128,571203542558079628563707169261748518015479973211487305954075126508249901320461562911378500738131691677737,38332820853848377894452339757811661697702395416973344852998375998411509903192905103999552426713768062976581019690,4679299420635788317193889312784160509831849814958179227721456412064372605433787202083892996004702194996717611,314022468434725911711353567295993132627578023255845641035762769804624295650427065014370629265393761668549123332220972,21073691127130314086313233803581650882438096212066287175855342027253226627878288976417330263105763506623071845010913892608045,2572472061417274668739408423288775742485119166511887491364968610264068009867604187532286727919371051779780314303844952110,1552867664385369772896907021131445814808433695094626521707509878226184541404590761879486130339761066970836430605946838062314079496240,175401428183083481921464366653289968014589962922033,1191613929833533011846217948922722627996605966049000970450821798714189584387942199920413815972315529324594,11585384217219849898358202930993264410337428988841254107893223907071187799497961443015608012806996469746541098881300292405131136615950387,38332820853848377894452339757811661697702395416973344852998375998411509903194234737722757576068183229738917144628,2572472061417274668739408423288775742485119166511887491364971020818268944091391259118247888543493017579552146865050986549,115375427704415945517887032990915072957020294197279963781986017644192175498681135543092582113269716771405865412650617195898830869187476432950,571203542558079628563707169261748518015479973211487305954075126508249901320461561702452681123502516971575,5376638963954068625468761817151691809608147841999725112589244501241364725880610269484582376195228092718887705500392204344,5376638963954068625468761817151691809608147841999725112589244501118699231365843061114722084903708634467969740137167956025,4679299420635788317193889130592243859582811940549106661191219889104981291478504283641269057955641868419180602,91052823015155026116368034068554958087206849621497279419644039014409931652602098969818661243249076283,592299738460408363490083757765488640315914096241454223659402935748474018578332715772159963809040530753498348228028479,8141538270703694170221103742613520822629327571922811922582,1633829685685196928285573467598181064318251457573318259854064720405556740549158965307750066582,38332820853848377894452339757811661697702395416973344852998390972226758222519704856180540259474861283619664669079,38332820853848377894452339757811661697702395416973344852998390972226758222525687112407551112646677838654704036250,81323718544786681614494480403447793681512677010232200581264585531923285349153462920952468053167618551143012084126,41038415305645049946002198876233888786167508306466713285008163632931231518470336874160258997100068936541259540901,330042799737249488999393703,11388916193526560841173049539780358949396896788761149527077407941167008903173911560785023980293794604853911683583286520036735488920009709165767403952,84776730019711453048571793124480709158436853787062,41038415305645049946002198876233888786167508306466713285008163632931231518470336143963802704697210650833639811582,42269383506331905562609615458445823]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 2290169605443835087199379137273808234065795040991868857242697681341902328976213084780081828502385719601339375238991494695243505771295043303861697982389204410838431500461021045557573409068155255163230716332511236507800169757254654682243077307686627465702564273087463706185751662588199632549976379113695599007580453447060390109943583681544507971198041429095711897996588626309878650813511643893080611199566112829344786795324797218842972437287024973484947576332231266864158951224502797758067778964488059271680323847075291337925318204386894115495926869585203600937178350217701561360331199833503776365504917730115929267882695775962152784940571400792621108148108775389291866978599845328366080975089135359379173986461687740552151715869330575605028836735992992318199799481857146262428243643575928368177810525081377429553382300372067283687197216827109368336874586497373751563208943410891202260047107721296109428186628244069522524747979180473995266053590220731642574022872088201555982281160207361209324373999646816838597708012169364286152901274954493398458050659085417497554045368339950859230275463979329283672294284536259536571787086347961584491378819208207779837043656510476131555411782724402819663249120552918747092636797904246661624734685361113611348236049991590367121388510441632021754279063421521927242917808335142795589873818700780392357460052934031449099932580291427468280841224328485480432194377144409394946224471916143340022086166272435139375512808452420518366139948235372237070232047970617088957947656493654421554875446923621834059785983443502999879539385991001203914710549187277790692272129101521868091057879038244712884687155744380142619862659330478683055770588494272847732278566461217815119475972293977230606053829439545483886044187743371210635128357340687569100094014913005345695429427949492621759186758971830864451250677196003914179481277190432888218229930208229577511213516487459757174487350621186968796558198384489004338210036493823220773527044574813967858222222535873199431230820800143633946171009266306611820244503780376827331743439860206400354841626978697970549598427342310756578994311085341214981299844334416320980333447712637981022103370279292213872739004474655785521309871187987622638508373981276865889779693217809273898633861663265427049243393581368730051720167884730637875871451637787402160636490488624763420486424572774009129539391748497399458641206394939288223118304985131894881992023764823899681516016746762111365478922949191581645449955106706476369099911009586549774376988415435500386217718692561130963361220550544781048149592205864331743543183395123352100885877941477040209887437259494198541776138872230954217991057005803537502158118911576300626778820644294055161693689458603716138200919236145254672471080288333850113338003651135222008879176374932172112469222890391275085091440260630052089069362244821611001463761577032120818391203746494777682235623069390830519877956480158340171692281096721178516881450783601574049939836310523489274116552587164826070305356681084566756373621391857106427070553906)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [4842033775795345615286924574392879096455142298071703630511797781050850162226006382949734100154316620525255657242717432328,314022468434725911711653981218115857184767585599690103452454213824955153488895332933872151446886449900025655651838686,4679299420635788317193889130592243859582811940548504010375783436355583191617221113476165984254217465897266075,1112348475743568490200851371365380255089075548794838579691212765370835127809744768524800338844,4679299420635788317193889130592243859582811940549106661191219889104981291478504214312997424148311781918485405,4679299420635788317200852809502458715865348134969101383758259628165777965996159932004534267506511172052560856,175401428183083482408301623105602656685133379578841,4679299420636255592893909422335821282611512277279568972283719293270563394664804171424033562193847298702814205,11770990589345654582626583536585406124803343542680525057023]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 18480716738562176266843263104056358753132945885299584521255165106060217030387125604997134340401260069689442296674275967455238892566104141255300365028526146460623703345896974223744261643951326359901874600155530268288055156832860362503338560163557248400651824563451805779731345602050303423020464606835036640588473666882906227713831736695999530260060195851638910055391079795112933251951818326127364011745432562221472339062794653937752138455841574664265869227433980547650554702886332266502667433549313707653444717427274625182385284237301091465226512100441067519558267713142751412459443989413247352544810964836942290837099467433133522897879078621388586413213951953989459704016258319625780346474324632654928332804055755358741461847941518360960812722242288424521134350360298191869885780828275924834237068912977487197192603712764222539535104000856671493704630783412309996332026147674263423994756699735214880586355494065091787562853011226297454571196401740926902902561605967273790921278108638952232711292266912000098977329775450567308568135687709341418463764051310501308513786713591725214681179445430848455642108454948595434897754207781904933726448829299110631709535756098097961880001384996204485589966888676126881703341435878821672460892322746418567248866916258480377608984300832458596200052683487311972813901785595041211030011142087060553280634903121855020433753835657857174952116425254692903754117604285323901327749347812478813739600196766571332059714745231417361134993005408297912445012985673614411297107240704569547548005839691010995144968669671083237907636930739200044178632446303510411809232253996404547899692578167054528946084952378216774801837683158472316389134461907196442973247111021033902757027750529755342577901885912951848077852277215519384779403719049310883914235373693963995766370754945409076972791028712290074434862093306651490831139697490432222271030672342200586325948416123904788972664713349882221862019142194826302478302446985964692373020198562231856409183369534752502648346667410239710868746089742987174105968820443907721910662448394089387353936863113638831700162571960133784405518992951651988214829954444367022960946282624838791961515739978519548662066800222511927797932369571762681658889717760525972471752669372982027126279348102147386436262218932542813295947189707926880742436631822873022746699830176528879524970158427195228961305832211952276109586362597425033407430959069651687108507445755757283845615901980203220616426772958452232562383815496629490509682850401245482173979874354022035755072087090485791802223498518555625559493978244603861899141367527621249252226050853368372565027497815433676958622139118509535406825850123853633578908524164647655956538384128534356236645021611456190276944301654424236067979262300521383091685951900563081531125380147503238880038260273707272592287796765062258955753643987403966933494)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [7387815280415060154270841510026186832458262745965438868915103176961029,38332820853848377894452339757811661697702395592222871618629595615010203544665610221300172492345833890469543783561,4679299420635788317201846909525539985797292339098988041740571020818874760479136958764754290331179443546074250,571203542558079628564678577822941561338448510078494899267098333004215075746151403778900585113995370933387,4679299420635788317201846909525539985797292339098988090792400949940332984652166413724259956627852752813403276,38332820853848377894452339757811661697702395592222871618629595615010203544665610221300172492345833894868664036495,314022468434725911711353567295993132627578023255845641035762696187968382375909101687678329702432384557037521138199696,38332820853848377894517529882833223563651418841898911042373115179032561138506331889165113511407098269120531115153,571203542558079628564678577822941561459776498206306341277504511526221791238883880566023577340325505641618,38332820853848377894517529882833223563651418841898911042373115179032561138506331889165113511407098269118920502419,4679299420635788317193889130592243859582811961941268508133495558472919792868068012701890798450840893328043156,571203542558079628563707169261748518015479975822908753434264594616387884373088394927602718923747787648150,571203542558079628563707169261748518015479975822908753434264594540151341902840332372847869401353047616663,38332820853848377894452339757811661697702395592222871618629595615010158943175213160053889420909288593746531822745,4679299420635788317201846909525539985797292342390600052406683004852324301239981996789952788264451275896237210,571203542558079628563707169261748518015479975822908753434264594540151341902840332372847959493139488681115,38332820853848377894517529882833201319809599033865280033281365322333045852547174765033669863425482212684278639772,4679299420635788317193889130614487701402619997218184038856150347714810164605624839127357202377250076998347933,172635677713451532995371632903317937880329082019323605865923551206548765390123283166055603163731489617203489345631133976980728990,314022468434725911711353567295993132627578023255845641035762696187969113349865888883624033942963672459875524246875295,38332820853848377894452339757811661697702395592222871618629595615010158943175213160053889420909414707729432423584,35534330794537279670166553935072442682248085357312725957535728031846798761215929561368967376354089524131978065053481699486881,4679299420635788317193889130592243859582811940548504010375778320207822725514322042365766289079398257001606306,2572472061417274668739408423288775742485119166511887491364968007171842976562101367179165875666143868227013653533477153955,571203542558079628563707169261748518015479975822908753434264594540151341902840332372847869416748894760100,38332820853848377894521608431302148716886542595797334804713971684296628648654396087116199418329969088399635754150,4679299420635788317193889130592243859582811961941268508133495559097449548784340329333045860936679268928302247,74556833403941652210716117593368819078284350587588477307197419769233201452387023754050604644014839277936384781480,38332820853848377894452339757811661697702395592222871618629595615010203544665610221300172492345833890469275348137,38332820853848377894452339757811661697702395592222871618629595615010203544665610221300166447421587916543437679787,308697191981920972854659851213393552852375340176198724142005531787603185657027290009708663684239033271000525283126714710284676268,4679299420635788317193889130592243859582811961941268508133495558472919792868068012701890060418926366249036973,4679299420635788317201846909525539985797292339098988041737577865465621071302655812227351342706924093698059438,4679299420635788317201847455975278289149780227453523106653565858627312954527884100772188364898990120354557103,4679299420635788317201349586289130199376168087829601423880791887650857564919444883234660213905995581498698928,4599946617810740651236318179798739162629486396710058097880839965070230747829193582350573738597144880824142884073686281393,314022468434725911711353567295993132627578023255845641035762696187969113349865889548238031835421608911770258025589938,571203542558079628564678577822941892797521037487669426714585990758550299682828445798502242869744207244467,523346227616718025415975518860910457673593305383632267623241192631979859605675854839704894947103368590999117998697652,1101612715269909135595398447376017169196847259581983925,4679299420636122073332808923491383403991365479999011858432011236882869640448752200266426976168545459508456630,2384668572621614244314871383459567413623118211834127812239699486344010054296772391780490123674265024999687538361731518056363295091901,8511596062154764362641530648129842479102552588418851452955732851241710350566961855621590935514322,5295943655263852732042014343026597688535344535973811877813286396349469487692583987596259215642346742964057546754395057365,314022468434725911711353567295993132627578023255845641035763064064730461223620205333824856449131132805314059272563927,27436395176856734131173229066918963590208123961606411303288897699194949741274470739967333601385272421259421662192740925025498,9559873434989176192986397233409228121983888912467737777898192857783697551579435135975234869068083461944880348,38332820853848377894452339757811661697702395592222871618629595615010069712967177142472463625409642850958176267496,34401353679209041055179220847963369,131243555083042870226712770634576925931005384672939563135127791599089645660728589563954536903212117250,4679299420635788317193889130592243859582811940549106661191219889104981291478504194505956795582227383532498191,38332820853848377894452339757811661697702395592222871618629595615010203544665609977871643167268782748290536025577,2024940593141418256849115039772781671240133389157178019976203686681597950103719612894962363882,38483200975587119861350440295029405807736955356531199525715707063200556363083846418710987211492519684536795246062,36997502126614031998874000266898929,138078713597989782368715464247755567286126763308509368983812367652341770219150020047343895431629352436,69726994941178792305626778597580346621016112956906982900772498705660739222879468675903836800552119798,571203542558079628563707191501972718485333229365012112758966847175826734061741601816881469223461816741367,4277166614963834361303520177937695553240521791841048995911881646111681376495893029319491230645812302135976912321127755258,4234887117726303697861339077795136430106498554116411603286364157402761159756747230975603288022722937704754589406109551116970387616929814642540754243397275118738063738646015]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 1254421744902759990946419309733697564239820398979110638025298159737082223525916221870421964066857760857310383551189916110969728712164611203168769838308307054181507955201420240026169770918691771670850808671411618051671498302444958381838165886760102749595600233248240596716909760603053874291569204605732329597236076222873772337845184678045459312113124131429883451464929201056822574706331661540802776320284140129448525745155499050441918616378395667127495990385784304926455924103247797379077662510670561467143418665889795170048327355540104021584113373629336833918361828130190107720434447499820127469181625301343319007983786411083812253057294437016543888983615645770282620732008612503899924492731764434931652025713959152143795387862023857505722847951459996555451837408087120676208295160071568754849804742572301301453547969636446616148550519129342372929471596960479266738469384647696019816403227841875256149790802703263949769566707733561828628684117192300437916400852309772371973245605986510691171531022038654316169125625307266877707560201828983165409580154329285498299427296745154381551941369415716826427218365526666773484928418812329153626880794880798653215651840344185646997223855337096139334599460606598761245493236571478875926923028694540615055016708118826278550444182763437392699172028293502906763250418212018671070380759205571007632797146973522251983600658743473463554173011115841229933869665294353540881970687440923434429434122198922228285659144207885340981189468584376446815813025819312639016036333131103940964378157016023299370759114835257540924033773895262826464332655354277698796442831371067782361050155524468434699017789930646732845961020396700085124959222642231941904614419446053881522327811017580723444558538407431101797249634881617253156492677741265803364225912116124808863152579876009779193665309845944594140929942452431188326400585748556448969224218889660886764071340568468298384670168009445536194106357560667915805104966767513960156047768840020024121399416538178817724062621043288477792590844231972330928547497773198869826812765406431391724181967789889002106354893289168188454216141023854418824150637315115896492581914743946593208475680969111749598433611081131970550380167202886600967634217552694202016115681310980333629780386568344225695726116864767936689308078413892964022989734797982981674866740214463709416923649423997147469147762604692817447498225849007130772137156335550652082347128792636061422605771496107324407974952337878965740547935630006689186399758107673776202625119060029695860053662147676936041843171033333228060691281922838548101394421287065926768494906696881240974182122119874530454182604384600043907494226160086706953694844858914071188796232013275317959480250461759980737481038983016608770467244138303259070616174284456337315439648318455121340415905077973859753341858025681403289665573644195060358746174848377838042056035536533781766756473700002217043110589674395979733944492423375118177043843386255837929657880433764436807617107364914590280015097834451952173020379107245399002191274182221677155039039813191520086543215901356348609)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [38332820853848377894452339757811661697702395416973344852998375999142483767425289385410444277326643427385903525409,8511596062155614295120454715221006882469988185561559364558610167897916934190768464566580467052256,324943386143256340729249817143370906533143132003432430091536221256104120277406650813590157066254268315665056356477932295382216423,442312513862273493670074445499844407696178189718287690439634622179961203978027451027863088035351284824108616777283261376731300490588430532641681269892595430762521669365,523346227616718025415975518860910457673591495690431805257743065157515019563761359841999312521145953876296897195519734,4697656369090224592450999868856516990135981777052076479267201582507520585300090527521713109463469203883405047,38483200975587119861350442781767249232516509054691243568286171252779848279541668621852831671649916855483008921336,4679299420636255609192683970751382325706053547999368913348382137376971090975588918068334984335867291052912377,4697656369090224592450005222383697415084689136525530853556287539302787997982903982091044070050373374348209914,4697656369090224592450999565299659479659724096761422036847899871073943926569590047366362301291352526310977275,571203542558136666567694525807215932416911483377103685210922852055340098052103685357327145941565828083452,69726994941178792609183630680191993360559649970928989579145242562490294481565415685383916855561924350,4697656369090224592450005222383697415084689133231910341983329302836358879190836114811072973051136387179458303,571203542558136671044028805023360333324035415270600568747359771940828961619227883674976281598981115588352,571203542558136669054432302533037435306874478959108503916090191131634530084646075922352375602339911937793,4697656369090224592449507595590436452113138120685543869760005443862910910468973429916735693269757209451015939,591068576146892775304046935646161425983994403226246316299379020890742081712705972789325883476183514916277431174278916,69726994941178792305626778598574332909497634380409544954548319093029392226740000934908755973385596678,1075147203240287202844667272388191122157590693970698267300241216818308872037633424440593333990315710852871,571203542558136672038371720990853656528286624772126734218921049746658370753642214174177336170528062418696,4697656369090224592447518302644797306538502875237160868916418051432863378249642481620226615888995262318882569,4679299420636255580671693564343734295158889880210688919729695573785130933705196893090979622245337994484625162,43385631293045317995883124306025108755483148104145209150093019447240898632685668344345007942274884917675043911420521572577037,571203542558079628563707169261748518015479973211487305954075126508249901320461570164933328349516145995535,38332820853848377894452339757811661697702395416973344852998375999142483767413326171149495168924385684784830066589,38332820853848377894452339757811661697702395416973344852998375999142483767425289385410461202583392040364707786654,8511596062154764362636102893946843282442072698496569207275110820710498539561635882587747206148087,23728945763620733150354675820055576366276521977,226112791912892795133224579225939801608834094144923670877187704182488734974719711221397657554470524706232956132619946616948895738,4679299420635788317193889130592243859582811961941268508133495558472919792868068181061737469428146980933185535]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 548732061963918396308215970963897730900660993333565927850971386350091246581626915387136344839593458440878953888196402437848642086605657458821997183644455360653205867040522179284435712237515603721587928725967424982773082073932479969877007287957801796674038413983284769918325676356867683347638583898320259096677408306322115289207780281989533781134021123905383342888148628516931475070067635703756166436872204538066653608692455218773927499487294332148816779254016101306059114492557080848936722862513619841576595915498149536827891932586763724668280318657970742199862665442305149789655533808365417069919957092043433285839365839120931313057247814779202196311396241437555337535742968007388446797623709410687757134675600806448954723793153326149185158659131657803529471488358296347533360115158041473158842068135465824636774414529974102719496992870509522495921068454237951904619102692242174665516472882469323575936722046637746709610474699180084789802854454165063260929438099960171185702779711787181205389033847544217939420732588081848407301142100296080419054510451786738866003592387889293465644897326563619512809652028107491589242441983285710282735721556369036506834580247988976273579805885568237818471164587867391176527487790490718387376191811537907691389593865615287908744530110739263287288178033369155256627458793179582506376305111958537125589781028079171032351367246910160767710967414145468211125491593548128415438488612449324339184180639205286223083741880140502189669104417930206247031510941396785271312754249937400901446178225649207519811707725166471741856823428221527379095538364296676443751855996830058309731880577541321344060941548113727516138362725916740323629162170842414948661198653323195117545833881488470400098064352519581373335287096815975356668233107632992175523346149667657589109908969288819663739519632766945144968342719758225256506186788464985039018787483167148586359301687296362640368928082789369327485366260470374812039305221725644600588500320675263184488591189530871478343830387641671939712717216218708354568617848978104240429833251570883801031657424501514408293869654572075864429083775924716506913532177195546590314818688503292816543852794929305910092829870578451579736181852705642841287732745972126137311136346087567233260820149185537255443240104221388954453258042697531975870083421605810336387739984623905482157117795343414257387789945054869817107910767506551878862222278495425015209001075505532505580871440487354984905408677418325861955902816147478101516044071834246186134575584208101916833049972844277228422307202497272656437221116248336724420463697949819339614209725225300566582820510913939223265028590440252186646276269227524296448442050192261770101331988443622150227377451759005159529434275646132159434850320740807515633131450152756666067574938209377968623961339964889374911139930425436185397004392224228291886558530079763984806386115150383793)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [27098418457642048744128284333649923,4679299420635788317201349586289129294529439790318064596863766074977920734463628052645301052567943022429450244,1039013191181001509110852404046245517876229577453194483309950051356262028754722177643674972165,38332820853848377894452339757811661697702395592222871618629595615010203544665610221300168865568501160565725573129,69726994941171829658655660310272035890561520167417884027596985103466995122807203805567107704341770250,1075147203240287192897231017038454177226796111240720901202966868779751683552421126955637259812936955834380,96427464736826333174267346262362179921036926956856862073991184,16020941782598006619471774421671277945581304339945005544112972683242209088466853025552572392517670,573444380992459056695678657873493588825649914155447025982409027777172050170376153902906771145537475424297,1414231471828736177553472896162190236514758515762459046542459526662208081525671249289400993325215945757619975680261895469111445663814,21073691127132568944145184790107789943780008279233230288654722525386914027789151092157320521750434318550386431766609640140873,20717421451266007369358591727458441586794169055487610241574850046210071867244018377278820727991631755730610683743598166321451838335987793,2572472061417274668739408423288775742485119166511887491364971623616200957851437077894175456489884000025567222752969076841,38944752137747086576724577092153470,91603609833566497628983662172048387901795482843475341013856411,8511596062154764362628864784063135587070742882577921233623189423817823312622861923718607424041161,20716744867737370315180178451591608584906785098636284080717425813206676396595271047264020159755474267255656994106150917145797159999877323,1841225312573934518293062096282326519965823150933711445525239754407897328483790559732336469816768796706529878473034127551689532747984,154208865999145605657357600560555241682,15577732467927930598208705726165207,314022468434732631493494199118088414546502605056134733422561321502072675038467277878927514701847800539115380424159448,1023633074170197695057881344571172347789264828740696957633864511182844820297113729162430583371083894862042,26936277996459205673998927826137340,4679299420635788317193889130592243859582811961941268508133495558472925237385938747717306212444559800814121214,1580431701878755946094407624953704173203978832291639570,1414231471828594958295679068724763721965018187114410901842434558968637689992587780185089685953472679050523442961238484184468595781911,13630759780753479773091092093841689,1158556283561332707124631947391968505595943326222855737791500270712268598176543404784045988922306880745281886565804625873142753601325247120912669,2572472061417531545072912006002642900727181316284976930535880296848446893376838941041147605142252629573505829898788385061,49906512098199044214512884572842885875375703058634045139552080413373648778698807753169751943284596417263195762982,8511596062155614295120454715221006880662060277139786822488345962833046327203505504218284818542993,69726994941178792305626765027090488366383597790329133649824530127528315512465624200625771759355933074,63885037550868899586911074079579492681890043846347781337790950809056881766140318149313938872308553306353707364755,4679299420635788317204333525707586203695374070688954034834666240736934271261565008828845502304882453175710104,1496454774608204464511978438566686694120560096914635101026192076157337,69726994941171829658655660310272035890561520167417884027597055896821228547266280698721228497180799386,11770990589344316488914010862710522215844786272656714805659,172635677713451532995078011318940884028932884169239612041312812369164766844709696710796728526455868403906033669554247585629319619,2572472061417274668743236746255715611677673802156401393689509145331229032602469699067628985478844438922506740432761893335,16317945219376933678732532433960487162623785709301820059992842476710412304050415475621253646807470025721953471878778436341935811220009554611232531405479941531548027999090755221733391839743]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 41980255836781791990014207053959317893844058598225753133677200657758137092924616785465032046510260123077659010078864589357344334562990349997008895636574372901141666419329733378973135288903327491748059679655228421737153772386688852045556520785441795212099708558093759266202405900963374344028048900028725615237615291381315154370376257126569727141572031885659567347561972046322393781731991393387472585272821246928599822436985125103002133265115575602697474794516744555504312623871400192615753132860301162578057563819350902827461738727860351222442026481591188256243590643577481971808734603589432915051767045812074711225687446406769592253996226075447233145797815892467711423207547886555096905287319008200215019216371085040872439660721364013605044665300057110565456438990103122537295394448518787086826269691881323812190269124450550549429896274347360344432103719759906628838901886461273734469960420420313806105824480790045495933662857022874030824164982826728070888168999391872764329387623370112064676963675253737431381227437427128200579009656677622407017314614763641947676958915127738283118285251596492000080371284988863986984946213911582194223066251004729220056578268858988733026763124471423644188378835359026934325521150884978817849113944012168448547875916411211335029385506286918041226719762272608686365130052573200444822592573730620689850473498318079595337475069688211295895205738475571284072310572943338950900573287505132135341350697859530308509358453363531469643119057531312351572530981511271395870839465661636972015375909999868261140170357103768481615100593173754719893352736923443219879968057084120701350879479402815996483325946170025764325867833223937988146302441793360043948635855226008505990092145563398974201788946539478339451249692103292954010617195072736822887369836448024957441252180376399278775450672327040901493075509834275780979693377165233599357509261159369591698538592960734965188487171794496012224752797078373677983425110194896954516032480714017602847698590263645021265790221129275085620901319294890773850463358375935138614801644373935096837687877314704173806258836292701243727922110737785280553202960705782505621003221733551963606695346328254496601325148221866258404392398140194276754589517759092225621192304861635485373253411734647573706625362033628791313642600846630245183810041085402228032389773150441588556161497552814695914074122671476518090684035972173045015097268395845472758694225412381390471293291179613655869653028945949744153162728358170591566383366338538087794852005269571410881186236669457859272900420666599884199970912292555354255769607030054148139493597274668271533850358221507382891776131544144015635153398805609348807266889399838778761217775386091570227291730574744158564170443694043840044862422906153860153163505871859547706998288676407083031716994821417011557262144435732834808585388784306716968516277780849132841538002476127181850251766109859832900588045568107383085845559946719459267417496871660844021713742690787605982723931827563311297106)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [7780118508980880647012468184033947890472630987772027078107476489263735620454823565798300716604045782849532570,8511596062154764362628864783968754381172060567311753421337531237404935125396944892034168194708144,314022468434725911711353567295993132627578023255845641035763039559767584001780763901519719499963578027318476663796431,16822755854792287889438213799876411830801907063505222432602509490936054258372967930285908350939857,9247957623214526434814749970452000533147353650603663136092798362046500810581470828918429714633585711336502121,824295792116373121314797414909497766492504119297024314994617717578035572994578504753539588273143208325999,16855311718504612105556086944306096230218746377945830632195261075737722848649179427598653922063216,69726994941178792973434047971853626508666863376745048011817930441331148254951885402132868006053786482,18824324462786328761422470980055923,46299150691058436376474635413042055614105701777024045699685489304336464009406101089325652892637366519706056504180,3644650234838350151290476475253,571203542558079628564617869420059728336113255654060604765281032127179387029631921546303516531844161057654,7798466497908801219105355722604918540269780739670362127043091055378881297478334077768413364194504459734332279,379282642461150710796080213303640519590753908957380982371823528381118100801836104486284314821803679230312166386152313,38332820853848377894452339757811661697702395416973344852998375999142483767413990785058249898074882424888279282554,36997581385003233618570839171806075,5659072544369824252462378510663698026422024090410494836380248976359145787433987332840322788180631357920958794772519170941,3349169333112394303121731830201150104927860479382707732215150600668830372044100492811958926860867761769601234198291657598,5296097569951821044419326697512830658628313977556788226329714287993273756680420584638568308947758776560403523422526747519,172635677713468771674007921894798612855805482881159551579890078938257822451849197107610009919191898055940995812697357958185595776,11182081278511535355100544698736375476145783909409342534529,172635677713451532995078011318940884028932884169239612041312812374101280516673313010875205804867270391909599970854307149813756802,15253321441563929543759820664678932144266717986178341054734979869871058054313699015081432356860803,8825953877872353248150404658384522597377862011341323616453984787494808916525126444050952982934453971687945092,1414231471828594958295679068724763721965018187114410901842434558833837956656834575223617026964331214844343776314368509650898826408847,21156363473349372698006362768887765258607185293299006948036206164676316587526455825203111378012476049233984922627092942795664,141425327583170496475174798265621155468254800564313444554626497889681225363347583591802488882117539131693404317515539195070291627481940210577,69726994941171829658655660310272035890561520167417884027597055896821228547266279665631502775407981492,58419441230665100154095432448034285673058380697964635649709216392915563448,49146720414010925593529,172635677713468772425578286917344965896750114077568751036813322132542065220334001961886387829936381425313947797650360654624830394,29683090426733670221587829194488803052984200065957318275586709918238456272311593227432376730621087922850541489932530065389359527909973209631626131955557991633223676190498337791]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 19192520192767340757188826459211730458194993337538766782110231739997437389286505765139880884575481855154563199058544720722471352043103338709415503675265395200262020058222969796515854335694221977313265380824088775646910001097496064231429714140367587066415977371008098622586567575853595599579853779350166124184776197664983031515932517180963745012324301798737102088070869579424721690620869087780882272751141948002953086741378489547901165451742934950418510847214995198791432962610715599619707367717862015383463778760484206512509750598139965796720615971032736577201374594924620377065753435476532005838280020708222638623607807695838256194456888913368227812046149777591179960672896116355963608295503192733817730138819610783066381719688513776068992605295929543448586436841215087791233174678807085265857635727983332607037207305546991628923917493853313686677937457640005452098467630689914942531344502643307152219166780804976709744916867712228808234911375721682530948919905569448332189514099131732129541323602038996060375165636470346295371187219698569885158128972714810471960876852702515484828586534264560484646537281021748990220966153330735095860204235640589962699133151060278826428260529503511219577551374101460631690148407591510467094563154275048418121558089541198638050188832927301978790397576546649963665410369616769678239039120922469157756070222127495764894617553757003050366193153911466470373618365391768590863994765490329686435859617464769258697866228522812596340986045437377522649188842685298179358227477543019043434268819110231485153682583828190022919843722992084105105279393147581838843866048798289373852645586829682369865905851315547865399212209142670185003616608851460464529411104425650761202461021859131361820440028042307393933116917624868811833120823527673184965364226397318709746976003026236816594257319233652147062883649108549915920607168113120029211456458632804723117865375916162423809841571207930565430402127442929920221541154663343227587832463047619810908264533417161146592099940375614890579595732100606404445732818930281122971645907378938772924229837114911172692046358568438155956074099336121155231487606973856769665422270746884443251842495001022354218138764633057423040188120960195743429177540095148970660231495853195564848074542461033640086664207041589924312635204260847944522410600737286034621851524649347005691852375000281259563542116564252158895027484665280555418169718443069930384156598088280849101615039415234428199033498636466700090279408395201398979856140652210014881235080653668030730760148197074321273016084179706339128420875613686888431482494831619462348145566198144382732430273599524785097000081743754766766342316901932786035848460039855955335035101417733288641286041797845923283523316915450007866428823211010510690049024986609092069004021734875855982824973445325646625491993918320060454586799661685486802945748587164892462536099445930682581993122828028)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [1039013191181001509109968845699310837545417549720673025065616606128532119799305609141488301379,454392716773027686794487133494538858410813519007530293914765129835425665849328136628880801403666366803555500016383303,69726994941171829658655660310272143738576314673286151421728423360164400279276853376670749191789720904,529502791084904662792894114801491176772039504715252088603547710789401608618139693497611122706688790636277650111444298,2107401603209532744812589857960062555495721110169789858975496510605462592550192408738951858452887343792393710748364669081756205430091,38332820853848377894452339757811720987775544975635063255426596635350720918583512727831741260127550982555833578963,243163876036034644669332087812728286039968221689118835970590235605742397588349313664654248105237366744848368971477838790875571453730010921794668483400696621969599939232538527118847]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 191968276130024352626777887926077135263398951877197535089621397046703829621084592016797313213652597854865192782924030301493880721061235030342299435141082135288327830590159429117263215173512475971861884071854400963092189325871468585982994305133872655486989114583627233196652861699453190796648887534392242469970969509801898500313619720894452971897536835751913889479952190864792293984603083573602078013902264548735134952739204642614212496980105522204478977721777777941690468169788968339613805348286149386410402007472133611081992038373384053464011555484417195154111214155931948182316799164698967868308696082467176184017709946278184706500564709261873611581985177038847891057444313278191392500100293514099630739807995432425734871107910768353245087905007606730539163458729784335719210847274818034723727562117331601139101906793340159662601192185201899967942979880503511895480043058329788356704286657413197223187590271794418181133440288043270423780650591163737813812166530479874633273731490704256056924634868939677862165815141167058937168443570085256612530657961898249746712304213660493629807287048602480640693459831508890304047258837416845865563635895158853693479948683634641583945301753886251652110619407556218113447507215176204725066701173298909727100686518521663416404685177173980034849387868703987250609539629790523383842077797331866121991344522655466861573800078792030632495229093877920701039930958248643385965876272329445480544061735093813087663460896610153670826959967538908324663911233435224553633457438725199924957144948803344601729398212102796103522093577764355682560011551991010284919664101507992529121074204917216943561698066483762403676106718320358319105145806754585659984538997715246910380593123777418460087230527698600339956922375082762659312383086855128388403945638132988991962949270791361583398603211848503685775618978220508523167813000747527283856187055700131419974014579078704450028422209129775771821870527606889954519725261550408111232429825572805248846295204253884231382157037553801657296464997545419549843897425658267274981614889520281018877781701448356553898156022226259787480550873300244705311294439550294378941991882062169400470673723498798010520187739623448954890152641393797755400785089622989157815957341395710527811069466349341324554683589797579449183873539138965911672565651808682054624989745359497917620906481515095990325162760709140644348617188160580896275066653882229227589003285609438983326990489275376684548738016267407789308378901371054660694518207738369110879865671092174832948526064439868238554308109868756807602766016105758848365063816896723234363343762373404532103992160993086205400008748342199712221925425818694024808745843815479422847416592212489966379909512154729141202772764700017196942009608117806746312188)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [8511596062155128627897398282953277016993282305834898762848847133017603981088333738495279164929828,1039013191181001509109968845699310837545417554836196375557189419819942984416364672994368403241,1039013191181001509109968845699310837545417549720673025065615551225349235860361368331803015150,1039013191181001509109968845699312444606070439119430652584559073450630907405225636009317873655,4679299420635955199345627905933212513104700297263429080191440640680497009955561553768754618892386026454628351]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 25251839244036603159729794607917749451104853102378504933297079492826606242146548446081391513992309843806512464434051281466499298026050622837595862193275942542061699604089746989965674277046259998586146759372575890507823956119314410147745702302494824532857686133987533864086716163881951207558794725589882682949366425544579528982041157116432482321533621294794408253782066954992543637199951091915529514078823162181313743245263166604834654483476194310516387728263230514790697032160048349160993542332548776878056527767011384140469995261580197440600651692326359061564703554860324998432821667456886382806632857537023428411392196892780203324177582465520304798069205046926115521692719237080748512459915142992663519513538288063120102533399079259698414554437442308157782214372679582527162142621229247176694995164751661229215040322663627848671190124257160125657279838345024146954438016252563684051700432042443532872530268158929629616699646505115281839508745957798648457039966638254003244750753251197854810929148297395972276267038756501575235765008509414622136554839714446218687516315578005974928574987970108918418394405422068963371564863828060142976201421934370026981406249920036229860886543273814944821252251603175697954714971897123310055161258364380512396376002955073248155633521833342941987716570082939555761015789002590273578798592462533788203907258907353521742892586045052912887092906397697942867242991112778656810240138854615365193186846337523757147265663027210835731049487641352205698211436846135684701174266152810265719716370386384190164270911068975177999691538095260834531260469249647523426739183736089470967087419605380450654340458110003078229622025687477486332398702146720533197023971599108603442908765453020944102825509361572978503804756548814489610891013836410021598645806676960326614704671396149295655072470828506952108407194320179487731670122937187872013652546124899615007612788443024973346016786275264285900338950489450007040232933687191367481763483222011279195472326368191232657976281287661000988800134897753689936891417824989121963066260117538170909425073713736064455262324033553890803210301370470576271595189413083527401868479522384436180534479197106277635590194472861476671525461465721314675974665582271168454588667423199307376573010678091862382458033059386815959955254247373589548086601273373353951003006964723320902873992664573474964023871483587729195491709593621612325407795843916034009656575920234689411175921592601274266784861571320442920882329294919976899318547084676778451694799444804529556757749549336909752516114044598439692368614210749661883982610592555991515881788231350133043454697774815108544882922757894160073209230955082161850436316931277740064228725190306453143208927969057974696430723232897311316881440406887324192486805926220006605158979914342027353069018890207341551394383608)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [126832664939087098280025493859779154973805853237386843880080023342938138962926948665374743]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 24 s20 14336 (Replay.Compact.unpack 24 14336 9465003977713549044788371669340934759003794505262502859035317371856224042676811242628111578451829423656237590512058814613185001)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 62419173374090228273308375744600416088420661338846025884617882576776436383752 := by
  have h := step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))))))) 14359
  rw [show get s21 14359 = 62419173374090228273308375744600416088420661338846025884617882576776436383752 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 62419173374090228273308375744600416088420661338846025884617882576776436383752)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b22 : f 22 = true)
    (b36 : f 36 = false)
    (b38 : f 38 = true)
    (b49 : f 49 = true)
    (b60 : f 60 = false)
    (b61 : f 61 = true)
    (b62 : f 62 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b80 : f 80 = false)
    (b86 : f 86 = true)
    (b91 : f 91 = false)
    (b96 : f 96 = false)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b124 : f 124 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 256 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 62419173374090228273308375744600416088420661338846025884617882576776436383752 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (62419173374090228273308375744600416088420661338846025884617882576776436383752 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=45 ∨ z.val=72 ∨ z.val=77 ∨ z.val=99 ∨ z.val=120 ∨ z.val=123 ∨ z.val=125 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=160 ∨ z.val=173 ∨ z.val=182 ∨ z.val=192 ∨ z.val=225 ∨ z.val=227 ∨ z.val=249 ∨ z.val=251 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b22,b36,b38,b49,b60,b61,b62,b65,b76,b77,b80,b86,b91,b96,b112,b113,b124,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have b36 : total t p u 36 = false := by
    have eq : total t p u 36 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j10.mp (eq.mp z))
  have b38 : total t p u 38 = true := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact eq.mpr (j4.mpr trivial)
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
  have b76 : total t p u 76 = false := by
    have eq : total t p u 76 = true ↔ (∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 11 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 11 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j1.mp (eq.mp z))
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
  have b91 : total t p u 91 = false := by
    have eq : total t p u 91 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j8.mp (eq.mp z))
  have b96 : total t p u 96 = false := by
    have eq : total t p u 96 = true ↔ (∃ i, q i = (fun h : Fin 6 => (31 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 31 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 31 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j11.mp (eq.mp z))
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
  exact block27 (total t p u) result b1 b9 b13 b22 b36 b38 b49 b60 b61 b62 b65 b76 b77 b80 b86 b91 b96 b112 b113 b124 b125 b127
