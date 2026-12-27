import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (leaf 4276483))) (.fork (.fork (leaf 4309251) (leaf 4334095)) (.fork (leaf 4342019) (leaf 4366867)))) (.fork (.fork (.fork (leaf 4374787) (leaf 4399639)) (.fork (leaf 37933755179011) (leaf 37934560485379))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4243717)) (.fork (leaf 4276485) (leaf 4342021))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 8246941245443) (leaf 21442020302851)) (.fork (leaf 13745036271623) (leaf 22541129293831))) (.fork (.fork (leaf 22541666164743) (leaf 13745036271621)) (.fork (leaf 22541129293829) (leaf 22541666164741)))) (.fork (.fork (.fork (leaf 22541666230281) (leaf 653673446877058981934644903940)) (.fork (leaf 18143619719177) (leaf 4227337))) (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 24740152582149)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 8, 20, 36, 68] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 42334217707533) (leaf 42334217674757)) (.fork (leaf 42334217805837) (leaf 25839664226311))) (.fork (.fork (leaf 43431850270727) (leaf 25840603766799)) (.fork (leaf 43432789811215) (leaf 43433863553039)))) (.fork (.fork (.fork (leaf 43433863536647) (leaf 44535522664463)) (.fork (leaf 61028197326863) (leaf 79716807745551))) (.fork (.fork (leaf 79716807745545) (leaf 673482905652448238364382035976)) (.fork (leaf 673482905652448238364382052360) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)) (.fork (leaf 673463561658670717739598970888) (leaf 4227345))) (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (leaf 4342033)))) (.fork (.fork (.fork (leaf 4374801) (leaf 15944596496389)) (.fork (leaf 29139004497941) (leaf 46731190542357))) (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (.fork (leaf 46732801122309) (leaf 31339638366229)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 42] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 48933971894293) (leaf 30238650343447)) (.fork (leaf 30238247673863) (leaf 47830433718279))) (.fork (.fork (leaf 47832447000599) (leaf 47832446984199)) (.fork (leaf 688339999733990172990103502854) (leaf 48934106112023)))) (.fork (.fork (.fork (leaf 65426780774423) (leaf 4342039)) (.fork (leaf 18143619768341) (leaf 13745439023113))) (.fork (.fork (leaf 18143619768329) (leaf 18143619751945)) (.fork (leaf 48929945329673) (.fork (leaf 48932092846089) (leaf 693292364427837485998026162184)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [3, 27, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 4, 44] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [4, 28, 44] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376)) (.fork (leaf 693292364427837485998026178580) (leaf 693292364427729395758477246472))) (.fork (.fork (leaf 693292363247137775041065943048) (leaf 35737953378329)) (.fork (leaf 53332286906393) (leaf 4260121)))) (.fork (.fork (.fork (leaf 4276505) (leaf 4342041)) (.fork (leaf 4374809) (leaf 85214231765019))) (.fork (.fork (leaf 85214097530891) (leaf 85216110813211)) (.fork (leaf 85218258296859) (.fork (leaf 85216110829595) (leaf 698225385127853240133640929290)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (leaf 703197093815532109814848192524))) (.fork (.fork (leaf 4325661) (leaf 52228882915343)) (.fork (leaf 53328528793625) (leaf 53328528777241)))) (.fork (.fork (.fork (leaf 35736342700049) (leaf 53328528744465)) (.fork (leaf 53330676293657) (leaf 53330676293649))) (.fork (.fork (leaf 70925010083873) (leaf 54428308889603)) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 29140078370853)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29140078338053) (leaf 55528894341157))) (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 30239321546759) (leaf 56628540153895)))) (.fork (.fork (.fork (leaf 56627600613383) (leaf 30239724199943)) (.fork (leaf 34638307647527) (leaf 732911281978543932467369508872))) (.fork (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064)) (.fork (leaf 732911281978507899821858521096) (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (leaf 4358441))) (.fork (.fork (leaf 4374825) (leaf 32438747504683)) (.fork (leaf 737863646672391243276268879882) (leaf 4358443)))) (.fork (.fork (.fork (leaf 95111044505643) (leaf 95110776053797)) (.fork (leaf 95110776053773) (leaf 95115071037483))) (.fork (.fork (leaf 95111044505637) (leaf 95111849844781)) (.fork (leaf 95111044505613) (leaf 95115071070253))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95111849812005) (leaf 95110776004621)) (.fork (leaf 95115071037477) (leaf 95111849811981))) (.fork (.fork (leaf 95115071168557) (leaf 95115071037453)) (.fork (leaf 742796666782183246296282071052) (leaf 4309293)))) (.fork (.fork (.fork (leaf 4358445) (leaf 25841409253391)) (.fork (leaf 96211495673871) (leaf 747768376060085867642511212558))) (.fork (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)) (.fork (leaf 747768376060022817247728025614) (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 747749031476021552104815771662) (leaf 4210991)) (.fork (leaf 4358447) (leaf 26941189365801))) (.fork (.fork (leaf 35737416622125) (leaf 26941189365777)) (.fork (leaf 35737416605737) (leaf 26941055115281)))) (.fork (.fork (.fork (leaf 35737416605713) (leaf 32439284441139)) (.fork (leaf 757673105447744465411428859922) (leaf 31339772813363))) (.fork (.fork (leaf 4325683) (leaf 64324987412501)) (.fork (leaf 762625470141591779518863147028) (.fork (leaf 762625470141591777869394378772) (leaf 762625470141591779518863261732)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [26, 29, 17, 9, 57, 89] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 58] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 762625468075538427215415115796) (leaf 4227381)) (.fork (leaf 4243765) (leaf 4358453))) (.fork (.fork (leaf 4374837) (leaf 767577834835439091427274178582)) (.fork (leaf 767577834835412069279418597398) (leaf 767577832769376733023948816406)))) (.fork (.fork (.fork (leaf 35738356228151) (leaf 4210999)) (.fork (leaf 4358455) (leaf 35737953558581))) (.fork (.fork (leaf 31339772813353) (leaf 31339772813337)) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 31339772715033)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 31339638497305) (leaf 35737953443865))) (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 35738222026797) (leaf 33539064504365)))) (.fork (.fork (.fork (leaf 68723570860077) (leaf 35738221977645)) (.fork (leaf 68723839311917) (leaf 33538661785629))) (.fork (.fork (leaf 68723570810925) (leaf 68723570745373)) (.fork (leaf 35738356244535) (.fork (leaf 35738356211759) (leaf 34638576148527)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 34638307647519) (leaf 792339658304644127970357018656)) (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888))) (.fork (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)) (.fork (leaf 792339655980340863884071403552) (leaf 4227393)))) (.fork (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (leaf 4358465))) (.fork (.fork (leaf 4399639) (leaf 54430456635395)) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 46734412128261)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 55530505150469) (leaf 802244386511814691661852196868)) (.fork (leaf 4227397) (leaf 4243781))) (.fork (.fork (leaf 4342085) (leaf 4391237)) (.fork (leaf 56630687948871) (leaf 47834057990151)))) (.fork (.fork (.fork (leaf 50033081294923) (leaf 817101480593356630685620125706)) (.fork (leaf 44535523156043) (leaf 4211019))) (.fork (.fork (leaf 4292939) (leaf 4391243)) (.fork (leaf 822053845287203943693542785036) (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 3] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244)) (.fork (leaf 53332555735117) (leaf 4227405))) (.fork (.fork (leaf 4243789) (leaf 4292941)) (.fork (leaf 4342093) (leaf 61029271330891)))) (.fork (.fork (.fork (leaf 52232104534031) (leaf 53332689952847)) (.fork (leaf 53331750412365) (leaf 44535523155985))) (.fork (.fork (leaf 53331750412305) (leaf 53331750395921)) (.fork (leaf 836910939368709852820780105746) (.fork (leaf 4211027) (leaf 117103693176853)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 55] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 7] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [34, 10, 106] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 841863304062557166928214392852) (leaf 4342101)) (.fork (leaf 846815668756404478286534066198) (leaf 846815668756404478836625424406))) (.fork (.fork (leaf 846815668756377456688769843222) (leaf 846815667870933741150711365654)) (.fork (leaf 846815668756404478836625522758) (leaf 53332690018391)))) (.fork (.fork (.fork (leaf 4211031) (leaf 4260183)) (.fork (leaf 53332287348821) (leaf 48934106603545))) (.fork (.fork (leaf 53332287348761) (leaf 53332287332377)) (.fork (leaf 52232909905947) (leaf 52232909840411))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 41, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 67626072694811) (leaf 67626072629275)) (.fork (leaf 53332555817045) (leaf 53332555817037))) (.fork (.fork (leaf 68725718605901) (leaf 53332555767885)) (.fork (leaf 68725987057749) (leaf 68725987057741)))) (.fork (.fork (.fork (leaf 53332555702301) (leaf 68725718556749)) (.fork (leaf 70926889394269) (leaf 53332690034775))) (.fork (.fork (leaf 53332690034767) (leaf 53332690001999)) (.fork (leaf 53332690001951) (.fork (leaf 69825498701903) (leaf 53332689936415)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [46, 48, 62, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 866625127531762202371785605150) (leaf 4342111)) (.fork (leaf 53332690051105) (leaf 70925010329633))) (.fork (.fork (leaf 53332555800609) (leaf 70925010280481)) (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256)))) (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248)) (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296))) (.fork (.fork (leaf 4227425) (leaf 4260193)) (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4366867)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39, 63, 15, 111] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 64, 16] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [44, 64, 16] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 124801482793059)) (.fork (leaf 124801751228515) (leaf 876496006111077417330701516834))) (.fork (.fork (leaf 4276579) (leaf 4358499)) (.fork (leaf 4391267) (leaf 59930430972003)))) (.fork (.fork (.fork (leaf 64328477483107) (leaf 57731139264581)) (.fork (leaf 64328745918563) (leaf 65427989127267))) (.fork (.fork (leaf 57731273482311) (leaf 57731273482279)) (.fork (leaf 65428391780451) (.fork (leaf 891386950410734484999132217384) (leaf 891386950410734484999266435112)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60, 36, 20, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60, 36, 20, 116] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 891386950410734484999266664520) (leaf 4276585)) (.fork (leaf 4358505) (leaf 61030076801099))) (.fork (.fork (leaf 67627146567755) (leaf 68726792429613)) (.fork (leaf 68726792233005) (leaf 4334095)))) (.fork (.fork (.fork (leaf 67627817787491) (leaf 65428660183091)) (.fork (leaf 67627683438675) (leaf 68727329300533))) (.fork (.fork (leaf 68727329169461) (leaf 65428660084791)) (.fork (leaf 926053502972490749277473914966) (.fork (leaf 4358519) (leaf 4301323)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 25] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 43, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 51, 43, 123] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68727732068411) (leaf 137997098901619)) (.fork (leaf 68727732002907) (leaf 68727732002875))) (.fork (.fork (leaf 137997098901611) (leaf 137997098901595)) (.fork (leaf 137997098901563) (leaf 70927023841403)))) (.fork (.fork (.fork (leaf 70926889607285) (leaf 940910596906454227163330347068)) (.fork (leaf 4227453) (leaf 4243837))) (.fork (.fork (leaf 4268551) (leaf 4358525)) (.fork (leaf 4391293) (.fork (leaf 4235779) (leaf 70927023841377)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 63, 64] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70926889394241) (leaf 950815326183454877938036244544)) (.fork (leaf 4292993) (leaf 74225961426947))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4407683)) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (leaf 4538755))) (.fork (.fork (leaf 4563499) (leaf 4571523)) (.fork (leaf 81922811273347) (.fork (leaf 960700713901814876047806603268) (leaf 4440453)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56, 48, 32, 128] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4571525) (leaf 78624276406403)) (.fork (leaf 91818415939715) (leaf 83022725570691))) (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 109411541508227) (leaf 109412615250051)))) (.fork (.fork (.fork (leaf 92918464454791) (leaf 110510650499207)) (.fork (leaf 110512261111943) (leaf 92918464454789))) (.fork (.fork (leaf 110510650499205) (leaf 110512261111941)) (.fork (leaf 110512261177481) (.fork (leaf 970605442699177659059233914888) (leaf 128106594902153)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4456841) (leaf 85221614641283)) (.fork (leaf 85221748859011) (leaf 111610833232003))) (.fork (.fork (leaf 95117487743109) (leaf 96216999387271)) (.fork (leaf 113809185431687) (leaf 96217938927759)))) (.fork (.fork (.fork (leaf 113810124972175) (leaf 113811198713999)) (.fork (leaf 113811198697607) (leaf 985462537371051437238592258062))) (.fork (.fork (leaf 4456847) (leaf 4489615)) (.fork (leaf 79724190703633) (.fork (leaf 97316510965777) (leaf 114908697010193)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 88, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 104, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)) (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288))) (.fork (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)) (.fork (leaf 4424081) (leaf 4489617)))) (.fork (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4571537) (leaf 85222151577731))) (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 117110136283269) (leaf 1005262323854377006304043515926)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4407703) (leaf 1015176725534081272640691126410)) (.fork (leaf 4489627) (leaf 4571547))) (.fork (.fork (leaf 87421577519247) (leaf 105014032031887)) (.fork (leaf 124805644050563) (leaf 124805778268291)))) (.fork (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 99517413499013) (leaf 100617059377319))) (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 1044890913106887354177939357734)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1044890913106860332580175134758) (leaf 1044890912811712427400822308902)) (.fork (leaf 101717107876007) (leaf 4407719))) (.fork (.fork (leaf 4456871) (leaf 4473255)) (.fork (leaf 4571559) (leaf 101716168335497)))) (.fork (.fork (.fork (leaf 128105521160359) (leaf 1049843277800734667185862017064)) (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168)) (.fork (leaf 1049828770395719859609753681960) (.fork (leaf 136904835539113) (leaf 4424105)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 67, 115, 19] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 92, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [84, 92, 116, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4506025) (leaf 4555177))) (.fork (.fork (leaf 4571561) (leaf 95119232770093)) (.fork (leaf 103915460059181) (leaf 95119232573485)))) (.fork (.fork (.fork (leaf 130303739125805) (leaf 97318390243373)) (.fork (leaf 103915728511021) (leaf 97318390046765))) (.fork (.fork (leaf 130304007577645) (leaf 103915460010029)) (.fork (leaf 95118829920301) (.fork (leaf 130303739076653) (leaf 103915459813421)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 130304812884013) (leaf 130303738880045)) (.fork (leaf 131403384938639) (leaf 96218475782191))) (.fork (.fork (leaf 131404458745999) (leaf 1064700371882249584611865772078)) (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)))) (.fork (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 140203773124783)) (.fork (leaf 4407727) (leaf 4489647))) (.fork (.fork (leaf 97318524526761) (leaf 106114751783085)) (.fork (leaf 97318524526737) (.fork (leaf 132503030849709) (leaf 106114751766697)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [87, 95, 119, 127] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 97318390276241) (leaf 132503030833321)) (.fork (leaf 106114751766673) (leaf 132504104607917))) (.fork (.fork (leaf 132503030833297) (leaf 133602945179827)) (.fork (leaf 134702322327605) (leaf 1079557465668652625654730358836)))) (.fork (.fork (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756)) (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004))) (.fork (.fork (leaf 1079540540559590555808458506292) (leaf 136905640845493)) (.fork (leaf 4473269) (.fork (leaf 4571573) (leaf 1084509830362486425114991837238)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830362490931464203583542)) (.fork (leaf 106115691389111) (leaf 136905775063223))) (.fork (.fork (leaf 4522423) (leaf 106115288719541)) (.fork (leaf 101717107974313) (leaf 136901614297269)))) (.fork (.fork (.fork (leaf 106115288719529) (leaf 136902151184567)) (.fork (leaf 136901614297257) (leaf 106115288703145))) (.fork (.fork (leaf 136902151184565) (leaf 136901614280873)) (.fork (leaf 136902151184553) (.fork (leaf 141303955857593) (leaf 106115557187757)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 123, 124] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [92, 96, 124, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106115557138605) (leaf 106115557073053)) (.fork (leaf 140200686117051) (leaf 106115691372719))) (.fork (.fork (leaf 140200686117047) (leaf 140200686117039)) (.fork (leaf 140200686117023) (leaf 140200551833759)))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 1109271653573446052925511303232)) (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776))) (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760)) (.fork (leaf 1109252612881106658073752371264) (leaf 4424129))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (leaf 4555201))) (.fork (.fork (leaf 4571585) (leaf 4596271)) (.fork (leaf 124807791796355) (leaf 124807926014083)))) (.fork (.fork (.fork (leaf 124808194449539) (leaf 125908377215173)) (.fork (leaf 117111478853765) (leaf 1119166712108040132263515553860))) (.fork (.fork (leaf 119311307448517) (leaf 4473285)) (.fork (leaf 4587973) (.fork (leaf 118211393167559) (leaf 113812943986823)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 118210990497927) (leaf 127007083520135)) (.fork (leaf 1124119076801887445271303995462) (leaf 114912858284231))) (.fork (.fork (leaf 119311441666247) (leaf 4407751)) (.fork (leaf 4456903) (leaf 119311039013001)))) (.fork (.fork (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)) (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040)) (.fork (leaf 132506789224649) (.fork (leaf 136904835801289) (leaf 4424137)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4456905) (leaf 4473289)) (.fork (leaf 4506057) (leaf 4538825))) (.fork (.fork (leaf 4587977) (leaf 1143928535577249675704961974350)) (.fork (leaf 1143928535577249675705230409806) (leaf 1143928535577249675705230868558)))) (.fork (.fork (.fork (leaf 132507191877839) (leaf 4407759)) (.fork (leaf 4489679) (leaf 132505178595529))) (.fork (.fork (leaf 114912858284177) (leaf 132505178595473)) (.fork (leaf 132505178546321) (.fork (leaf 120410953392339) (leaf 136905641107669)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568221270) (leaf 1163737994057491022557568614486)) (.fork (leaf 4407767) (leaf 119311441764553))) (.fork (.fork (leaf 136903762043093) (leaf 136903762043081)) (.fork (leaf 136903762026697) (leaf 140202699612375)))) (.fork (.fork (.fork (leaf 140202699579599) (leaf 4563499)) (.fork (leaf 127008962797667) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4588003)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 127] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 134705544192197) (leaf 135805726941411)) (.fork (leaf 131407143526599) (leaf 131407143526567))) (.fork (.fork (leaf 135805190037703) (leaf 135805190037671)) (.fork (leaf 127008828350631) (leaf 136905372803303)))) (.fork (.fork (.fork (leaf 132506789404873) (leaf 136904835915977)) (.fork (leaf 132506789388489) (leaf 136904835899561))) (.fork (.fork (leaf 136905372803273) (leaf 136905372803241)) (.fork (leaf 132506789159081) (.fork (leaf 136904835670185) (leaf 141303956250857)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132507057873069) (leaf 132507057823917)) (.fork (leaf 132507057627309) (leaf 140203907735787))) (.fork (.fork (leaf 132507192090831) (leaf 132507192090799)) (.fork (leaf 140203907735783) (leaf 132507192058063)))) (.fork (.fork (.fork (leaf 140203907735759) (leaf 140203907735727)) (.fork (leaf 132507191861423) (leaf 140203773452463))) (.fork (.fork (leaf 140203773255855) (leaf 141304358904047)) (.fork (leaf 141303419347153) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [119, 120, 127, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [118, 128, 104] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496))) (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (leaf 4506097)))) (.fork (.fork (.fork (leaf 4530727) (leaf 4555249)) (.fork (leaf 4588017) (leaf 135806129692899))) (.fork (.fork (leaf 138005287166179) (leaf 135805995344051)) (.fork (leaf 138005018599603) (.fork (leaf 136905641320661) (leaf 136905641320629)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide))⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205973) (leaf 136905641205941))) (.fork (.fork (leaf 136905641074869) (leaf 140204444672243)) (.fork (leaf 136905775538391) (leaf 140204444672231)))) (.fork (.fork (.fork (leaf 140204444672215) (leaf 140204444672183)) (.fork (leaf 136905775308983) (leaf 141304358969591))) (.fork (.fork (leaf 136905775554745) (leaf 141303956283609)) (.fork (leaf 136905641107641) (leaf 141303956054201))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [123, 124, 127, 128] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 108] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 108, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [128, 108, 92] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928)) (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584))) (.fork (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552)) (.fork (leaf 4424185) (leaf 4456953)))) (.fork (.fork (.fork (leaf 4473337) (leaf 4497955)) (.fork (leaf 4522489) (leaf 4588025))) (.fork (.fork (leaf 140204578857083) (leaf 140204578791547)) (.fork (leaf 140204578660475) (.fork (leaf 140204578398331) (leaf 4465183)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140204578824383) (leaf 140204310388927)) (.fork (leaf 4432411) (leaf 141304358969585))) (.fork (.fork (leaf 141304358969537) (leaf 141304358904001)) (.fork (leaf 141303956250817) (leaf 1089541)))) (.fork (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1155085) (leaf 1171471))) (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (.fork (leaf 1351717) (leaf 1368103)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 119, 95] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 13 (by decide)),⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1384489) (leaf 1400875)) (.fork (leaf 1450033) (leaf 1515577))) (.fork (.fork (leaf 1564735) (leaf 1581121)) (.fork (leaf 1613893) (leaf 1630279)))) (.fork (.fork (.fork (leaf 1663051) (leaf 1679437)) (.fork (leaf 1695823) (leaf 1712209))) (.fork (.fork (leaf 1728595) (leaf 1777753)) (.fork (leaf 1826911) (.fork (leaf 1876069) (leaf 1908841)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 19 (by decide)),(Wedge.Fifth.gone h fit 20 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 23 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 31 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 37 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 38 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 40 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 46 (by decide)),⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1941613) (leaf 1957999)) (.fork (leaf 2007157) (leaf 2023543))) (.fork (.fork (leaf 2072701) (leaf 2089087)) (.fork (leaf 2105473) (leaf 96216998600721)))) (.fork (.fork (.fork (leaf 99515533533201) (leaf 137998441078801)) (.fork (leaf 9663807499) (leaf 9664815120))) (.fork (.fork (leaf 1204235) (leaf 11274616843)) (.fork (leaf 11677319179) (.fork (leaf 12886040640) (leaf 13422362635)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 53 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 61 (by decide)),(Wedge.Fifth.gone h fit 62 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 7 22 (by decide))⟩⟩⟩,⟨⟨⟨(uniqueC h sub rfl (by decide) 7 25 (by decide)),(uniqueC h sub rfl (by decide) 7 60 (by decide))⟩,⟨(jointC h 4 0 7 0 (by decide)),(jointC h 4 1 7 0 (by decide))⟩⟩,⟨⟨(jointC h 4 0 8 1 (by decide)),(jointC h 4 0 19 0 (by decide))⟩,⟨(jointC h 4 0 22 0 (by decide)),⟨(jointC h 4 1 31 0 (by decide)),(jointC h 4 0 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13422911560) (leaf 13825564750)) (.fork (leaf 15033524320) (leaf 16643981323))) (.fork (.fork (leaf 16644137080) (leaf 9866182672)) (.fork (leaf 9663963152) (leaf 10939924496)))) (.fork (.fork (.fork (leaf 92368640737296) (leaf 95667175669776)) (.fork (leaf 98965710602256) (leaf 100065222246416))) (.fork (.fork (leaf 105562780467216) (leaf 9664225296)) (.fork (leaf 13087408144) (.fork (leaf 109960827043856) (leaf 113259361976336)))))) :=
  ⟨⟨⟨⟨(jointC h 4 1 35 0 (by decide)),(jointC h 4 1 38 0 (by decide))⟩,⟨(jointC h 4 1 47 0 (by decide)),(jointC h 4 0 59 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 59 0 (by decide)),(jointC h 7 0 8 1 (by decide))⟩,⟨(jointC h 7 0 16 0 (by decide)),(jointC h 7 0 16 1 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 7 0 19 0 (by decide)),(jointC h 7 0 22 0 (by decide))⟩,⟨(jointC h 7 0 25 0 (by decide)),(jointC h 7 0 26 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 31 0 (by decide)),(jointC h 7 0 32 0 (by decide))⟩,⟨(jointC h 7 0 32 1 (by decide)),⟨(jointC h 7 0 35 0 (by decide)),(jointC h 7 0 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 116557896908816) (leaf 117657408552976)) (.fork (leaf 123154966773776) (leaf 136349106503696))) (.fork (.fork (leaf 1204259) (leaf 11275493416)) (.fork (leaf 11678146606) (leaf 12080799796)))) (.fork (.fork (.fork (leaf 12215017526) (leaf 12886106176)) (.fork (leaf 1204291) (leaf 13422977096))) (.fork (.fork (leaf 13825630286) (leaf 14228283476)) (.fork (leaf 14362501206) (.fork (leaf 15033589856) (leaf 16644202616)))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 41 0 (by decide)),(jointC h 7 0 42 0 (by decide))⟩,⟨(jointC h 7 0 47 0 (by decide)),(jointC h 7 0 59 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 16 0 (by decide)),(jointC h 8 1 19 0 (by decide))⟩,⟨(jointC h 8 1 22 0 (by decide)),(jointC h 8 1 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 8 1 26 0 (by decide)),(jointC h 8 1 31 0 (by decide))⟩,⟨(jointC h 8 1 32 0 (by decide)),(jointC h 8 1 35 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 38 0 (by decide)),(jointC h 8 1 41 0 (by decide))⟩,⟨(jointC h 8 1 42 0 (by decide)),⟨(jointC h 8 1 47 0 (by decide)),(jointC h 8 1 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 11274616867) (leaf 11275624488)) (.fork (leaf 11677319203) (leaf 11678277678))) (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 12215148598) (leaf 12885426211)))) (.fork (.fork (.fork (leaf 12886237248) (leaf 13422362659)) (.fork (leaf 13423108168) (leaf 13825761358))) (.fork (.fork (leaf 15033720928) (leaf 16643981347)) (.fork (leaf 16644333688) (.fork (leaf 95668786282536) (leaf 98967321215016)))))) :=
  ⟨⟨⟨⟨(jointC h 16 0 19 0 (by decide)),(jointC h 16 1 19 0 (by decide))⟩,⟨(jointC h 16 0 22 0 (by decide)),(jointC h 16 1 22 0 (by decide))⟩⟩,⟨⟨(jointC h 16 0 25 0 (by decide)),(jointC h 16 1 25 0 (by decide))⟩,⟨(jointC h 16 1 26 0 (by decide)),(jointC h 16 0 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 16 1 31 0 (by decide)),(jointC h 16 0 35 0 (by decide))⟩,⟨(jointC h 16 1 35 0 (by decide)),(jointC h 16 1 38 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 47 0 (by decide)),(jointC h 16 0 59 0 (by decide))⟩,⟨(jointC h 16 1 59 0 (by decide)),⟨(jointC h 19 0 22 0 (by decide)),(jointC h 19 0 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 100066832859176) (leaf 105564391079976)) (.fork (leaf 13087604776) (leaf 109962437656616))) (.fork (.fork (leaf 113260972589096) (leaf 116559507521576)) (.fork (leaf 117659019165736) (leaf 123156577386536)))) (.fork (.fork (.fork (leaf 136350717116456) (leaf 98967723868206)) (.fork (leaf 100067235512366) (leaf 105564793733166))) (.fork (.fork (leaf 13087653934) (leaf 109962840309806)) (.fork (leaf 113261375242286) (leaf 117659421818926))))) :=
  ⟨⟨⟨⟨(jointC h 19 0 26 0 (by decide)),(jointC h 19 0 31 0 (by decide))⟩,⟨(jointC h 19 0 32 1 (by decide)),(jointC h 19 0 35 0 (by decide))⟩⟩,⟨⟨(jointC h 19 0 38 0 (by decide)),(jointC h 19 0 41 0 (by decide))⟩,⟨(jointC h 19 0 42 0 (by decide)),(jointC h 19 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 19 0 59 0 (by decide)),(jointC h 22 0 25 0 (by decide))⟩,⟨(jointC h 22 0 26 0 (by decide)),(jointC h 22 0 31 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 32 1 (by decide)),(jointC h 22 0 35 0 (by decide))⟩,⟨(jointC h 22 0 38 0 (by decide)),(jointC h 22 0 42 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123156980039726) (leaf 136351119769646)) (.fork (leaf 105565196386356) (leaf 13087703092))) (.fork (.fork (leaf 109963242962996) (leaf 113261777895476)) (.fork (leaf 123157382692916) (leaf 136351522422836)))) (.fork (.fork (.fork (leaf 105565330604086) (leaf 13087719478)) (.fork (leaf 109963377180726) (leaf 113261912113206))) (.fork (.fork (leaf 116560447045686) (leaf 117659958689846)) (.fork (leaf 123157516910646) (.fork (leaf 136351656640566) (leaf 13087801408)))))) :=
  ⟨⟨⟨⟨(jointC h 22 0 47 0 (by decide)),(jointC h 22 0 59 0 (by decide))⟩,⟨(jointC h 25 0 31 0 (by decide)),(jointC h 25 0 32 1 (by decide))⟩⟩,⟨⟨(jointC h 25 0 35 0 (by decide)),(jointC h 25 0 38 0 (by decide))⟩,⟨(jointC h 25 0 47 0 (by decide)),(jointC h 25 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 26 0 31 0 (by decide)),(jointC h 26 0 32 1 (by decide))⟩,⟨(jointC h 26 0 35 0 (by decide)),(jointC h 26 0 38 0 (by decide))⟩⟩,⟨⟨(jointC h 26 0 41 0 (by decide)),(jointC h 26 0 42 0 (by decide))⟩,⟨(jointC h 26 0 47 0 (by decide)),⟨(jointC h 26 0 59 0 (by decide)),(jointC h 31 0 32 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 109964048269376) (leaf 113262583201856)) (.fork (leaf 116561118134336) (leaf 117660629778496))) (.fork (.fork (leaf 123158187999296) (leaf 136352327729216)) (.fork (leaf 13422362691) (leaf 13423370312)))) (.fork (.fork (.fork (leaf 13825065027) (leaf 13826023502)) (.fork (leaf 15033172035) (leaf 15033983072))) (.fork (.fork (leaf 16643981379) (leaf 16644595832)) (.fork (leaf 113263120072776) (.fork (leaf 116561655005256) (leaf 117661166649416)))))) :=
  ⟨⟨⟨⟨(jointC h 31 0 35 0 (by decide)),(jointC h 31 0 38 0 (by decide))⟩,⟨(jointC h 31 0 41 0 (by decide)),(jointC h 31 0 42 0 (by decide))⟩⟩,⟨⟨(jointC h 31 0 47 0 (by decide)),(jointC h 31 0 59 0 (by decide))⟩,⟨(jointC h 32 0 35 0 (by decide)),(jointC h 32 1 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 32 0 38 0 (by decide)),(jointC h 32 1 38 0 (by decide))⟩,⟨(jointC h 32 0 47 0 (by decide)),(jointC h 32 1 47 0 (by decide))⟩⟩,⟨⟨(jointC h 32 0 59 0 (by decide)),(jointC h 32 1 59 0 (by decide))⟩,⟨(jointC h 35 0 38 0 (by decide)),⟨(jointC h 35 0 41 0 (by decide)),(jointC h 35 0 42 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123158724870216) (leaf 136352864600136)) (.fork (leaf 116562057658446) (leaf 117661569302606))) (.fork (.fork (leaf 123159127523406) (leaf 136353267253326)) (.fork (leaf 136353669906516) (leaf 136353804124246)))) (.fork (.fork (.fork (leaf 136354475212896) (leaf 2236427)) (.fork (leaf 2236555) (leaf 2433035))) (.fork (.fork (leaf 2433163) (leaf 2482187)) (.fork (leaf 2531339) (.fork (leaf 2629643) (leaf 2629771)))))) :=
  ⟨⟨⟨⟨(jointC h 35 0 47 0 (by decide)),(jointC h 35 0 59 0 (by decide))⟩,⟨(jointC h 38 0 41 0 (by decide)),(jointC h 38 0 42 0 (by decide))⟩⟩,⟨⟨(jointC h 38 0 47 0 (by decide)),(jointC h 38 0 59 0 (by decide))⟩,⟨(jointC h 41 0 59 0 (by decide)),(jointC h 42 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 47 0 59 0 (by decide)),(endpointC h 4 0 7 0 (by decide))⟩,⟨(endpointC h 4 1 7 0 (by decide)),(endpointC h 4 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 19 0 (by decide)),(endpointC h 4 0 22 0 (by decide))⟩,⟨(endpointC h 4 0 25 0 (by decide)),⟨(endpointC h 4 0 31 0 (by decide)),(endpointC h 4 1 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2727947) (leaf 2891787)) (.fork (leaf 3285003) (leaf 3285131))) (.fork (.fork (leaf 3481739) (leaf 3678219)) (.fork (leaf 3678347) (leaf 3793035)))) (.fork (.fork (.fork (leaf 4071435) (leaf 4071563)) (.fork (leaf 4137099) (leaf 18858770448))) (.fork (.fork (leaf 19932512272) (leaf 20335165456)) (.fork (leaf 20737818640) (.fork (leaf 20872036368) (leaf 21543125008)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 0 37 0 (by decide)),(endpointC h 4 0 47 0 (by decide))⟩,⟨(endpointC h 4 0 7 1 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 19 1 (by decide)),(endpointC h 4 0 31 1 (by decide))⟩,⟨(endpointC h 4 1 31 1 (by decide)),(endpointC h 4 1 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 4 0 55 1 (by decide)),(endpointC h 4 1 55 1 (by decide))⟩,⟨(endpointC h 4 1 59 1 (by decide)),(endpointC h 7 0 11 0 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 19 0 (by decide)),(endpointC h 7 0 22 0 (by decide))⟩,⟨(endpointC h 7 0 25 0 (by decide)),⟨(endpointC h 7 0 26 0 (by decide)),(endpointC h 7 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 23690608656) (leaf 25569656848)) (.fork (leaf 28522446864) (leaf 29327753232))) (.fork (.fork (leaf 30133059600) (leaf 33354285072)) (.fork (leaf 33891155984) (leaf 2236563)))) (.fork (.fork (.fork (leaf 2302099) (leaf 2433171)) (.fork (leaf 2482323) (leaf 2531475))) (.fork (.fork (leaf 2547859) (leaf 2629779)) (.fork (leaf 2728083) (.fork (leaf 2891923) (leaf 3121299)))))) :=
  ⟨⟨⟨⟨(endpointC h 7 0 47 0 (by decide)),(endpointC h 7 0 61 0 (by decide))⟩,⟨(endpointC h 7 0 19 1 (by decide)),(endpointC h 7 0 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 31 1 (by decide)),(endpointC h 7 0 55 1 (by decide))⟩,⟨(endpointC h 7 0 59 1 (by decide)),(endpointC h 8 1 7 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 11 0 (by decide)),(endpointC h 8 1 19 0 (by decide))⟩,⟨(endpointC h 8 1 22 0 (by decide)),(endpointC h 8 1 25 0 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 26 0 (by decide)),(endpointC h 8 1 31 0 (by decide))⟩,⟨(endpointC h 8 1 37 0 (by decide)),⟨(endpointC h 8 1 47 0 (by decide)),(endpointC h 8 1 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3285139) (leaf 3481747)) (.fork (leaf 3580051) (leaf 3596435))) (.fork (.fork (leaf 3678355) (leaf 3743891)) (.fork (leaf 3858579) (leaf 4071571)))) (.fork (.fork (.fork (leaf 4137107) (leaf 2236451)) (.fork (leaf 2236579) (leaf 2433059))) (.fork (.fork (leaf 2433187) (leaf 2482211)) (.fork (leaf 2531363) (.fork (leaf 2629667) (leaf 2629795)))))) :=
  ⟨⟨⟨⟨(endpointC h 8 1 7 1 (by decide)),(endpointC h 8 1 19 1 (by decide))⟩,⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 8 1 26 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 31 1 (by decide)),(endpointC h 8 1 35 1 (by decide))⟩,⟨(endpointC h 8 1 42 1 (by decide)),(endpointC h 8 1 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 59 1 (by decide)),(endpointC h 16 0 7 0 (by decide))⟩,⟨(endpointC h 16 1 7 0 (by decide)),(endpointC h 16 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 19 0 (by decide)),(endpointC h 16 0 22 0 (by decide))⟩,⟨(endpointC h 16 0 25 0 (by decide)),⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 1 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2727971) (leaf 2891811)) (.fork (leaf 3285027) (leaf 3285155))) (.fork (.fork (leaf 3481763) (leaf 3678243)) (.fork (leaf 3678371) (leaf 4071459)))) (.fork (.fork (.fork (leaf 4071587) (leaf 4137123)) (.fork (leaf 18322096168) (leaf 19932708904))) (.fork (.fork (leaf 20335362088) (leaf 21543321640)) (.fork (leaf 22348628008) (.fork (leaf 23690805288) (leaf 26912030760)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 37 0 (by decide)),(endpointC h 16 0 47 0 (by decide))⟩,⟨(endpointC h 16 0 7 1 (by decide)),(endpointC h 16 1 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 19 1 (by decide)),(endpointC h 16 0 31 1 (by decide))⟩,⟨(endpointC h 16 1 31 1 (by decide)),(endpointC h 16 0 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 55 1 (by decide)),(endpointC h 16 1 59 1 (by decide))⟩,⟨(endpointC h 19 0 7 0 (by decide)),(endpointC h 19 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 19 0 22 0 (by decide)),(endpointC h 19 0 31 0 (by decide))⟩,⟨(endpointC h 19 0 37 0 (by decide)),⟨(endpointC h 19 0 47 0 (by decide)),(endpointC h 19 0 7 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30133256232) (leaf 30670127144)) (.fork (leaf 33354481704) (leaf 33891352616))) (.fork (.fork (leaf 18322145326) (leaf 19932758062)) (.fork (leaf 20738064430) (leaf 21543370798)))) (.fork (.fork (.fork (leaf 22348677166) (leaf 23690854446)) (.fork (leaf 25569902638) (leaf 26912079918))) (.fork (.fork (leaf 28522692654) (leaf 30133305390)) (.fork (leaf 33354530862) (.fork (leaf 33891401774) (leaf 18322194484)))))) :=
  ⟨⟨⟨⟨(endpointC h 19 0 31 1 (by decide)),(endpointC h 19 0 35 1 (by decide))⟩,⟨(endpointC h 19 0 55 1 (by decide)),(endpointC h 19 0 59 1 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 7 0 (by decide)),(endpointC h 22 0 19 0 (by decide))⟩,⟨(endpointC h 22 0 25 0 (by decide)),(endpointC h 22 0 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 37 0 (by decide)),(endpointC h 22 0 47 0 (by decide))⟩,⟨(endpointC h 22 0 61 0 (by decide)),(endpointC h 22 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 19 1 (by decide)),(endpointC h 22 0 31 1 (by decide))⟩,⟨(endpointC h 22 0 55 1 (by decide)),⟨(endpointC h 22 0 59 1 (by decide)),(endpointC h 25 0 7 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18859065396) (leaf 19932807220)) (.fork (leaf 21543419956) (leaf 26912129076))) (.fork (.fork (leaf 30133354548) (leaf 33354580020)) (.fork (leaf 33891450932) (leaf 18322210870)))) (.fork (.fork (.fork (leaf 19932823606) (leaf 21543436342)) (.fork (leaf 23690919990) (leaf 25569968182))) (.fork (.fork (leaf 26912145462) (leaf 30133370934)) (.fork (leaf 33354596406) (.fork (leaf 33891467318) (leaf 18322292800)))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 11 0 (by decide)),(endpointC h 25 0 19 0 (by decide))⟩,⟨(endpointC h 25 0 31 0 (by decide)),(endpointC h 25 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 31 1 (by decide)),(endpointC h 25 0 55 1 (by decide))⟩,⟨(endpointC h 25 0 59 1 (by decide)),(endpointC h 26 0 7 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 26 0 19 0 (by decide)),(endpointC h 26 0 31 0 (by decide))⟩,⟨(endpointC h 26 0 47 0 (by decide)),(endpointC h 26 0 61 0 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 7 1 (by decide)),(endpointC h 26 0 31 1 (by decide))⟩,⟨(endpointC h 26 0 55 1 (by decide)),⟨(endpointC h 26 0 59 1 (by decide)),(endpointC h 31 0 7 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18859163712) (leaf 19932905536)) (.fork (leaf 20201340992) (leaf 20335558720))) (.fork (.fork (leaf 20738211904) (leaf 21543518272)) (.fork (leaf 22348824640) (leaf 23019913280)))) (.fork (.fork (.fork (leaf 23691001920) (leaf 26912227392)) (.fork (leaf 28522840128) (leaf 28925493312))) (.fork (.fork (leaf 29328146496) (leaf 29462364224)) (.fork (leaf 30133452864) (.fork (leaf 30670323776) (leaf 33354678336)))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 11 0 (by decide)),(endpointC h 31 0 19 0 (by decide))⟩,⟨(endpointC h 31 0 21 0 (by decide)),(endpointC h 31 0 22 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 25 0 (by decide)),(endpointC h 31 0 31 0 (by decide))⟩,⟨(endpointC h 31 0 37 0 (by decide)),(endpointC h 31 0 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 47 0 (by decide)),(endpointC h 31 0 7 1 (by decide))⟩,⟨(endpointC h 31 0 19 1 (by decide)),(endpointC h 31 0 22 1 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 25 1 (by decide)),(endpointC h 31 0 26 1 (by decide))⟩,⟨(endpointC h 31 0 31 1 (by decide)),⟨(endpointC h 31 0 35 1 (by decide)),(endpointC h 31 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33891549248) (leaf 2236483)) (.fork (leaf 2236611) (leaf 2433091))) (.fork (.fork (leaf 2433219) (leaf 2482243)) (.fork (leaf 2531395) (leaf 2629699)))) (.fork (.fork (.fork (leaf 2629827) (leaf 2728003)) (.fork (leaf 2891843) (leaf 3285187))) (.fork (.fork (leaf 3481795) (leaf 3678275)) (.fork (leaf 3678403) (.fork (leaf 3743939) (leaf 3793091)))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 59 1 (by decide)),(endpointC h 32 0 7 0 (by decide))⟩,⟨(endpointC h 32 1 7 0 (by decide)),(endpointC h 32 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 19 0 (by decide)),(endpointC h 32 0 22 0 (by decide))⟩,⟨(endpointC h 32 0 25 0 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 31 0 (by decide)),(endpointC h 32 0 37 0 (by decide))⟩,⟨(endpointC h 32 0 47 0 (by decide)),(endpointC h 32 1 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 19 1 (by decide)),(endpointC h 32 0 31 1 (by decide))⟩,⟨(endpointC h 32 1 31 1 (by decide)),⟨(endpointC h 32 1 35 1 (by decide)),(endpointC h 32 1 38 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4071491) (leaf 4071619)) (.fork (leaf 4137155) (leaf 18322358344))) (.fork (.fork (leaf 19932971080) (leaf 20335624264)) (.fork (leaf 20738277448) (leaf 20872495176)))) (.fork (.fork (.fork (leaf 21543583816) (leaf 22348890184)) (.fork (leaf 23691067464) (leaf 25570115656))) (.fork (.fork (leaf 26912292936) (leaf 28925558856)) (.fork (leaf 30133518408) (.fork (leaf 33354743880) (leaf 33891614792)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 55 1 (by decide)),(endpointC h 32 1 55 1 (by decide))⟩,⟨(endpointC h 32 1 59 1 (by decide)),(endpointC h 35 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 19 0 (by decide)),(endpointC h 35 0 22 0 (by decide))⟩,⟨(endpointC h 35 0 25 0 (by decide)),(endpointC h 35 0 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 35 0 31 0 (by decide)),(endpointC h 35 0 37 0 (by decide))⟩,⟨(endpointC h 35 0 47 0 (by decide)),(endpointC h 35 0 61 0 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 7 1 (by decide)),(endpointC h 35 0 22 1 (by decide))⟩,⟨(endpointC h 35 0 31 1 (by decide)),⟨(endpointC h 35 0 55 1 (by decide)),(endpointC h 35 0 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18322407502) (leaf 19933020238)) (.fork (leaf 20335673422) (leaf 20738326606))) (.fork (.fork (leaf 21543632974) (leaf 23691116622)) (.fork (leaf 28522954830) (leaf 30133567566)))) (.fork (.fork (.fork (leaf 30670438478) (leaf 33354793038)) (.fork (leaf 33891663950) (leaf 18322456660))) (.fork (.fork (leaf 19933069396) (leaf 20335722580)) (.fork (leaf 21543682132) (.fork (leaf 26912391252) (leaf 30133616724)))))) :=
  ⟨⟨⟨⟨(endpointC h 38 0 7 0 (by decide)),(endpointC h 38 0 19 0 (by decide))⟩,⟨(endpointC h 38 0 22 0 (by decide)),(endpointC h 38 0 25 0 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 31 0 (by decide)),(endpointC h 38 0 47 0 (by decide))⟩,⟨(endpointC h 38 0 19 1 (by decide)),(endpointC h 38 0 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 38 0 35 1 (by decide)),(endpointC h 38 0 55 1 (by decide))⟩,⟨(endpointC h 38 0 59 1 (by decide)),(endpointC h 41 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 19 0 (by decide)),(endpointC h 41 0 22 0 (by decide))⟩,⟨(endpointC h 41 0 31 0 (by decide)),⟨(endpointC h 41 0 7 1 (by decide)),(endpointC h 41 0 31 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33354842196) (leaf 18322473046)) (.fork (leaf 19933085782) (leaf 21543698518))) (.fork (.fork (leaf 26912407638) (leaf 30133633110)) (.fork (leaf 33354858582) (leaf 18322554976)))) (.fork (.fork (.fork (leaf 19933167712) (leaf 20335820896)) (.fork (leaf 21543780448) (leaf 26912489568))) (.fork (.fork (leaf 28523102304) (leaf 28925755488)) (.fork (leaf 29328408672) (.fork (leaf 29462626400) (leaf 30133715040)))))) :=
  ⟨⟨⟨⟨(endpointC h 41 0 55 1 (by decide)),(endpointC h 42 0 7 0 (by decide))⟩,⟨(endpointC h 42 0 19 0 (by decide)),(endpointC h 42 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 42 0 7 1 (by decide)),(endpointC h 42 0 31 1 (by decide))⟩,⟨(endpointC h 42 0 55 1 (by decide)),(endpointC h 47 0 7 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 47 0 19 0 (by decide)),(endpointC h 47 0 22 0 (by decide))⟩,⟨(endpointC h 47 0 31 0 (by decide)),(endpointC h 47 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 47 0 19 1 (by decide)),(endpointC h 47 0 22 1 (by decide))⟩,⟨(endpointC h 47 0 25 1 (by decide)),⟨(endpointC h 47 0 26 1 (by decide)),(endpointC h 47 0 31 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30670585952) (leaf 33354940512)) (.fork (leaf 18322751608) (leaf 18859622520))) (.fork (.fork (leaf 19128057976) (leaf 19933364344)) (.fork (leaf 20336017528) (leaf 20738670712)))) (.fork (.fork (.fork (leaf 21543977080) (leaf 22349283448)) (.fork (leaf 23691460728) (leaf 26912686200))) (.fork (.fork (leaf 28523298936) (leaf 28925952120)) (.fork (leaf 30133911672) (.fork (leaf 30670782584) (leaf 33355137144)))))) :=
  ⟨⟨⟨⟨(endpointC h 47 0 35 1 (by decide)),(endpointC h 47 0 55 1 (by decide))⟩,⟨(endpointC h 59 0 7 0 (by decide)),(endpointC h 59 0 11 0 (by decide))⟩⟩,⟨⟨(endpointC h 59 0 13 0 (by decide)),(endpointC h 59 0 19 0 (by decide))⟩,⟨(endpointC h 59 0 22 0 (by decide)),(endpointC h 59 0 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 59 0 31 0 (by decide)),(endpointC h 59 0 37 0 (by decide))⟩,⟨(endpointC h 59 0 47 0 (by decide)),(endpointC h 59 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 59 0 19 1 (by decide)),(endpointC h 59 0 22 1 (by decide))⟩,⟨(endpointC h 59 0 31 1 (by decide)),⟨(endpointC h 59 0 35 1 (by decide)),(endpointC h 59 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (leaf 4276483))) (.fork (.fork (leaf 4309251) (leaf 4334095)) (.fork (leaf 4342019) (leaf 4366867)))) (.fork (.fork (.fork (leaf 4374787) (leaf 4399639)) (.fork (leaf 37933755179011) (leaf 37934560485379))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4243717)) (.fork (leaf 4276485) (leaf 4342021))))) (.fork (.fork (.fork (.fork (leaf 8246941245443) (leaf 21442020302851)) (.fork (leaf 13745036271623) (leaf 22541129293831))) (.fork (.fork (leaf 22541666164743) (leaf 13745036271621)) (.fork (leaf 22541129293829) (leaf 22541666164741)))) (.fork (.fork (.fork (leaf 22541666230281) (leaf 653673446877058981934644903940)) (.fork (leaf 18143619719177) (leaf 4227337))) (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 24740152582149))))))) (.fork (.fork (.fork (.fork (.fork (leaf 42334217707533) (leaf 42334217674757)) (.fork (leaf 42334217805837) (leaf 25839664226311))) (.fork (.fork (leaf 43431850270727) (leaf 25840603766799)) (.fork (leaf 43432789811215) (leaf 43433863553039)))) (.fork (.fork (.fork (leaf 43433863536647) (leaf 44535522664463)) (.fork (leaf 61028197326863) (leaf 79716807745551))) (.fork (.fork (leaf 79716807745545) (leaf 673482905652448238364382035976)) (.fork (leaf 673482905652448238364382052360) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)))))) (.fork (.fork (.fork (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)) (.fork (leaf 673463561658670717739598970888) (leaf 4227345))) (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (leaf 4342033)))) (.fork (.fork (.fork (leaf 4374801) (leaf 15944596496389)) (.fork (leaf 29139004497941) (leaf 46731190542357))) (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (.fork (leaf 46732801122309) (leaf 31339638366229)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 48933971894293) (leaf 30238650343447)) (.fork (leaf 30238247673863) (leaf 47830433718279))) (.fork (.fork (leaf 47832447000599) (leaf 47832446984199)) (.fork (leaf 688339999733990172990103502854) (leaf 48934106112023)))) (.fork (.fork (.fork (leaf 65426780774423) (leaf 4342039)) (.fork (leaf 18143619768341) (leaf 13745439023113))) (.fork (.fork (leaf 18143619768329) (leaf 18143619751945)) (.fork (leaf 48929945329673) (.fork (leaf 48932092846089) (leaf 693292364427837485998026162184)))))) (.fork (.fork (.fork (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376)) (.fork (leaf 693292364427837485998026178580) (leaf 693292364427729395758477246472))) (.fork (.fork (leaf 693292363247137775041065943048) (leaf 35737953378329)) (.fork (leaf 53332286906393) (leaf 4260121)))) (.fork (.fork (.fork (leaf 4276505) (leaf 4342041)) (.fork (leaf 4374809) (leaf 85214231765019))) (.fork (.fork (leaf 85214097530891) (leaf 85216110813211)) (.fork (leaf 85218258296859) (.fork (leaf 85216110829595) (leaf 698225385127853240133640929290))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (leaf 703197093815532109814848192524))) (.fork (.fork (leaf 4325661) (leaf 52228882915343)) (.fork (leaf 53328528793625) (leaf 53328528777241)))) (.fork (.fork (.fork (leaf 35736342700049) (leaf 53328528744465)) (.fork (leaf 53330676293657) (leaf 53330676293649))) (.fork (.fork (leaf 70925010083873) (leaf 54428308889603)) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 29140078370853)))))) (.fork (.fork (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29140078338053) (leaf 55528894341157))) (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 30239321546759) (leaf 56628540153895)))) (.fork (.fork (.fork (leaf 56627600613383) (leaf 30239724199943)) (.fork (leaf 34638307647527) (leaf 732911281978543932467369508872))) (.fork (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064)) (.fork (leaf 732911281978507899821858521096) (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (leaf 4358441))) (.fork (.fork (leaf 4374825) (leaf 32438747504683)) (.fork (leaf 737863646672391243276268879882) (leaf 4358443)))) (.fork (.fork (.fork (leaf 95111044505643) (leaf 95110776053797)) (.fork (leaf 95110776053773) (leaf 95115071037483))) (.fork (.fork (leaf 95111044505637) (leaf 95111849844781)) (.fork (leaf 95111044505613) (leaf 95115071070253))))) (.fork (.fork (.fork (.fork (leaf 95111849812005) (leaf 95110776004621)) (.fork (leaf 95115071037477) (leaf 95111849811981))) (.fork (.fork (leaf 95115071168557) (leaf 95115071037453)) (.fork (leaf 742796666782183246296282071052) (leaf 4309293)))) (.fork (.fork (.fork (leaf 4358445) (leaf 25841409253391)) (.fork (leaf 96211495673871) (leaf 747768376060085867642511212558))) (.fork (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)) (.fork (leaf 747768376060022817247728025614) (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478))))))) (.fork (.fork (.fork (.fork (.fork (leaf 747749031476021552104815771662) (leaf 4210991)) (.fork (leaf 4358447) (leaf 26941189365801))) (.fork (.fork (leaf 35737416622125) (leaf 26941189365777)) (.fork (leaf 35737416605737) (leaf 26941055115281)))) (.fork (.fork (.fork (leaf 35737416605713) (leaf 32439284441139)) (.fork (leaf 757673105447744465411428859922) (leaf 31339772813363))) (.fork (.fork (leaf 4325683) (leaf 64324987412501)) (.fork (leaf 762625470141591779518863147028) (.fork (leaf 762625470141591777869394378772) (leaf 762625470141591779518863261732)))))) (.fork (.fork (.fork (.fork (leaf 762625468075538427215415115796) (leaf 4227381)) (.fork (leaf 4243765) (leaf 4358453))) (.fork (.fork (leaf 4374837) (leaf 767577834835439091427274178582)) (.fork (leaf 767577834835412069279418597398) (leaf 767577832769376733023948816406)))) (.fork (.fork (.fork (leaf 35738356228151) (leaf 4210999)) (.fork (leaf 4358455) (leaf 35737953558581))) (.fork (.fork (leaf 31339772813353) (leaf 31339772813337)) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 31339772715033)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 31339638497305) (leaf 35737953443865))) (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 35738222026797) (leaf 33539064504365)))) (.fork (.fork (.fork (leaf 68723570860077) (leaf 35738221977645)) (.fork (leaf 68723839311917) (leaf 33538661785629))) (.fork (.fork (leaf 68723570810925) (leaf 68723570745373)) (.fork (leaf 35738356244535) (.fork (leaf 35738356211759) (leaf 34638576148527)))))) (.fork (.fork (.fork (.fork (leaf 34638307647519) (leaf 792339658304644127970357018656)) (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888))) (.fork (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)) (.fork (leaf 792339655980340863884071403552) (leaf 4227393)))) (.fork (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (leaf 4358465))) (.fork (.fork (leaf 4399639) (leaf 54430456635395)) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 46734412128261))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55530505150469) (leaf 802244386511814691661852196868)) (.fork (leaf 4227397) (leaf 4243781))) (.fork (.fork (leaf 4342085) (leaf 4391237)) (.fork (leaf 56630687948871) (leaf 47834057990151)))) (.fork (.fork (.fork (leaf 50033081294923) (leaf 817101480593356630685620125706)) (.fork (leaf 44535523156043) (leaf 4211019))) (.fork (.fork (leaf 4292939) (leaf 4391243)) (.fork (leaf 822053845287203943693542785036) (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188)))))) (.fork (.fork (.fork (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244)) (.fork (leaf 53332555735117) (leaf 4227405))) (.fork (.fork (leaf 4243789) (leaf 4292941)) (.fork (leaf 4342093) (leaf 61029271330891)))) (.fork (.fork (.fork (leaf 52232104534031) (leaf 53332689952847)) (.fork (leaf 53331750412365) (leaf 44535523155985))) (.fork (.fork (leaf 53331750412305) (leaf 53331750395921)) (.fork (leaf 836910939368709852820780105746) (.fork (leaf 4211027) (leaf 117103693176853)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557166928214392852) (leaf 4342101)) (.fork (leaf 846815668756404478286534066198) (leaf 846815668756404478836625424406))) (.fork (.fork (leaf 846815668756377456688769843222) (leaf 846815667870933741150711365654)) (.fork (leaf 846815668756404478836625522758) (leaf 53332690018391)))) (.fork (.fork (.fork (leaf 4211031) (leaf 4260183)) (.fork (leaf 53332287348821) (leaf 48934106603545))) (.fork (.fork (leaf 53332287348761) (leaf 53332287332377)) (.fork (leaf 52232909905947) (leaf 52232909840411))))) (.fork (.fork (.fork (.fork (leaf 67626072694811) (leaf 67626072629275)) (.fork (leaf 53332555817045) (leaf 53332555817037))) (.fork (.fork (leaf 68725718605901) (leaf 53332555767885)) (.fork (leaf 68725987057749) (leaf 68725987057741)))) (.fork (.fork (.fork (leaf 53332555702301) (leaf 68725718556749)) (.fork (leaf 70926889394269) (leaf 53332690034775))) (.fork (.fork (leaf 53332690034767) (leaf 53332690001999)) (.fork (leaf 53332690001951) (.fork (leaf 69825498701903) (leaf 53332689936415))))))) (.fork (.fork (.fork (.fork (.fork (leaf 866625127531762202371785605150) (leaf 4342111)) (.fork (leaf 53332690051105) (leaf 70925010329633))) (.fork (.fork (leaf 53332555800609) (leaf 70925010280481)) (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256)))) (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248)) (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296))) (.fork (.fork (leaf 4227425) (leaf 4260193)) (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4366867)))))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 124801482793059)) (.fork (leaf 124801751228515) (leaf 876496006111077417330701516834))) (.fork (.fork (leaf 4276579) (leaf 4358499)) (.fork (leaf 4391267) (leaf 59930430972003)))) (.fork (.fork (.fork (leaf 64328477483107) (leaf 57731139264581)) (.fork (leaf 64328745918563) (leaf 65427989127267))) (.fork (.fork (leaf 57731273482311) (leaf 57731273482279)) (.fork (leaf 65428391780451) (.fork (leaf 891386950410734484999132217384) (leaf 891386950410734484999266435112)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 891386950410734484999266664520) (leaf 4276585)) (.fork (leaf 4358505) (leaf 61030076801099))) (.fork (.fork (leaf 67627146567755) (leaf 68726792429613)) (.fork (leaf 68726792233005) (leaf 4334095)))) (.fork (.fork (.fork (leaf 67627817787491) (leaf 65428660183091)) (.fork (leaf 67627683438675) (leaf 68727329300533))) (.fork (.fork (leaf 68727329169461) (leaf 65428660084791)) (.fork (leaf 926053502972490749277473914966) (.fork (leaf 4358519) (leaf 4301323)))))) (.fork (.fork (.fork (.fork (leaf 68727732068411) (leaf 137997098901619)) (.fork (leaf 68727732002907) (leaf 68727732002875))) (.fork (.fork (leaf 137997098901611) (leaf 137997098901595)) (.fork (leaf 137997098901563) (leaf 70927023841403)))) (.fork (.fork (.fork (leaf 70926889607285) (leaf 940910596906454227163330347068)) (.fork (leaf 4227453) (leaf 4243837))) (.fork (.fork (leaf 4268551) (leaf 4358525)) (.fork (leaf 4391293) (.fork (leaf 4235779) (leaf 70927023841377))))))) (.fork (.fork (.fork (.fork (.fork (leaf 70926889394241) (leaf 950815326183454877938036244544)) (.fork (leaf 4292993) (leaf 74225961426947))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4407683)) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (leaf 4538755))) (.fork (.fork (leaf 4563499) (leaf 4571523)) (.fork (leaf 81922811273347) (.fork (leaf 960700713901814876047806603268) (leaf 4440453)))))) (.fork (.fork (.fork (.fork (leaf 4571525) (leaf 78624276406403)) (.fork (leaf 91818415939715) (leaf 83022725570691))) (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 109411541508227) (leaf 109412615250051)))) (.fork (.fork (.fork (leaf 92918464454791) (leaf 110510650499207)) (.fork (leaf 110512261111943) (leaf 92918464454789))) (.fork (.fork (leaf 110510650499205) (leaf 110512261111941)) (.fork (leaf 110512261177481) (.fork (leaf 970605442699177659059233914888) (leaf 128106594902153))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456841) (leaf 85221614641283)) (.fork (leaf 85221748859011) (leaf 111610833232003))) (.fork (.fork (leaf 95117487743109) (leaf 96216999387271)) (.fork (leaf 113809185431687) (leaf 96217938927759)))) (.fork (.fork (.fork (leaf 113810124972175) (leaf 113811198713999)) (.fork (leaf 113811198697607) (leaf 985462537371051437238592258062))) (.fork (.fork (leaf 4456847) (leaf 4489615)) (.fork (leaf 79724190703633) (.fork (leaf 97316510965777) (leaf 114908697010193)))))) (.fork (.fork (.fork (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)) (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288))) (.fork (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)) (.fork (leaf 4424081) (leaf 4489617)))) (.fork (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4571537) (leaf 85222151577731))) (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 117110136283269) (leaf 1005262323854377006304043515926))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407703) (leaf 1015176725534081272640691126410)) (.fork (leaf 4489627) (leaf 4571547))) (.fork (.fork (leaf 87421577519247) (leaf 105014032031887)) (.fork (leaf 124805644050563) (leaf 124805778268291)))) (.fork (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 99517413499013) (leaf 100617059377319))) (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 1044890913106887354177939357734)))))) (.fork (.fork (.fork (.fork (leaf 1044890913106860332580175134758) (leaf 1044890912811712427400822308902)) (.fork (leaf 101717107876007) (leaf 4407719))) (.fork (.fork (leaf 4456871) (leaf 4473255)) (.fork (leaf 4571559) (leaf 101716168335497)))) (.fork (.fork (.fork (leaf 128105521160359) (leaf 1049843277800734667185862017064)) (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168)) (.fork (leaf 1049828770395719859609753681960) (.fork (leaf 136904835539113) (leaf 4424105)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4506025) (leaf 4555177))) (.fork (.fork (leaf 4571561) (leaf 95119232770093)) (.fork (leaf 103915460059181) (leaf 95119232573485)))) (.fork (.fork (.fork (leaf 130303739125805) (leaf 97318390243373)) (.fork (leaf 103915728511021) (leaf 97318390046765))) (.fork (.fork (leaf 130304007577645) (leaf 103915460010029)) (.fork (leaf 95118829920301) (.fork (leaf 130303739076653) (leaf 103915459813421)))))) (.fork (.fork (.fork (.fork (leaf 130304812884013) (leaf 130303738880045)) (.fork (leaf 131403384938639) (leaf 96218475782191))) (.fork (.fork (leaf 131404458745999) (leaf 1064700371882249584611865772078)) (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)))) (.fork (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 140203773124783)) (.fork (leaf 4407727) (leaf 4489647))) (.fork (.fork (leaf 97318524526761) (leaf 106114751783085)) (.fork (leaf 97318524526737) (.fork (leaf 132503030849709) (leaf 106114751766697))))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318390276241) (leaf 132503030833321)) (.fork (leaf 106114751766673) (leaf 132504104607917))) (.fork (.fork (leaf 132503030833297) (leaf 133602945179827)) (.fork (leaf 134702322327605) (leaf 1079557465668652625654730358836)))) (.fork (.fork (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756)) (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004))) (.fork (.fork (leaf 1079540540559590555808458506292) (leaf 136905640845493)) (.fork (leaf 4473269) (.fork (leaf 4571573) (leaf 1084509830362486425114991837238)))))) (.fork (.fork (.fork (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830362490931464203583542)) (.fork (leaf 106115691389111) (leaf 136905775063223))) (.fork (.fork (leaf 4522423) (leaf 106115288719541)) (.fork (leaf 101717107974313) (leaf 136901614297269)))) (.fork (.fork (.fork (leaf 106115288719529) (leaf 136902151184567)) (.fork (leaf 136901614297257) (leaf 106115288703145))) (.fork (.fork (leaf 136902151184565) (leaf 136901614280873)) (.fork (leaf 136902151184553) (.fork (leaf 141303955857593) (leaf 106115557187757))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115557138605) (leaf 106115557073053)) (.fork (leaf 140200686117051) (leaf 106115691372719))) (.fork (.fork (leaf 140200686117047) (leaf 140200686117039)) (.fork (leaf 140200686117023) (leaf 140200551833759)))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 1109271653573446052925511303232)) (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776))) (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760)) (.fork (leaf 1109252612881106658073752371264) (leaf 4424129))))) (.fork (.fork (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (leaf 4555201))) (.fork (.fork (leaf 4571585) (leaf 4596271)) (.fork (leaf 124807791796355) (leaf 124807926014083)))) (.fork (.fork (.fork (leaf 124808194449539) (leaf 125908377215173)) (.fork (leaf 117111478853765) (leaf 1119166712108040132263515553860))) (.fork (.fork (leaf 119311307448517) (leaf 4473285)) (.fork (leaf 4587973) (.fork (leaf 118211393167559) (leaf 113812943986823))))))) (.fork (.fork (.fork (.fork (.fork (leaf 118210990497927) (leaf 127007083520135)) (.fork (leaf 1124119076801887445271303995462) (leaf 114912858284231))) (.fork (.fork (leaf 119311441666247) (leaf 4407751)) (.fork (leaf 4456903) (leaf 119311039013001)))) (.fork (.fork (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)) (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040)) (.fork (leaf 132506789224649) (.fork (leaf 136904835801289) (leaf 4424137)))))) (.fork (.fork (.fork (.fork (leaf 4456905) (leaf 4473289)) (.fork (leaf 4506057) (leaf 4538825))) (.fork (.fork (leaf 4587977) (leaf 1143928535577249675704961974350)) (.fork (leaf 1143928535577249675705230409806) (leaf 1143928535577249675705230868558)))) (.fork (.fork (.fork (leaf 132507191877839) (leaf 4407759)) (.fork (leaf 4489679) (leaf 132505178595529))) (.fork (.fork (leaf 114912858284177) (leaf 132505178595473)) (.fork (leaf 132505178546321) (.fork (leaf 120410953392339) (leaf 136905641107669)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568221270) (leaf 1163737994057491022557568614486)) (.fork (leaf 4407767) (leaf 119311441764553))) (.fork (.fork (leaf 136903762043093) (leaf 136903762043081)) (.fork (leaf 136903762026697) (leaf 140202699612375)))) (.fork (.fork (.fork (leaf 140202699579599) (leaf 4563499)) (.fork (leaf 127008962797667) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4588003)))))) (.fork (.fork (.fork (.fork (leaf 134705544192197) (leaf 135805726941411)) (.fork (leaf 131407143526599) (leaf 131407143526567))) (.fork (.fork (leaf 135805190037703) (leaf 135805190037671)) (.fork (leaf 127008828350631) (leaf 136905372803303)))) (.fork (.fork (.fork (leaf 132506789404873) (leaf 136904835915977)) (.fork (leaf 132506789388489) (leaf 136904835899561))) (.fork (.fork (leaf 136905372803273) (leaf 136905372803241)) (.fork (leaf 132506789159081) (.fork (leaf 136904835670185) (leaf 141303956250857))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132507057873069) (leaf 132507057823917)) (.fork (leaf 132507057627309) (leaf 140203907735787))) (.fork (.fork (leaf 132507192090831) (leaf 132507192090799)) (.fork (leaf 140203907735783) (leaf 132507192058063)))) (.fork (.fork (.fork (leaf 140203907735759) (leaf 140203907735727)) (.fork (leaf 132507191861423) (leaf 140203773452463))) (.fork (.fork (leaf 140203773255855) (leaf 141304358904047)) (.fork (leaf 141303419347153) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)))))) (.fork (.fork (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496))) (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (leaf 4506097)))) (.fork (.fork (.fork (leaf 4530727) (leaf 4555249)) (.fork (leaf 4588017) (leaf 135806129692899))) (.fork (.fork (leaf 138005287166179) (leaf 135805995344051)) (.fork (leaf 138005018599603) (.fork (leaf 136905641320661) (leaf 136905641320629))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205973) (leaf 136905641205941))) (.fork (.fork (leaf 136905641074869) (leaf 140204444672243)) (.fork (leaf 136905775538391) (leaf 140204444672231)))) (.fork (.fork (.fork (leaf 140204444672215) (leaf 140204444672183)) (.fork (leaf 136905775308983) (leaf 141304358969591))) (.fork (.fork (leaf 136905775554745) (leaf 141303956283609)) (.fork (leaf 136905641107641) (leaf 141303956054201))))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928)) (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584))) (.fork (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552)) (.fork (leaf 4424185) (leaf 4456953)))) (.fork (.fork (.fork (leaf 4473337) (leaf 4497955)) (.fork (leaf 4522489) (leaf 4588025))) (.fork (.fork (leaf 140204578857083) (leaf 140204578791547)) (.fork (leaf 140204578660475) (.fork (leaf 140204578398331) (leaf 4465183))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140204578824383) (leaf 140204310388927)) (.fork (leaf 4432411) (leaf 141304358969585))) (.fork (.fork (leaf 141304358969537) (leaf 141304358904001)) (.fork (leaf 141303956250817) (leaf 1089541)))) (.fork (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1155085) (leaf 1171471))) (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (.fork (leaf 1351717) (leaf 1368103)))))) (.fork (.fork (.fork (.fork (leaf 1384489) (leaf 1400875)) (.fork (leaf 1450033) (leaf 1515577))) (.fork (.fork (leaf 1564735) (leaf 1581121)) (.fork (leaf 1613893) (leaf 1630279)))) (.fork (.fork (.fork (leaf 1663051) (leaf 1679437)) (.fork (leaf 1695823) (leaf 1712209))) (.fork (.fork (leaf 1728595) (leaf 1777753)) (.fork (leaf 1826911) (.fork (leaf 1876069) (leaf 1908841)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1941613) (leaf 1957999)) (.fork (leaf 2007157) (leaf 2023543))) (.fork (.fork (leaf 2072701) (leaf 2089087)) (.fork (leaf 2105473) (leaf 96216998600721)))) (.fork (.fork (.fork (leaf 99515533533201) (leaf 137998441078801)) (.fork (leaf 9663807499) (leaf 9664815120))) (.fork (.fork (leaf 1204235) (leaf 11274616843)) (.fork (leaf 11677319179) (.fork (leaf 12886040640) (leaf 13422362635)))))) (.fork (.fork (.fork (.fork (leaf 13422911560) (leaf 13825564750)) (.fork (leaf 15033524320) (leaf 16643981323))) (.fork (.fork (leaf 16644137080) (leaf 9866182672)) (.fork (leaf 9663963152) (leaf 10939924496)))) (.fork (.fork (.fork (leaf 92368640737296) (leaf 95667175669776)) (.fork (leaf 98965710602256) (leaf 100065222246416))) (.fork (.fork (leaf 105562780467216) (leaf 9664225296)) (.fork (leaf 13087408144) (.fork (leaf 109960827043856) (leaf 113259361976336))))))) (.fork (.fork (.fork (.fork (.fork (leaf 116557896908816) (leaf 117657408552976)) (.fork (leaf 123154966773776) (leaf 136349106503696))) (.fork (.fork (leaf 1204259) (leaf 11275493416)) (.fork (leaf 11678146606) (leaf 12080799796)))) (.fork (.fork (.fork (leaf 12215017526) (leaf 12886106176)) (.fork (leaf 1204291) (leaf 13422977096))) (.fork (.fork (leaf 13825630286) (leaf 14228283476)) (.fork (leaf 14362501206) (.fork (leaf 15033589856) (leaf 16644202616)))))) (.fork (.fork (.fork (.fork (leaf 11274616867) (leaf 11275624488)) (.fork (leaf 11677319203) (leaf 11678277678))) (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 12215148598) (leaf 12885426211)))) (.fork (.fork (.fork (leaf 12886237248) (leaf 13422362659)) (.fork (leaf 13423108168) (leaf 13825761358))) (.fork (.fork (leaf 15033720928) (leaf 16643981347)) (.fork (leaf 16644333688) (.fork (leaf 95668786282536) (leaf 98967321215016)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100066832859176) (leaf 105564391079976)) (.fork (leaf 13087604776) (leaf 109962437656616))) (.fork (.fork (leaf 113260972589096) (leaf 116559507521576)) (.fork (leaf 117659019165736) (leaf 123156577386536)))) (.fork (.fork (.fork (leaf 136350717116456) (leaf 98967723868206)) (.fork (leaf 100067235512366) (leaf 105564793733166))) (.fork (.fork (leaf 13087653934) (leaf 109962840309806)) (.fork (leaf 113261375242286) (leaf 117659421818926))))) (.fork (.fork (.fork (.fork (leaf 123156980039726) (leaf 136351119769646)) (.fork (leaf 105565196386356) (leaf 13087703092))) (.fork (.fork (leaf 109963242962996) (leaf 113261777895476)) (.fork (leaf 123157382692916) (leaf 136351522422836)))) (.fork (.fork (.fork (leaf 105565330604086) (leaf 13087719478)) (.fork (leaf 109963377180726) (leaf 113261912113206))) (.fork (.fork (leaf 116560447045686) (leaf 117659958689846)) (.fork (leaf 123157516910646) (.fork (leaf 136351656640566) (leaf 13087801408))))))) (.fork (.fork (.fork (.fork (.fork (leaf 109964048269376) (leaf 113262583201856)) (.fork (leaf 116561118134336) (leaf 117660629778496))) (.fork (.fork (leaf 123158187999296) (leaf 136352327729216)) (.fork (leaf 13422362691) (leaf 13423370312)))) (.fork (.fork (.fork (leaf 13825065027) (leaf 13826023502)) (.fork (leaf 15033172035) (leaf 15033983072))) (.fork (.fork (leaf 16643981379) (leaf 16644595832)) (.fork (leaf 113263120072776) (.fork (leaf 116561655005256) (leaf 117661166649416)))))) (.fork (.fork (.fork (.fork (leaf 123158724870216) (leaf 136352864600136)) (.fork (leaf 116562057658446) (leaf 117661569302606))) (.fork (.fork (leaf 123159127523406) (leaf 136353267253326)) (.fork (leaf 136353669906516) (leaf 136353804124246)))) (.fork (.fork (.fork (leaf 136354475212896) (leaf 2236427)) (.fork (leaf 2236555) (leaf 2433035))) (.fork (.fork (leaf 2433163) (leaf 2482187)) (.fork (leaf 2531339) (.fork (leaf 2629643) (leaf 2629771)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2727947) (leaf 2891787)) (.fork (leaf 3285003) (leaf 3285131))) (.fork (.fork (leaf 3481739) (leaf 3678219)) (.fork (leaf 3678347) (leaf 3793035)))) (.fork (.fork (.fork (leaf 4071435) (leaf 4071563)) (.fork (leaf 4137099) (leaf 18858770448))) (.fork (.fork (leaf 19932512272) (leaf 20335165456)) (.fork (leaf 20737818640) (.fork (leaf 20872036368) (leaf 21543125008)))))) (.fork (.fork (.fork (.fork (leaf 23690608656) (leaf 25569656848)) (.fork (leaf 28522446864) (leaf 29327753232))) (.fork (.fork (leaf 30133059600) (leaf 33354285072)) (.fork (leaf 33891155984) (leaf 2236563)))) (.fork (.fork (.fork (leaf 2302099) (leaf 2433171)) (.fork (leaf 2482323) (leaf 2531475))) (.fork (.fork (leaf 2547859) (leaf 2629779)) (.fork (leaf 2728083) (.fork (leaf 2891923) (leaf 3121299))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3285139) (leaf 3481747)) (.fork (leaf 3580051) (leaf 3596435))) (.fork (.fork (leaf 3678355) (leaf 3743891)) (.fork (leaf 3858579) (leaf 4071571)))) (.fork (.fork (.fork (leaf 4137107) (leaf 2236451)) (.fork (leaf 2236579) (leaf 2433059))) (.fork (.fork (leaf 2433187) (leaf 2482211)) (.fork (leaf 2531363) (.fork (leaf 2629667) (leaf 2629795)))))) (.fork (.fork (.fork (.fork (leaf 2727971) (leaf 2891811)) (.fork (leaf 3285027) (leaf 3285155))) (.fork (.fork (leaf 3481763) (leaf 3678243)) (.fork (leaf 3678371) (leaf 4071459)))) (.fork (.fork (.fork (leaf 4071587) (leaf 4137123)) (.fork (leaf 18322096168) (leaf 19932708904))) (.fork (.fork (leaf 20335362088) (leaf 21543321640)) (.fork (leaf 22348628008) (.fork (leaf 23690805288) (leaf 26912030760))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30133256232) (leaf 30670127144)) (.fork (leaf 33354481704) (leaf 33891352616))) (.fork (.fork (leaf 18322145326) (leaf 19932758062)) (.fork (leaf 20738064430) (leaf 21543370798)))) (.fork (.fork (.fork (leaf 22348677166) (leaf 23690854446)) (.fork (leaf 25569902638) (leaf 26912079918))) (.fork (.fork (leaf 28522692654) (leaf 30133305390)) (.fork (leaf 33354530862) (.fork (leaf 33891401774) (leaf 18322194484)))))) (.fork (.fork (.fork (.fork (leaf 18859065396) (leaf 19932807220)) (.fork (leaf 21543419956) (leaf 26912129076))) (.fork (.fork (leaf 30133354548) (leaf 33354580020)) (.fork (leaf 33891450932) (leaf 18322210870)))) (.fork (.fork (.fork (leaf 19932823606) (leaf 21543436342)) (.fork (leaf 23690919990) (leaf 25569968182))) (.fork (.fork (leaf 26912145462) (leaf 30133370934)) (.fork (leaf 33354596406) (.fork (leaf 33891467318) (leaf 18322292800))))))) (.fork (.fork (.fork (.fork (.fork (leaf 18859163712) (leaf 19932905536)) (.fork (leaf 20201340992) (leaf 20335558720))) (.fork (.fork (leaf 20738211904) (leaf 21543518272)) (.fork (leaf 22348824640) (leaf 23019913280)))) (.fork (.fork (.fork (leaf 23691001920) (leaf 26912227392)) (.fork (leaf 28522840128) (leaf 28925493312))) (.fork (.fork (leaf 29328146496) (leaf 29462364224)) (.fork (leaf 30133452864) (.fork (leaf 30670323776) (leaf 33354678336)))))) (.fork (.fork (.fork (.fork (leaf 33891549248) (leaf 2236483)) (.fork (leaf 2236611) (leaf 2433091))) (.fork (.fork (leaf 2433219) (leaf 2482243)) (.fork (leaf 2531395) (leaf 2629699)))) (.fork (.fork (.fork (leaf 2629827) (leaf 2728003)) (.fork (leaf 2891843) (leaf 3285187))) (.fork (.fork (leaf 3481795) (leaf 3678275)) (.fork (leaf 3678403) (.fork (leaf 3743939) (leaf 3793091)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4071491) (leaf 4071619)) (.fork (leaf 4137155) (leaf 18322358344))) (.fork (.fork (leaf 19932971080) (leaf 20335624264)) (.fork (leaf 20738277448) (leaf 20872495176)))) (.fork (.fork (.fork (leaf 21543583816) (leaf 22348890184)) (.fork (leaf 23691067464) (leaf 25570115656))) (.fork (.fork (leaf 26912292936) (leaf 28925558856)) (.fork (leaf 30133518408) (.fork (leaf 33354743880) (leaf 33891614792)))))) (.fork (.fork (.fork (.fork (leaf 18322407502) (leaf 19933020238)) (.fork (leaf 20335673422) (leaf 20738326606))) (.fork (.fork (leaf 21543632974) (leaf 23691116622)) (.fork (leaf 28522954830) (leaf 30133567566)))) (.fork (.fork (.fork (leaf 30670438478) (leaf 33354793038)) (.fork (leaf 33891663950) (leaf 18322456660))) (.fork (.fork (leaf 19933069396) (leaf 20335722580)) (.fork (leaf 21543682132) (.fork (leaf 26912391252) (leaf 30133616724))))))) (.fork (.fork (.fork (.fork (.fork (leaf 33354842196) (leaf 18322473046)) (.fork (leaf 19933085782) (leaf 21543698518))) (.fork (.fork (leaf 26912407638) (leaf 30133633110)) (.fork (leaf 33354858582) (leaf 18322554976)))) (.fork (.fork (.fork (leaf 19933167712) (leaf 20335820896)) (.fork (leaf 21543780448) (leaf 26912489568))) (.fork (.fork (leaf 28523102304) (leaf 28925755488)) (.fork (leaf 29328408672) (.fork (leaf 29462626400) (leaf 30133715040)))))) (.fork (.fork (.fork (.fork (leaf 30670585952) (leaf 33354940512)) (.fork (leaf 18322751608) (leaf 18859622520))) (.fork (.fork (leaf 19128057976) (leaf 19933364344)) (.fork (leaf 20336017528) (leaf 20738670712)))) (.fork (.fork (.fork (leaf 21543977080) (leaf 22349283448)) (.fork (leaf 23691460728) (leaf 26912686200))) (.fork (.fork (leaf 28523298936) (leaf 28925952120)) (.fork (leaf 30133911672) (.fork (leaf 30670782584) (leaf 33355137144))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348545,329669314667782341886561420658827857922,312389269533495926504506357522828562443,200727545010089187232405967261389066260,20771574467875787060727238515757077,186104251986542214890497141950568992790,186104251986539797038821883895200616471,43974660955555465882030788471492632,204715715923834479875035254791665913888,22717804197570936019325552790081593,2795589178279578608743152335584827031729545696354209435709,42512821916204311943080085215842366,180786690887057399296261342489443831872,32886730854116157514563312765433374896712696565828,329669314529127012267222960764056244293,252573765135816229811517976824885186631,2177945403340812686520137377560824216293448,22717804196366732980586534314741837,22068687851214777970012097658523729,334986226591506927531424742891830644818,11374692308342003635476822723193151226289492063,180781498580256658232740009300354928738,43567269502090665129625028923592804,1355845137446244637285237627743401414136033,170161387127468201730075197489563570402,186104251986542214742670987781759832292,196739373710084838569004015051107209445,180786691055414826934773596026428461286,180786691055414826935007800800579948776,22717804196366732980586532435136746,180786691055417244786286724495748370668,3169205089899514502266808701165,34400878286054996355003299541553392,145237709041,143085244658,281815159004971260743622292214492958964,24989711405599679413259709092335862,147387617527,2308629782568823610469485178274284269998329,2951377208353343733151826252026,149531234555,129667010812,139865002237,149533528318,308312834365974307799765247,129667797249,281811264772426257750606996552715342083,42918648374063510722972253082226951,3288099321908733349556975440136,1484759985806680735895459857299617038740705919328588042,3268289863133344097525284802827,28337441763843861025037,303083537579696611855188474320744878350,2341300881777161219535163002824500014649615,212692057929625910616795628322530791699,3169281252668872079474821173529,93181479281038694599904993233537999656354956742941,25962752094399687139706233443356962,2525698731155825208326818042152,36348613611995264012430942070116651,127617814890256184926303713363908923701,265862476112590165051119559366939251093,1644360053834124851057981014944967000494486,186104252075675106644611919399380095384,196739374185455023761037313553412002202,1611692946204433047520157276264273997336987,1889944935884801789527071854668664483352757093131711220533002351367652522890203548,24016036828635119678110564402598302,112546911607397776044286712184767738778019303297482,1388512243372580509098204704975796508070355,18174494996454778696950890637824472,334986226650931676194581820187061522905,281815159004983351034998308820271501786,329669314608361220000863099292069925345,28162482004877157329464766461577874904851607568552551096047468184314089968,329669314667782341296265542130132849137,33059213780375966880242,3169205088866370713557492830707,2177964678688214697677821434983189379027444,159158978892221706090038194299089668972977843734506133754974033309499033055659995387695615]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 896565299230119209610808607925926056890022135402493860813013002932407046625416182283306053739943353850276228371607413291365802831659203422944567428572200333055697102038903577453240616280539834751441784215466287047798183724779401401172555344315122433264733961377670106905417919163435113778005790719573845916089261678251381343539371076785182871991674251165763378854879687721023157744454810093187501369275142217073093851644913599624565649579203911614313390663370488248060249689331051824049099454198510350645092689374305230506584447519463643924211327899714083814305188426910260385331119186865544628837449322657223053667355199858998611062495889036447007550240736910797052675317612437887071548977221152317094414129386361760670463760549763902956444319428470495263428987254001126281842275365156584408173622976802151332270057724411060530773639572568804531232762772445359041126569610432837963891512885042470068198728487441494579642428208001649632218801666024920586839679410972552611674516299848778501718540169470316832228947316844196224142296561057165565350753213224770944962324041214054505364661291645989899044744034938878021869740840103270805848180975324354791033635068553024704400221007596348614011747183134783824386973803766133750044003539430638907926405435229505072555598997041397305589427925559431784240367175866423596130839136374826845613495321216403174461195458997308937905810545434617399226703004427533764513951068606774261375651440081363522300558534074899949486563688624338222635117843921249970691273135118150835508844865211507270353442541205044102272271218828962478462397628322602188640407972983595933644756059484510280829713162071504070717727047968666125942173384933870850307087762582002361785415126425643016841519010303918561866529590848305416105285663961822309184133754042988361696109226652956136372655092600032410660729786355497011472042465124581478934004046228240349062109437552679508459880003908889994299263342345031258391560865717931614993208363135957386830467994609849387171581659046278572037572414802987736492384693198300423173093377903537536605429470716018675747831708022250930164856201092316014524552423466576139615438301030380278073918487828984986066748067668984353914922770545932896562243037388974044727955964596548133059096200265890673062872544427443849779725498959519809602662323482212177919323003647130738403706021167195075344659943336574946994575837258121342767278251329751102026467684461393838503914188773925719888154277177529283710651163327454971381804779162476801411268128196446856030634579691959988564906642074333908893882132459737929864065567635578299693680344956654299339825377446123108513316705045892755099785859542851581303664508312480544023017362212116535024541205598881145945571175861993792052799730238204829452415303913738936454132159030427578916353203790368963849770579925072171553348211960669128178190693829553758231460171826648956143224758786276291511322021740501586788032803838689497926438055116843368579982843975158768443345840558206960342270603317699369174089107876972374182200187541328934714283314171700729900835965650536537095594708809729379865795704228214730553225947751990777118688404629324269618354751409446)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [34401264525765547754731697400451593,186104252075671479867369263687937561109,43162096766047774152942870219264534,24990355211791360284353322327609889,2308641084901010426155525582032168899842595,2341300877964058310528334680080217579885239,43242750948432238402841872903017232,329669314608361220000863092695000159060,285804709538530755002259443106014761813,4199373111202938668743448073046,34401432955729768821830085427598168,265862476172014914599720371986606068572,25962722349988821341376621411570528,21073600335058588283232179342198533919098726448830221877582145180415863413319736367825397018162929684478788354995314697016162,2341300877963929563555027474510490168103779,314021115527430002141478349897242130799988170428246866183019821931691430587882678896179960705889634675033040652178277,40242836246231324739646833957540710,334986145461866096401557601740264313704,34888101785837554388561591848637289,40891863459700451058728490971698027,2341300881777161219535163002771723456516972,36348603640774365979220955191317358,32453915510862602248077773164221297,34401314102605517420796239815283572,329669314529129430118844100839923422070,334986145461851585601670849906387719031,2177964678688214697677821434996383518561144,152295843268326205387435451714460092945898587442958345939017180437381506716240954547001504606585983865,329669314529127012267078770800868201338,44542568424457712653901311507501948,329669314529127007691781828566540882813,220668399459952862018772237913366631297,220668399459952862018772237907192353667,13551206767339703929004350071227336165026740614728240206755321930935191304772638226335012197864324,220668399459952862018772224714126824326,30830530399281991810323858977592201,30830976061325863755319076650914700,40242826342711010456606833787802510,150108592543543193463062949487342471580545418012065133502591409830971553717041578623777991429562930065,4679277016352306778368411270070033837984594848638633951461603858485118782329771158480035129480053436146881428,3941850149484205748954369037205,24502874109260193320881697697502103,2177945402285968896952347396363626518451096,24502874146735860711267074377716633,115659393628210755654196039410239935076232999475497037628885522780014793979651407833007658891449832348,314020965018854419117439975749825693554226119980363131186716445481965896771634452578510276092979628975957344264491933,220668398984582678007402633110841856928,297767842768886324675532517439380132770,200734117808355358642840545602935657380,329669314667782341886543331485206188966,265862475865002157194043504385235358632,314020964908726170144290340257683209600429038828371859794432775717065928824835612763093124861611774792526007004926892,1644360053834124834132871930343372253205421,180786690887057403723516010550748517294,281815158995077412869076046160164295599,32453915510862602248077773164024753,4199373112531194322840518398900,42837340469862738669863241236419513,5268800961895575607762986800059,43486615319706200879726026239841212,149835186202945318429614404847377728452431091363466655678267866833290538828459164311031204421786768321,45434994447018386152554990564086723,138791064516,138791326661,138792375238,138791982023,138792244168,41944676733798531495709248820712393,139867362250,139865527244,139865789389,42269195287456958222492404841288654,145238496207,145237447632,145239020497,145236923346,145238758355,147921341818760181538690447260224850215192248581171921066165639224561600717842202700554478252539876308,146310075349,149014967181151687500876698373783660897868833296618527284378524527766577217441890662166234841051403222,44218049870799285927118155486925783,140937171928,140937827289,140938351578,140940448731,42593713841115384949275560861864924,142011306973,42918232394773811676058716882441182,143087670239,143085310944,143085048801,143084655586,143086752739,143087014884,143087277029,143087604710,43242988661935772078342186262139879,144159052776,144159970281,144158790634,144159577067,147384931308,147385390061,147384996846,147386045423,147385914352,148457952241,148461097970,148458738675,148459787252,151202217905934699425249200600901282263222002727511739720804295134176530216641266585389748018074457077,149531694070,150606156791,150607008760,150606615545,150605435898,150606222331,150605042684,153389468630717711349621702828018903628575172158404952157230065740586483215840642508613261195097510909,153389468630717712806719720966443863171129991688668125887459744068706712452158150186269413334449230846,42269848960903835281478738002482175]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 36151169392095181664637972848081248872751699951199624832289912074328551458830493117203779434129990786835067475581094736936749704027579084169684689281885141584561215887676957681135821570320971914936648687298978758761796025177318512491928233003851742982355139364070705897999094982369406931670008267611823768123697710949825926510541395383912331283533810302839605176837769235790819246557294432588809665624503810250770128517112919942611018566196416546453655692895570550201048911406047134851561638031294123093235259255456678029816866022012050717631356514994576594142609582211064932253811777539771831416479965642612159722126698920911288415492458474338679597833478938546181816164594431285050907587294593628666901528305745912749350445357108100930429505446904103083508808347537282468711257058372307052024111099709834160940963220046609885891065854970443577264844507291431119241618324797168045930170661601309864263545625589920655757805252123058497002532235501868740022904462267572588284947771909098004190210049464324598340248136485592578449399640921717972080660308935281091691233094062342672286948758320896899542445822193300496869672029707631311594652684743174425592857205794439894265316409371443938517430427405099652538410989904304491121301806017648032918949169212702806863428746749213317522870654438090295147145115299428482979273982746291710465359937831576879268146597684216528821641045844065602460976509595487852579305262221735781045081564732241759911349066132998435715291154301859394776734885783190457807902090952896776706243026130117291744111265536311052971176724541337406168725851152283605729034751093769498348531406862025761664967162664714317758440941655789609887881357075410845260289917660722355087175333167956916737086029742480022402729716291354850465861115222683583518120975544572091576392594337999929309453434716066239532439606752858043533405727234061216865260893703280973096650946722832724847915001340021471517410399754171235780261487757903591081634510672295758817688167264172845556875321640816949075398947513181708360238874108632064878324569573789069817932982284734477976241142746656666665982011667108413255241221870131858396961586814563849333272930372250147454170371703130423442434191510128153591570757163366880871366054462126681699737974328603262409699299199436028498993443077505599992375982977734383912170869618405126162914812109896489809525700232224670472537950850758720472203079778620344045957477407527390178045902017363895101679609931738758741208652839918605591057736906709900667025329111085507221521376557127450293439598572836290408086636697209907604319832978031008308227850119573807910895211407965477677943943082926274615311373936438382491046966765842541739350605964030436616486200503995504498910964206012981895915468850210751668363633180843143115824141365069427933653634799224117096451747364177644763188030737323713035350388035370182600930898237395952036438585932952601587037671323651550034040997308089327307683019695967624037882662303139326393822347721207801992197411347811381543379502806028539100371291773362984445256817387395235681813540537044113750098784127400752451503574038979149052640943084385120019861293258578788466580328123433981680528289780641505712912389147982713680610674493015260492622484737160743615513696476901947275109968788970154096395218375359851100673325899560057458391504727354419289872492376364098750003589607653920183878921262565356620424263394815004910379006570347389881158572)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [42594367514562262008261894023058432,43243404621879115461828206064210945,42837994143311386508185462827783170,164836928889455914626799908256729142275,43162037289307330768059620097659908,127614650230198544068040666104337929221,44217594224227918884573400583508998,45515668438861625791706024665814023,34401264526974030852492955592594440,25963197756440607443559670334100489,26936753373896771997326899487872010,2931508511770125558515583161355,26936753373896771997313700248065036,26936753373896771997326893313594381,32291636424574613711617968346076174,3169281252668908119266956416015,3169281252668872081673844429840,4437086614293784211702045217809,4437086614293820249297304687635,3763492480381300689683561190420,2614616411532981747643557483541,2753282622960706511864854680598,3466384448673483194015612343319,3704068939906147500674024936472,2931567749578026538715247285273,2931509719957967308410813944858,3347527697054273456135469601819,4575714142308998702820923479068,3565412400770423373424914338846,3288099321908733349558586053663,3288099321908679299764377228320,3565412400770423369019350586401,4575714142308998702820921644066,4575714142308998702819847902243,4199373110022220940639400629284,4199373111202938668743985861669,3565412400770423373417397097512,4437086614293820240499064181801,4437086614293820249297305211946,4437086614293820249295157204011,3803107770711898492090389107756,4496476307207549781085215986738,4476666848432160529054062220339,24014927634359034497631122274653237,36348613611995264012428742509990966,281816538684205374286563181400411247671,34401432955729768767786889899152440,4437085405367964597072870511674,4199373111055364716153771660347,24015403004544226530929624579445820,34401264525766285732600836907078717,26936278003712760627722096963097662,36348613619248818930118715507741759,40891863459698679883016460899718208,38332637317959737566441691925986719921927372903853985987794529709874108371296729390949943602393664946646919779393,265862475865004575045682733644121642051,26936753373896771997313703469290573,354244615838900883189965544579389297743,12163153856342387330883731875086823016473211623996599571536,281815565128545608079776399151200638033,1484759985137642026444994002446335716239624968705840212,181245115373247317113187939999496747845991951406168,265862394982955378107340423002442962009,38332820835931240276318705418810739296709058318526927316559743689282067381025205342678748460792378407934148842590,34238985495089327314007140776121440,1211771632179283410647489756810564830201880511870731422849233525168473734142405451721695426157326020744294,5457542365090589355715977453026446439993041710555556980124504995888860899374277327637854920285582194076511768977434842219,303081428020921273522829946884962129004,18290428008263487892514301691819713309573690992188313911805671684513343766925109176091565814289518,372203474579307724337596985681841820784,19983776343617473274592404213491803012799566967,1341079759840499971006083916684386130050996685400183928,157122042436485520159703673733862617460938336801915,297767842768886324380384625457659942013,2700651025758472939899007879572004011414654,2700651025758472939898860197533023278109823,233962301564954213651421260552936100992,1229689590116705844331949295048779783623400044525721531142172731426330308855832325015588892774998164477057,36348613544293942338457013966607491,36348613619248818930129712503493768,110356576607101797108096338201424233487612941472905,1256566527022839494858638602415601114960859790492537325560972600637895811309994256360159422694257449866379,1677031144686099795064038543006562897466510,25962752094399687139712835882325135,26773880095735248403402004212552850,40891863459698679306395162180883604,30830530399283615249887734573470869,38332637324683893274061339431501089394030606633382397010914408687104566176467088373976321464304158114085131621528,38332637331403127333671872039773644232693618161665421287440972348872790133256158762025180187131104202445637653657,38332637326923638450152258494082796082730567481900322068559084730334868156761596696905310537635936989007916930203,233962301564917945138872997732151694493,334986226650931676194563843172215821471,1256566527022839491376101041443796640417447128154266348351191055131217748261940522113010281643596715234466,5538277075787001643621937940534974463712488585125963898154201528920337665124617118116198225773052740273438460397681218723,28559851265248772599960081387230374,26286993318060046824709804441834663,204715715834672574343773432228915319976,265862475865002155865607695309296112810,36997412994932088985341109347816623,43486476661956663344217073532376240,34401432944849288871359028661458098,34238985495089327422093531833013427,1238648569085417057691641503199249086192473964176389152071991142323507413292499234549963261697423858308277,233962301564951795799709984695933473974,24014927625896553688260121381278908,265862476172013705378482625205320029373,27748455804794756830026510030836927,751327671079381300143742187551609514912241527158019264,36348613619248819002193903611188419,34401264547527393225536329593558212,303082807254484882779267842521732224198,36348613619248819020208301852234956,36348613619248819020188510105638093,904041075565377917918433631717740013201130757940319438,40891873363221060705815666282468560,2373973971095984761285114265297955621311697,334986226650931676047007904981048890579,36348603708474949747400941826479318,334986226591506925169971285479365809367,45369565804847117464550915608862535253651038685240197286607844709510330061805476578308501045021294311091643573122099304305880,3044700035301484325139652900309795430288281085983491254661372338231043504479499777028475746255225687887391832771082156653111066858714,24502874186631445776217964878697691,10073617122236054301211760341053437022664241425668253076534885610307097363020274179523264209050878291025695964,2572460978400706577542717135848406041470831414840717424314958977466834108998558931642921877664610991254394498714454562014,10544766676478624438165159962418319496776630366195948197087,2700651025271695116664775025046064295482593,4199393671353677495840956224739,2931567749430542671314674816231,233962301257902770176578692055997322472,36348613611995263976402144514282733,22068687851214777970012093631698158,30830530399283615051696364278158576,329669314529127008725411999445253887217,1484762178059136712309389044516303180361157172960597237,3049094187148236516265884678856758157972726,862311080207371770828475226045567417779263266879826537581291836666,52093929536524157818110,147926214596231339768452574153546174266630308111635344934763262453618666799695634021854626355202856191,138253991962742876746046859520825103617,128983942544662694295178733459481759675131256476934,34238985495088146722386423364818183,34401432955729768821830085965387018,180786690877151461277913056608269047052,269408099157023010857464874322448136472502234062624015,362234832558000212017263669949102101777,312389269503781738784198393634795230483,25962128096455789640779783964759317,303083537579696609788990885333387449622,36347989618887069809970807240135960,24015403000916416018380015402784026,4437085413632196007489959269659,5538237673780805249142725160815867313088674681437750400338903648751043729327702383075852071828778480732501818978047464733,200727545634048443732645679314963469599,200727463880430218673145489740817437985,2700651024622628291532537856485110651983138,181245383063859461870383145730450198027520330601766,206045106109543777319787973784808133930,22717804196362452921568692107744556,24015403000916416018380011912566061,35374939035030409237454178627523886,1644360053834689409744334489852514943800623,2700651025758472939898859693068292361458993,22068687852419423748623281525495091,34401432955731096933360196986869044,24014917728420868575359661779752245,2700646372324623240917706738804126041773368,107069113233770075964654000251119853755270839671903934306424124,107069113233770075964654000251119853755270839671919328006083903,1644360053833817841928238240636792017687872,36348613544293647100473243922863426,24016086405474498940258565040117060,289786957275600183955413390601866614085,4437078158896686718790319641928,30830530399283615249872344632399177,2700651024622568841397317967286723029669196,24014927634359181999515119844037967,34401432907372293315395946845312338,181246185890695916327758966363132915085447773197653,24014917718748576448615305640973654,196739779833647096794409754901029819736,329668746621658105445370254809787536730,24014927625896258540359344638301532,4437085412451604391172205090141,329669314667782341886993695853505942879,22124778546456907211651537655579851583191946597,329669314529129430709572300759698511208,329669314667782341887047811617607128425,269408099157033899893044085076450046244453651451057515,334985658634516796935760820683008644461,24989711416483701102559725712348527,34401264547527393225527532158752112,24015403004542750683297541253535090,22717804197571378615075934646605172,24014927634359919941346655232824696,180789044280397931634582743388680099194,334985658654325046490110490913550374267,2744202515533941793456828929065437424784765,289791906767859638938543304787067803007,24014897915335315691232747059418497,4437085413632196022885269640578,24014917721167018437698118224188803,163707095806951563424863613256766459896982276576646,303082807254493345260005092149665469831,348267877318712142683245419468543038857,351586159847331051444157930458828608906,30830520495764333570149508827223435,334986226650931677965451300632585311631,38332820835931240276318705418810739296709058318526927316559743689282067381025205342678748460792378407934148842896,34401432944848993723449451261203857,212686865157322237048653658938628543890,212686864563100137711684613937781183891,303083537579696610674488624275496637845,186104252075673897719044521743305938326,346274602856122751956330644648507905468,719027788900166470397737616505623955701390229694915264033458621061018886358711417123012852081337064068607]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 185798350914179343558669590093012420661698171169174828912503737455282530414673812049720778249879252241227221856339038272588095910381654809693346892482030841211359843589984331597799291190935933769607085531116272701220467993107647687174428766060625163042566208976979921429031273943693584577135222799243989023485208319723541995950439573413561979253764687933679161399570054614991610405326649111699593628245541273567913474789026608463817714576784166810774201065045872405101067880317770019846162962326323923273534594131398853645853548594116488825719966806602256323609030716571130802604189960440826977752999599378028541014263213657233551499071914006647558287454756079657419049333508781284223271570518429382973153587487413761481053764663139652608963310386610123801308971487905578311510817701126583945541203117030550569104341477560658980651707320049804619536215195710645565503046592388033729837460319022962753781626046873761739252802183462823754423871660602417432160341338994274902159105592040349865128623840690649157921042787142811317851230346198823669316086544609135150350920282098594007997692752285475082939013563558433154264264311731271544707532863919865712944117034621875016661664568518191196986674353564203124855014852730773848510552713132002487921597464272977679407748409866243965443111963637481853749505694737179510200563690745271987891958058210923642388157388624777271729159382693527827642649205109534274807224864328475101402380976376486859018689901502910258272727554335102090614975279476346238295306994974704487600217557839297609751349207816027092504664630414574020995160905211035838954184960458388696478844798847715270555045335606905303356204363755122431151479819584477695525734883222976561415694791267737678124961520588734570148546733862174020472072205437328819104481608399996123313394840559818931852404211310808697837352042623759475880054792069631426208211589707777693524475909614360593578163150471816985754711682812117652297648123097865083711166421305045219408905834078775896588729639001277156946068579423389648750176034462484795643895913946087779641689623913945916276011979418973250550251475226538474936417662333486241940056119602347893396029930334574488536384693848324360087667339736002411142742928543842421354602980700780839279966966695500630900913681845138411144351418368378836417860904190077602514084724191324765431834656338482189854165227042027775864284142042158908814149700310316653302292968493645717607800770498567201188680865170470300433224350617006790361266676679685420375685312076828178200836081376081707610199739720822974567452454046621200407559545138352179847028332632636011957613740758855863811055269015055160647782226220203077785025342600646333728596007338002773564098545286622015600023277241394593805370290427303383806389848628803486596412445639282181924275923032275892582248058253033735031374921522516187093907812936049167286699017651983426052784090545982789572220866593261674265667041656810757030454506562305685094842413427487011893042453227828952545469562467537424201947520748569701711830522484477692917841739838396457185628572859554773569105101833488864806883311842358097187553923327266080554197482498494627387415986439209024636598425486653872917938722670321220211783894781410621505682393742040117987453245780470201575612449748589608017044140509960289054767095087263035334065082546645060276383443885896644843929951791565389158459836456298875130650079061586181134737363394707184422322606117113756546485865022359155980827813762633685767249251388164259198940420249505609636616484620386210612394550198109747084655178488941115352069664227289561515079670238979897171596031957933231007758700055967567047213928192584609364802225271034827718153502496853321961576488937756719948280687608814965071796754068615333381882166976552966409676129180286464110838710077572714522447529649337561571083893948882589084691330200203274893656834)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [2057533168155500714540079440846348829574354209683823514682798124273235839417001940121095869961,25962128092829455029901055595910671,233962301257901561250849151631009781265,4199393671353677495840957208085,8511555308998878027178276752009145498037409646488068862828654662883376584298892126389333544506907,213358294589640321828791837823978444319,25962752021862366931282220647487011,24014917728420573355390289171453478,196739779833645886687998519554443843113,2931567749135250637747737105962,186104252075673897571218367574496777771,206045106109574001498440136028421133868,281815159004974888111431000675795244589,204715715834672573900997489475398571566,40891804028902583452531050313160242,22068687851210498055109441380161075,303082807254490927555939795688977864246,2700651025271695116663889076865795320354359,181245383063859461870531700954049100557894309811768,334985658624599975928668794741375899193,334986226591490000208748882253810767419,34401264547528721481181629229078076,36348603698803543262561294213355072,40242836246231619959596413208761922,233962301555048275485498986883753481795,22124778550444591446594294754788921208657581636,22124778550444591446594293426587290517248579143,36348613544294975410161736666748489,17841908445161171953006299367780495452797408842,28559851261621995177147189905331788,4679277016352507027153526846433925771719650012677488523900699427474866744543057786981194287401570428057130573,40891873363221060489669272447751764,314020965018861146554257224667987313663858403987733559754475468628785039782267086265416063088817997143757074959799893,24014927624687332720740317417150039,30831689114788491990253233103574621,334986145461862468295644954169500767839,227315350190566762419493051415436924513,2341300881777161219535163002560616954566242,3169243775968373949579543352934,2896650335486922270927977336381814061733479,3050580465614582504431130121833,2700650360657697179471860376453654129317483,265862394982954168886372903193915430508,25962722349988821341376621411341933,3169277630613869768457377846895,181244044981035924937849545678570439377933604230774,265862475835275876673440246468148991608,29208918073457376189238369511020154,354244615838900884223001227105633670779,334986226650931677965757481639330190977,34401264547527393171484336630306434,28559851265248772599962280142050948,334986226591506929155026502343768938117,25962128094038233131441306458691208,13551206767339704054994286228292060597083408866315536366112545223864607652674928570181235511498379,42269383506330724808859309045880460,180786691055414826935007816193742739089,42269383506330724898931301593290386,297767842768956450637517797513793377939,200727545010051708318298544116743771799,18457473108456114035197136835784426299625832815641960958740201512007340257136910540897990719149722,359057019408000589192337053,303084186616802718602122595749840819870,9266399682514976838695001339588194267871409292917236035760157736295064790521224673201573146372208072297911972,1617122836075932170164761636860495122241194,26936109651121710621469832621758125,135574623918,1211771632179283407164952195835141852869801718425473843378464422780313454630110837639470362840368456767151,2177924133907869592566920800272141586536118,359054658098656165780100796,2177945404801314537828400712023808433198782,36835133924361464179372770690438848,4199373111055454801342875604675,4437086614293658086721343985350,24016086405474351366305971874010823,2931508511770089520916028692168,197402041002726274903511473691285362377,36348613619248818930112118437975754,32453915507237153225034192329905867,5199430377267353556949168985804,5229169955971864506967905408717,5397655544949697129464526444238,5556111869978225804651614344911,5159816296010221388152397010640,36348613619248818894087720539559636,2931508511032147689380639905493,25962752094399687139728229582411478,34401432944849288853340232105465561,4575714142308980675212971579098,265862475855098636879760462186579236571,2439425823195492343089745482477069460215516,22124647872710854139793449264175849703808079581,20121338860490201443845370439669470,38332637331403948553986481599250556859626241624952732416006978107205686828619172797578991531555778697229456479967,35374988619123491063346348387079905,22124647882680307497095562130999490022926096098,22068687872975737888951016173573859,181245115454917082018488752111769658049402578048740,314021115527430002141444962872119878109213352090048691312078352297415007541246465329561482502829199610950994580575974,19983776343622017019636671540078572498660529895,1484759992229295328476936901707767183290977016246441704,163706025371154781616953599482190788302644208735977,666203901988597333461423028933892326971235210680830224781509926356501111449530228202312246954664365396954411431991018,676029001444228666602713981674440458973898140979919489825373565843343525068325884196272279791041112696995598953453291,110356576607101796620902541725073395621210079106796,154937015416500935859068806712253161830527730718445,84326752168928060787920660243822467041298965034921660370577586362935552151359108226517185249085131127990824048366,1287202963437332084736957993318950218541094544068843247,211377857903074086353292585213013087453167595430917475343015009998687515544981465502684914,43829788191502278694643,27422946905149825990960749471700725,26773830569670458164952863059580662,43162017529416284924488251405866743,571200807760415871054119565925336146001362093497708092341891715232296721959405326748117336215921180645113,3169281252668782003083959244538,22124647872710854139794658189995464332982785788,15745110173908939150254142969809128699843417853,105262583033126436868710354741890553928132723007791325388052222,13069576964273974769410437655799813804353867107354575738623,45367538327828399481602772157686699039943385753111422158991766122533730282832883629720782281843039735248165910168867392558848,233962301257901561250759077438902245122,43242939167307185580800907216590596,621857556063540758631132823122940057709161994453799070456159159061194948347699249214872058381894424448321095634884362,9266399682514976838695001339640070028475424114999772583719308697566893049911517165044783230888426364830062353,26773880087272767395863820668868370,25962445012733657300747364502116123,5457542365090589355715977686690773192440852431286403892909973513695502982036489702074270087319944971144107178748618577695,43242770778445114142980012639426336,3495972896744041673226151106337,9926833210812689757064726266416378238313540258948996910418669953646642211466959696901282827835050304993335076,154937996649304294823732040184644721864048277296934,23773421985572761190621173329161529265876047656,36672854840491326939714692990801705,4679277017446833382532252677376888429876567416970417396082812224417407826030250101872996621119103340732585770,2177945402042579981707936028535229224818476,329669314667792014031492556575431202606,2700651025758552178941706838402279394416431,520872246318556035876081059660764140187873598341945147,102285481788,34401264526974473574346326309705534,1481004571746467187767210688394810408146751,3288119873500074831258585700161,26936278024267008336379222115620676,36997412991305459100454209546622790,24015403004543193477223899436586824,36348603698803543262541502466758473,180781498273247526571234090485746472778,265862475865004574750264601492279760716,36997412993723310739679069849524049,303082807244587407241656753489784870738,4437085405367838472092169279316,329669233399488593970904145081876879189,2700650360008570948939381839642366060173142,102284433239,2836646320513669412425570823782266377967448,329669314667782341887047864394165262169,9171381261204932511828412091348095080017296630266249025371,334986226650931677965757549813882951516,334986226591489999765774803113902610269,329669314667782341738987399898625218398,34238985495091836323404952289515359,334986226650931677818183529049116907361,690830155861361803387959037417677250500699313352187256592862007294982524646249359688411675872621845749783486189901667,334986145461851585159093107324897466213,19180029382980763326010922409612572752151484262,1921986594551649649267268345641602916652906,40891873363220765341770689896257388,329668746621656901094343174866144335725,301058098604288299313403762,4922357907851473458932661786484,73348596419514594498425,8029210258143395572575752797456063657709016957,196739779833645886687998519554444138366,1486468370563103889895195782924636499580800,120541452165,19554550621165237809230871253260168,334986226650931677817625082695322965898,2357306247030429951114795390861,2357312293725581489278889858960,40288013329350044784529,13069553010992042246355860416995210182237063697913593567125,2941563158437869562961677031320,170161873974571343774956152075113404314,84326752168930248672888829635026342285204263567367725959204843030850372250311934630064138122098346213356614031269,74707121749888627671235417665003306462480903889817647804585535491829442660257121121057656065389346443777800247207,5538029579831121236813534500326864584238655248949854553091646773600920357546276645128029446829188497272972104064565352362,18824324472458768444223765541558189,690804753767876597128305292370135249587713920101687960545062097743425725716489090341933502714969125516193159148836787,75909593931616645252110823179217856547301998010780991051319821734470133187643743697826602370240945528086701643700,44715231907040337172405,1350361405726991632593307064793224102287286,829419474954409802416448413734490844494884033455875334750361884604,904041075565377921906117698301859367216473538402981821,1005715115898958027290685896544879817333217929765692726953851245845134319320161563655415346602843660457918,334986226591490000060922708293792307135,297767842709465203822978041957615835072,36348603708474949729382141777057730,334985658654310536576153805993287620547,2783106833409340887774589130693,22717804193944601282339434295203783,2297891166231496493352251135944,45600675622578395649996,34401264547526212615892416237639630,42269215117471162128203851665414095,107872582255899571949907744684937721758330525281917259015624659,5457542365090736159785103730867754179995132289966613376164089758799268001822112373812466590969109960759403666237022115796,666203901988615253880017545271942648865898783106661588439887269708394562435572982466587566269906175456861220161820630,5457542365090736159787291749212882701420003882227594406987934189616575061905193962582134340474137828997005540097391695831,329669233399488597660252964229349906392,1484768762577240275642494071526380411887058966063519705,334985658624599975928452584575061465050,1747791264892740010956296754528368424228833,232140616978426982589831138,350923493178663382704348382329758357476,107677697782156332955455546982673157297491663838976164132886502,47371563053654512605159,350926332983410195683655685715863607273,25962128094038233149460105430833130,133426550763,7798466495174170429343482558375227574898049886738254973097533022947247392145698619547513310293671381706053614,34401264525765105032823350836500464,1132574708316795968929658889488231364564978,388068877769407265973049332,3049090863185692273556871445893619108616181,5457334271141015431321994987677915041512120644773362934598328947348808826523562597021436964352835759677369563984018118646,2700651025758472939902402098495965078394871,388071239078751689385285626,35569520371000612755451,186104251986539797038605711113086736381,3000337320195551277534543963737208559823996418822669868616823540129358086853250465423004886478013302669699509494833663844499148871679]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 1831626135573159913947640733244945543073226244136627369036524073473198296818098053341749681220771877104998533499318882822074935052150820302167889009998813832252720350588641242335979955185277990315775679237898685844782512985369287047549134066225562653319142307641397736965951851702127791090260904183310535858454074123347879318299310319544050255459295269309706322622231134447688645453963772896777762256742706924536183645568871161889664993558730708809261825464619728157753986377097236046014293544539964339421076997464680626248764870827687230732663849404162140888642740706161641730646414671301443112760204424517066959235198750880244683478368420220373153761498352131612216856943554314898177764073779697094792105822805645315755509320970489559206066886818069104222526190461721205529894072735885222553789393334753886297621494787545764087163495554155255488154929314028771100012616161498693454134993413667873391980003850142083964476998421479973000307110692480288005593000778464307280718543821284826169840456385940680244505770265957466437519387102873507516419122554600083578240341190101383320166192394481495923868668559322068160036563643175822778970305817268021455283297163394650599041084221901977187974853327523095222978018777127059400757594442931546109512991363168947911862577914551694777043433120130226041353553555046231858759706241041556869883817184585915422246274359321797692600088228080162570026173295807053817448124847465737944433050838778992071174684460497260979646092149512436632423743664079249078335203536502584497805179029525246765280196740036792563441890840650960165121294132846762784957263203567026749293660845558197271466930360501812608222128678126865132599401912478406853959944239906126351269287150657586127049462643027666920018968959960405123662738718682730431553523962940761515111619336094805641215498077953549803311366412332462762942664002310702437083348249350218504788262714159072714180023147407872668414167690502310255069569137100588917387738877626834607162867258400040108836408386209994063329424937049834304249933991276609449571618759934905700772904554180264284413787095562694489572570685905788468836614870314958715484094279597351597569424542770210496232617432422363041113585163803202187087801558010296991194730359211055477296564402289736684661624538519066834964709001606507110364264582224689314590574643999824120360844983244163112935169369678794279936439295713580499895380149350968179039640013782290421870346036388848585840284934567933934426624310801226974736396408704823499317851385413534395609371886082024066642513365068573875948296591229855835516529400843086791238026917113959543119802756966644494100119534518167771008667989665571903816806900577667959232198391932830156600923028375247872459314585465545597351910644402968023912734300157880583527176503362035512407711356621776838654597937127114835321528852833847679412179496675778864389765156659575654309751660136536377353678853369459129209563798254819604306462976293258633150368154822756647236627701161600002976184156923958163120889472324029783051764095070903425245446370427534362591357616275485499003081753017673595023437272259866199024121233132387159328503805103192624452441898579355509148632411931762015454877550124566416388242092112732464850777137721830218458582304082621429433975554608431120815938870463781413919012686769488834482415631523872191129783960580837816394714381781534802079598869815011680656521554997995969717099080544165814255182970486961985278996137727567024195233905315387746983291185831502287039742734692522521488324027603431922433078188297849015204127518126282260810289474783399708417371230326830547803816480079270789973357296873210976847247983922538945825035902210679559640984057112397613157691993411170444881046090819654116793396399315913065943987248380721081483915888617561471888318660367953497608365752463362402392770444816504885899189359038395193949992563080031975086145325554553413642607750817995789913564689031250866)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [25963316598693233331240442138236929,1524607248402738305877448117557134420121604,33055370899256962269104449603525344701370671226353992347599288328715334647122336623316895602359726678729087931214288056850441,223313615576908965765021759168536787615578543050053820561586145444123343473282266515478543,4679277016352507027153526846433925771719650012679095682624316302438404310237370859228238931493786815331145745,180786690877116401986188172019386980371,426754503997075399563646996,13167656678890239139108759512824135390689579517708918167583,4922357907851473454532463892512,3268295909090913988742438033441,138253748573827632040485981406441773090,1922010519275993548615007686744275989665828,1131152304994504008629760905710544648982787308247296137505078956272779350177212184798654728231502416549925,40242826352383154955394987140323367,25962128094038233131441308874840104,265862475855098636584342330034737354794,676029001444228667423700652332581394410809017875263418044581487716833580052177636362653152869387282150890673652471851,10293792989371101170400471221169734746252315067739460445400446496002894039105079466261306836172426337107154988,30831689114788491792050864470267949,9266307852980547516126809470119367254309325929050413946694311618675576017639585750271931944759239853922687022,12848960464113831284714535611809212740503681601742701697071,63583037880682445071679369822354803458437265528880,5538029579831121243534956244587516774266161143326786337949890689438615769616529114636248435102740518105790910927929972785,110356576607101797107680383093341082296983585298482,5457542365090589355716798673361431332951360163859029697812374105781246145561224499938021063052572877432968014505489569843,666203901988615253880017545271942588164906594763816358713811224513984755962968541105828523249293656492608747796011060,666203901988597333461423057457370320843500718220919667409123421196392073541571055483469321743487736889344459494496310,904041079178468957027499746278451503659484231619582008,2060145019929749903983484868667,5278679097571677947133996210236,234622372461494951896500310352523794493,666178499895143486089084044695283763449910569703764826272957608638886808219222737024218696519036425511220243192715326,13144250228509732085025277803941118475626628276869793126463,366252114281683505558416017919811461060487306486383745671215995505212316319994440268061602938591720210376695844614048661473695808,14604483842678171126063670352779331,204715715834671364975213941032007899204,11374692328946660202536274394662010186448148554,20690355645787014686121191260035148,194748884720298308927348689736665649560902680287309,8762912169371864912962428359252047,81320617662977554489923127432865190913917045460546002667510913065197273307471525976933513152306339235722831173712,1747791264973582418266536449509162773223507,612000741375087637883227866095119161871173870843998499364830874565871955416845127781770701071826436540209176579774553,2297891165050778758643886168156,4179560028158991884237173528674,364891909048585995331683781792820893795,676029001444228666603214660681447468982722089922951858455305441733033600211563713931011957810415737992830390596900964,4741349336836529589761379930291600028156588560571662554783242947007421003483554885487042829969475685272429862941876131941,343613469487408930241038062815040084071,36541956938209240966662420811063165305217582471272,22068044119972070678404813124016236,233962301564951795799691959301502408814,34888101768912445249696905690585199,26936278010966315509361283783071856,18823977800884979702348124209748081,26286993318060046824709805784012915,34401353679211550028561421966022772,38332637331403948553986481599250556859626241624952733420441335483690025929280414720543237895684249115294729082997,16588313334039748041338096093905561303953021248589632897321757337256679981511308482343128419899510,30830500677841159234456969133725816,30830500677841159234443774994192506,24015393153007870083274670648596604,22068687872975442687037827812202623,28559851265248772635991076624144513,110356576607101796621070923332704526101786609883269,1889953984019142827579837128539538318404249276753855786144621261189663186544072897,3288099321908715335158465960131,127896201647346867409199607614884408111261188233413,676050796176288810468836682900780107642992315324752283450188983280240521693355256274771526536753233872950768408041674,289791906777763158809924318839562705100,904041075565377927890970420377279473224282520822257870,3211666673355196745085684786210872366706301136,30830530399282434243902862874024148,278644593320595867425281739901218278747926050733860478624069801983688388483286,106868932620058592285278143606612802948402671092047824969373913,27423036036831769076487460338374875,22068687851214777970012095779477727,3763492480381030438511077398754,40891873363221060489675868712212708,334986226650931677818183599426451020005,36348613544294975211974764958095591,40891863459700450500231559374444778,233962301564951795799691952692352555243,26936753373896624423361110571653357,26936753373896624423361109497649391,329669233478722805394613746869342836976,22717804208456286324611615256254709,506646052782286946726517082553632365956100771325606827437520147064906837399800,1287211732447286754534100815122849225521768033678694650,169708075973047682514053716972594040010811761275190429549078439989132925887904776003045390866195216344448429533062954011645071190184157092093,40242836246230291163457577316522239,2700651025758472938690081951870983779817728,1484768754816580953203871984383404798074934614436518149,2700650360008570947729570576312198826989832,28559851265248772509883690526349578,112498021908509621475820009055347863115289884623480265897679117,24015403000916268444427422236154126,1677031144685535290778904084764570642159888,34014232647260450506971616765847073281657789413167633436292456676602255635,17623416903439059525565824733895573789242738047828868986659521002383474159855554430349294201575701,220665883688493256400344882080453662998,26936109651121710567420040023546137,20716317867126007111266970364899094681731090653829436623391684831419773655716214163090155569827854563235963021025169940141301494941063454,5538237673780805249142725160815862836997392135604142462249038925689598167980370013761672801173222742207420739930636261665,265862394982954168886102676221156923682,2378717460973023234774528611437486695393006668360135579940,36348603708481443163462066356263206,233962301257905187880734042928320616744,2700651024622568840187506703956555796486441,334986145461851585454241032296264898858,2700650360008323352466977630651960259942699,1484759985806680731905747628988131621336072204945103148,1633829685077927583265287465021353864203943441024652161433155840510060441020651659460448721198,354245508532341465924518042068999903535,5358092247137341008949218089264,252563705030939839641123597313348868402,13247998461162515246703218003977310736270596424,1388517564747119658883072548628853662587210,233962301564917945138836955728106527051,1655299685651887890159782656728240904864029639753341264,60127369396028670992526047089005836093266142559619238928657865588736665594076562480466437924042690896727902361940,1269252068551100783196012873197446002658504953189996885,75910346199164877813720023381245300848325124509053070537499710631211486067353265399705678012814439517014508804439,180786690887019920381739585985157634392,1508709613137665801482099936108461378678161753276815711,13731926384918024299751670402807615764197448938243934132630,3268310416200443119517873314200,5013510073344717936261097162095394996040125985265501038694386567537792709036076900992780787446669432982668989331581016482,9913353846787086381401204709447180452595442850457255357420639081359049654803491184903162343561683,194752809771249925952492705603810014553930637351384,201066703347184178542013045828845513920820156475927140335419528030980531411451712986989363460801165612208774984429156994463668730,365738202794426214120179309619734320415577564686969671897884976987767616677529697828236450391465491132622723101071871]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 82125523070655355141004550360809751364306446399599061837467610701967963319278879904916101983946651133830054530627614843904907636049822860320973722313108373551652808302639161719230673252861720601947544512735996952064775906045676880120751383507318270707193277739108069002843432643184879834457375612893155277092429227792928061505467003923714350877608677220912643418263961785355582659315539605975590380609492368957938118062445194213262254242290881110327365593692815287028609157059207954679397447834572119244061737604741274231385652213993825852004533839482633044658740121889202838497390016369711481437436663393693767961213025299354609784214322537920523595171117148940235206610273190538441981452602994627577505838437158165412517832843562934940614676267285055005686828321248935330940164858266529540694674165367177554457477504021275904684317557479409458598283615636552757791745284887224211911429171536204575797368038536358484215003689408425555574677550920957845990792486233168964614505208524940393029128517166486955986892309122452763085232674110424749689605246096066092792994516670079300303975175371974979957894977245000234635926231810638323516155065332154185071218527826611149964745847336626447110654046994592604478565563669645701572374281611873452577122331151767567307247332532354870825739848146864839561881463743350838880931542610883752167331846434169579393927289613752958318882211543325126166028116723409953092363791915181040518083624423979590408986625063648167129789442091638037140104837069702472559366936487142552854854128428701970426782347749912407040065246659217612441843717337228129132271754608203424490763009688518978587178140180773503661209717804092948697136394160069463191780986444030398232025945336646194733806969435480684548459155088748799547782781886635558224569787912423722612671006684562040581853428408312279927693540228547917426848722992022142636879096310046714997713336795135366338235776730399904499572095213161346547296029914820983848395006388035164441146665718804564106692238495426146603622518724263780942304489407355584276179789695990414433753084400943671680032016841852769053095332909744729158086437096019857549573769254091675433112600719887382563388404182200819339051863994127560497036109308977550061707488895023256034243845487658648315067964217419095294661327817877246926617721842051267660580324714917057032705971013678611970118639989620991210039817192309168741904925122653747716027537198940123979282424576927759816921083061340388547106826499703712242930852309480191948630211044181182074889180689400879834261106644995769612547773927494948558065516717335540115048749989470146350814454534540270529947382482149608563055922242822906596179243176994896162669742022281812152017565615891035818771488080440416748490600628715937584458570555738774648697525330548075025611509663589702986284436838180450933671006149041251035273978599194676186734243388174571060034389675924655297093881577232949622934141230974217976655176539065354161830985457954877175334196250245905476468912677027810876348713645092260766060966712909198842908352841570056532434581105578293430677509246491479994803836346453130951035049305341796513205994436151986860447661356870926610657664873811434277707051922394429986202572830463001415374545456628920145909729627208441669633764105489499857944311164306638444269196727990488245689373434538662087612436460599332863244256444061526454644087324594087680678117090254710168779772688)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [816260259359509654339394599594737401916026644026080118780498188861,9119615771091612261951910745231972116971469805699456634819571327126841546347713799233546724215909917346863827,81210194753627493870793085963308901093338777251506425254956386650906120440571053057300008906956839795,81210194753627493870793085963308901093338777251506425254956386650905958131743978619024620537954540439,44645776708303981048955987505185975860889325407707143508485148315539992813539900806828435558495240679456440949672,665273915421749029327865976684066176455308219242726046675488452052021487412585768583462502332523983510527]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 10512362545607061390676720444286575754538699230099311917995236190525311341469553233446494060191631736716569381191176915820958023722630900288058508362236851418212395008444871884666776409399288325382122919762740799044536036470541982303597501075836389773573316760644125605066052542132464010578526351723750917725010177377062812659829544929376545212785676490437745482246356559996331753658021067421595477511202925875126252903266652873300975659309885385370239810594877409135812133653877564299281041234701839040047576576886068145255347845250297288635143568808760974026180452149975904744811275397616537484290422190811752269688499161709482341077737838239957956121406898708262197539432683577547410456608777748238398825710240435898144231924834335914606791580396486342492532413362281575881383903591198846157838712309856120354644599950263802386658075631345437715967993644589346245650103760318777071570770382512690521958560545648359745893127384165407153673479234214866835682911137969709421748163290163625650100277291304187571144334787916298540453415711993789943038030480108782356599034874070220149370748270545063265969924345747500338819670850852886445507690532466478517967884768485651992151165415890112631859557410955323136065905637995823500806195015517342708496316618701585583729488729124587607235457121749709515732340190352970448125689280762312214250740292585403598091846340995681355392788096819111022532330715861593155393040103162535368068196528977511262123313042088998695478696721016992546817702606021977443940894329444702531105404523374226737986104498760625596349531507040825561676674583277527894441655620564193237751481824913301699134280673284375193595938974199522743313183698458010751392321274405080920635564781492985942401411238523826735896070054444517434335353624581746446272663725242805522096211289516913924514555500143410400714289145977043057936786768628561594274624059633114658695310550210396414503620353023995017365623147235259303344248222086174119027224315813719716104908006020544989009163455395502195834794821143883546578942203894103342937845777957824994327920824092746066853325747491944212360973842578498794663871377487208081985523019639721577528346600084824020061353272959464328407213721898584718884398942732526969753651603384845849684198898263272139923824557752694820264345728507904035622325554973912511626327203919319681830337561214637251780034489586014038600086327799117626309796957508378064026882092006384186774203342506598198052074090807125544608183284641370338506532554888802020855653092233544000826465087043400819900944910788005010473424009416136643986411769153778490255873318801107835734957387399408101655145393433187889955816503546238257709610106589212975615205242836617551665606571028746814137245802139882589501649135659277174792109915670583122454525369867045796)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [2177973983284185192088931761632634967268390,28559851227770596326262297649486888,43242859928264339102089824987946029,204715715834672573900997509266607873070,121319355060043456867103957465123348651404796468271,84776730046938696971980846140639459486599932550196,28559851261621995051022207056124982,30830500654868174100515509490850875,225985960004830868458990729612585245844,5659424725803378123884128046051159132557303070277846418888843615642155565934478988911561404042416143496028932251595152533,18175079362195191048564987669552281,353595011656118440685056017081438379162,2700650360657697224210527417536525614095517,22717804208451710991607597218667679,38332820835930419923577690327783181370007638175981042726545903288085481666265969421428394089452634525753661299872,38332820835930419923577690327783181370007638175981042726423237793570848262367300313915346389544441884533858606241,4679299418448537588327354776340720382081010519528935879705310459971372273713864166856255080034918499241532578,38332820835930419923577690327783181370007638175981042726423237793570848300480254961604503432684877633705778191523,4679299418448537588327354776340720382081010519528935879690336644722998497082619892442404620336022258245016740,38332820835930419923577690327783181370007638175981042726545903288085481666270621881712538251435593101485252123813,4679299418448537588327354776340720382081010519528935879705310459971372273049899265500700429543517328859307174,4679299418448537588327354776340720382081010519528935879705310459971372271720265601711834748664830639439191207,4679299418448537588327354776340720382081010519528935879690336644722998491765221062141566659551250745284205736,24957435293892099431298917417690981406863257340236913917168018363207365284339389245546156946677853729142094554910838914915497,4679299418448537588327354776340720382081010519528935879690336644722998497082619892442404620336022260660935850,571203542291081248575116549846279343515748354434684555628089655758224154424957296014465168981106431728811,4679299418448537588327354776340720382081010519528935879705310459971372273713864166853837228395689243308039340,4679299418448537588327354776340720382081010519528935879690336644722998493094773606190701902030967556748188845,4679299418448537588327354776340720382081010519528935879690336644722987604723646134054746862134662528655006894,4679299418448537588327354776340720382081010519528935879690336644722998497082457593534568893091848906805976239,4679299418448537588327354776340720382081010519528935879690336644723003938277258339100993104115819252723850416,4679299418448537588327354776340720382081010519528935879690336644722998493759387604083159838482871086619925681,4679299418448537588327354776340720382081010519528935879705310459971372273049412467858334391537419231407742130,38332820835930419923577690327783181370007638175981042726423237793570803688099492606344129514550214642521788751027,571203542291081248575116549846279343515748354434684555628089655758224154262698019185251805589531105795252,4679299418448537588327354776340720382081010519528935879690336644723003937612644341206117316024686464771136693,24957435293892099431298917417690981406863257340236913917168018364412568817533631952251630506322884882206194513210607977733302,4679299418448537588327354776340720382081010519528935879705310459971372273049412467858334391537419233823661239,3046561925523937945737489923984547098139436394557847296338642055195083552644832599479963839064699328418277203707277974712,4679299418448537588327354776340720382081010519528935879705310459971372273714107595389206934671018549747752121,38332820835930419923577690327783181370007638175981042726521383359431627444532235868993989142514734699798723665084,4679299418448537588327354776340720382081010519528935879705310459971372271720265601711833125315307960132541629,4679299418448537588327354776340720382081010519528935879705310459971372271720184472073418518633612171127397566,297767274722768139061941833841035877567,200727545010089185166370624409654500546,186104252075671479867153090905823681736,40891804034951787901631410705538250,3046561925523937918859731130089231128767487468290638905904299116602461583291934481837537947656301344581929179227134991563,25962752060549764136460023461878989,334986226650931677965757479436548840654,8141586158628819130934744450660123121291832237798641999210,329669233399480131637884917059992165759,69726994908579253976454656963657146446655014794960417032294085021217533999446551560543213116610157952,1307705524235362103491457352333503247477071118604857828405319833853318,571203542291081248577544982305103210354240290258800017551534880683287843957688333026729360633730273746363,571203542558136666567633758101593870947040974805856839773129077961777957448072152162041232721984603921866,173312929573678061142159868233146006056482219061377698547730710819493992371229145726744051855350466996867570612067017637849308671]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 73975714446145538060935750354466563306988813890180619818783739290070046445692958724541790058715752315432689398731894263460277017430747908460994113225384899112442404417101026878001195402864190038514838237257264372584476233535371673327939100048710987661611719671604114721780766177500558487016652594778852545378842111028739249427973300008612036419174268531749653637092271449818237748758749623855598805217468887520816623008893292614312942674026734336038656716922709693058077151739047508464611970453362183028217275538663910446086022278374249761962186685182138949909909269762490431826985210634814638699535533741904736490087292207650272932329012347816799646566875334678232343320123174217485472474699777943907042608679783519730804005179593116958084452494811290486203735892679330790546321732984725900037982224494062313521825830983511646636584979744626401485444805020027459630830585268833276636822294904922257587361094750435882319995573707843113556707031936292455481538512121122976207256523249733476219996168754335984233855438687676737756574501880531217349641220860642678348525530095336211179706975569232013611443233970290797424676052844591031752177627335225829038057491258600482460636767632102846206419667645125182051405387166174058928536165597313976045501535775771659138875703416554270865090168858538720372901557554555511384941597629590941081276466620583956625496407307863212854458666123900875493814792691990138223966533426199054207978902605905597339405861696587727654009047170409137213263872539194713809410977073750995430989509720971514868354585368428473801971642633639215111381659499108456718994577434655264564681426435923342578169169117848251676223007245908500344223793570026109546681150513916717685435584686240951702856214118530410138572786918133515458247294106560081953374253165566347832705912551253326523468262045579319881922205276938151378147396035088755129311057489940833997341095659869550043417252436101152716952470861609894645076480700038397057838108409773770409074026468581715181789632755928545586798743877568648404970779405029090821575514165028910119416615427495614698314845834642430787092405366961840775536888308856159775627873946776561085472638108128295207159368713500392287293549280693251855048024409439166684577163847358819668568924667421340935696768395951025294750964816769011932910160785936554591593063263613332792344053323423038500290138823128668637254636186187981121317656124159501704050493726823263128352027458457122348579395490844537119779337269689264726267267422872646215762197164213793748711867556256585384983772634703730344007561310298076333129429796162247837319183252855828324243051727189035375944882224924491468191239203726638240048880672647864971539772209379494195573406196323583854771714805014667305200074966304657788258816788419268885897086286366483014188316747194216136426924566608453006344133942338769540918640107610291124257728014720359910964639623209764384855092292090800144604236623511151663395846990608516830035786069489729537262635215760823471569143473762416438244168249708159699709)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [8511596058176178463922687617633929009601442235712941532262461550441593505789749304662426506075667,1595382863628683746732840535666752228087485845148376596,2482854357028789677329333220856673905942038,329669314529129430709013854405904571927,353589251451745057640261645543064509982,25962128096456822784548699386715688,571200807660218142963077007621328829515176482722904800998544976563061198505443604381871471307947165982269,199442100229239206941563411257489387290756647811781130124443874553251687616680664489893438,1069691426925276478632840240704,7339766774710519918403204106406968903489194871172830823563815772969991732792824168740501530257453706194820673,40888108580345337368688405583685119692939398466038825295784524739792521865510413458445113980683860013654906871362,7339766774710519918403204106406977045672649534085510343798634966039668821269597258934338120103682942078918211,4991224191936686690513721384727187462517016414311380040989321867650448884768068427683942815853360564576296516,609280296867271324525600754971580500795534230262619633909829329547173936128914602988762460686957204840005,3763492480380742175149576855110,609280296867271324525600754971580500795534230262619633909829329547185899180876664813176659910882672877127,329669233478722801114410671000509652552,5159836853800137316764074810953,334955385490189003724295418541548500524559552233790056823066826668380339122261309046479102226546333593791618036637258,60127369418428579171559048039868110809571351836584748260719936426893425008617424585000331162895365157743648415307,492563410275766920573411721542599563752008514245329224281507582536950972542719913830300543564422226510171215356862028,60127369418428579171559048039868110809571351836588040073303600968472872717963585456591597895728129208866763284045,334955385490189003724295418541548500524559552233790056823066826668379242772895188460189849180810525443867638459637326,334955385490189003724295418541548500524559552233790056823066826668380339122261309046479102226546333593796017156890191,4991224191936686690513721384727187462517016414311380040989321867650546886089741667864939844117535971766017616,60127369418428579171559048039807402414831481257784719166501089757085798295841159784352021963962886233491775790673,60127369418428579171559047544062599304984169137663679343914288694224089836941291470343932645795425688664615788114,40888108580345337368688405583685119692939398466038825295784524739792477264020016640716497962077411440800915627603,334955385490189003724295418541548500524559552233790056823066826668379973746851976320749551305338154523036704053501524,40888108580345337368688405583685119692939398466038825295784524739793280101739524501750134595984338552993509121621,492563410275766920573411721558017798345113083379919156134783366276171999097526896267024147512149055938376679353851478,40888108580345337368688405583685119692939398466038825295784524739793280090847163743149593247935226781813520309847,40888108580345337368688405583685119692939398466038825295784524739792477264020016640716497962077411440798499708504,492563410275766920573411717480960813506430313575740867768368565671129111801262011724361689767916981806994676464590425,28559851227771186676115851883585114,334955385490189003724295418541548500524559552233790056823066826668380339122261309046479102226546333593791617768201819,40888108580345337368688405583685119692939398466038825295784524739792521865510413701962774988589584649612504964700,1005715115898958027291536029124297312606209621837807819049911824936386063929205680198259196692266018250333,690804753951376644110190642055399060477343227625648347873066003189059729853381383537053001650225436071820779424161374,74559475514347272773097493258979543128340730447841121580035302875863376286686125860552273619803878203695579635295,200727545010089185018760643022959124064,38332637331403948553986477620603920124982494407245978514136819557593392189721960908847564622048579305848304672353,1005715115898958027291596737526274740942509322245649405695364025870002771534044482429505275076116859690594,610794833435407353239317048900904170891292703427360887864591571450704637272752947700948297434576499422491860038426211,4519429850212745938472944182336117436139298242017778443661595941350150224821955493989543677043411613145156493161017744996,35040001425340154827076048259023780044423184184206119059955921259105516463916590317290125193758432179848800073482844080545381,4460688102808745235149595802857950492928089703,4035079456979082624536933286914936501675405557934290801828597237731035800583186682711775840433992393770572894711717142120,181245115454917081531463333616272491819688722341482,43055799326620563863951064361914903417918566588159071020004610263949561442888418583733494112241596373252376155569958374448748,35535793401932841276278785195584446671088946679625490887021949156434136520323189564797537813515941985293484951337724475973229,45369000937687789185688525402538516648657839758892555014603442105862651689244282860492314605326095614139297293600434665135726,157130338433506683903088477199329891199830707314287,13731926387110321368124134350590634615138937980970755169905,2218308390974284643886886196328646007886254779373394453884686631418332770898738753392890270181660893466413963755643878026016532307570,2528847395889405164949581343371471518766002277078788635490456894938068346703711879730949402360737947940875134909084285850717159267956,9119521697984451620030818374382244970135950177935941605175107131898382025324375818194487551204444138092207735,1263271719916741504847717972698755879935608,24665887440023892431661250364803325310452375161,82523071465359944653651609090571822227948279708493823237384094772561999257996268281221926916433571089266577088122,506851563561863459750542385569008290795428885751933686323007823483,34014232583082358616608751840467900200392389016911309017167114818950372988,7549206365990832622698693849949424204227066399289010705830261705678461,12132133559409650120947586654377053681873034881,60127369418428579171559048039868110809571351836584748059852680894519640565872163042355005847619990934894544002707,34401432955731096933360189470580372,233962301564951795799655930492403621530,303083537579696609788954856536368488164,14986323062073330131087723178533167362676879448056330755254642110924690565982924946322188830613482,334986226650931677965703436241020395499,233962301564917945138836957927129784300,67492398958009507892204636485570424306857027607484577133589373562246936207448301736671271818453292677818977722367]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 182535532689301220025073511684400044861224619413208461426789451624320543686991001514763628972155183035434142529332795313316472580186686874783990295265394426217565157196735045205192435821428162859028978614387728964485503136332880306428069428059561589932390696463963082251453782835624591294021107510519985089021226568183819535020895865000253683368060339865176346801543340515528176508014694539649303224364818696421512775683424962113256114992572294507030419521266019960510933956835285363497419017939096533805975726105550797067541233322504452197945192279615486621041424885411938235950562431522167596994481026591168110346739478936776753705760497559240649408403530544302456236027818217066000499598439925992205467669051095378532671556014659650632112398302607899747094022068401503897808014956523011838203039854547241315346690990282944357518776452002316158022235316629904499587102326977258980579212837370775658413474615443224107096415781101670691340144020500526484111541108927121307014305728553839035989175215415999652621254856262679741711188708365072470725375111030492910600034151982087383533417472270700245577476921672834372936187806813914980789022606249389346503204296032942546077027697862245818220806051050140532332104309552954436777079117493691015980316645209097421541163490930928367114127570643160164717040574495398241871678332858578131948672916606410540386238990923834957309351132423226590801329530726125661319443071734422490956361843766511576435215059192518408617553678862502187174612760505993231231670154128877860472060609401843565133729550521119750484153453785622770766148355965070596482199838491285124134027581427891690451279645746666195483279266749182995355116928960125158839412636978659820809784395406179109869891420186562914671971905030986891668868859535442304684549194308572423042600596876340621991606438376770088708944359755216878389726150715427079238606450500042154664909799774644122258163157057071633131568344059817984695438542559963886528205833250030802969574480858918153200839791716810399770545493017850616545825297904513021033756366393097612961970778180695313298023181364353930354124934546959482550764292839511558591006010329867141706905709625653058289365675182903844878541062084152825792088927034350441373595420355246398205668782823299216178654741478478800379723165885963087704860752505986832203948596705444974973898591762605030383172276795835910242844470116860432374051821370150659722315302416696272501879026209196648692172607401622787621068911625941462569404253477897962994861281756433683502490113653206725609265211644346468254873371567793662801495536545168891877264570239284875189376178268425633804806112718080944219191873753602408088277170320980394456619169487758154567161180312168077169800959615394957887547302091848233320893835907223628663700852354605437383615645080437926179210888630050015504683046202275500312885351635012454578810197081548029393274413797421078543133198246947495034585982261451878478520457006622155434861566998040479207185351253818659286122807834977383287087917642401502515307814619341293934946573748255886480640502724039534615212860621649598212706256631958160258014797647926294312)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [117291216067220279634553458242476192518924526297252,47375869029324551102630,30830530399283614961624373072928935,233962301564917945138872984537205317800,220665883965799078755151702838503383209,26936278010966315509361283783237805,10073764949217294278083065616255320460989592481650242011660173864446706058461353679593872065964123004812239024,1676284294747831798349486414774604047138536843971567820,395289857858557706718035434776718440369728905709303931886687782142454725911334478734983347921046839917942860656255183,75910786550899694720131449906236544822259040718956731110016830356104641492513656414554296529063921467529732661484,2528945550636690755042208548057422352052437230840601841216969176283470616892660428260222550613802103913979715063272540522927949455598,233962301564917944105729211209777717490,395289707478418051385229733874646071941010091294123558952457420774670118673374717823491748533319928109760109598580995,388071239078751689385287943,44707944968897540586736610094539091878312706966523121043432447388307125606582013889862155170189394238684246931915000210628873,69726994908579253976454656963657146446655014794960417032294085034510219872887668397390120288126083338,24086198771178778775250646092651802222474469644,690814674268638237860659564789273063858240474955098805471908586837625929750710834108647279708027030486262466971017490,523346227433200059655633400667232659332074028775124187403148577242191244976091312819998732263272048310744637335773466,233962301564951795799709971500988637467,303082807254484881893734002214568206620,5094286650777173190565650030646534315544784975675603630368169310362676393381585651707734851787818919404062953165243392299,334986226650931675751265480666391519534,3179086843055015857887421505839,621851242924186258506816972194883925480701946675561750085506584510160079180921413950986177489278286529056137057247539,4697656369089957537027537524504103635884875436131005749530862689910109396287757584416909250121213168494682420,573444380992426457156681826723501589718724711501197923748456103400506068303916460800882872444049242038581,4697656369089957537027537524518928641810040575276329822205256263612448369011980377881586053923726296373895478,571203542291081248576330925429581133510338314366008116280746845691346058540697489511253351675762430812472,573444380992426457156681826717167995077282053590443517399427692509261473275060851621860182252145883586873,492563560655906575085631330846656062313104566637296207942067404016886292483403387664308803170408132325942208709632314,522115065303202434494840610914303316925578346243575228026589016170395575255687882029049481807187221564948046577508667,4697656369089957537027537524467047453451842753997132794383121418274222690179487002973563148451555781545926972,571203542558136666567633758111546410277648751336248030756566088781106837720898439761881848352112403128637,4679299420636255572522055746479438205176287921764601457571198889757887402837321535191817039118105720496693566,573444380992426457156681826721691344472917708106519236502851186948633571833823834452102404290437372289343,4697656369089957537027537524452220637943945537246973865335629468403852249132753303922049592331529160061198656,4697656369090224592445528827336782887394979188518294770099333461826791253290889927971166388713364720583811393,571203542558136666567633758108832533186149153006008085795424965940795822455297489042207061226926939152706,573444380992426457156681826715358743682948988036950220758666943949054129764660217808743657502022240936259,69726994908579253976602891647143355593088824839307703114884295827929342162376258915749739922328756548,9101173711791161894738304946420550380858047532674953726946675347958103064723256603694811069311633574819111237,571203542558136666567633758116974827028297239890851514415411113056172303558561669558340718204808815812934,4277166614963834361303520177937695055431603327658233788992068816332321167013907858849471450221335767157671199317000560967,9101173711790894859692167258535743596945753940387943510029783413192995187505322751017009524780517255089856840,1110983119115099470177266511051725519420586951979271529117338103096011281606380342039361493589986258297161,571203542291081248576330925429581023082396765716987517324653049258938819322953934785068469075374850023754,69726994908579253976602896169609273776460814448955568453977101902852811702632434597766012905950650699,69726994941178792305619355238115425237957915014535854097892633368062454334413079157004230469089337676,4697656369089957537027537524518915070657520324704831527766667812026905856356531877372734677697295790259675469,571203542558136671541048477157706555465232836905940020427608243263585686375285910359239934632490390626638,571203542558136666567633758116975047884180337188892712327598705920986781994048779010710483405583977390415,186104251956794177099251662695453401523,87771946927976529643910574550712191213802913435378381763603603873180248223634861863925779226832249327,5890275649404794723065165543409661485121899644848455639783001353778522194152405938649669801494271761236206076,63887698018222974318512275436351415301489859745576753902331723832187883098641225281843038444830801315871175320063]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 78645746014424519238619361325273364409681979908073510933882268411577112621941202526935465717458054559402615137747157332429116270579633205291170653958745159706904670541480936073058867702590899950812799701840489870950805255059624305730937157394743003514094349798631006356376242521710258216269682570279343600015034067097475528143055920147273445591538531077362750407871758604607803935942997270534229768337470563422688067721582358750107327213933941440727417057295898029408270326244413385402100250560740708878098512000008949237516054305371784326431253700831952671472244376987494067208567477388636605943656518717640590986217035830186245305548542876841482188869433582456045430539332833037170309871021730889083323720008311606594902234377147513464770039625234366828552172164692774519352124381808913349163414033503631042423725150802250379104489214431650892606534972479361757249810822810798817607195224394002738449453627206128022118107163376424200885214062475181226500232166659929512849478797773050035452906752296092857365884696283966193440275098250220882944612332827605178987178627757667368337555403020362983496229627584966427889560887669043118250585777362601666534179581509251223144039738607865335292004836429494616377497108202244214861039978323751734578878288635524111960567806932666587940251715992467367788757443902010805842130688924784239075507545867737646981691487049127961636600693483437301795842823165477114459798245557708789180011498311502341486886630585403524746767058791115480031464933734628633980960547609793251603192415000786915750857032708731514757091500739220688854688579683921370128067312321878442213307329555822046316343559807079685489663842090217649942397587387360946736363519261236865683369920821465914944934216221091866372547378654740676405979881716535222571767088332901407319514004763811461376612919735454802424957692267488855667228739241547419922955474289269319629431598540627908708686278786699546898016819841371780980235240743706213044571817408371561637654700866701332108996454004525932023542949652625002388146236144982797113716093275926959972511958848048736628251708585683678945930485109407698406735742136267408104215507877971374967658448701977502057778501121531210886125997539956018030048827528744492215597653144931589840755289806200725600354287290398469845547114409983445995588693981862179172670505464262515740090235882132536161524613544947191327749187276559044505976729488250030555029840646247485947811743031773899200505032631846746477084191706555474134122684503055523614426378502326015988517734745256340112729676083958390846107347128523008798007098818858881700927526840405328708247664893866874882102900422413687719478394506320624685681412162957221818431991607028087621699835386113985446875929467283677217207521390109761706664043267118577314821013183239614601716582864940385234048001634850000621771205591411550544030153534950986047241019461647917405922194721418283037735610607757800449390388108600799047066193672414541278722942131536650632621913371576758970939868861017777714539271198175927231610881610)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [4991224191936686690513721384727187462517016414311380040989321867650546886089741657961419529834493772573024984,34401264526974473646414918148334504,1113222863523492629398293258591582637956048605705070996725111301782648073745853405576541316369303159808938,106066297377271340149598054896736849659158218935922277690450859,40891804028902878600436230202860462,4697656369089957537027537524474453623703153493407741939826028593055786150598964218245686925578461335552893871,571203542558136666567633758108832643614090701655028684751518762373203061673041043768391943827314519942064,334986226591489999765774822905111913393,233962301564951795799655928293380367283,571200807927289850277722470864692440761037411065568784137158489439239313353552110343597228631154246132660,33055370911572644860206557486373760579856942096727252813072723217709544696670497245894302312084369701217796218197264516096952,4287430837577995105216532974617176733496196174748662519995732404226321254805853585125634683328376264055936471920382419898,1110983119115099467690468033348190789213837348194912690928959263454694128501032834078587326602454562350014,60127369418428579171559048041385820889764886127906782970131476530601676066297330858595746123252617079466529760201,38332820835930419923577690327783181370007969486770573461564507257381460322896917210048537888057707128672229630923,38332820835930419923577690327783181370007969486770573461564507257381460322895587657534199313758076538455928710092,38332820835930419923577690327783181370007638175981042726423237793571249752014094482434119020629378370339975832525,4679299418448537588327354776340720382081050962740548518257386139817072793322377549499543207020821584667583438,4679299418448537588327354776340720382081010519528935879690336644723052943591042036023839343017543191803044815,38332820835930419923577690327783181370007969486770573461564507257381460322895587576404560899151394842666923566032,4679299418448537588327354776340720382081010519528935879690343952454285168362417808714611503962322312175395793,58751102693692937487190215217259754360857877528701567508078452878795187154,59303242401436182590184995686152642618251283825902730648103986398241072083,58419818869046990425393346935781183360337541877464921169043183297594762196,57978107102852394342997522560595453731380670903246016429512781747271607253,58861530635241586507789171310966912989294412851683825908573584847917917142,57094683570463202178205873810223994473466928954808206950451978646625297367,57536395336657798260601698185409724102423799929027111689982380196948452312,482193658963899076671808891379440951208299830081063245829228691995901414187993,17789806041745259807041726863582651433417858020773312684372070925655020829277916881210137699787738,4679299418448537588327354776340720382081010519528935879690336644723052948243340031174565212463910101977244635,571203542291081248575116549846279343515753291350164614045091081520638768716051106287667286606970706043868,4679299418448537588327354776340720382081050962740548518257386139817072793321890761767955022748217575586505693,38332820835930419923577690327783181370007638175981042726423237793571249735677882333107864528034907903705535849438,4679299418448537588327354776340720382081050962740548518257386139817072793321647303525649232621221890077336543,4679299418448537588327354776340720382081010519528935879690343952454285168362336728596218238796450443278001120,69726994908579253976454656963657146425262250297202704544221519715402799373291810055757268258176213985,571203542291081248575116549846279343515748354434684555626262689508579732466115455165357759528383199421410,4679299418448537588327354776340720382081010519528935879690336644723052946914274284762958238640452420514194403,4679299418448537588327354776340720382081010519528935879690343952454285168362742396595331900771013786689709028,17923305231490316687191415720218248440580527077367673899199230266719507796877954885662084593460197,38332820835930419923577690327783181370007638175981042726423237793571249741121734940778164772012868567657368101862,571203542291081248575845147024405697417164368928482496232553406771494899006416879782166032332462959469543,126832057669742074128573097935170988650409210987512552606315642084517493144930256490177512,689911107251855019142542508614444816904764437207777142610795396173702176812460584331844677709360028296169,1889944935884208591708140044438401905840055170318824903881399474940549523409314794,482193658963899076671808891379440951208299830081063245830261727678427658560491,84217664459454958391423673210422329443774389116850067355380208745987959454661722143397638792953308140,58751102710151399054406360623944961994092725576138675919554037965775807469,32359468681070684046093995525573675193591655397256932252865010331936095844129279419374,69726661091318806673590931811451553507157225442702416430544323711199884121075312266045118640774292463,4679299418448537588327354776340720382081010519528935879690336644723052948243908007968108921311268880531956720,4679299418448537588327354776340720382081050962740548518257386140709129828505497494693566136174863620098860017,548004244648095702946155556316382162890596153448808854042651501554,281816538773337057115110561193148195827,4679299418448537588327354776340720382081010519528935879705310459971372273714026465750792327989322761279480820,109644454175806648887635614011212281676397203106469866548117124430563591921018961128739297226037240822,69726994908579253976602892551989908642718899627153935682851440746079532849802617843777315759311660024,109644454175806648887635605869581007177602212386634983124748603497517795118166802104377921669645313018,69726994908579253976602886218505573813621509812158378020598070926923446312968061311949912958608450555,38483200975584932143329587400434052735962183118599973684170744424168164945115821797859108268384128911928717321213,69726994941178792305619355237894569354860616973337941910299768553584018847303626787239029693927760895]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 7070195699035065918974628449661900770517329641324057420891171197857251560375339602096308038502194034590715610284410879686219223371435119811268630096041582430389075646624424359763008842186506984919520125375342998074269306381660290846809834776460346732792718602494192708838234471285527456939409099459613401675621895522510418094850045419101624465972964397047642667992135466394036683996204382925128084257576815344583257071468685714555820648800621698782110754729285613982877558041477993710985169933673343299325369721637941483041039566350039819428905863516152126820926068625407587692958757841342712661229267608393786871176186623403051569698039610605511101832297811803130656679998823836218500256240939939568401794659839954395330703235649622365894907680566539594365558927175964424345573013625999938344736270939248784380671910242032644115079563528768674607052857578118695216903170238626742727546398842882965609322593401910097772695844800796096669286084668111250851372410829314095400260752838594077803212012356358154090864321285416223327909780184335615172411243055934121825669968960779826938731811898284553495688351920522037421274453699772286229764774011401637657157462355375127662222769549159641046526119863952877979050536730493658183273382267807017345386746863012661813604948724000221992486915025752597175382761384653493954421241751071002718707900170872849269231352687036437050300934183960341230628497705451916409486040352057768587869362814949744355311874261485576773439774064431716455972775151534150089191163411485358388183366764781881657755521408056258693628272138258674039454580708942673728861244660678177722436675766873482469875749373982719570975896207465218382931887163492746052440568655696047589799223957021276441167847283145691407751099722290545608102793842271435966969716054860325570198231768510771836369198891812901667569465859833880836012861903671355567697328993227761581534952922162927516872376384896122048763695617361067849287984192320666585290163008672928484739611662403549311149811786984212253580286709063390609218571232016696536823979392180296359986199994269903960753627475315571347783007672450235952837141383934724530303421174285348514456750323748122039265201997095912605293236737477560909105693902125192581149532879499518965469592417334397750120370078786626150212956197693303584753128584479348566304700856517782516203310661119762851566994169731158712372280110500463301573624170118380440789323565931211905301604135553961769424788961979103416586872845756127285731572358710143398172591870170178349599141913764802995353811591584276381071146335492312838760515493055447850792884269827489021485211837717220442065183529006855909010602073572669295245814439343544038270736006257037901087392446001080399418245879040092839472002425084859134016207354690858207104556780559202026515187372182375102117271878184348465686262107191786258465158205303719459390430062567521519422191080547866694252056488442471374353679513368637438919076669589022248596762666854107348604208461089019225246061860778490611986227152)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [676059213352905474074943596253229305169985853305069895062359340280448422289128262050677639360156373690370886310405121,32298552723571063886619654483269459165114004944555566603837765884761462484148645110798,69726994941178792305619355237894569354860616973337941910299768553584018847303626787239029693927761024,4679299418448537588327354776340720382081050962740548518257386140709129828505497494692357210355248990924154071,1633829685685137642735773277608877492954352613453723581550438849985407178732296352175747081455,1039008216430527071261602209970748530083781866166876085610051868441839910861367842523876271348,9927211736424155462367223200436362780327374345034488165198248808381711463998898296153154543556380745873335544,330042799737249488999392514,74648442579278458097675561188006463021683896850019107145048980226745162253737573567899160207234803093,336186698183844252985572547759840353551512033885613074218406805128340394839978232195306335052317706414584543121090036,103122543796099504632552302288087337125781159114911206645931684827606754289913442166566871459754440921928085804318682316341949665760289638556451490342399]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 18801557357642780295080911151682696467085043929484692903309488946003174203337948158427155024108793252877809783721289954151620084715106353854567877237255089375847917493076835119345150661685799562496164077351740646610884091438317647265555918256049388539230540074699517052119544548708992530222611639620918034870754231093283541344193034664701367571018389310524271652816651430104524261285530735925146317184831061834392928892779787169149895952542140310441992879134289523292985622587491657761286177486413473030835244262744374127648483896963164072074256300382188812170020177159861478105572103581961015601115449575517020402188014119507387436997030140757270742199525536948406304207784533789908497180007075081207796173824755391241832883071337495677206359621209775682113711048786928004736156266419642389460996229747329080967260469147592735786341780880566102319599975058048083739509886974247102094960565056295375446239519609141199825017521820973444546444504171115391108978827612127507057407305667349024926375758871189471777106956694270835808842157661555935456529567073692891912573788651563814136143886336573963249065318191183063633234417599672175526093925241298452420409246862406100728232592442104436228913687111240348005578723184250494304699668828546390557396744165215577990568252273104149745881618926783970979131067889725517862267452039130460061982244799649564084682930856982455231067575366111328940067432251158155466178831270406837154636988834904187842917694967642571853263713936203274270240767187238126322327129133895111274565351113432533086061772093876686489393674256382802592588904774239860396256320892124704619716563421315558196608635950225812700703924146745522718660810405918683840295822921273094894876728621367329099001241498419536073073849872351906351668972296743340376147365137582653514294189627266846396688126284280812139107763425969151523257836138011523897662600754259108819291325154449165143744619695762339520229914938391705084667548948374980406490624675673071872780014165345710209943615318442200867223387797038180539415312492248493487698671835109179139236752322318458075847758559764763307883963798683313074727478688528438094300767885021711241267113106348734936099881263474750679491873435972293018791683340425988096009892304205344141887390170463061777720127230273850351294192683900601857707790872629603932075730431798725306574899134933316108287326234510169445622822836893922324946613045633955129493463137295618817597428815861886746902526500456387055918154073260574933874484222932050514516302046958465118461658437355748404018875913928570946168484676278230124684812813275314433467578340236222394150020219800074862038790750470130168188469863957787283239392396750515749833113519224716359668125138587844954467014363890742182992457596064189245853364010822824022336399715148713152934386264916994709338659922889707481)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [227315350190574016859854454728006772272,2387030105122709719901128140620,1112348475743509204651051181376076683725176704675243901387586894950685565992882155392797353946,38332820835930419923577690327783181370007638175981042726423297658505504099228915346533113163358236151993428191196,571200807760415874536535673034288680684997974873876895566138055462318175442717157996783203934341416724464,314022468434757268685624829060307684055309371857797771447655599154247624114082810818032702466904003152439301820753916,38332820835930419923712144649839600952998618734899344239998261935871893762112169013935148905588069368776850778111]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 38163241933631142667467726651930771441339636543665180583651314155133986856567000170107902041591119484050714555356367280297386996951079066889280386995560458391683135682995740531814005050375775426458007641785899892156071638105389914960474699664070006283917206926930899841659730009111976384343523380760030553269789073217989328443311496738067617066296123990636691046406953762153885557204734266817770810462548852794433183408092266796921722589416707739002528306941407146515252681777736480644510301795320064073831870273605857291828707045759601119507120699330257008847089333075479322690215979761979959809984395463719555469860805441371938076913303029139207157089583048398318015533715961358098807070315722627237968041054399256112103597732182153627471829174507346055320881780138265165981035544708296210174212291954560203420190362074801305970596566971385758955536775845997792790296628184020240783568215200297093198618445387715909066956921529368053280633430326282149779957270431921442880820811564317463045285079937961414618799063485756176407072482052655940856311163243796795861636661453611198383486247928304962607573937327910550114266357142502718085762608800984156842181626940040075043688667447855027158413405744692113996382576605904503770201985024483637527802197605159226033579209480978708214023430633711662271302553832421219405839806393710576710187916613489330859328281760484133310387834135055147461795215587177836249552493488001648461718469417877815184259753487825435690751330884603988469975259558351205054946196525953990946649899162495898965725929354993721260431574699273701320270413166414447218418925113180615339623717988108947163286234676957006566901491444419541186947178550663988745188430655683169102847850488169206848067964138702903954006948217538934517587316565989139989733547620916729307908686269496266833527368648725948948307426674638035046462884352233913777630050860326836591477331002528228648737452479927596998746086608752705820365208220253869451913968849367871224824777139114193715121847484257860058268302101082025001152129728572302642667269332729811256755342141798231218795688089684843647280922855719652015429215631575202445857847539448563421168944993842423367490673377236130051017336815828780329813492799421522343783397640077234863121522054116391291496517580867402721325635754895237488564579153140993150515677064613113216073883129225874815530777073023724008124902608238727428084579566985442920236496306003033267431994281734686644693647629403194729546283914291421969736806725900022617822931063825166707133499141139856747855465172619031340333281821069049304848370241157866667591278030437047898991448112975183685931454950092714184614881217164681866812258821905372869914034741666885747483567771703226800847606556451418509293770192492549804146905926039339809098112778541289157199242269624085667756)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [38332820835930419923577690327783181381768434833760145506332732291704064535018849457839060024550646935280119031839,4679299418448537588344762061082908753878584531759570613287555668873965683448432329636804245286360126113032224,571203542291081248577241440290692940186905834331227603531486931838529309672782916442160305051509220026401,38332820835930419923720290804391188511773364511140932153914983879450399004781187622215378360781000088365478029346,4679299418448537588344762061082908753878584535051383196952097248321675029609303920903537078050411249227900963,4679299418448537588327354776340720383516654642792986512003507359827156315309674629041816801806431274982811684,38332820835930419923577690327783181381768434833760145506332732291704064535018849457839060024550646939679239284774,314022468287942000013948439165199821783102571937636702014859237579689973300795888883911852260047413151483789398091815,571203542291081248575116549846279343690997881200315736328553144602707721198725504579472549902477823158312,38332820835930419923720290804391188511773364551580851150157540350251684473088863730497499631050019373475531171881,571203542291081248577241440298835123641568747010747838350680001515617786445873110278750151280745104123946,74559915866081542599772304545774075579584513272311969667218639309827396023103548723734358288426201316829163530283,38483200975584932143329594860889749607825756478124592713736463814770339688255021630474984346686815859358830798892,38332820835930419923720290804391188511773364551580851150157540350251684473088863730497499631050019373473920559149,4679299418448537588327354776340720383516654642792986512003507359782554824912856900425798195357858420991567918,38332820835930419923577690327783181381768434833760145506332732291338689125686123728288138816371576180366135896111,4277165383049730304817175709290215880954397017292177573862983876685214106653067417093569705392095848162952078978535499824,4679299418448537588327354776340720383516654642792986512003507360585392544420717934062432102284970613585061937,38332820835930419923720306222625781616342499101072785429698723100476953811763624345819326087610428293829475018802,9101173711791161894738304946420534097595377207096844206088743773582150216831387573210389326569071177109710899,4679299418448537588327354776340720383516654642792986512003507360585381652059959333521084053173199433596250164,571203542291081248575116549846279343690997881200315736328553144504706399525485323582444285727070633437237,38332820835930419923720289311632232988763529500765530145502273094810522710958751896428788857475926656191979169846,172635677632756224154849014179045137105119072741193748302966926635724654238254960910745298349230988500994986521020562837206050871,314022468287942000013948439165199821783102571937636702014859237585678111954796598071120921374968973042935652541376568,4679299418448537588327354776340720383516654642792986512003507359782554824912856900425798195357858418575648825,4679299418448537588327354776340720382081010519528935879690337375696917167335341345567974024594262817476028474,69726994908579253976454656963657146446655014794960417032294085022547167910825845163782517080069351483,69726994908579253976454656963657146446655014794960417032294085034510219872887669577981741005537388604,5538029581334353628410560495183918438549352043488975192120749860165814463668742840266824672660521695553296401268964698173,38332820835930419923577690327783181381768434833760145506332732291704064535018849457839060024550646935279850596415,4679299418448537588344762061082908753878584539987093448951402850361443900188552197597068860510644753664157760,4679299418448537588327354776340720383516654642792986512003507359827156315309918146702824707531067232580905025,308697191981911122353110750353845740914538135997028403730457663452199699622515085580891896910263722453230936934845954362116778050,4679299418448537588344762061082908753878584531759369746032023295089522938186889684311488969912137277008619587,4679299418448537588344763578792988947412875853794280024827659377125023363354705925051764602538281848994375748,571203542291081248575116549846279343690997881200315736328553144602707721198715601059158266860278630164549,172635677632759918544143674354469236639100329780717926199413475163815100187575424020993995997303400499470331701414305400147257414,4679299418448871348549299675763892147454212732022726061497276197222375969253991748736401796223884268327249991,646477496980432854996376579333308947170959480044249715438753234566694458295292376898322736243419311775376706174560330,38332820835930419923720290804391188511773364511140931149431580658251161842559417720041775743388968953676491237453,8511596058176178463952541701271069528459836024078497515294235669351819775592558356262224648054969,2024940592534148911828829037195954471125825372608511921555294806786101650575212307047661021370,3349169333112247519210034124630571224343120305361434867740058489457149753979893448165820822364486591941523946543054432476,172635677632756224154848946979046359405572927178320870787979598463165346505454359089362432509085675111485319160986215492310116576,146827716456368674301472077580027891225235677817795984582240094344966775799308612812580842030126704865,4679299418448537588327354776340720383516654642792986512003507359693324616876839319000002695586001647319492837,34401353679209041055179220847962342,40323955981118827727593615576738025,69726994908579253976699221616812601577145588130698531834803082786527331024360457742001886317970041073,571203542291081248577120023484928832119976657966682372790706854187231895751560869823217358523953081067762,612000741393455787248291986792671615974774354089422468789055730532996721911142603052299887958627242033403109759363343,265103458972593597007660092292763485138537121002974401976594760062156355068065499662362904,9119521700718815411413201485411805661871530082064367289290894923490374754520948823596720284432153440124250543,16588313334039748033927402382717324797848863522557435730440666895129059607997106766918050509859256,74707121772288535850296926177937277166388975894267956891275392265368091229177300903685684261507119673067673070037,3288119874385482498208415918550,74707121772288535850296926177451572887147791566638578995975768608637213800673969893553116778570599958817636723173,74707121772288535850296926177451572887147791566638578995975768608637213800673969893553116778570599976410896509432,73348452163589031340538,2756320711666086572529060754800729841189739278115586813309783344301187869376696221784224832139275798632472703467546491275943446948351]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 3719062427676239090407521466162467571094698659489152641292816689455482078974279460964310863823791225899982385970404410059472208577454936837702277974185447074054335338574693982378627628435047834382063497399293391781621326187885997463813529198138822856172697396151274959423672301335634833789407961090518213694697417184335472085975080618094071927880514052133012903870773546392283465713793259479095166945303573007120591959177354430277943676195190187217251198602966048323680939771947960670070557440463413322154239404585125232635328349209564560037365356372571309919118976547834915405934358539539114913398447950436989405028192317970706912592090079948678628164018014858067931081888229148841903156145080297790630144612676470672799141274606555101758528240918534328744373458767946698020108109439774511089182094398202750996453419494782847991998885568060515770674085377191845459139764632089779599585278170658382462405571258799470199564990888589239439604840708857802583997967963441573104249730367531922161702679175818585259651468589225735885062757788706371857826110395030907924370865791743779188934356210301802923633600448099878694803474160738123982953588257817531652574543901681076872671316328670011847734598436729146120718821939467076357716948671687308003938867459723409514083887426205837087014855121758370069967939980349110786912834380507685311162997568577019608146203877107962972521752399632680272503738398050836383039884863084268735948152304698033225410866921387979024420672997042968531985228878446326069275041787666164944893213387439069433729795788320609868554615265786369534338559591993900479859093998046236377748336226779358722566723953679969315968390461750156825163616512225106078684334826106549333608247733494048244808885598389376992107922448694778838847916275707495546485957741567525598156959903362088246254254320689550183930597019457002518235617123539465635220955595968871609872216752078576475539949857341901302971553668816785572017681685822357230941843787698721081018717540598465933959639056327121964435632753209785976408441512475681867576201277815586135198542029303569343080578259002316647772083127849809804955776818454983208373928461910078812680621544560757742320802188754020920538500529386244529439279057912388903289115733305041789880198840693915992806668526955258542916165249322081601656707066620225837984421473091186833038149163465511215546317537344284181780353539832500802977516134622174303335917392774693846949933953545748539203541477159287341670405237117837741119149677073779621353402999971807283928487612968267224049785483451899975686108525901454842638870323425455135036575965961792019619292941456424240127506760615168465173390921361871269767582680624493531283639985377196472614273464937738791248980519780774972860318302761176675105529005079145345913498445288668532350630396374219063136074149666926903598390470100873937759886148121969729497218063490476307977605591550857085874267885666717469775724441185136625107190698470731310336682464144285056190181690989865210004630184355608723502726949537470100354513352450413574513600)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [571203542291081248575116549846279343515753291350164614045091081520638768716021395726724437480373127064212,74707121772288535850296940103473660207013094012517049239573041965453633204300195345704413347487122041529285323485,4679299418448537588337302941119125930403969326748171072785643825636174077029663333755143725911795337699371818,135891462873202791980105623547299861251572640988594828733722840495169682618641616944546956214572002117,135891462873202791980105630785741069228774692064056891601109290567095343350244035359009861792769878859,41070674533154409122498530596571482613708080370365001817641922576743453995414482638179666918831600606037344260475792398592855,247185130983879658547431283353605945334666727017172646345168376536896647804169438789479287,9119521700718815411413200696217401343277714841192726569212012573195929930490619063924243377898721848032603054,1515240816418631789246284647151015542501665060678636786473123894063296314783214745417896768038826499430822943953275378393049613485124777588927487]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 26779514163129550311141748242196261097759460145469606528131865640303642371252222724708457828621580542261199634494344525664305661377567527410136477076143838981189139689564826738983394973392401437609651058923996648944372940650656992226501117373638301706512183934154218626607638810326325801303312092190686773052594413490450770366506617287114970539191049016446920656883403963394389211516250977404211282465951808078991761201008764987039508862658104886267474163878757331144221294440281819110431076278308300466160804322886140708654278774622222461099158585281820859242887339762984325561188618260840219031090547122227287581124888384429259917688328271552805834080120872454855288028218206389244738964856339688274867376146080809580331429454737002876570780436845284170088098517493109155441986353461293015840063365951092007420637540273462426448328486831490122943681300185313704849811013759647451677344125404229727041082360195878636888870939825935684446206539467061803633734401653332772322664744282029676088027505624349557878957842359314628792006501926619352645878722057180082773523104033075756812175628933516602642340649002241710862898116304450090005208801588739662735701014645347417087116003463644817220493378888513635312507237670815769392144689826948998755557123932085739406458552811829774295278138434915183474021962391634523232368331989989667497472551955003287979149535125832721450860887879442134315353978228437173668126228747232142917171245142016523639157502882847875779138966629657649502773815957538521060735351061674245368830074072018134326035434414563750961029725643635497201225125420434986885681080903397487344481991958655746303744290530848778269198571493196903573014320557198990667981994647845273821063746154603342763950761505488121954054523533737975330926369293425894839047416645007878916198840314462009819430856756529997361358762979786843249921481297132879186960244361638317682433690483524395680102009903281611221452774272804219216484230187301109620796854734030442475590109333684244621477927176702974193346453726369995277308107084312683973223121169178166443856831171393007199611642734155950477726029071459506609705809257086279375853366057202192790625191420182077925739648678416225841412412381074367530134343100323593005280151545090525743041457096922940824319851236887372028346776202605606425484878200949470334590065550315676969286294318290832464386297754751371538017924517699602729720884050641694738150666998848756091705316532702975432816273644730123865940769404691260660077799484913940236546627281115377455571213320447577611104594636946043072008301097871545944630211380480479284762268348943190977356391219633754826889750432340686452048218454850553615200277186839226765942902826994886015773415578338566660417261107840913131022045437279009753500058680437884796061869481354157433527115251142077567934074462205)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [4679299418448537588327354776340720383516654642792986512003507359827156315309674718179544554725898979679251579,2024940593141358971299314849783478099876234545037583341672577816261448388286856999762959379580,4697656369089957573695678950098222921423195803552773453496887894527102738086083329270143953383412189460802688,314022468416409279757704236583135452914565755021194634997118927415032349168674154942272511583898851538634975098285245,36997502126614031998874000266898624,1355829187359520482812750169327888751176972,4277165383049877108889035917062739167488164301842837190609723747315979870588828716290438864799762906294067378260168256801,2572472061417531567470906841171558514533832382164215811419620054016603071343656281729235148084179787700819765810564279712,2057533168155500689209345091498407813433987337121744589910361822105244881544761957358290185635,571203542558136669054432295121436999993989687094043736056470059082313805942191752323175986340091117284773,38332820853852205816986905490512379117164654728573698024010466596496734364914885030680981416369478598700006747586,69726994941178792305619367901770852234036964960343189151138056707813502429013664042706515251559509449,69726994941178792305619355237011091902578090507266703825898135256408929624576972227033264386060955090,571203542558136666567633609884101144393644701528009435371085528655782898407348916450608659512994622975444,1292730014528296804964223949268076994719308043045406294231712833787135752729000239469602642115464360041777998770152606756018752086483620637814271]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 47403107190912581213383581223595133241167310701563539728735825680502245388497329460972999471979513947924992627578402457183040898269260684121456007771354340267932014971717282534719083928062991619611673714763370176285456352484910365907194708585193633501718542899727498076446125363260283655921097898946408914042571436250947620149335296817277479635824270184370024861784751369434169977632059020268312138374276436579621594282441269085366528463918704121921905559153468495291440241968929562098811391080478883876802860458467802542068217998421763415554214748777790514261643763032966834179536919985146181180447352574038343194044867881464644775783265556077301725762068687785382634894730355789680660815386119414042076977053431990205491932802699451864397985823399192131910841302954415696372814957769113484574370852027243105342445467303837585847960555991323655369367390611137649135938320725096628047357755370248318278133554172279659243878444034919386641588359196739341934425558911546349111701672831063956078957931527332714557839756502053643120378478945562772091363688498034237342920100842913699941923278179237329004503540297778425794824199835381067004804906695215574959698723588814280327646821697746853130256085271431158534564149300307837214264731599193620778316528953925076302997588042541887892443028420340956708161558623830857786447465367778064240505636579758414746860215962753636099781024026071758335828814743772839741356357322266307891188282465664242685102232722485743966285712204296131838301260259105646786628145781607319394448263604093769199460897056492512738115888642769103113821352753035956728623593728808717279526784189291694983754635545321015812427768646254655097514446254069758985495544143187091553440273506954794562287071943843649396184984703284689645880902691310032471631421990254723481656678253124401827110015950195652192293686676685822971091440526295128021604886598364653604424665202249246577088256687433903006553161304816692738499877505177978762465151160691796632001268838992751755857468320088286423849994732094059841092585577934086655578520319972177810826583206677618399411840300162390569940665280088763955373697674250974940357352531535402912234901467103498030005399241669513796608109853195841897432943440192611086544568497634792268997599221755587370041609177024226283822164072358910526152316751296058262926871381498694840812705466031267002449516203262975699233373534909970756442224215758250426469816250658859611431322374896540127972329309421220731232469050439127242467359602564778473465398602804636564640146840116599143429188873912363914881784570762292697035247259744475686735941376671381987135345835532175794996444774909479043544714760479539161080448819410382368065797643495224918685406355512096557254603212502196940442654475461362237720841567699975953599664133035820320308)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [41649098505847079265526936589194825454075073883269535275645877658029557322571753173772928061877913566589428411404177461325395,38332820835930419923720290804391188511773364484174402464051656039415526878822850330258158419479457675468293123802,233962301257902770176578692055728697087,8511596062155614295119547991217689877653788014003455458445787667506918850004862381376409950072635,38332820835930419923720290804391188511773364484166173736012467975264693958070519038232058701866806794133826547516,4679299420636255572522055017874844860547189633071852709594725193473117035714608602842108843088816581730479933,14185327923602988850189587830106834453386151993461376007702317462289212785446405943093619211743038,573444380992426462627723346448557190069959830269276841324205692497879208365856597839192970033591635521343,4697656369089957573698165748768636156310787248455812684186641801337263715167811381814270941274410511736352576,4679299418448904760017363253711357136467798837513643706207600477034959951403810867157063397784382622188810049,4697656369089957573698165748768629823599448010198966356680737612622213855442245605768746245479507194158362434,571203542291117919204555189962101559422150639172942772059858272845664938594494886872944504873105672482627,573444380992426461632773309367110000022121505344611708923058263318816722796171786959801480828302303276868,7780118508980613648632481293360982570846439766263691486394709508952729865418294422697283700103607783419653957,63734730825569187376732292209990533969812495209314611341421822117334425283886129497677722667500559951178462506822,63734730825569187376732292209990526559118784021078104232878781561308322674607110896681624142215183444738165550919,529502941465026399347142930940043194782587983731278235640748003229819675288589035831857962901225948127123622640856904,573444380992426459643480363727963431400592512757328348521233660129425853034315879387163492778168801144649,4679299420636255609190197172266254525780773580499340479344642771010389819136417806817347352472786781715148619,4697656369090224592450999565292248783850108381795954230301318867782603828309270660639640780163702326506401613,69726994908581740775139889777157472250785350885359806943509017970513501020513130446256927269128875854,63734749182519828429545973012485583838138627009489046401856760602632624978370874897196281349758673472627713093455,571203542558136666567633817388954247477911034453792151615919242477679156670434103352537423350581138927440,573444380992426461135450072958228315022978317383638484804508581890706700390281954151988204468715577782099,571203542291117916717756756709159379428249558979541484740404339569332797487745389286720703020403609677652,571203542291117919204555189948532063536711098872722448298058862211702623048746578548385686646790771814229,571203542291101620429946080827708446174153400610677409471418640760214172386767347012719657811722415222614,69726994941178792305619367904862888517292471838393549111468338149772946522834842300564288311042092887,571203542291081248577180939417089435362694427070659691456550181653730678190492337404612585496449999023960,4697656369089957581848298947052213317450586371683508735396928132523588305946550273351368013483388626096205657,573444380992426459146157127319084507099988041021870098305028889511496811072014914733972281428271595368282,571203542291089398214088081321882669413253124416903958963488208401066307443426888905063450091336738385755,69726994908579253976662186242427265501181566526521618564669376653360395673005169672089939737432928092,38332820835930419923720289311632232988763529433355790048473651571187325236083458968731947268660543749065493557085,4679299418448537588327354776340720382081010519528935879690337375696917179298555695671735436520079506322599778,4337688096481496263454802460201054565072946296383241943589126728902410123688652242423183857849538880723725384422967586671,8511596058176178463947113947088070331799356134156215269613613638739438709674549947802664527048560,571203542291081248575116549846279343690997881200315736328553144504706399525663586949429546059963195043701,69726994941178792305619361570274449520590054199876184572919729279286305249521972695075655126677041015,571203542558136666567633809994545013721277033927954540137016343458658166684365974133567788676239100850069,69726994941178792305619361569390850740319399652616781760879185000310940602015216359347506390396678112,4679299420636255572522056171475302800086401985137422203829640508351754037568553957247101824427745429338304496,4679299420636255572522056171475302800086401985137422203829640508351754037568878525349793893879719939866210300,2572472061417531545072638633032768886053591901351335880587631724349128470857156140472288761280997519747828274716339187711]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 1013980004758739767735801764174293382205302765777725673931833557257347290578771392076152321932439703203608828478080019264785232729855485870431802069906909858343959518831656889669788906229540105197214080099223822828440119478718717453497742676181030521993002701680804519107204619073882925771297634498260702208240006703140303583996833552330670864380153573442200989323029498046144175935566773514008166187461335421859763814105176550579195233205209054657604694351869626049040965569258063069920898525217387318294134248953331768100307157257342293373503379023502052303439442797402830611200210318594479657321204163829324165818669324207105860484952774922792694551846204863226551565229831698229468378462521154533689030492059113091197276231839496340634701100447413916796205279880227352358873608841270901917512888908986934683789622001190506705278886286135985752471312232419417175999386205475033231312269283488635539061071635244099029208768684974313227546547969490922516452838636617716157597140341726607746946964391999545414254463958077790681688451094383000994460855668378044168234384316292112524446629722073812657865319682713382030688298846821735682715460832431190400529830279761192748896313827270202948330630252353273380360375576365567696430602435963226635784928490836019701484581381234369700452015559942851277947734103798521324443494419103588244478058249098208782552522410619230184962668539426647672188759327690989730021518990014641280261794036681849578820897393197021230197373437420943004997989939400845225424816178680240891122423557050235303756869342812177198697105680683130303479418770228599670634193383832146042985195974589723827901119385919019235111423056657375003324699787721472784976824516580827278260842072323919752942618918477395441708178270410967288932532171476988998133918616169636376645291827541225129446260050072051589978377655541765453426981432476635420950090062229228473431626611988066093653854464181485305860724000830502925197110205491138256436175427302188592117544109929316985245931888695305124969582971364476899780376369690904363518788304588973924493276364859087952937306780000084527311776373763563477929692989360291515684781034158728491712675270973893446944633138493714372987180673675277163216777661800672978714852765434136791216281665608942658058418001937591012540250784011667903600432930093570918431730771352960060987301827464627741140280611303006305745317231613938600757577969408915189359428786321396339113152127610701430217182274697281844837234363569932077255719775524952605135298938087200525645532369786701584382944772683597634478218510588388795229953360835532685702422979437883335423316131171428825515264080954459937888286945019863751050340370249484072203566217740185623447679431115424658327020986705272949300430211279879823063958154518692173469181601484569626049618761395247068301237396666234182018072527666161319729179576963728736363644950498623502468348385608252896684082467559655199464919804821420269755885385388981025048114184205240604)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [573444380992426457156681937868525970177191404485865613098094705509244247143379930021953926761092256739371,1039013190695334285149794182994149210424726090595241121779005571135185386412765770058504974380,5084118469952036043155143626610690995217051866086782448224317794623887982331811441273460798437205335713240919181654863921,36997502108475421419261427561181240,172635677632756224154812307000551139933224616733489289989794610759839280100335657719813121809312515663868048263290014216969367620,8791856159500928176372571366629242690758631585481659227029657682443630551688122372790860740381575791347997616343852515171688663090452545919871201366,1674865130926604931409517016164922113750657958033360152668134496880264396249419821537018321638257137165586999152972174968883609972841,4600154710257228988104588646103473056755688393077604024378171026747090612038933329501813414677867314606601333666077585528,4697656369090224592450004918819429210565797617299660588621117955481009132874389732685854461169677259755335811,8511596058176178463929021433144739676264423167748607784011540203635432355827349045311248829362312,154208865999145605657357600560555241617,38483200975584932143329587400312584055342096734011957555192990600320296252708640184944647556877023870422200987794,571203542524761869131369389838536746780087470357470691930885358323413214378152770606709271678976769765829,25680894312502955258310,1414231471828736192329526163540190626294864087342121880285532479053277906114635543965697964965050655978665429968029195266570978439630,2572472061417531545072638833285621606984095115874433587083773766591080712836424513215772087448445172602365558192729076206,94907467463102295178987134844967871626341854458335483493374371914029830343403961037237947084947635388265883910290756553963186375227921773052,6794485828953394610266946588349808526543502891613984436546527432815103]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 1960386887762718374460447603172533546899974720204219129893432461246429300054673656872032664072718933649685060113343439383320939858798274900885424999559826870612387293697187856419177826092687481069950286246628676765127658152744139671798964770125471744337542003309851956519377128320092983943564219859535543083253934085637841161685525039375202847545572280262310042417199144035880277696652347911012480508013885989413437315131710044064167056431923519846727526854218140210699042879317828080000896835525789365098935791907091877879263976855994557273490773928479169674919461290660238026053880316701830470258133997405773042115237977175161709109070528008715095467782238762095052877499443221349355353664813438008133572244310784567284126738200175907288070974271972237915610882881669340332579417833752756131450461682385261304722075003293612257171352526084575039819541489194987581159185037216337759077622125596553935805174642095173505896529317898683036532753113839589938273904255691283525500211753091999212627833638293168458937632477042289967666974205103497018641919862795297259001939858553982705030578130998979669965351838966496880288715558114051087420805642811298277694294781541708336915674291279153128629737980877524731271748396111141550459729434053033636997283030893951606167283912443686513424557171410122981683951760235896251208269376697596143946490761015342623938646410622390099417792588861454191267752463662534952998751114448480262026897021397968834247345235710469761817065705820507660030285062869829995583478286135060208732503682888805498926466284195090786248194943900153715433961420969821838796062124073021208986100161366785078059979748526121424780400584720417128882629114904087523294765037590256544157877158162095712190966544187934453559154156561261928485211855451813070241747523388390910547419573490721308492480203272720850379504130126845396236435147263597079472875462865346878512340470542088717958607348505521859997633041891435407494723092582161599888154428075444050145194157920822997136747994287800396336315494348778739736892851480121448387129783077073348202414870486102346485702185133042900943894954799340996308230731953589470724433496726658963261143715306056263231502340728674294432281023420623776917368836868466069047324304436942117475154323824418491141937468817729145505376700526111585588662848388487185389926297776163234943160876401808647320920073601933269080818468405834616768999652956330338570359127746856191804560090584193608290312503927399545315725932843894504272387348562337770878982288356179525534596188096684602207699658831584018913113148036165698839556284866397399510324844479364525355602230170480171970933411556340875226901569932572808541784973138286072556790277312468399203289991230452314568875454071799977681537401151927573007624933786712424894095553277077497393758186437667446951443024955577426101323276257855140633794724568932779196111397018844636)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [571203542291081248576816496303667664491323004881914676808165752287469726153953723780767954061454626370246,1039013190695334285146812453324454224486086522001068361762485069360147295782875279310794633992,69726994908579253976595471904855966266043457106683267279853848696404673930962192493601761943915442954,18824324462786328761422470980055819,21073691117280263494158163373348295488171426990013014079951149673921817504939598268692578616694304278607983050190938624340750,4679299418448537588341280616273194255124785848901507556903648213307145505619014968726211241333674878424953617,68544546035089997460314943018591191107198459061254833071390817030660937089530338759189669013070190340341734945554,1039013190695334285146812453324454224486086522001068361762485069360138832711842166547866039260,38332820853852205816986905490148276925507240535853587231833577920263018129746310398577461911627564799595947078641,231000661325953486231476211665855634684773274066350223275086391096838977506465359423325521133319154976940568168198200353248662094948489876968850286829738423641680705154475781895167]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 957828576194690985460024767780308641316661930349690218022147821676225497477932764012342910532125054374098859635094175076699207180332275814887052797063822497691695304083923874144746256477304096088333100065263386214158008543369563475927450154775176466389433089281817773308338635419073997316232080329176188427097891136360810571396186334391331217098266237795821016963103999979576431661850231928341228452369209790602024408306183859396741341358144469693412824808150046280088652863970774118770177130161805558283485859703569517179980784318373597528412176195870347667282738485066815640413146341925143035618286225634157622445571344140302959862251420075096890194428482891990594564913190233042142991713635300448060224143700138681003322132591978375968531668486275536876325485433103607900152502874838541032140997870318175625189802275180423904781929026530365289263063164882155617172443865269819508535086963250120903610773001838279501654912518879483722459464005446542696569516279112029356910469090561030141941025225624540614656023467465447040320636612878052517563593564061727648795923182741894550811469187635482398530704742743220181871658453301700227961043684808335357808413318600703966326160474132863956581974880847088152140638290286997962450930388004637679216038559832494589998501260998862357108118480888611566811029883855140949638513196408405283150954683763202189794936904716100688173457286247833293803432982397661350946347392329754484549850109642103098407322498234229031670530908047850633560090249375617779140070809245789535972877098873973114479940189738868903753036609895096303395043564835786409405829457727877823867353182835717526901293808737409240161195240970905778647683829250985441567764369733201699682513071126765446298825702355572676058708638150428374486296342994578213041876893597882794567510714253558981034186995759779452432000784308055571424181262552879880424983387916119181342572976990468347995465739891185236428434918404721509597484858699424618037784101462195750594166366194835025408339071099593037052299704727515941673458871879894129757966009345308022460830125688265593143412568414566795349144399128992406807523641898011011459407123585220006529439529827201366909574665374448507096686646555898932328916316413997764197906315147634349128108630679676613301984617373560489259963604451625927104748138537800465945640421363597852265726227090016553416673192635774488705440189848934854977536653775787616218172996254340251294169381288616069243336366302970607665880108238570847867696905778914905070176271572039359019980423915999185231013700958722603086587881157431301586654683929994694224742400132008814230831307604750567764374918268625766958874421270543854948599967010426538753159914770042403848757573779776438315813167641956292816244245454233298987047448061837215622719416995679187184272266645686692461325574507756148146753378866706702914206092542950131940117848787996)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [126832664879801548479835504556207791074961733642708540254209603193376322100313816662389850]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 91 s18 13312 (Replay.Compact.unpack 91 13312 2436355044336048579843108066542907177692573734451849529031676186717097774468960013538653163024984126481195355366735217875157172077638397389232435281935875701451165597522815163858130296275009614451610979416928764213956673600691787860579848534876283468747970868859244592940479903146269734318007344038512846520117869771358818179209388785395582524443941906705954094344658679377814774110109878636016745847626267366269708674683596886770763690315627826571768726004216126058795606803617468799466342752)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 61518081344093305591787022507004368239059796258782906675426089062557183901704 := by
  have h := step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))))) 13402
  rw [show get s19 13402 = 61518081344093305591787022507004368239059796258782906675426089062557183901704 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 61518081344093305591787022507004368239059796258782906675426089062557183901704)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b12 : f 12 = true)
    (b13 : f 13 = true)
    (b22 : f 22 = true)
    (b36 : f 36 = false)
    (b38 : f 38 = true)
    (b49 : f 49 = true)
    (b56 : f 56 = false)
    (b60 : f 60 = false)
    (b61 : f 61 = true)
    (b62 : f 62 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b80 : f 80 = false)
    (b86 : f 86 = true)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b120 : f 120 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 256 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 61518081344093305591787022507004368239059796258782906675426089062557183901704 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (61518081344093305591787022507004368239059796258782906675426089062557183901704 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=25 ∨ z.val=27 ∨ z.val=45 ∨ z.val=72 ∨ z.val=77 ∨ z.val=99 ∨ z.val=112 ∨ z.val=120 ∨ z.val=123 ∨ z.val=125 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=160 ∨ z.val=173 ∨ z.val=224 ∨ z.val=227 ∨ z.val=241 ∨ z.val=251 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b12,b13,b22,b36,b38,b49,b56,b60,b61,b62,b65,b76,b77,b80,b86,b112,b113,b120,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
    exact eq.mpr (j10.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun z => j11.mp (eq.mp z))
  have b38 : total t p u 38 = true := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact eq.mpr (j6.mpr trivial)
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b56 : total t p u 56 = false := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j8.mp (eq.mp z))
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
  have b80 : total t p u 80 = false := by
    have eq : total t p u 80 = true ↔ (∃ i, q i = (fun h : Fin 6 => (15 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 15 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 15 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j9.mp (eq.mp z))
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
  have b120 : total t p u 120 = true := by
    have eq : total t p u 120 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact eq.mpr (j7.mpr trivial)
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = true := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact eq.mpr (j0.mpr trivial)
  exact block27 (total t p u) result b1 b9 b12 b13 b22 b36 b38 b49 b56 b60 b61 b62 b65 b76 b77 b80 b86 b112 b113 b120 b125 b127
