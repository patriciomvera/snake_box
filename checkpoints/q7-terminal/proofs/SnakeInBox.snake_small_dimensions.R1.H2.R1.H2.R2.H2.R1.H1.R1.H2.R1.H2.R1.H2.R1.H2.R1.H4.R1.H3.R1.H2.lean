import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 4334095)) (.fork (leaf 22541666230281) (.fork (leaf 40133852274697) (leaf 40134926016521)))) (.fork (.fork (leaf 40134926082057) (leaf 18143619719177)) (.fork (leaf 57729259741193) (.fork (leaf 41233498071043) (leaf 42334217707533))))) (.fork (.fork (.fork (leaf 43433863553039) (leaf 44535522664463)) (.fork (leaf 18143082831881) (.fork (leaf 79716807745551) (leaf 673482905652448238364382035976)))) (.fork (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)) (.fork (leaf 673482905652448230117843501064) (.fork (leaf 673482904471784551806394269704) (leaf 53331750035473)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4309265) (leaf 4374801)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267)))) (.fork (.fork (leaf 45631544647683) (leaf 46732801155093)) (.fork (leaf 693273020434023940974270644232) (.fork (leaf 35736342700049) (leaf 53328528744465))))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 70925010083873) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (leaf 29140078370853) (leaf 30239724216359)) (.fork (leaf 31339772715047) (.fork (leaf 31338833174537) (leaf 57727112241161)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 44] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 28, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 4, 52] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256)) (.fork (leaf 732911281978543928618877485064) (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)))) (.fork (.fork (leaf 732911280207620468745741565960) (leaf 66527500378153)) (.fork (leaf 4260137) (.fork (leaf 4309289) (leaf 4374825))))) (.fork (.fork (.fork (leaf 95111044505643) (leaf 95110776053797)) (.fork (leaf 95111849812011) (.fork (leaf 95110776053773) (leaf 95115071037483)))) (.fork (.fork (leaf 95111044505637) (leaf 95111849844781)) (.fork (leaf 95115071070253) (.fork (leaf 95111849812005) (leaf 95110776004621)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [20, 28, 52, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95115071037477) (leaf 95111849811981)) (.fork (leaf 95115071168557) (.fork (leaf 95115071037453) (leaf 747768376060085867642511212558)))) (.fork (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)) (.fork (leaf 747768376060022817247728025614) (.fork (leaf 747768376060085868192602603558) (leaf 4210991))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 26941189365801) (leaf 35737416622125)) (.fork (leaf 26941189365777) (.fork (leaf 35737416605737) (leaf 26941055115281)))) (.fork (.fork (leaf 35737416605713) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772))) (.fork (leaf 762625470141573763470884896788) (.fork (leaf 762625470141591779518863261716) (leaf 762625468075538427215415115796))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 762606125262424593148619816980) (leaf 66528305684533)) (.fork (leaf 4243765) (.fork (leaf 65425170161703) (leaf 767577834835439090877182820374)))) (.fork (.fork (leaf 767577834835439091427274178582) (leaf 767577834835412069279418597398)) (.fork (leaf 767577834835439091427274276886) (.fork (leaf 767577832769376733023948816406) (leaf 66528439902263))))) (.fork (.fork (.fork (leaf 4210999) (leaf 35737953558581)) (.fork (leaf 31339772813353) (.fork (leaf 66524279136309) (leaf 35737953558569)))) (.fork (.fork (leaf 66524816023607) (leaf 66524279136297)) (.fork (leaf 66524279136281) (.fork (leaf 35737953542185) (leaf 35737953542169)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 58, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 59] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 59, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66524816023605) (leaf 31339638497305)) (.fork (leaf 66524279119913) (.fork (leaf 66524279119897) (leaf 35737953443865)))) (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 35738221977645) (.fork (leaf 68723839311917) (leaf 68723570810925))))) (.fork (.fork (.fork (leaf 35738356211759) (leaf 69823350956087)) (.fork (leaf 69823350956079) (.fork (leaf 69823216672815) (leaf 70927023349823)))) (.fork (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)) (.fork (leaf 792339658304644129070137081888) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4374849)))) (.fork (.fork (leaf 4399639) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 46734412161093))))) (.fork (.fork (.fork (leaf 802244386511814693860875452420) (leaf 48933972287557)) (.fork (leaf 4391237) (.fork (leaf 47834058006599) (leaf 807196751205662006868798095366)))) (.fork (.fork (leaf 44535523123271) (leaf 48934106505287)) (.fork (leaf 4391239) (.fork (leaf 40136939708425) (leaf 57729259986953)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 38, 42, 50, 2, 98] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 52, 4] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 48933166948361) (leaf 812149115899509319876720754696)) (.fork (leaf 812149115899509319876720771080) (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)))) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140)) (.fork (leaf 66527500640329) (.fork (leaf 4391241) (leaf 817101480593356630685620125706))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 4] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 44535523156043) (leaf 4211019)) (.fork (leaf 4309323) (.fork (leaf 4342091) (leaf 822053845287203943693542785036)))) (.fork (.fork (leaf 822053845287203942044074016780) (.fork (leaf 822053845287203943693542834188) (leaf 822053844696854088489839919116))) (.fork (leaf 822053845287203943693542834244) (.fork (leaf 53332555735117) (leaf 4243789))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 43435743043599)) (.fork (leaf 52232104534031) (.fork (leaf 52232104501263) (leaf 827006209981051255051862458382)))) (.fork (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358)) (.fork (leaf 827006209980988204657079271438) (.fork (leaf 827006209981051255601953849414) (leaf 44535523156041))))) (.fork (.fork (.fork (leaf 53331750412365) (leaf 44535523155985)) (.fork (leaf 53331750412361) (.fork (leaf 44535523123217) (leaf 53331750412305)))) (.fork (.fork (leaf 53331750395977) (leaf 44535388905489)) (.fork (leaf 53331750395921) (.fork (leaf 53331750363153) (leaf 64327672045637)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 7] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [35, 47, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [46, 34, 58] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 117105840857173) (leaf 841863304062539150880236142612)) (.fork (leaf 841863304062557166928214507540) (.fork (leaf 841863303177095435342177665044) (leaf 53332555800661)))) (.fork (.fork (leaf 66528305946709) (leaf 65427317907527)) (.fork (leaf 846815668756404478836625522710) (.fork (leaf 846815668756404478836625522758) (leaf 53332287348821))))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 66526426882133)) (.fork (leaf 53332287348809) (.fork (leaf 66526963769431) (leaf 53332287348761)))) (.fork (.fork (leaf 66526426882121) (leaf 66526426882073)) (.fork (leaf 53332287332425) (.fork (leaf 66526963769429) (leaf 53332287332377)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [46, 58, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 43 [47, 35, 59] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66526426865737) (leaf 66526426865689)) (.fork (leaf 66526963769417) (.fork (leaf 53332287234073) (leaf 66526963769369)))) (.fork (.fork (leaf 66526426767385) (leaf 67626072629275)) (.fork (leaf 53332555767885) (.fork (leaf 68725987057749) (leaf 68725987057741))))) (.fork (.fork (.fork (leaf 68725718556749) (leaf 53332690001999)) (.fork (leaf 69825498701911) (.fork (leaf 69825498701903) (leaf 69825364418639)))) (.fork (.fork (leaf 70927023611999) (leaf 53332690018385)) (.fork (leaf 53332690018337) (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [47, 48, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 16] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248)) (.fork (leaf 871577491081897872010833952800) (.fork (leaf 871577492225609516479488393296) (leaf 4227425)))) (.fork (.fork (leaf 4260193) (leaf 4292961)) (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4366867))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4391265) (leaf 876496006111077417330701516834)) (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 64328209031237)))) (.fork (.fork (leaf 57731273482311) (.fork (leaf 57731139051561) (leaf 66527500509225))) (.fork (leaf 67627146567755) (.fork (leaf 68726792429613) (leaf 68726792233005))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4334095) (leaf 68727597867123)) (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528305913909)))) (.fork (.fork (leaf 68727329169461) (leaf 69827109511283)) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223))))) (.fork (.fork (.fork (leaf 66528440148023) (leaf 69826975031351)) (.fork (leaf 70927023808631) (.fork (leaf 66528440393833) (leaf 931005867666333555936184696888)))) (.fork (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776)) (.fork (leaf 931005867666333557036501631032) (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [59, 60, 63, 64] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4227449) (leaf 4276601)) (.fork (leaf 4301323) (.fork (leaf 4325753) (leaf 4391289)))) (.fork (.fork (leaf 69827377979499) (leaf 137997233135739)) (.fork (leaf 137997233119347) (.fork (leaf 137997233119339) (leaf 137997233119323))))) (.fork (.fork (.fork (leaf 70927023841403) (leaf 68727732084829)) (.fork (leaf 940910596906454227163330347068) (.fork (leaf 4243837) (leaf 4268551)))) (.fork (.fork (leaf 4325757) (leaf 70927023825015)) (.fork (leaf 69827243728991) (.fork (leaf 69827243532351) (leaf 69826975096895)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 47, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 945862961526514563876414799934) (leaf 4211071)) (.fork (leaf 4235779) (.fork (leaf 4358527) (leaf 4391295)))) (.fork (.fork (leaf 70927023841401) (leaf 70927023841377)) (.fork (leaf 70927023841345) (.fork (leaf 70927023808609) (leaf 70927023808577))))) (.fork (.fork (.fork (leaf 70927023611969) (leaf 70926889590881)) (.fork (leaf 70926889590849) (.fork (leaf 70926889394241) (leaf 70926620958785)))) (.fork (.fork (leaf 74225961426947) (leaf 76424984682499)) (.fork (leaf 76425118900227) (.fork (leaf 955748349207967563039883952259) (leaf 4407683)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 69, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987)))) (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4571523) (.fork (leaf 108311090339971) (leaf 108311895646339))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 960700713901814876047806603268) (leaf 4473221)) (.fork (leaf 4538757) (.fork (leaf 4571525) (leaf 83022322917507)))) (.fork (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 91818818592899))) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 965653078595662189055595044870)) (.fork (leaf 4407687) (.fork (leaf 4505991) (leaf 84122371432583)))) (.fork (.fork (leaf 92919001325703) (leaf 110511187370119)) (.fork (leaf 110512261111943) (.fork (leaf 92918464454789) (leaf 92919001325701))))) (.fork (.fork (.fork (leaf 110511187370117) (leaf 110512261111941)) (.fork (leaf 92919001391241) (.fork (leaf 110511187435657) (leaf 110512261177481)))) (.fork (.fork (leaf 110512261243017) (leaf 970605443289473469417939566600)) (.fork (leaf 88520954880137) (.fork (leaf 128106594902153) (leaf 4456841)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4571529) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003)))) (.fork (.fork (leaf 112711552868493) (leaf 112711552835717)) (.fork (leaf 112711552966797) (.fork (leaf 113809185431687) (leaf 113810124955783))))) (.fork (.fork (.fork (leaf 113811198697607) (leaf 985452865374135659451705769998)) (.fork (leaf 4456847) (.fork (leaf 79724190703633) (leaf 88520417943569)))) (.fork (.fork (leaf 990414902064898750246649168008) (leaf 4538769)) (.fork (leaf 99516339658901) (.fork (leaf 99516071190661) (leaf 117108257235077)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 8] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 117110136316053) (leaf 1000319631452557347465475424276)) (.fork (leaf 101716973527189) (.fork (leaf 134704470073493) (leaf 4473237)))) (.fork (.fork (leaf 4571541) (leaf 87421443301511)) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559))))) (.fork (.fork (.fork (leaf 101717107744919) (leaf 88520954929301)) (.fork (leaf 88520954929289) (.fork (leaf 88520954912905) (leaf 101715631349909)))) (.fork (.fork (leaf 119307280490633) (leaf 84122639867929)) (.fork (leaf 101715631349897) (.fork (leaf 119307817394313) (leaf 1010224360840251973481186525208)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 78, 66, 90, 106, 10] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 90, 92] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 91, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 92] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 68, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 68, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [80, 68, 92] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [80, 68, 108] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1010224360840251973481320742936) (leaf 1010224360840220446634527490072)) (.fork (leaf 1010224360840251973481320841240) (.fork (leaf 1010224359954776731096469012504) (leaf 1010214688548219814063071363096)))) (.fork (.fork (leaf 106115288539289) (leaf 123709622067353)) (.fork (leaf 4424089) (.fork (leaf 4473241) (leaf 4538777))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 92, 96] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4571545) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))) (.fork (.fork (leaf 4522395) (.fork (leaf 4571547) (leaf 88521223397525))) (.fork (leaf 88521223397517) (.fork (leaf 121506840682651) (leaf 88521357615255))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 88521357615247) (leaf 105014166282395)) (.fork (leaf 122606352326811) (.fork (leaf 122608365592731) (leaf 1025081454921766890906921844766)))) (.fork (.fork (leaf 4407711) (leaf 88521357598865)) (.fork (leaf 106113677910169) (.fork (leaf 123705863954585) (leaf 88521223381137))))) (.fork (.fork (.fork (leaf 106113677893785) (leaf 123705863938201)) (.fork (leaf 106113677861009) (.fork (leaf 123705863905425) (leaf 123708011454617)))) (.fork (.fork (leaf 1030033819615609698666218127392) (leaf 4424097)) (.fork (leaf 4489633) (.fork (leaf 4571553) (leaf 124805644050563)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 99517413531813) (leaf 95119098552453)))) (.fork (.fork (leaf 125905692598437) (leaf 99517413499013)) (.fork (leaf 125906229502117) (.fork (leaf 100617059377319) (leaf 96218610196615))))) (.fork (.fork (.fork (leaf 127005338443943) (leaf 100616656707719)) (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 100617059360903)))) (.fork (.fork (leaf 1044890913106887354177939357734) (leaf 101717107876007)) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 1049843277800734667185862017064)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928)) (.fork (leaf 1049843277505555235159850156072) (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)))) (.fork (.fork (leaf 4424105) (leaf 4456873)) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177))))) (.fork (.fork (.fork (leaf 4571561) (leaf 1054795642494563965795006758954)) (.fork (leaf 4489643) (.fork (leaf 97318390243373) (leaf 103915728511021)))) (.fork (.fork (leaf 97318390046765) (leaf 130304007577645)) (.fork (leaf 103915460010029) (.fork (leaf 95118829920301) (leaf 130303739076653)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 103915459813421) (leaf 130304812884013)) (.fork (leaf 130303738880045) (.fork (leaf 1059748007188411278803332268172) (leaf 4424109)))) (.fork (.fork (leaf 4489645) (leaf 131404458746023)) (.fork (leaf 105015105871919) (.fork (leaf 131404458745903) (leaf 97318524526761))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106114751783085) (leaf 132503030849709)) (.fork (leaf 106114751766697) (.fork (leaf 97318390276241) (leaf 132503030833321)))) (.fork (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 132503030833297))) (.fork (leaf 102816619602099) (.fork (leaf 133602945179827) (leaf 133603213615283))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 93, 121] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 133603213631667) (leaf 101717107974323)) (.fork (leaf 134702322573461) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)))) (.fork (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)) (.fork (leaf 1079557465668652625655670014004) (.fork (leaf 1079540540559590555808458506292) (leaf 4424117))))) (.fork (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4522421) (.fork (leaf 4571573) (leaf 135801968418967)))) (.fork (.fork (leaf 135802505322663) (leaf 1084509830362490931463398277174)) (.fork (leaf 1084509830362490931464203583542) (.fork (leaf 1084492905179650891422031331382) (leaf 106115691389111)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 121] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 122] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 75, 123] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 83, 123] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136905775063223) (leaf 4407735)) (.fork (leaf 4555191) (.fork (leaf 106115288719541) (leaf 101717107974313)))) (.fork (.fork (leaf 101717107974297) (leaf 136901614297269)) (.fork (leaf 106115288719529) (.fork (leaf 106115288719513) (leaf 101717107875993))))) (.fork (.fork (.fork (leaf 136901614297257) (leaf 136901614297241)) (.fork (leaf 106115288703145) (.fork (leaf 106115288703129) (leaf 136902151184565)))) (.fork (.fork (leaf 101716973658265) (leaf 136901614280873)) (.fork (leaf 136901614280857) (.fork (leaf 106115288604825) (leaf 136902151184553)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 123, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 76, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136902151184537) (leaf 136901614182553)) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 106115557187757)))) (.fork (.fork (leaf 103916399665325) (leaf 106115557138605)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139100905971885))))) (.fork (.fork (.fork (leaf 139100905906333) (leaf 106115691405495)) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 1104319288879598739917588643902)))) (.fork (.fork (leaf 4456895) (leaf 4489663)) (.fork (leaf 4571583) (.fork (leaf 106115691389089) (leaf 141300197695649)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [84, 76, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [86, 78, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 80, 128] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)) (.fork (leaf 1109271653573455062323789299776) (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760)))) (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4571585))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451)))) (.fork (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661))) (.fork (leaf 125907571875973) (.fork (leaf 125908377247941) (leaf 1119166712108022117865006071876))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 114, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 114912724066501) (leaf 121510330736837)) (.fork (leaf 4424133) (.fork (leaf 4473285) (leaf 4538821)))) (.fork (.fork (leaf 4587973) (leaf 118211393167559)) (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 118210990497927))))) (.fork (.fork (.fork (leaf 127007083520135) (leaf 114912858284231)) (.fork (leaf 119311441666247) (.fork (leaf 128106595147973) (leaf 119310502125705)))) (.fork (.fork (leaf 128107668906181) (leaf 1129071441495734758279226654792)) (.fork (leaf 1129071441495734758279360872520) (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040)) (.fork (leaf 132506789224649) (.fork (leaf 136904835801289) (leaf 4424137)))) (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4538825) (.fork (leaf 4587977) (leaf 120410416455883))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682)) (.fork (leaf 1134023806189555049689116655690) (.fork (leaf 114912858317003) (leaf 4407755)))) (.fork (.fork (leaf 4440523) (.fork (leaf 4489675) (leaf 4538827))) (.fork (leaf 4587979) (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076)) (.fork (leaf 1138971334737397541162416439372) (.fork (leaf 1138976170883411369896697167948) (leaf 131405532717255)))) (.fork (.fork (leaf 131406606491851) (leaf 131406606491847)) (.fork (leaf 1143928535577249675704961974350) (.fork (leaf 1143928535060736335292688089166) (leaf 1143923699357457876775989264462))))) (.fork (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 132507191877839)) (.fork (leaf 4489679) (.fork (leaf 4587983) (leaf 114912858317001)))) (.fork (.fork (leaf 123709085573325) (leaf 132505178595533)) (.fork (leaf 132505178595529) (.fork (leaf 132506252353743) (leaf 132505178595473)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 119] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 119] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123709085556937) (leaf 132505178579145)) (.fork (leaf 132506252353741) (.fork (leaf 132505178579089) (leaf 132506252353737)))) (.fork (.fork (leaf 132505178546321) (leaf 132506252353681)) (.fork (leaf 133605092925651) (.fork (leaf 1153833264669805403740172337234) (leaf 1153833264669796396540917596242))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 121] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 119311441764563) (leaf 4473299)) (.fork (leaf 4522451) (.fork (leaf 4587987) (leaf 119311307530325)))) (.fork (.fork (leaf 134704738771141) (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629216065251710269030484))) (.fork (leaf 1158778375661147563935220793428) (.fork (leaf 1158785629363652716749034913876) (leaf 136905641107669))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 42] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 122] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4424149) (leaf 4473301)) (.fork (leaf 4522453) (.fork (leaf 4587989) (leaf 135804653068487)))) (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 1163737994057491022556762914902)) (.fork (leaf 1163737993836125587323841855574) (.fork (leaf 1163730740281207899548793618518) (leaf 123710025179351))))) (.fork (.fork (.fork (leaf 136905775325399) (leaf 4473303)) (.fork (leaf 4587991) (.fork (leaf 123709622509781) (leaf 119311441764553)))) (.fork (.fork (leaf 136903762043093) (leaf 119311441764505)) (.fork (leaf 123709622509769) (.fork (leaf 136904298930391) (leaf 123709622509721)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 123] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136903762043081) (leaf 119311441666201)) (.fork (leaf 136903762043033) (.fork (leaf 123709622493385) (leaf 136904298930389)))) (.fork (.fork (leaf 123709622493337) (leaf 136903762026697)) (.fork (leaf 119311307448473) (.fork (leaf 136903762026649) (leaf 136904298930377))))) (.fork (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 136903761928345) (.fork (leaf 122610379350171) (leaf 121510733373595)))) (.fork (.fork (leaf 138003542139035) (leaf 122610245066907)) (.fork (leaf 122610245001371) (.fork (leaf 138003676356763) (leaf 120410684874907)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 105, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 101, 77] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138003407790235) (leaf 123709890977997)) (.fork (leaf 139103322218715) (.fork (leaf 121510733455565) (leaf 139103053766861)))) (.fork (.fork (leaf 123709890928845) (leaf 139103322218709)) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653))))) (.fork (.fork (.fork (leaf 139103053717709) (leaf 141304224555229)) (.fork (leaf 123710025195727) (.fork (leaf 123710025162959) (leaf 123710025097375)))) (.fork (.fork (leaf 122610245099727) (leaf 1183547452574598831010953281630)) (.fork (leaf 4407775) (.fork (leaf 4456927) (leaf 141302345490593)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [110, 112, 126, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 128, 80] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952)) (.fork (leaf 1188499817268455153417153937504) (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632)))) (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4563499) (leaf 129207986053219)) (.fork (leaf 129208120270947) (.fork (leaf 127008828317795) (leaf 127008828055651)))) (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4407779) (leaf 4440547))) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4588003) (leaf 134705812644067)) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 1198399711211152762293703704676)))) (.fork (.fork (leaf 4440549) (leaf 4588005)) (.fork (leaf 131407277777123) (.fork (leaf 128108608643239) (leaf 135805726941411))))) (.fork (.fork (.fork (leaf 131407143526599) (leaf 131407143526567)) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 136905372803303)))) (.fork (.fork (leaf 132506789404873) (leaf 132506789404841)) (.fork (leaf 128108608430249) (.fork (leaf 136905372803301) (leaf 132506789388489)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 82] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132506789388457) (leaf 136904835899593)) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136905372803273)))) (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 136904835670185) (.fork (leaf 1208304440340565946931072008296) (leaf 141303956250857))))) (.fork (.fork (.fork (leaf 4424169) (leaf 4473321)) (.fork (leaf 138004750229731) (.fork (leaf 131407411962059) (leaf 138004481728715)))) (.fork (.fork (leaf 132507057873069) (leaf 139104127639725)) (.fork (leaf 132507057823917) (.fork (leaf 139104396091565) (leaf 132507057627309)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 126, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139104127590573) (leaf 130307497500845)) (.fork (leaf 139104127393965) (.fork (leaf 132507192090831) (leaf 132507192090799)))) (.fork (.fork (leaf 132507192058063) (leaf 132507192058031)) (.fork (leaf 132507191861423) (.fork (leaf 1223161534422098876556561989742) (leaf 1223161534459014884902751813742))))) (.fork (.fork (.fork (leaf 4407791) (leaf 4456943)) (.fork (leaf 4489711) (.fork (leaf 4506095) (leaf 4588015)))) (.fork (.fork (leaf 132507192107241) (leaf 141303419363565)) (.fork (leaf 141303419363561) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 87, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)) (.fork (leaf 1228113899115955198964373258352) (.fork (leaf 1228113899115955198964373520496) (leaf 4424177)))) (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (.fork (leaf 4530727) (leaf 4555249))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4588017) (leaf 135806129692899)) (.fork (leaf 138005152948451) (.fork (leaf 134706483716307) (leaf 138005287166179)))) (.fork (.fork (leaf 135805995344083) (.fork (leaf 138005018599635) (leaf 138005018599603))) (.fork (leaf 139104933028083) (.fork (leaf 136905641320661) (leaf 136905641320629))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 105] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139104664576213) (leaf 139104664576181)) (.fork (leaf 134706483601589) (.fork (leaf 139104933028069) (leaf 139104933028053)))) (.fork (.fork (leaf 139104933028021) (leaf 136905641205973)) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461525))))) (.fork (.fork (.fork (leaf 139104664461493) (leaf 139104664330421)) (.fork (leaf 134705544077493) (.fork (leaf 1238015001726190974494014079092) (leaf 1238016210762704572061983342708)))) (.fork (.fork (leaf 141304224751861) (leaf 4473333)) (.fork (leaf 4588021) (.fork (leaf 136905775538359) (leaf 136905775440055)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 114, 106, 90, 58] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 90, 58] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [122, 124, 126, 128] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136905775308983) (leaf 135805995245751)) (.fork (leaf 1242968575345848894931856703606) (.fork (leaf 4522487) (leaf 4555255)))) (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928)) (.fork (leaf 1247918824308831417896466317432) (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408))))) (.fork (.fork (.fork (leaf 1247920940039705221737177874552) (leaf 4424185)) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4497955)))) (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4588025) (.fork (leaf 139105067229403) (leaf 139105067229371)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 107, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 4 (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139105067229307) (leaf 139105067163867)) (.fork (leaf 139105067163835) (.fork (leaf 139105067163771) (leaf 139105067032699)))) (.fork (.fork (leaf 139105066770555) (leaf 138005018534011)) (.fork (leaf 138005018271867) (.fork (leaf 141304224768245) (leaf 1257824460501553204927940493436))))) (.fork (.fork (.fork (leaf 4424189) (leaf 4440573)) (.fork (leaf 4465183) (.fork (leaf 4489725) (leaf 4522493)))) (.fork (.fork (leaf 4555261) (leaf 4588029)) (.fork (leaf 4432411) (.fork (leaf 141304224751857) (leaf 141304224751841)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 141304224751809) (leaf 141304224686305)) (.fork (leaf 141304224686273) (.fork (leaf 141304224555201) (leaf 141303956250849)))) (.fork (.fork (leaf 141303956250817) (leaf 141303419248833)) (.fork (leaf 1267728283084202655529647472768) (.fork (leaf 4424193) (leaf 4522497))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4588033) (leaf 1089541)) (.fork (leaf 1105927) (.fork (leaf 1122313) (leaf 1155085)))) (.fork (.fork (leaf 1171471) (.fork (leaf 1204243) (leaf 1220629))) (.fork (leaf 1302559) (.fork (leaf 1318945) (leaf 1351717))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 2 (by decide)),⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 5 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 6 (by decide)),⟨(Wedge.Fifth.gone h fit 8 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 14 (by decide)),⟨(Wedge.Fifth.gone h fit 15 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1368103) (leaf 1384489)) (.fork (leaf 1400875) (.fork (leaf 1450033) (leaf 1515577)))) (.fork (.fork (leaf 1548349) (leaf 1564735)) (.fork (leaf 1581121) (.fork (leaf 1613893) (leaf 1630279))))) (.fork (.fork (.fork (leaf 1646665) (leaf 1663051)) (.fork (leaf 1679437) (.fork (leaf 1695823) (leaf 1712209)))) (.fork (.fork (leaf 1728595) (leaf 1777753)) (.fork (leaf 1810525) (.fork (leaf 1826911) (leaf 1843297)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 19 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 20 (by decide)),⟨(Wedge.Fifth.gone h fit 23 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 29 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 31 (by decide)),⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 35 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 37 (by decide)),⟨(Wedge.Fifth.gone h fit 38 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 40 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 45 (by decide)),⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 47 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1876069) (leaf 1908841)) (.fork (leaf 2007157) (.fork (leaf 2023543) (leaf 2039929)))) (.fork (.fork (leaf 2072701) (leaf 2105473)) (.fork (leaf 84122370514961) (.fork (leaf 137998441078801) (leaf 99516070404121))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 57 (by decide)),⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 59 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 61 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 11 (by decide)),⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),(uniqueC h sub rfl (by decide) 11 25 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138000991215671) (leaf 138003004481621)) (.fork (leaf 1138707) (.fork (leaf 11275427880) (leaf 12080734260)))) (.fork (.fork (leaf 12214951990) (.fork (leaf 12886040640) (leaf 13422911560))) (.fork (leaf 13825564750) (.fork (leaf 14228217940) (leaf 14362435670))))) :=
  ⟨⟨⟨(uniqueC h sub rfl (by decide) 26 60 (by decide)),(uniqueC h sub rfl (by decide) 41 60 (by decide))⟩,⟨(jointC h 4 1 8 0 (by decide)),⟨(jointC h 4 1 19 0 (by decide)),(jointC h 4 1 25 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 26 0 (by decide)),⟨(jointC h 4 1 31 0 (by decide)),(jointC h 4 1 35 0 (by decide))⟩⟩,⟨(jointC h 4 1 38 0 (by decide)),⟨(jointC h 4 1 41 0 (by decide)),(jointC h 4 1 42 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 15033524320) (leaf 16107266160)) (.fork (leaf 16644137080) (.fork (leaf 16912572540) (leaf 1335315)))) (.fork (.fork (leaf 11274616851) (leaf 12080021523)) (.fork (leaf 12214255635) (.fork (leaf 12885426195) (leaf 1597459))))) (.fork (.fork (.fork (leaf 13422362643) (leaf 13690830867)) (.fork (leaf 13825064979) (.fork (leaf 14227767315) (leaf 14362001427)))) (.fork (.fork (leaf 15033171987) (leaf 16107044883)) (.fork (leaf 16643981331) (.fork (leaf 16912449555) (leaf 11275624488)))))) :=
  ⟨⟨⟨⟨(jointC h 4 1 47 0 (by decide)),(jointC h 4 1 55 0 (by decide))⟩,⟨(jointC h 4 1 59 0 (by decide)),⟨(jointC h 4 1 61 0 (by decide)),(jointC h 8 0 16 1 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 0 19 0 (by decide)),(jointC h 8 0 25 0 (by decide))⟩,⟨(jointC h 8 0 26 0 (by decide)),⟨(jointC h 8 0 31 0 (by decide)),(jointC h 8 0 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 8 0 35 0 (by decide)),(jointC h 8 0 37 0 (by decide))⟩,⟨(jointC h 8 0 38 0 (by decide)),⟨(jointC h 8 0 41 0 (by decide)),(jointC h 8 0 42 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 0 47 0 (by decide)),(jointC h 8 0 55 0 (by decide))⟩,⟨(jointC h 8 0 59 0 (by decide)),⟨(jointC h 8 0 61 0 (by decide)),(jointC h 16 1 19 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 12080930868) (leaf 12215148598)) (.fork (leaf 12886237248) (.fork (leaf 13423108168) (leaf 13825761358)))) (.fork (.fork (leaf 14228414548) (leaf 14362632278)) (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 16107462768))))) :=
  ⟨⟨⟨(jointC h 16 1 25 0 (by decide)),(jointC h 16 1 26 0 (by decide))⟩,⟨(jointC h 16 1 31 0 (by decide)),⟨(jointC h 16 1 35 0 (by decide)),(jointC h 16 1 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 1 41 0 (by decide)),(jointC h 16 1 42 0 (by decide))⟩,⟨(jointC h 16 0 47 0 (by decide)),⟨(jointC h 16 1 47 0 (by decide)),(jointC h 16 1 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 16644333688) (leaf 16912769148)) (.fork (leaf 98967321215016) (.fork (leaf 100066832859176) (leaf 105564391079976)))) (.fork (.fork (leaf 13087604776) (.fork (leaf 109962437656616) (leaf 113260972589096))) (.fork (leaf 116559507521576) (.fork (leaf 117659019165736) (leaf 123156577386536))))) :=
  ⟨⟨⟨(jointC h 16 1 59 0 (by decide)),(jointC h 16 1 61 0 (by decide))⟩,⟨(jointC h 19 0 25 0 (by decide)),⟨(jointC h 19 0 26 0 (by decide)),(jointC h 19 0 31 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 19 0 32 1 (by decide)),⟨(jointC h 19 0 35 0 (by decide)),(jointC h 19 0 38 0 (by decide))⟩⟩,⟨(jointC h 19 0 41 0 (by decide)),⟨(jointC h 19 0 42 0 (by decide)),(jointC h 19 0 47 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131952670539816) (leaf 136350717116456)) (.fork (leaf 138549740404776) (.fork (leaf 100067638165556) (leaf 105565196386356)))) (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 113261777895476) (.fork (leaf 116560312827956) (leaf 117659824472116))))) (.fork (.fork (.fork (leaf 123157382692916) (leaf 131953475846196)) (.fork (leaf 136351522422836) (.fork (leaf 138550545711156) (leaf 105565330604086)))) (.fork (.fork (leaf 13087719478) (leaf 109963377180726)) (.fork (leaf 113261912113206) (.fork (leaf 116560447045686) (leaf 117659958689846)))))) :=
  ⟨⟨⟨⟨(jointC h 19 0 55 0 (by decide)),(jointC h 19 0 59 0 (by decide))⟩,⟨(jointC h 19 0 61 0 (by decide)),⟨(jointC h 25 0 26 0 (by decide)),(jointC h 25 0 31 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 25 0 32 1 (by decide)),(jointC h 25 0 35 0 (by decide))⟩,⟨(jointC h 25 0 38 0 (by decide)),⟨(jointC h 25 0 41 0 (by decide)),(jointC h 25 0 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 25 0 47 0 (by decide)),(jointC h 25 0 55 0 (by decide))⟩,⟨(jointC h 25 0 59 0 (by decide)),⟨(jointC h 25 0 61 0 (by decide)),(jointC h 26 0 31 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 26 0 32 1 (by decide)),(jointC h 26 0 35 0 (by decide))⟩,⟨(jointC h 26 0 38 0 (by decide)),⟨(jointC h 26 0 41 0 (by decide)),(jointC h 26 0 42 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123157516910646) (leaf 131953610063926)) (.fork (leaf 136351656640566) (.fork (leaf 138550679928886) (leaf 13087801408)))) (.fork (.fork (leaf 109964048269376) (leaf 113262583201856)) (.fork (leaf 116561118134336) (.fork (leaf 117660629778496) (leaf 123158187999296))))) (.fork (.fork (.fork (leaf 131954281152576) (leaf 136352327729216)) (.fork (leaf 138551351017536) (.fork (leaf 13423370312) (leaf 13826023502)))) (.fork (.fork (leaf 14228676692) (leaf 14362894422)) (.fork (leaf 15033983072) (.fork (leaf 16107724912) (leaf 16644595832)))))) :=
  ⟨⟨⟨⟨(jointC h 26 0 47 0 (by decide)),(jointC h 26 0 55 0 (by decide))⟩,⟨(jointC h 26 0 59 0 (by decide)),⟨(jointC h 26 0 61 0 (by decide)),(jointC h 31 0 32 1 (by decide))⟩⟩⟩,⟨⟨(jointC h 31 0 35 0 (by decide)),(jointC h 31 0 38 0 (by decide))⟩,⟨(jointC h 31 0 41 0 (by decide)),⟨(jointC h 31 0 42 0 (by decide)),(jointC h 31 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 31 0 55 0 (by decide)),(jointC h 31 0 59 0 (by decide))⟩,⟨(jointC h 31 0 61 0 (by decide)),⟨(jointC h 32 1 35 0 (by decide)),(jointC h 32 1 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 1 41 0 (by decide)),(jointC h 32 1 42 0 (by decide))⟩,⟨(jointC h 32 1 47 0 (by decide)),⟨(jointC h 32 1 55 0 (by decide)),(jointC h 32 1 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 16913031292) (leaf 113263120072776)) (.fork (leaf 116561655005256) (.fork (leaf 117661166649416) (leaf 123158724870216)))) (.fork (.fork (leaf 131954818023496) (leaf 136352864600136)) (.fork (leaf 138551887888456) (.fork (leaf 138552156323916) (leaf 116562057658446))))) (.fork (.fork (.fork (leaf 131955220676686) (leaf 136353267253326)) (.fork (leaf 138552290541646) (.fork (leaf 117661971955796) (leaf 123159530176596)))) (.fork (.fork (leaf 131955623329876) (leaf 136353669906516)) (.fork (leaf 138552693194836) (.fork (leaf 123159664394326) (leaf 131955757547606)))))) :=
  ⟨⟨⟨⟨(jointC h 32 1 61 0 (by decide)),(jointC h 35 0 38 0 (by decide))⟩,⟨(jointC h 35 0 41 0 (by decide)),⟨(jointC h 35 0 42 0 (by decide)),(jointC h 35 0 47 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 35 0 55 0 (by decide)),(jointC h 35 0 59 0 (by decide))⟩,⟨(jointC h 35 0 61 0 (by decide)),⟨(jointC h 37 0 61 0 (by decide)),(jointC h 38 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 38 0 55 0 (by decide)),(jointC h 38 0 59 0 (by decide))⟩,⟨(jointC h 38 0 61 0 (by decide)),⟨(jointC h 41 0 42 0 (by decide)),(jointC h 41 0 47 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 41 0 55 0 (by decide)),(jointC h 41 0 59 0 (by decide))⟩,⟨(jointC h 41 0 61 0 (by decide)),⟨(jointC h 42 0 47 0 (by decide)),(jointC h 42 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138552827412566) (leaf 131956428636256)) (.fork (leaf 136354475212896) (.fork (leaf 138553498501216) (leaf 136355548954736)))) (.fork (.fork (leaf 138554572243056) (leaf 138555109113976)) (.fork (leaf 2629771) (.fork (leaf 2728075) (leaf 2891915))))) :=
  ⟨⟨⟨(jointC h 42 0 61 0 (by decide)),(jointC h 47 0 55 0 (by decide))⟩,⟨(jointC h 47 0 59 0 (by decide)),⟨(jointC h 47 0 61 0 (by decide)),(jointC h 55 0 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 55 0 61 0 (by decide)),(jointC h 59 0 61 0 (by decide))⟩,⟨(endpointC h 4 1 31 0 (by decide)),⟨(endpointC h 4 1 37 0 (by decide)),(endpointC h 4 1 47 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3088523) (leaf 3350667)) (.fork (leaf 3481739) (.fork (leaf 3514507) (leaf 3580043)))) (.fork (.fork (leaf 3678347) (.fork (leaf 3743883) (leaf 3793035))) (.fork (leaf 3940491) (.fork (leaf 4071563) (leaf 4137099))))) :=
  ⟨⟨⟨(endpointC h 4 1 59 0 (by decide)),(endpointC h 4 1 11 1 (by decide))⟩,⟨(endpointC h 4 1 19 1 (by decide)),⟨(endpointC h 4 1 21 1 (by decide)),(endpointC h 4 1 25 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 31 1 (by decide)),⟨(endpointC h 4 1 35 1 (by decide)),(endpointC h 4 1 38 1 (by decide))⟩⟩,⟨(endpointC h 4 1 47 1 (by decide)),⟨(endpointC h 4 1 55 1 (by decide)),(endpointC h 4 1 59 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4169867) (leaf 2236435)) (.fork (leaf 2301971) (.fork (leaf 2433043) (leaf 2482195)))) (.fork (.fork (leaf 2531347) (leaf 2547731)) (.fork (leaf 2629651) (.fork (leaf 2695187) (leaf 2727955))))) (.fork (.fork (.fork (leaf 2744339) (leaf 2793491)) (.fork (leaf 2809875) (.fork (leaf 2891795) (leaf 3088403)))) (.fork (.fork (leaf 3121171) (leaf 3137555)) (.fork (leaf 3285011) (.fork (leaf 3481619) (leaf 3481747)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 61 1 (by decide)),(endpointC h 8 0 7 0 (by decide))⟩,⟨(endpointC h 8 0 11 0 (by decide)),⟨(endpointC h 8 0 19 0 (by decide)),(endpointC h 8 0 22 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 0 25 0 (by decide)),(endpointC h 8 0 26 0 (by decide))⟩,⟨(endpointC h 8 0 31 0 (by decide)),⟨(endpointC h 8 0 35 0 (by decide)),(endpointC h 8 0 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 8 0 38 0 (by decide)),(endpointC h 8 0 41 0 (by decide))⟩,⟨(endpointC h 8 0 42 0 (by decide)),⟨(endpointC h 8 0 47 0 (by decide)),(endpointC h 8 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 0 61 0 (by decide)),(endpointC h 8 0 62 0 (by decide))⟩,⟨(endpointC h 8 0 7 1 (by decide)),⟨(endpointC h 8 0 19 1 (by decide)),(endpointC h 8 1 19 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3579923) (leaf 3596307)) (.fork (leaf 3678227) (.fork (leaf 3743763) (leaf 3776531)))) (.fork (.fork (leaf 3792915) (leaf 3858451)) (.fork (leaf 3940371) (.fork (leaf 4071443) (leaf 4136979))))) (.fork (.fork (.fork (leaf 4169747) (leaf 2236579)) (.fork (leaf 2433059) (.fork (leaf 2433187) (leaf 2629795)))) (.fork (.fork (leaf 2810019) (leaf 2891939)) (.fork (leaf 3088547) (.fork (leaf 3481763) (leaf 3514531)))))) :=
  ⟨⟨⟨⟨(endpointC h 8 0 25 1 (by decide)),(endpointC h 8 0 26 1 (by decide))⟩,⟨(endpointC h 8 0 31 1 (by decide)),⟨(endpointC h 8 0 35 1 (by decide)),(endpointC h 8 0 37 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 0 38 1 (by decide)),(endpointC h 8 0 42 1 (by decide))⟩,⟨(endpointC h 8 0 47 1 (by decide)),⟨(endpointC h 8 0 55 1 (by decide)),(endpointC h 8 0 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 8 0 61 1 (by decide)),(endpointC h 16 1 7 0 (by decide))⟩,⟨(endpointC h 16 0 19 0 (by decide)),⟨(endpointC h 16 1 19 0 (by decide)),(endpointC h 16 1 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 42 0 (by decide)),(endpointC h 16 1 47 0 (by decide))⟩,⟨(endpointC h 16 1 59 0 (by decide)),⟨(endpointC h 16 1 19 1 (by decide)),(endpointC h 16 1 21 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3580067) (leaf 3678371)) (.fork (leaf 3743907) (.fork (leaf 3842211) (leaf 3940515)))) (.fork (.fork (leaf 4071587) (leaf 4137123)) (.fork (leaf 4169891) (.fork (leaf 18322096168) (leaf 20335362088))))) (.fork (.fork (.fork (leaf 21543321640) (leaf 22348628008)) (.fork (leaf 22482845736) (.fork (leaf 23690805288) (leaf 25301418024)))) (.fork (.fork (leaf 25569853480) (leaf 25704071208)) (.fork (leaf 27448901672) (.fork (leaf 29327949864) (leaf 30133256232)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 25 1 (by decide)),(endpointC h 16 1 31 1 (by decide))⟩,⟨(endpointC h 16 1 35 1 (by decide)),⟨(endpointC h 16 1 41 1 (by decide)),(endpointC h 16 1 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 55 1 (by decide)),(endpointC h 16 1 59 1 (by decide))⟩,⟨(endpointC h 16 1 61 1 (by decide)),⟨(endpointC h 19 0 7 0 (by decide)),(endpointC h 19 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 19 0 31 0 (by decide)),(endpointC h 19 0 37 0 (by decide))⟩,⟨(endpointC h 19 0 38 0 (by decide)),⟨(endpointC h 19 0 47 0 (by decide)),(endpointC h 19 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 19 0 61 0 (by decide)),(endpointC h 19 0 62 0 (by decide))⟩,⟨(endpointC h 19 0 11 1 (by decide)),⟨(endpointC h 19 0 25 1 (by decide)),(endpointC h 19 0 31 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30670127144) (leaf 31072780328)) (.fork (leaf 32280739880) (.fork (leaf 33354481704) (leaf 33891352616)))) (.fork (.fork (leaf 34159788072) (leaf 18322194484)) (.fork (leaf 19932807220) (.fork (leaf 20335460404) (leaf 21543419956))))) :=
  ⟨⟨⟨(endpointC h 19 0 35 1 (by decide)),(endpointC h 19 0 38 1 (by decide))⟩,⟨(endpointC h 19 0 47 1 (by decide)),⟨(endpointC h 19 0 55 1 (by decide)),(endpointC h 19 0 59 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 19 0 61 1 (by decide)),(endpointC h 25 0 7 0 (by decide))⟩,⟨(endpointC h 25 0 19 0 (by decide)),⟨(endpointC h 25 0 22 0 (by decide)),(endpointC h 25 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22080290868) (leaf 22348726324)) (.fork (leaf 23690903604) (.fork (leaf 25301516340) (leaf 25569951796)))) (.fork (.fork (leaf 25704169524) (.fork (leaf 28522741812) (leaf 29462265908))) (.fork (leaf 30133354548) (.fork (leaf 30670225460) (leaf 31072878644))))) :=
  ⟨⟨⟨(endpointC h 25 0 35 0 (by decide)),(endpointC h 25 0 37 0 (by decide))⟩,⟨(endpointC h 25 0 47 0 (by decide)),⟨(endpointC h 25 0 59 0 (by decide)),(endpointC h 25 0 61 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 62 0 (by decide)),⟨(endpointC h 25 0 19 1 (by decide)),(endpointC h 25 0 26 1 (by decide))⟩⟩,⟨(endpointC h 25 0 31 1 (by decide)),⟨(endpointC h 25 0 35 1 (by decide)),(endpointC h 25 0 38 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 31475531828) (leaf 32280838196)) (.fork (leaf 33354580020) (.fork (leaf 33891450932) (leaf 34159886388)))) (.fork (.fork (leaf 18322210870) (leaf 19932823606)) (.fork (leaf 20335476790) (.fork (leaf 20738129974) (leaf 21543436342))))) (.fork (.fork (.fork (leaf 22348742710) (leaf 23690919990)) (.fork (leaf 25301532726) (.fork (leaf 27449016374) (leaf 28522758198)))) (.fork (.fork (leaf 29328064566) (leaf 30133370934)) (.fork (leaf 30670241846) (.fork (leaf 32280854582) (leaf 33354596406)))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 41 1 (by decide)),(endpointC h 25 0 47 1 (by decide))⟩,⟨(endpointC h 25 0 55 1 (by decide)),⟨(endpointC h 25 0 59 1 (by decide)),(endpointC h 25 0 61 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 7 0 (by decide)),(endpointC h 26 0 19 0 (by decide))⟩,⟨(endpointC h 26 0 22 0 (by decide)),⟨(endpointC h 26 0 25 0 (by decide)),(endpointC h 26 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 26 0 37 0 (by decide)),(endpointC h 26 0 47 0 (by decide))⟩,⟨(endpointC h 26 0 59 0 (by decide)),⟨(endpointC h 26 0 11 1 (by decide)),(endpointC h 26 0 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 25 1 (by decide)),(endpointC h 26 0 31 1 (by decide))⟩,⟨(endpointC h 26 0 35 1 (by decide)),⟨(endpointC h 26 0 47 1 (by decide)),(endpointC h 26 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33891467318) (leaf 34159902774)) (.fork (leaf 18322292800) (.fork (leaf 19932905536) (leaf 22348824640)))) (.fork (.fork (leaf 22483042368) (leaf 23691001920)) (.fork (leaf 25301614656) (.fork (leaf 27449098304) (leaf 28522840128))))) (.fork (.fork (.fork (leaf 29328146496) (leaf 30670323776)) (.fork (leaf 31609847872) (.fork (leaf 32280936512) (leaf 33354678336)))) (.fork (.fork (leaf 33891549248) (leaf 34159984704)) (.fork (leaf 2236611) (.fork (leaf 2433091) (leaf 2433219)))))) :=
  ⟨⟨⟨⟨(endpointC h 26 0 59 1 (by decide)),(endpointC h 26 0 61 1 (by decide))⟩,⟨(endpointC h 31 0 7 0 (by decide)),⟨(endpointC h 31 0 19 0 (by decide)),(endpointC h 31 0 37 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 38 0 (by decide)),(endpointC h 31 0 47 0 (by decide))⟩,⟨(endpointC h 31 0 59 0 (by decide)),⟨(endpointC h 31 0 11 1 (by decide)),(endpointC h 31 0 19 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 25 1 (by decide)),(endpointC h 31 0 35 1 (by decide))⟩,⟨(endpointC h 31 0 42 1 (by decide)),⟨(endpointC h 31 0 47 1 (by decide)),(endpointC h 31 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 59 1 (by decide)),(endpointC h 31 0 61 1 (by decide))⟩,⟨(endpointC h 32 1 7 0 (by decide)),⟨(endpointC h 32 0 19 0 (by decide)),(endpointC h 32 1 19 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2629827) (leaf 2891971)) (.fork (leaf 3088579) (.fork (leaf 3137731) (leaf 3481795)))) (.fork (.fork (leaf 3580099) (leaf 3678403)) (.fork (leaf 3743939) (.fork (leaf 3776707) (leaf 3793091))))) (.fork (.fork (.fork (leaf 3858627) (leaf 3940547)) (.fork (leaf 4071619) (.fork (leaf 4137155) (leaf 4169923)))) (.fork (.fork (leaf 18322358344) (leaf 19932971080)) (.fork (leaf 20335624264) (.fork (leaf 21543583816) (leaf 23691067464)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 31 0 (by decide)),(endpointC h 32 1 47 0 (by decide))⟩,⟨(endpointC h 32 1 59 0 (by decide)),⟨(endpointC h 32 1 62 0 (by decide)),(endpointC h 32 1 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 25 1 (by decide)),(endpointC h 32 1 31 1 (by decide))⟩,⟨(endpointC h 32 1 35 1 (by decide)),⟨(endpointC h 32 1 37 1 (by decide)),(endpointC h 32 1 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 42 1 (by decide)),(endpointC h 32 1 47 1 (by decide))⟩,⟨(endpointC h 32 1 55 1 (by decide)),⟨(endpointC h 32 1 59 1 (by decide)),(endpointC h 32 1 61 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 7 0 (by decide)),(endpointC h 35 0 19 0 (by decide))⟩,⟨(endpointC h 35 0 22 0 (by decide)),⟨(endpointC h 35 0 31 0 (by decide)),(endpointC h 35 0 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25301680200) (leaf 25570115656)) (.fork (leaf 25704333384) (.fork (leaf 28522905672) (leaf 30133518408)))) (.fork (.fork (leaf 32281002056) (leaf 33354743880)) (.fork (leaf 33891614792) (.fork (leaf 34160050248) (leaf 18322407502))))) :=
  ⟨⟨⟨(endpointC h 35 0 59 0 (by decide)),(endpointC h 35 0 61 0 (by decide))⟩,⟨(endpointC h 35 0 62 0 (by decide)),⟨(endpointC h 35 0 19 1 (by decide)),(endpointC h 35 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 47 1 (by decide)),(endpointC h 35 0 55 1 (by decide))⟩,⟨(endpointC h 35 0 59 1 (by decide)),⟨(endpointC h 35 0 61 1 (by decide)),(endpointC h 38 0 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 20335673422) (leaf 21543632974)) (.fork (leaf 22080503886) (.fork (leaf 23691116622) (leaf 25301729358)))) (.fork (.fork (leaf 25570164814) (.fork (leaf 28522954830) (leaf 30133567566))) (.fork (leaf 33354793038) (.fork (leaf 18322456660) (leaf 19933069396))))) :=
  ⟨⟨⟨(endpointC h 38 0 22 0 (by decide)),(endpointC h 38 0 31 0 (by decide))⟩,⟨(endpointC h 38 0 35 0 (by decide)),⟨(endpointC h 38 0 47 0 (by decide)),(endpointC h 38 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 61 0 (by decide)),⟨(endpointC h 38 0 19 1 (by decide)),(endpointC h 38 0 31 1 (by decide))⟩⟩,⟨(endpointC h 38 0 55 1 (by decide)),⟨(endpointC h 41 0 7 0 (by decide)),(endpointC h 41 0 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 20335722580) (leaf 21543682132)) (.fork (leaf 22483206228) (.fork (leaf 23691165780) (leaf 25570213972)))) (.fork (.fork (leaf 28523003988) (leaf 30133616724)) (.fork (leaf 30670487636) (.fork (leaf 32281100372) (leaf 33354842196))))) (.fork (.fork (.fork (leaf 33891713108) (leaf 34160148564)) (.fork (leaf 19933085782) (.fork (leaf 20335738966) (leaf 21543698518)))) (.fork (.fork (leaf 23691182166) (leaf 25301794902)) (.fork (leaf 25570230358) (.fork (leaf 27449278550) (leaf 28523020374)))))) :=
  ⟨⟨⟨⟨(endpointC h 41 0 22 0 (by decide)),(endpointC h 41 0 31 0 (by decide))⟩,⟨(endpointC h 41 0 38 0 (by decide)),⟨(endpointC h 41 0 47 0 (by decide)),(endpointC h 41 0 61 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 19 1 (by decide)),(endpointC h 41 0 31 1 (by decide))⟩,⟨(endpointC h 41 0 35 1 (by decide)),⟨(endpointC h 41 0 47 1 (by decide)),(endpointC h 41 0 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 59 1 (by decide)),(endpointC h 41 0 61 1 (by decide))⟩,⟨(endpointC h 42 0 19 0 (by decide)),⟨(endpointC h 42 0 22 0 (by decide)),(endpointC h 42 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 47 0 (by decide)),(endpointC h 42 0 59 0 (by decide))⟩,⟨(endpointC h 42 0 61 0 (by decide)),⟨(endpointC h 42 0 11 1 (by decide)),(endpointC h 42 0 19 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 29328326742) (leaf 33354858582)) (.fork (leaf 33891729494) (.fork (leaf 34160164950) (leaf 18322554976)))) (.fork (.fork (leaf 20335820896) (leaf 21543780448)) (.fork (leaf 22349086816) (.fork (leaf 27449360480) (leaf 28523102304))))) :=
  ⟨⟨⟨(endpointC h 42 0 25 1 (by decide)),(endpointC h 42 0 55 1 (by decide))⟩,⟨(endpointC h 42 0 59 1 (by decide)),⟨(endpointC h 42 0 61 1 (by decide)),(endpointC h 47 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 47 0 22 0 (by decide)),(endpointC h 47 0 31 0 (by decide))⟩,⟨(endpointC h 47 0 37 0 (by decide)),⟨(endpointC h 47 0 11 1 (by decide)),(endpointC h 47 0 19 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 29328408672) (leaf 33891811424)) (.fork (leaf 34160246880) (.fork (leaf 19933298800) (leaf 20335951984)))) (.fork (.fork (leaf 21543911536) (.fork (leaf 23691395184) (leaf 25302007920))) (.fork (leaf 25570443376) (.fork (leaf 25704661104) (leaf 27449491568))))) :=
  ⟨⟨⟨(endpointC h 47 0 25 1 (by decide)),(endpointC h 47 0 59 1 (by decide))⟩,⟨(endpointC h 47 0 61 1 (by decide)),⟨(endpointC h 55 0 19 0 (by decide)),(endpointC h 55 0 22 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 31 0 (by decide)),⟨(endpointC h 55 0 47 0 (by decide)),(endpointC h 55 0 59 0 (by decide))⟩⟩,⟨(endpointC h 55 0 61 0 (by decide)),⟨(endpointC h 55 0 62 0 (by decide)),(endpointC h 55 0 11 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 28523233392) (leaf 29328539760)) (.fork (leaf 30133846128) (.fork (leaf 30670717040) (leaf 31073370224)))) (.fork (.fork (leaf 31476023408) (leaf 32281329776)) (.fork (leaf 32549765232) (.fork (leaf 33891942512) (leaf 34160377968))))) (.fork (.fork (.fork (leaf 18322751608) (leaf 19933364344)) (.fork (leaf 20336017528) (.fork (leaf 21543977080) (leaf 25570508920)))) (.fork (.fork (leaf 27449557112) (leaf 29328605304)) (.fork (leaf 30133911672) (.fork (leaf 30670782584) (leaf 31476088952)))))) :=
  ⟨⟨⟨⟨(endpointC h 55 0 19 1 (by decide)),(endpointC h 55 0 25 1 (by decide))⟩,⟨(endpointC h 55 0 31 1 (by decide)),⟨(endpointC h 55 0 35 1 (by decide)),(endpointC h 55 0 38 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 41 1 (by decide)),(endpointC h 55 0 47 1 (by decide))⟩,⟨(endpointC h 55 0 49 1 (by decide)),⟨(endpointC h 55 0 59 1 (by decide)),(endpointC h 55 0 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 59 0 7 0 (by decide)),(endpointC h 59 0 19 0 (by decide))⟩,⟨(endpointC h 59 0 22 0 (by decide)),⟨(endpointC h 59 0 31 0 (by decide)),(endpointC h 59 0 61 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 11 1 (by decide)),(endpointC h 59 0 25 1 (by decide))⟩,⟨(endpointC h 59 0 31 1 (by decide)),⟨(endpointC h 59 0 35 1 (by decide)),(endpointC h 59 0 41 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 32281395320) (leaf 33355137144)) (.fork (leaf 34160443512) (.fork (leaf 18322784380) (leaf 19933397116)))) (.fork (.fork (leaf 20336050300) (leaf 20738703484)) (.fork (leaf 21544009852) (.fork (leaf 22080880764) (leaf 23691493500))))) :=
  ⟨⟨⟨(endpointC h 59 0 47 1 (by decide)),(endpointC h 59 0 55 1 (by decide))⟩,⟨(endpointC h 59 0 61 1 (by decide)),⟨(endpointC h 61 0 7 0 (by decide)),(endpointC h 61 0 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 22 0 (by decide)),(endpointC h 61 0 25 0 (by decide))⟩,⟨(endpointC h 61 0 31 0 (by decide)),⟨(endpointC h 61 0 35 0 (by decide)),(endpointC h 61 0 47 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25302106236) (leaf 25704759420)) (.fork (leaf 27449589884) (.fork (leaf 28523331708) (leaf 30133944444)))) (.fork (.fork (leaf 30670815356) (.fork (leaf 31073468540) (leaf 31476121724))) (.fork (leaf 32281428092) (.fork (leaf 33355169916) (leaf 33892040828))))) :=
  ⟨⟨⟨(endpointC h 61 0 59 0 (by decide)),(endpointC h 61 0 62 0 (by decide))⟩,⟨(endpointC h 61 0 11 1 (by decide)),⟨(endpointC h 61 0 19 1 (by decide)),(endpointC h 61 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 35 1 (by decide)),⟨(endpointC h 61 0 38 1 (by decide)),(endpointC h 61 0 41 1 (by decide))⟩⟩,⟨(endpointC h 61 0 47 1 (by decide)),⟨(endpointC h 61 0 55 1 (by decide)),(endpointC h 61 0 59 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 4334095)) (.fork (leaf 22541666230281) (.fork (leaf 40133852274697) (leaf 40134926016521)))) (.fork (.fork (leaf 40134926082057) (leaf 18143619719177)) (.fork (leaf 57729259741193) (.fork (leaf 41233498071043) (leaf 42334217707533))))) (.fork (.fork (.fork (leaf 43433863553039) (leaf 44535522664463)) (.fork (leaf 18143082831881) (.fork (leaf 79716807745551) (leaf 673482905652448238364382035976)))) (.fork (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)) (.fork (leaf 673482905652448230117843501064) (.fork (leaf 673482904471784551806394269704) (leaf 53331750035473)))))) (.fork (.fork (.fork (.fork (leaf 4309265) (leaf 4374801)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267)))) (.fork (.fork (leaf 45631544647683) (leaf 46732801155093)) (.fork (leaf 693273020434023940974270644232) (.fork (leaf 35736342700049) (leaf 53328528744465))))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 70925010083873) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (leaf 29140078370853) (leaf 30239724216359)) (.fork (leaf 31339772715047) (.fork (leaf 31338833174537) (leaf 57727112241161))))))) (.fork (.fork (.fork (.fork (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256)) (.fork (leaf 732911281978543928618877485064) (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)))) (.fork (.fork (leaf 732911280207620468745741565960) (leaf 66527500378153)) (.fork (leaf 4260137) (.fork (leaf 4309289) (leaf 4374825))))) (.fork (.fork (.fork (leaf 95111044505643) (leaf 95110776053797)) (.fork (leaf 95111849812011) (.fork (leaf 95110776053773) (leaf 95115071037483)))) (.fork (.fork (leaf 95111044505637) (leaf 95111849844781)) (.fork (leaf 95115071070253) (.fork (leaf 95111849812005) (leaf 95110776004621)))))) (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 95111849811981)) (.fork (leaf 95115071168557) (.fork (leaf 95115071037453) (leaf 747768376060085867642511212558)))) (.fork (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)) (.fork (leaf 747768376060022817247728025614) (.fork (leaf 747768376060085868192602603558) (leaf 4210991))))) (.fork (.fork (.fork (leaf 26941189365801) (leaf 35737416622125)) (.fork (leaf 26941189365777) (.fork (leaf 35737416605737) (leaf 26941055115281)))) (.fork (.fork (leaf 35737416605713) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772))) (.fork (leaf 762625470141573763470884896788) (.fork (leaf 762625470141591779518863261716) (leaf 762625468075538427215415115796)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 762606125262424593148619816980) (leaf 66528305684533)) (.fork (leaf 4243765) (.fork (leaf 65425170161703) (leaf 767577834835439090877182820374)))) (.fork (.fork (leaf 767577834835439091427274178582) (leaf 767577834835412069279418597398)) (.fork (leaf 767577834835439091427274276886) (.fork (leaf 767577832769376733023948816406) (leaf 66528439902263))))) (.fork (.fork (.fork (leaf 4210999) (leaf 35737953558581)) (.fork (leaf 31339772813353) (.fork (leaf 66524279136309) (leaf 35737953558569)))) (.fork (.fork (leaf 66524816023607) (leaf 66524279136297)) (.fork (leaf 66524279136281) (.fork (leaf 35737953542185) (leaf 35737953542169)))))) (.fork (.fork (.fork (.fork (leaf 66524816023605) (leaf 31339638497305)) (.fork (leaf 66524279119913) (.fork (leaf 66524279119897) (leaf 35737953443865)))) (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 35738221977645) (.fork (leaf 68723839311917) (leaf 68723570810925))))) (.fork (.fork (.fork (leaf 35738356211759) (leaf 69823350956087)) (.fork (leaf 69823350956079) (.fork (leaf 69823216672815) (leaf 70927023349823)))) (.fork (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)) (.fork (leaf 792339658304644129070137081888) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440))))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4374849)))) (.fork (.fork (leaf 4399639) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 46734412161093))))) (.fork (.fork (.fork (leaf 802244386511814693860875452420) (leaf 48933972287557)) (.fork (leaf 4391237) (.fork (leaf 47834058006599) (leaf 807196751205662006868798095366)))) (.fork (.fork (leaf 44535523123271) (leaf 48934106505287)) (.fork (leaf 4391239) (.fork (leaf 40136939708425) (leaf 57729259986953)))))) (.fork (.fork (.fork (.fork (leaf 48933166948361) (leaf 812149115899509319876720754696)) (.fork (leaf 812149115899509319876720771080) (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)))) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140)) (.fork (leaf 66527500640329) (.fork (leaf 4391241) (leaf 817101480593356630685620125706))))) (.fork (.fork (.fork (leaf 44535523156043) (leaf 4211019)) (.fork (leaf 4309323) (.fork (leaf 4342091) (leaf 822053845287203943693542785036)))) (.fork (.fork (leaf 822053845287203942044074016780) (.fork (leaf 822053845287203943693542834188) (leaf 822053844696854088489839919116))) (.fork (leaf 822053845287203943693542834244) (.fork (leaf 53332555735117) (leaf 4243789))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 43435743043599)) (.fork (leaf 52232104534031) (.fork (leaf 52232104501263) (leaf 827006209981051255051862458382)))) (.fork (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358)) (.fork (leaf 827006209980988204657079271438) (.fork (leaf 827006209981051255601953849414) (leaf 44535523156041))))) (.fork (.fork (.fork (leaf 53331750412365) (leaf 44535523155985)) (.fork (leaf 53331750412361) (.fork (leaf 44535523123217) (leaf 53331750412305)))) (.fork (.fork (leaf 53331750395977) (leaf 44535388905489)) (.fork (leaf 53331750395921) (.fork (leaf 53331750363153) (leaf 64327672045637)))))) (.fork (.fork (.fork (.fork (leaf 117105840857173) (leaf 841863304062539150880236142612)) (.fork (leaf 841863304062557166928214507540) (.fork (leaf 841863303177095435342177665044) (leaf 53332555800661)))) (.fork (.fork (leaf 66528305946709) (leaf 65427317907527)) (.fork (leaf 846815668756404478836625522710) (.fork (leaf 846815668756404478836625522758) (leaf 53332287348821))))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 66526426882133)) (.fork (leaf 53332287348809) (.fork (leaf 66526963769431) (leaf 53332287348761)))) (.fork (.fork (leaf 66526426882121) (leaf 66526426882073)) (.fork (leaf 53332287332425) (.fork (leaf 66526963769429) (leaf 53332287332377))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526426865737) (leaf 66526426865689)) (.fork (leaf 66526963769417) (.fork (leaf 53332287234073) (leaf 66526963769369)))) (.fork (.fork (leaf 66526426767385) (leaf 67626072629275)) (.fork (leaf 53332555767885) (.fork (leaf 68725987057749) (leaf 68725987057741))))) (.fork (.fork (.fork (leaf 68725718556749) (leaf 53332690001999)) (.fork (leaf 69825498701911) (.fork (leaf 69825498701903) (leaf 69825364418639)))) (.fork (.fork (leaf 70927023611999) (leaf 53332690018385)) (.fork (leaf 53332690018337) (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256)))))) (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248)) (.fork (leaf 871577491081897872010833952800) (.fork (leaf 871577492225609516479488393296) (leaf 4227425)))) (.fork (.fork (leaf 4260193) (leaf 4292961)) (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4366867))))) (.fork (.fork (.fork (leaf 4391265) (leaf 876496006111077417330701516834)) (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 64328209031237)))) (.fork (.fork (leaf 57731273482311) (.fork (leaf 57731139051561) (leaf 66527500509225))) (.fork (leaf 67627146567755) (.fork (leaf 68726792429613) (leaf 68726792233005)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4334095) (leaf 68727597867123)) (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528305913909)))) (.fork (.fork (leaf 68727329169461) (leaf 69827109511283)) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223))))) (.fork (.fork (.fork (leaf 66528440148023) (leaf 69826975031351)) (.fork (leaf 70927023808631) (.fork (leaf 66528440393833) (leaf 931005867666333555936184696888)))) (.fork (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776)) (.fork (leaf 931005867666333557036501631032) (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136)))))) (.fork (.fork (.fork (.fork (leaf 4227449) (leaf 4276601)) (.fork (leaf 4301323) (.fork (leaf 4325753) (leaf 4391289)))) (.fork (.fork (leaf 69827377979499) (leaf 137997233135739)) (.fork (leaf 137997233119347) (.fork (leaf 137997233119339) (leaf 137997233119323))))) (.fork (.fork (.fork (leaf 70927023841403) (leaf 68727732084829)) (.fork (leaf 940910596906454227163330347068) (.fork (leaf 4243837) (leaf 4268551)))) (.fork (.fork (leaf 4325757) (leaf 70927023825015)) (.fork (leaf 69827243728991) (.fork (leaf 69827243532351) (leaf 69826975096895))))))) (.fork (.fork (.fork (.fork (.fork (leaf 945862961526514563876414799934) (leaf 4211071)) (.fork (leaf 4235779) (.fork (leaf 4358527) (leaf 4391295)))) (.fork (.fork (leaf 70927023841401) (leaf 70927023841377)) (.fork (leaf 70927023841345) (.fork (leaf 70927023808609) (leaf 70927023808577))))) (.fork (.fork (.fork (leaf 70927023611969) (leaf 70926889590881)) (.fork (leaf 70926889590849) (.fork (leaf 70926889394241) (leaf 70926620958785)))) (.fork (.fork (leaf 74225961426947) (leaf 76424984682499)) (.fork (leaf 76425118900227) (.fork (leaf 955748349207967563039883952259) (leaf 4407683)))))) (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987)))) (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4571523) (.fork (leaf 108311090339971) (leaf 108311895646339))))) (.fork (.fork (.fork (leaf 960700713901814876047806603268) (leaf 4473221)) (.fork (leaf 4538757) (.fork (leaf 4571525) (leaf 83022322917507)))) (.fork (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 91818818592899))) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 965653078595662189055595044870)) (.fork (leaf 4407687) (.fork (leaf 4505991) (leaf 84122371432583)))) (.fork (.fork (leaf 92919001325703) (leaf 110511187370119)) (.fork (leaf 110512261111943) (.fork (leaf 92918464454789) (leaf 92919001325701))))) (.fork (.fork (.fork (leaf 110511187370117) (leaf 110512261111941)) (.fork (leaf 92919001391241) (.fork (leaf 110511187435657) (leaf 110512261177481)))) (.fork (.fork (leaf 110512261243017) (leaf 970605443289473469417939566600)) (.fork (leaf 88520954880137) (.fork (leaf 128106594902153) (leaf 4456841)))))) (.fork (.fork (.fork (.fork (leaf 4571529) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003)))) (.fork (.fork (leaf 112711552868493) (leaf 112711552835717)) (.fork (leaf 112711552966797) (.fork (leaf 113809185431687) (leaf 113810124955783))))) (.fork (.fork (.fork (leaf 113811198697607) (leaf 985452865374135659451705769998)) (.fork (leaf 4456847) (.fork (leaf 79724190703633) (leaf 88520417943569)))) (.fork (.fork (leaf 990414902064898750246649168008) (leaf 4538769)) (.fork (leaf 99516339658901) (.fork (leaf 99516071190661) (leaf 117108257235077))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117110136316053) (leaf 1000319631452557347465475424276)) (.fork (leaf 101716973527189) (.fork (leaf 134704470073493) (leaf 4473237)))) (.fork (.fork (leaf 4571541) (leaf 87421443301511)) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559))))) (.fork (.fork (.fork (leaf 101717107744919) (leaf 88520954929301)) (.fork (leaf 88520954929289) (.fork (leaf 88520954912905) (leaf 101715631349909)))) (.fork (.fork (leaf 119307280490633) (leaf 84122639867929)) (.fork (leaf 101715631349897) (.fork (leaf 119307817394313) (leaf 1010224360840251973481186525208)))))) (.fork (.fork (.fork (.fork (leaf 1010224360840251973481320742936) (leaf 1010224360840220446634527490072)) (.fork (leaf 1010224360840251973481320841240) (.fork (leaf 1010224359954776731096469012504) (leaf 1010214688548219814063071363096)))) (.fork (.fork (leaf 106115288539289) (leaf 123709622067353)) (.fork (leaf 4424089) (.fork (leaf 4473241) (leaf 4538777))))) (.fork (.fork (.fork (leaf 4571545) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))) (.fork (.fork (leaf 4522395) (.fork (leaf 4571547) (leaf 88521223397525))) (.fork (leaf 88521223397517) (.fork (leaf 121506840682651) (leaf 88521357615255)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 88521357615247) (leaf 105014166282395)) (.fork (leaf 122606352326811) (.fork (leaf 122608365592731) (leaf 1025081454921766890906921844766)))) (.fork (.fork (leaf 4407711) (leaf 88521357598865)) (.fork (leaf 106113677910169) (.fork (leaf 123705863954585) (leaf 88521223381137))))) (.fork (.fork (.fork (leaf 106113677893785) (leaf 123705863938201)) (.fork (leaf 106113677861009) (.fork (leaf 123705863905425) (leaf 123708011454617)))) (.fork (.fork (leaf 1030033819615609698666218127392) (leaf 4424097)) (.fork (leaf 4489633) (.fork (leaf 4571553) (leaf 124805644050563)))))) (.fork (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 99517413531813) (leaf 95119098552453)))) (.fork (.fork (leaf 125905692598437) (leaf 99517413499013)) (.fork (leaf 125906229502117) (.fork (leaf 100617059377319) (leaf 96218610196615))))) (.fork (.fork (.fork (leaf 127005338443943) (leaf 100616656707719)) (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 100617059360903)))) (.fork (.fork (leaf 1044890913106887354177939357734) (leaf 101717107876007)) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 1049843277800734667185862017064))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928)) (.fork (leaf 1049843277505555235159850156072) (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)))) (.fork (.fork (leaf 4424105) (leaf 4456873)) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177))))) (.fork (.fork (.fork (leaf 4571561) (leaf 1054795642494563965795006758954)) (.fork (leaf 4489643) (.fork (leaf 97318390243373) (leaf 103915728511021)))) (.fork (.fork (leaf 97318390046765) (leaf 130304007577645)) (.fork (leaf 103915460010029) (.fork (leaf 95118829920301) (leaf 130303739076653)))))) (.fork (.fork (.fork (.fork (leaf 103915459813421) (leaf 130304812884013)) (.fork (leaf 130303738880045) (.fork (leaf 1059748007188411278803332268172) (leaf 4424109)))) (.fork (.fork (leaf 4489645) (leaf 131404458746023)) (.fork (leaf 105015105871919) (.fork (leaf 131404458745903) (leaf 97318524526761))))) (.fork (.fork (.fork (leaf 106114751783085) (leaf 132503030849709)) (.fork (leaf 106114751766697) (.fork (leaf 97318390276241) (leaf 132503030833321)))) (.fork (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 132503030833297))) (.fork (leaf 102816619602099) (.fork (leaf 133602945179827) (leaf 133603213615283))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 133603213631667) (leaf 101717107974323)) (.fork (leaf 134702322573461) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)))) (.fork (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)) (.fork (leaf 1079557465668652625655670014004) (.fork (leaf 1079540540559590555808458506292) (leaf 4424117))))) (.fork (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4522421) (.fork (leaf 4571573) (leaf 135801968418967)))) (.fork (.fork (leaf 135802505322663) (leaf 1084509830362490931463398277174)) (.fork (leaf 1084509830362490931464203583542) (.fork (leaf 1084492905179650891422031331382) (leaf 106115691389111)))))) (.fork (.fork (.fork (.fork (leaf 136905775063223) (leaf 4407735)) (.fork (leaf 4555191) (.fork (leaf 106115288719541) (leaf 101717107974313)))) (.fork (.fork (leaf 101717107974297) (leaf 136901614297269)) (.fork (leaf 106115288719529) (.fork (leaf 106115288719513) (leaf 101717107875993))))) (.fork (.fork (.fork (leaf 136901614297257) (leaf 136901614297241)) (.fork (leaf 106115288703145) (.fork (leaf 106115288703129) (leaf 136902151184565)))) (.fork (.fork (leaf 101716973658265) (leaf 136901614280873)) (.fork (leaf 136901614280857) (.fork (leaf 106115288604825) (leaf 136902151184553))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136902151184537) (leaf 136901614182553)) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 106115557187757)))) (.fork (.fork (leaf 103916399665325) (leaf 106115557138605)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139100905971885))))) (.fork (.fork (.fork (leaf 139100905906333) (leaf 106115691405495)) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 1104319288879598739917588643902)))) (.fork (.fork (leaf 4456895) (leaf 4489663)) (.fork (leaf 4571583) (.fork (leaf 106115691389089) (leaf 141300197695649)))))) (.fork (.fork (.fork (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)) (.fork (leaf 1109271653573455062323789299776) (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760)))) (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4571585))))) (.fork (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451)))) (.fork (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661))) (.fork (leaf 125907571875973) (.fork (leaf 125908377247941) (leaf 1119166712108022117865006071876)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 114912724066501) (leaf 121510330736837)) (.fork (leaf 4424133) (.fork (leaf 4473285) (leaf 4538821)))) (.fork (.fork (leaf 4587973) (leaf 118211393167559)) (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 118210990497927))))) (.fork (.fork (.fork (leaf 127007083520135) (leaf 114912858284231)) (.fork (leaf 119311441666247) (.fork (leaf 128106595147973) (leaf 119310502125705)))) (.fork (.fork (leaf 128107668906181) (leaf 1129071441495734758279226654792)) (.fork (leaf 1129071441495734758279360872520) (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800)))))) (.fork (.fork (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040)) (.fork (leaf 132506789224649) (.fork (leaf 136904835801289) (leaf 4424137)))) (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4538825) (.fork (leaf 4587977) (leaf 120410416455883))))) (.fork (.fork (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682)) (.fork (leaf 1134023806189555049689116655690) (.fork (leaf 114912858317003) (leaf 4407755)))) (.fork (.fork (leaf 4440523) (.fork (leaf 4489675) (leaf 4538827))) (.fork (leaf 4587979) (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076)) (.fork (leaf 1138971334737397541162416439372) (.fork (leaf 1138976170883411369896697167948) (leaf 131405532717255)))) (.fork (.fork (leaf 131406606491851) (leaf 131406606491847)) (.fork (leaf 1143928535577249675704961974350) (.fork (leaf 1143928535060736335292688089166) (leaf 1143923699357457876775989264462))))) (.fork (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 132507191877839)) (.fork (leaf 4489679) (.fork (leaf 4587983) (leaf 114912858317001)))) (.fork (.fork (leaf 123709085573325) (leaf 132505178595533)) (.fork (leaf 132505178595529) (.fork (leaf 132506252353743) (leaf 132505178595473)))))) (.fork (.fork (.fork (.fork (leaf 123709085556937) (leaf 132505178579145)) (.fork (leaf 132506252353741) (.fork (leaf 132505178579089) (leaf 132506252353737)))) (.fork (.fork (leaf 132505178546321) (leaf 132506252353681)) (.fork (leaf 133605092925651) (.fork (leaf 1153833264669805403740172337234) (leaf 1153833264669796396540917596242))))) (.fork (.fork (.fork (leaf 119311441764563) (leaf 4473299)) (.fork (leaf 4522451) (.fork (leaf 4587987) (leaf 119311307530325)))) (.fork (.fork (leaf 134704738771141) (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629216065251710269030484))) (.fork (leaf 1158778375661147563935220793428) (.fork (leaf 1158785629363652716749034913876) (leaf 136905641107669))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424149) (leaf 4473301)) (.fork (leaf 4522453) (.fork (leaf 4587989) (leaf 135804653068487)))) (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 1163737994057491022556762914902)) (.fork (leaf 1163737993836125587323841855574) (.fork (leaf 1163730740281207899548793618518) (leaf 123710025179351))))) (.fork (.fork (.fork (leaf 136905775325399) (leaf 4473303)) (.fork (leaf 4587991) (.fork (leaf 123709622509781) (leaf 119311441764553)))) (.fork (.fork (leaf 136903762043093) (leaf 119311441764505)) (.fork (leaf 123709622509769) (.fork (leaf 136904298930391) (leaf 123709622509721)))))) (.fork (.fork (.fork (.fork (leaf 136903762043081) (leaf 119311441666201)) (.fork (leaf 136903762043033) (.fork (leaf 123709622493385) (leaf 136904298930389)))) (.fork (.fork (leaf 123709622493337) (leaf 136903762026697)) (.fork (leaf 119311307448473) (.fork (leaf 136903762026649) (leaf 136904298930377))))) (.fork (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 136903761928345) (.fork (leaf 122610379350171) (leaf 121510733373595)))) (.fork (.fork (leaf 138003542139035) (leaf 122610245066907)) (.fork (leaf 122610245001371) (.fork (leaf 138003676356763) (leaf 120410684874907))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138003407790235) (leaf 123709890977997)) (.fork (leaf 139103322218715) (.fork (leaf 121510733455565) (leaf 139103053766861)))) (.fork (.fork (leaf 123709890928845) (leaf 139103322218709)) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653))))) (.fork (.fork (.fork (leaf 139103053717709) (leaf 141304224555229)) (.fork (leaf 123710025195727) (.fork (leaf 123710025162959) (leaf 123710025097375)))) (.fork (.fork (leaf 122610245099727) (leaf 1183547452574598831010953281630)) (.fork (leaf 4407775) (.fork (leaf 4456927) (leaf 141302345490593)))))) (.fork (.fork (.fork (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952)) (.fork (leaf 1188499817268455153417153937504) (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632)))) (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849))))) (.fork (.fork (.fork (leaf 4563499) (leaf 129207986053219)) (.fork (leaf 129208120270947) (.fork (leaf 127008828317795) (leaf 127008828055651)))) (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4407779) (leaf 4440547))) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588003) (leaf 134705812644067)) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 1198399711211152762293703704676)))) (.fork (.fork (leaf 4440549) (leaf 4588005)) (.fork (leaf 131407277777123) (.fork (leaf 128108608643239) (leaf 135805726941411))))) (.fork (.fork (.fork (leaf 131407143526599) (leaf 131407143526567)) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 136905372803303)))) (.fork (.fork (leaf 132506789404873) (leaf 132506789404841)) (.fork (leaf 128108608430249) (.fork (leaf 136905372803301) (leaf 132506789388489)))))) (.fork (.fork (.fork (.fork (leaf 132506789388457) (leaf 136904835899593)) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136905372803273)))) (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 136904835670185) (.fork (leaf 1208304440340565946931072008296) (leaf 141303956250857))))) (.fork (.fork (.fork (leaf 4424169) (leaf 4473321)) (.fork (leaf 138004750229731) (.fork (leaf 131407411962059) (leaf 138004481728715)))) (.fork (.fork (leaf 132507057873069) (leaf 139104127639725)) (.fork (leaf 132507057823917) (.fork (leaf 139104396091565) (leaf 132507057627309))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104127590573) (leaf 130307497500845)) (.fork (leaf 139104127393965) (.fork (leaf 132507192090831) (leaf 132507192090799)))) (.fork (.fork (leaf 132507192058063) (leaf 132507192058031)) (.fork (leaf 132507191861423) (.fork (leaf 1223161534422098876556561989742) (leaf 1223161534459014884902751813742))))) (.fork (.fork (.fork (leaf 4407791) (leaf 4456943)) (.fork (leaf 4489711) (.fork (leaf 4506095) (leaf 4588015)))) (.fork (.fork (leaf 132507192107241) (leaf 141303419363565)) (.fork (leaf 141303419363561) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)))))) (.fork (.fork (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)) (.fork (leaf 1228113899115955198964373258352) (.fork (leaf 1228113899115955198964373520496) (leaf 4424177)))) (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (.fork (leaf 4530727) (leaf 4555249))))) (.fork (.fork (.fork (leaf 4588017) (leaf 135806129692899)) (.fork (leaf 138005152948451) (.fork (leaf 134706483716307) (leaf 138005287166179)))) (.fork (.fork (leaf 135805995344083) (.fork (leaf 138005018599635) (leaf 138005018599603))) (.fork (leaf 139104933028083) (.fork (leaf 136905641320661) (leaf 136905641320629))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139104664576213) (leaf 139104664576181)) (.fork (leaf 134706483601589) (.fork (leaf 139104933028069) (leaf 139104933028053)))) (.fork (.fork (leaf 139104933028021) (leaf 136905641205973)) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461525))))) (.fork (.fork (.fork (leaf 139104664461493) (leaf 139104664330421)) (.fork (leaf 134705544077493) (.fork (leaf 1238015001726190974494014079092) (leaf 1238016210762704572061983342708)))) (.fork (.fork (leaf 141304224751861) (leaf 4473333)) (.fork (leaf 4588021) (.fork (leaf 136905775538359) (leaf 136905775440055)))))) (.fork (.fork (.fork (.fork (leaf 136905775308983) (leaf 135805995245751)) (.fork (leaf 1242968575345848894931856703606) (.fork (leaf 4522487) (leaf 4555255)))) (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928)) (.fork (leaf 1247918824308831417896466317432) (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408))))) (.fork (.fork (.fork (leaf 1247920940039705221737177874552) (leaf 4424185)) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4497955)))) (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4588025) (.fork (leaf 139105067229403) (leaf 139105067229371))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139105067229307) (leaf 139105067163867)) (.fork (leaf 139105067163835) (.fork (leaf 139105067163771) (leaf 139105067032699)))) (.fork (.fork (leaf 139105066770555) (leaf 138005018534011)) (.fork (leaf 138005018271867) (.fork (leaf 141304224768245) (leaf 1257824460501553204927940493436))))) (.fork (.fork (.fork (leaf 4424189) (leaf 4440573)) (.fork (leaf 4465183) (.fork (leaf 4489725) (leaf 4522493)))) (.fork (.fork (leaf 4555261) (leaf 4588029)) (.fork (leaf 4432411) (.fork (leaf 141304224751857) (leaf 141304224751841)))))) (.fork (.fork (.fork (.fork (leaf 141304224751809) (leaf 141304224686305)) (.fork (leaf 141304224686273) (.fork (leaf 141304224555201) (leaf 141303956250849)))) (.fork (.fork (leaf 141303956250817) (leaf 141303419248833)) (.fork (leaf 1267728283084202655529647472768) (.fork (leaf 4424193) (leaf 4522497))))) (.fork (.fork (.fork (leaf 4588033) (leaf 1089541)) (.fork (leaf 1105927) (.fork (leaf 1122313) (leaf 1155085)))) (.fork (.fork (leaf 1171471) (.fork (leaf 1204243) (leaf 1220629))) (.fork (leaf 1302559) (.fork (leaf 1318945) (leaf 1351717)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1368103) (leaf 1384489)) (.fork (leaf 1400875) (.fork (leaf 1450033) (leaf 1515577)))) (.fork (.fork (leaf 1548349) (leaf 1564735)) (.fork (leaf 1581121) (.fork (leaf 1613893) (leaf 1630279))))) (.fork (.fork (.fork (leaf 1646665) (leaf 1663051)) (.fork (leaf 1679437) (.fork (leaf 1695823) (leaf 1712209)))) (.fork (.fork (leaf 1728595) (leaf 1777753)) (.fork (leaf 1810525) (.fork (leaf 1826911) (leaf 1843297)))))) (.fork (.fork (.fork (.fork (leaf 1876069) (leaf 1908841)) (.fork (leaf 2007157) (.fork (leaf 2023543) (leaf 2039929)))) (.fork (.fork (leaf 2072701) (leaf 2105473)) (.fork (leaf 84122370514961) (.fork (leaf 137998441078801) (leaf 99516070404121))))) (.fork (.fork (.fork (leaf 138000991215671) (leaf 138003004481621)) (.fork (leaf 1138707) (.fork (leaf 11275427880) (leaf 12080734260)))) (.fork (.fork (leaf 12214951990) (.fork (leaf 12886040640) (leaf 13422911560))) (.fork (leaf 13825564750) (.fork (leaf 14228217940) (leaf 14362435670))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15033524320) (leaf 16107266160)) (.fork (leaf 16644137080) (.fork (leaf 16912572540) (leaf 1335315)))) (.fork (.fork (leaf 11274616851) (leaf 12080021523)) (.fork (leaf 12214255635) (.fork (leaf 12885426195) (leaf 1597459))))) (.fork (.fork (.fork (leaf 13422362643) (leaf 13690830867)) (.fork (leaf 13825064979) (.fork (leaf 14227767315) (leaf 14362001427)))) (.fork (.fork (leaf 15033171987) (leaf 16107044883)) (.fork (leaf 16643981331) (.fork (leaf 16912449555) (leaf 11275624488)))))) (.fork (.fork (.fork (.fork (leaf 12080930868) (leaf 12215148598)) (.fork (leaf 12886237248) (.fork (leaf 13423108168) (leaf 13825761358)))) (.fork (.fork (leaf 14228414548) (leaf 14362632278)) (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 16107462768))))) (.fork (.fork (.fork (leaf 16644333688) (leaf 16912769148)) (.fork (leaf 98967321215016) (.fork (leaf 100066832859176) (leaf 105564391079976)))) (.fork (.fork (leaf 13087604776) (.fork (leaf 109962437656616) (leaf 113260972589096))) (.fork (leaf 116559507521576) (.fork (leaf 117659019165736) (leaf 123156577386536)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131952670539816) (leaf 136350717116456)) (.fork (leaf 138549740404776) (.fork (leaf 100067638165556) (leaf 105565196386356)))) (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 113261777895476) (.fork (leaf 116560312827956) (leaf 117659824472116))))) (.fork (.fork (.fork (leaf 123157382692916) (leaf 131953475846196)) (.fork (leaf 136351522422836) (.fork (leaf 138550545711156) (leaf 105565330604086)))) (.fork (.fork (leaf 13087719478) (leaf 109963377180726)) (.fork (leaf 113261912113206) (.fork (leaf 116560447045686) (leaf 117659958689846)))))) (.fork (.fork (.fork (.fork (leaf 123157516910646) (leaf 131953610063926)) (.fork (leaf 136351656640566) (.fork (leaf 138550679928886) (leaf 13087801408)))) (.fork (.fork (leaf 109964048269376) (leaf 113262583201856)) (.fork (leaf 116561118134336) (.fork (leaf 117660629778496) (leaf 123158187999296))))) (.fork (.fork (.fork (leaf 131954281152576) (leaf 136352327729216)) (.fork (leaf 138551351017536) (.fork (leaf 13423370312) (leaf 13826023502)))) (.fork (.fork (leaf 14228676692) (leaf 14362894422)) (.fork (leaf 15033983072) (.fork (leaf 16107724912) (leaf 16644595832))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16913031292) (leaf 113263120072776)) (.fork (leaf 116561655005256) (.fork (leaf 117661166649416) (leaf 123158724870216)))) (.fork (.fork (leaf 131954818023496) (leaf 136352864600136)) (.fork (leaf 138551887888456) (.fork (leaf 138552156323916) (leaf 116562057658446))))) (.fork (.fork (.fork (leaf 131955220676686) (leaf 136353267253326)) (.fork (leaf 138552290541646) (.fork (leaf 117661971955796) (leaf 123159530176596)))) (.fork (.fork (leaf 131955623329876) (leaf 136353669906516)) (.fork (leaf 138552693194836) (.fork (leaf 123159664394326) (leaf 131955757547606)))))) (.fork (.fork (.fork (.fork (leaf 138552827412566) (leaf 131956428636256)) (.fork (leaf 136354475212896) (.fork (leaf 138553498501216) (leaf 136355548954736)))) (.fork (.fork (leaf 138554572243056) (leaf 138555109113976)) (.fork (leaf 2629771) (.fork (leaf 2728075) (leaf 2891915))))) (.fork (.fork (.fork (leaf 3088523) (leaf 3350667)) (.fork (leaf 3481739) (.fork (leaf 3514507) (leaf 3580043)))) (.fork (.fork (leaf 3678347) (.fork (leaf 3743883) (leaf 3793035))) (.fork (leaf 3940491) (.fork (leaf 4071563) (leaf 4137099)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4169867) (leaf 2236435)) (.fork (leaf 2301971) (.fork (leaf 2433043) (leaf 2482195)))) (.fork (.fork (leaf 2531347) (leaf 2547731)) (.fork (leaf 2629651) (.fork (leaf 2695187) (leaf 2727955))))) (.fork (.fork (.fork (leaf 2744339) (leaf 2793491)) (.fork (leaf 2809875) (.fork (leaf 2891795) (leaf 3088403)))) (.fork (.fork (leaf 3121171) (leaf 3137555)) (.fork (leaf 3285011) (.fork (leaf 3481619) (leaf 3481747)))))) (.fork (.fork (.fork (.fork (leaf 3579923) (leaf 3596307)) (.fork (leaf 3678227) (.fork (leaf 3743763) (leaf 3776531)))) (.fork (.fork (leaf 3792915) (leaf 3858451)) (.fork (leaf 3940371) (.fork (leaf 4071443) (leaf 4136979))))) (.fork (.fork (.fork (leaf 4169747) (leaf 2236579)) (.fork (leaf 2433059) (.fork (leaf 2433187) (leaf 2629795)))) (.fork (.fork (leaf 2810019) (leaf 2891939)) (.fork (leaf 3088547) (.fork (leaf 3481763) (leaf 3514531))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3580067) (leaf 3678371)) (.fork (leaf 3743907) (.fork (leaf 3842211) (leaf 3940515)))) (.fork (.fork (leaf 4071587) (leaf 4137123)) (.fork (leaf 4169891) (.fork (leaf 18322096168) (leaf 20335362088))))) (.fork (.fork (.fork (leaf 21543321640) (leaf 22348628008)) (.fork (leaf 22482845736) (.fork (leaf 23690805288) (leaf 25301418024)))) (.fork (.fork (leaf 25569853480) (leaf 25704071208)) (.fork (leaf 27448901672) (.fork (leaf 29327949864) (leaf 30133256232)))))) (.fork (.fork (.fork (.fork (leaf 30670127144) (leaf 31072780328)) (.fork (leaf 32280739880) (.fork (leaf 33354481704) (leaf 33891352616)))) (.fork (.fork (leaf 34159788072) (leaf 18322194484)) (.fork (leaf 19932807220) (.fork (leaf 20335460404) (leaf 21543419956))))) (.fork (.fork (.fork (leaf 22080290868) (leaf 22348726324)) (.fork (leaf 23690903604) (.fork (leaf 25301516340) (leaf 25569951796)))) (.fork (.fork (leaf 25704169524) (.fork (leaf 28522741812) (leaf 29462265908))) (.fork (leaf 30133354548) (.fork (leaf 30670225460) (leaf 31072878644))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 31475531828) (leaf 32280838196)) (.fork (leaf 33354580020) (.fork (leaf 33891450932) (leaf 34159886388)))) (.fork (.fork (leaf 18322210870) (leaf 19932823606)) (.fork (leaf 20335476790) (.fork (leaf 20738129974) (leaf 21543436342))))) (.fork (.fork (.fork (leaf 22348742710) (leaf 23690919990)) (.fork (leaf 25301532726) (.fork (leaf 27449016374) (leaf 28522758198)))) (.fork (.fork (leaf 29328064566) (leaf 30133370934)) (.fork (leaf 30670241846) (.fork (leaf 32280854582) (leaf 33354596406)))))) (.fork (.fork (.fork (.fork (leaf 33891467318) (leaf 34159902774)) (.fork (leaf 18322292800) (.fork (leaf 19932905536) (leaf 22348824640)))) (.fork (.fork (leaf 22483042368) (leaf 23691001920)) (.fork (leaf 25301614656) (.fork (leaf 27449098304) (leaf 28522840128))))) (.fork (.fork (.fork (leaf 29328146496) (leaf 30670323776)) (.fork (leaf 31609847872) (.fork (leaf 32280936512) (leaf 33354678336)))) (.fork (.fork (leaf 33891549248) (leaf 34159984704)) (.fork (leaf 2236611) (.fork (leaf 2433091) (leaf 2433219))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2629827) (leaf 2891971)) (.fork (leaf 3088579) (.fork (leaf 3137731) (leaf 3481795)))) (.fork (.fork (leaf 3580099) (leaf 3678403)) (.fork (leaf 3743939) (.fork (leaf 3776707) (leaf 3793091))))) (.fork (.fork (.fork (leaf 3858627) (leaf 3940547)) (.fork (leaf 4071619) (.fork (leaf 4137155) (leaf 4169923)))) (.fork (.fork (leaf 18322358344) (leaf 19932971080)) (.fork (leaf 20335624264) (.fork (leaf 21543583816) (leaf 23691067464)))))) (.fork (.fork (.fork (.fork (leaf 25301680200) (leaf 25570115656)) (.fork (leaf 25704333384) (.fork (leaf 28522905672) (leaf 30133518408)))) (.fork (.fork (leaf 32281002056) (leaf 33354743880)) (.fork (leaf 33891614792) (.fork (leaf 34160050248) (leaf 18322407502))))) (.fork (.fork (.fork (leaf 20335673422) (leaf 21543632974)) (.fork (leaf 22080503886) (.fork (leaf 23691116622) (leaf 25301729358)))) (.fork (.fork (leaf 25570164814) (.fork (leaf 28522954830) (leaf 30133567566))) (.fork (leaf 33354793038) (.fork (leaf 18322456660) (leaf 19933069396)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 20335722580) (leaf 21543682132)) (.fork (leaf 22483206228) (.fork (leaf 23691165780) (leaf 25570213972)))) (.fork (.fork (leaf 28523003988) (leaf 30133616724)) (.fork (leaf 30670487636) (.fork (leaf 32281100372) (leaf 33354842196))))) (.fork (.fork (.fork (leaf 33891713108) (leaf 34160148564)) (.fork (leaf 19933085782) (.fork (leaf 20335738966) (leaf 21543698518)))) (.fork (.fork (leaf 23691182166) (leaf 25301794902)) (.fork (leaf 25570230358) (.fork (leaf 27449278550) (leaf 28523020374)))))) (.fork (.fork (.fork (.fork (leaf 29328326742) (leaf 33354858582)) (.fork (leaf 33891729494) (.fork (leaf 34160164950) (leaf 18322554976)))) (.fork (.fork (leaf 20335820896) (leaf 21543780448)) (.fork (leaf 22349086816) (.fork (leaf 27449360480) (leaf 28523102304))))) (.fork (.fork (.fork (leaf 29328408672) (leaf 33891811424)) (.fork (leaf 34160246880) (.fork (leaf 19933298800) (leaf 20335951984)))) (.fork (.fork (leaf 21543911536) (.fork (leaf 23691395184) (leaf 25302007920))) (.fork (leaf 25570443376) (.fork (leaf 25704661104) (leaf 27449491568))))))) (.fork (.fork (.fork (.fork (.fork (leaf 28523233392) (leaf 29328539760)) (.fork (leaf 30133846128) (.fork (leaf 30670717040) (leaf 31073370224)))) (.fork (.fork (leaf 31476023408) (leaf 32281329776)) (.fork (leaf 32549765232) (.fork (leaf 33891942512) (leaf 34160377968))))) (.fork (.fork (.fork (leaf 18322751608) (leaf 19933364344)) (.fork (leaf 20336017528) (.fork (leaf 21543977080) (leaf 25570508920)))) (.fork (.fork (leaf 27449557112) (leaf 29328605304)) (.fork (leaf 30133911672) (.fork (leaf 30670782584) (leaf 31476088952)))))) (.fork (.fork (.fork (.fork (leaf 32281395320) (leaf 33355137144)) (.fork (leaf 34160443512) (.fork (leaf 18322784380) (leaf 19933397116)))) (.fork (.fork (leaf 20336050300) (leaf 20738703484)) (.fork (leaf 21544009852) (.fork (leaf 22080880764) (leaf 23691493500))))) (.fork (.fork (.fork (leaf 25302106236) (leaf 25704759420)) (.fork (leaf 27449589884) (.fork (leaf 28523331708) (leaf 30133944444)))) (.fork (.fork (leaf 30670815356) (.fork (leaf 31073468540) (leaf 31476121724))) (.fork (leaf 32281428092) (.fork (leaf 33355169916) (leaf 33892040828))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,⟨bLLLLRRL h sub fit,bLLLLRRR h sub fit⟩⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,⟨bLLLRRRL h sub fit,bLLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,⟨bLLRLRRL h sub fit,bLLRLRRR h sub fit⟩⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,⟨bLLRRRRL h sub fit,bLLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,⟨bLRLLRRL h sub fit,bLRLLRRR h sub fit⟩⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,⟨bLRLRRRL h sub fit,bLRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,⟨bLRRLRRL h sub fit,bLRRLRRR h sub fit⟩⟩⟩,⟨⟨bLRRRLL h sub fit,⟨bLRRRLRL h sub fit,bLRRRLRR h sub fit⟩⟩,⟨bLRRRRL h sub fit,⟨bLRRRRRL h sub fit,bLRRRRRR h sub fit⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,⟨bRLLLRRL h sub fit,bRLLLRRR h sub fit⟩⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,⟨bRLLRRRL h sub fit,bRLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,⟨bRLRLRRL h sub fit,bRLRLRRR h sub fit⟩⟩⟩,⟨⟨bRLRRLL h sub fit,⟨bRLRRLRL h sub fit,bRLRRLRR h sub fit⟩⟩,⟨bRLRRRL h sub fit,⟨bRLRRRRL h sub fit,bRLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,⟨bRRLLRRL h sub fit,bRRLLRRR h sub fit⟩⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,⟨bRRLRRRL h sub fit,bRRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,⟨bRRRLRRL h sub fit,bRRRLRRR h sub fit⟩⟩⟩,⟨⟨bRRRRLL h sub fit,⟨bRRRRLRL h sub fit,bRRRRLRR h sub fit⟩⟩,⟨bRRRRRL h sub fit,⟨bRRRRRRL h sub fit,bRRRRRRR h sub fit⟩⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348545,513829190448619188720340996,62721974620447916003341,249914984625692740376979467474434691086,36348583872420101510567642270797842,249914984625695158228834904699001540628,26611551472501694385986224773140503,36348583872420101510567642270568472,200727545010089187232405967261389066266,28558890620151509595946479669252127,305741587804228498985678562294759821344,204715715923834479875035254791665913891,38944762041267400733681391961640999,252573765135816230549585931142220648488,180786690887057399296261342489443831850,252573765106100831984798803976665862189,180786690887057399296261375476134842415,4536095224758256227553485590576,36348583891762914624401709066096691,329669314529127012267222960764056244277,252573765135816229811517976824885186615,40161567950068951842328705229721658,334986226631124635566015799560618381371,249914984625695158228618696732784169020,1644360050102290287785534671779975079858238,24502874215652748996693369538678847,36754123136655471211105567013670978,38944762046103104174287087970193477,22068687851214777970012097658523721,40891873363221060489675871935041611,28559851377678873860151590677123148,204715716399240931661029344854877540430,36348583872420101366445856051204175,252573765581478272060221599536183152721,196739373710084838569004015051107209299,4753999269073820604872522731604,180786691055414826934773596026428461141,180786691055414826935007800800579948631,3169205089899514502266808701016,281811994949073091083036218040371122265,34400878286054996355003299541553244,334986226631124635566015735788138664029,140940972127,101211738208,110339657826,2439314167801031911181859215795346656301157,297766625527204496884829708158133866598,281815159004971260743622292214492958824,337644682622688424010962916457897136233,41216362200273177183272971102195819,36348613544294680262263128614473837,337644682622678749505226878858565652591,271179793743935201530920368754601496688,147387617393,111951057012,149531234424,129667010681,28558900526093217473228474466439290,146314006651,139865002108,149533528189,136650199167,212692057483959033993285391561339703424,212692057414605377573633345066795798657,310722272073888647323062405,310729355623630548272943240,32027168942542960988299,129667797134,146311647375,334985983202574757716887362800646361232,281811264772426257750606996552715341970,142013272211,27304225998921011302548,3288099321908733349556975440021,1484759985806680735895459857299617038740705919328587927,3723878398533872701730916634778,30506011848043778176203174583111836,2991094064391856910206391095454,3268289863133344097525284802719,28558900489821458316007685877665953,34388352219162156208291,37929982867170267762856,249914984615784383621548223609961156778,249914984615784381850534671952799076524,212692057929625910616795628322530791598,233962301564951795799709967101868380336,233962301564954213651349200758264303793,39674790119581311752153971198857395,220668398984603230484223859161219600565,25962752021863400093065534578921656,28559851264039846780347651235778746,1644360053834124851057981014944967000494268,196739374185455023761037313553412001982,24016036828635119678110564402598080,281815159004983351034998308820271501508,3169205088866370713557492830406,34401264525765547754731697400451272,43162096766047774152942870219264201,271180036964453118732863071963556090058,2308641084901010426155525582032168899842252,180786690857339584946068513693184037069,253903155380969617994779996593158066383,1807715528375983369304425462182405211590866,11683460271361666857865580508352723,329669314608361220000863092695000158420,2384862337841872043820618311883674622726369,162180745052741368800293712649786069221,2308629782568754283408842667279402754740456,119644556286174483091781704285918695661,5689201190991146288720681099177973212778680090477400953079,271179793743935201531046476141237637369,41216362200273177273388948142854396,19554233687972445991505091044675841,4199373111202938668743448072450,34401432955729768821830085427597572,1782706200384914396352170004743,32778473683437399161717882312298763,33265310942300775141890164678824204,31317961906845500442008207579779341,37808808416700183469757949964554510,37808808416699888321852770611728655,1782712243390789063004150403345,14766852084827947504147050811986198,3723878398533908730527130325273,37889938074459964754846613085688092,2545508197900856370166179139870,25151990491887668129863527463325984,25151990491887668039765141536477473,14766762881815838998141544949715238,28484961778804814614823,28484961778804814614824,14605048363886200681223671378972974,337644439194159098196006006725696950576,165503815071903326696741732516450898230,329669314529127012267078777397937967415,36749247195021419581752,334986226591504507318584238012697940365,413071664248355307131198995629193232571790171828408767601006711236,20203270781989344379749825904218571,1128947284693257113262548889081419708114156866307271780051551729992877439098682733717746635213157534110207]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 753329951752177060820579281384068718928902184853670585580504188741409878883430338924421746651189151394298552882667265817199294343632268857316726716156674296860179919386051109473167757753785791330501037577178733244139411442389804300985027576060167487627936975592838100815367716972981206939355834234278025610034346253873177776060698566438890298817380005755841040372213786546850232405303282519461635155220490155712500590001121442415805813491944284456711707176199844919430686761253268255006828469182438457475732790893897731591366901554662047456305018062026481321744337174695128127217850053419715934118967815453878171292058860129764648772263206753458861414357462043186024147327340359950941665928668801473411466913754762287519552374748939445062972658410027872023650381600462869160398284147872205168096698350077618286846049745487860347764356372409357384912223542476836752140952110722981044164361840715611572309807522327421436617228374196855421562332473141897945792822671482113725376857123494717368638072573190152212455059346883033174475331181037392840483702507996434347892942541925218233811693255591371335432102711489719930192482806479189998712176675557223435110718280940883085393411414350706494894710728768702071094658394732592175469330353898231022901534509135113173579789902729103090738731441740182625440569641245636832451148691435556243710569110287935826645056748387996929798660273732843251331846660995321524256109484459602798146476525074547122459811999694962006984237238928164913883155651586416543858755366318162831906871188780163226451458273878175543812081377456973745520549858489088970537773613167355555401242121930454902289390219047267190383729104615299123375141283195291665054091500759963905745817632058607962803404048263630134822028093772113606328842923017709211326666944467322548501701748248567453614840727281640836340204713905265066500174810096319717391969398865290043983559576652630941875714823787454065501607955695929957564600394865909744354319605370211432306674303253969047798907155208955613397931037374455056754791888285985202143944658930200895363175054043352700645970387436135521815921686967474798854171240558542737590245036414773028527124185627913128371215702133281417974975582242048795464549487070943145927420915513576740938156530965629547649476544785400469149200299464931696011604811639772265380011039513952656418815787992171201780011962769360179398672770390029439032210912819350387984653577126044525169780926300381192635435285131002941730541099166598591274099098851492923518947070116705976574005203284367179165759608180335576251167675669050654237040146496324389715640292366145869001952026056059374704134964149318037149556344085488191172102394146889021971532342127278887364960150393956438257626243239586373957463897231627317266498662935933813899691244015066890824808586474652685080903858989710911087684723580255042981590587349419449394835439125560840525805284211652144902588987928269836857880643503871668304452997611290302467130735589307234425477090415432293612256361356824140571154650883805203652957534863250033964591683056713446325832783808152766439652966454621286752652937539734784753796839966913693668472699413576626371631442393712698166983221351834251641630686719346177650974668046215365886408375239251795368075870715245163798433398603965165690138449532917389254078974111202489763610689383985703086338492361016476446418233707469086451353855837534815174)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [165508926308408199436049346892853776923,17363000510473306802512033401115166,319035490681676628510171989515533554340,297767842154862020708585894520412967657,17200721424185612963590821013197551,206045105554939386165073979248915190666,50423787118732413811915925440191128310673241839002377192051598,212690516010896621932307325074059301788,114991934178446731835314865152853119949,413071664076655933947215261206048400399102879165711525787277038589,311059148824479106846075963685976282110,39187774546567062905682762054341631]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 13867663134224670814850108164610126091571709311116716383715474332802623438526174267449714865589167914134671017057526589797088712646489143290102306667892823358328025311746869877778918114824646894334312567183845121042251569187927161473982258718628812980827455057960310432755906349487412924481132527231160149931209987809171984271528829891635011310673839042793131423854292079870399669978711648286292123907394828360791430950875726467248721511979624244903275035196767317288507281702748653079853456167602532263197949908879155641890731275606449077692078081874798758354573728905779472435456516028794327811221146940456341195731249551720869009228931055878584699483165032525573324565384954694720465725790771304381071893586903682740047915062198550734895500814966444462564369054386985480971068366582726402620526750755587912940827120534492676109734846862934208580760057807966579049607863438449305815003395639297321076282542293316020722525103031720307409920615697117082674147753524638068043885242211262482633567723937924528790085960635783464026357908885654966131818896723600238719537143196006485184650021314485026021166818643985063016332660406941340255966405457589164477395923983920623768230393039861297111036610502788347161446228784229830791456582721684465472901965039266527502380462484282232688739675656042441505694434609024618250296554981753794934103607503604298368804048953509027312978331288514346502596030113516548364799171519184102067449743851766291083869028001954966603439729991271942160606030806672762560463027365113918793214818299749075037965748923289929291924928100207889240098984418851889354968580148215664791852458453598348862668408436168237601520158685113216865723316119340125527948468307175320259420407775854366060968817613481131883480893712358321375925885108052740976491354836583070710278362496322807092594042409072222148426591482890872830383000892025488351196314222743407705708190069716420674645713912885725231370011300784691637453782357877389525844539527102581525481956698281857177698528978581480327743036555460928533403510692933348657779118761889690473934104279040355774137578975932241544646498435260248056400336740106552255754936695270487624778518719478528468255802763567329481369931818246154803560815501500004191432196838830476046207411607099219878719627732056610936424472859726021201031512643376260111042322696317040530319471119620950964330698622362094420725362230402915072773017421777423474395904207878871909227899453337470035573894643076417896750071267257691395947486144836468973011559338428289207066262491210296804911309029090146814306330066129077518641682961987130452067717544377212325911062623262911464958891130864306866387986850121750589053823150678420014629775449593216966258338028150936618716482394995477033114491544606572153499467143326326491234902444235329210090230644242055699994146586650775230810302781139272180552714868633438406765767389487954581189560884)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [5934523216631897545218722287661325828012691576040091915264,20203112337738224212161092577760263,38944454997077333360948870497735690,1312278362197861317354473556595408277443650,225985959678009861941595997354538439758,88431287059663199561875595973254363853903456998493,271179956122054270383555546618413192426,40242836246231324739646833957541106,25962682735907564155164629111149812,17200444091763938610147833189340416,4437082994599965164110731023639,36348465030176330186136438178845977,2221506200552036980309000792616955120719176,14766237987985627079217212672808316,27720473567360650087110602062285323319497325934382008516580427424235361672,79660492936459243168279190775188774686678399423882,289791500822561956476607493682885170572,38944762046103104066176506045404558,149533595023,337644439194159096572332202881644893584,311059879228909325849004238567654430097,25962752089563983807211123655054739,7405832655303098032860190200639126858159774909499028280725,4536095224758220198756466627990,4952060006904763897976056321431,22068687848796335998934887491474841,35374632025900666463176820036081052,212692057483966287548203083734434747806,2504646385162247045344412018594736892188065,4575714140242945341170752361890,329669314529129430118844100839923422628,233954431920667086385933130382164006311,45191130075743243011988127459415464,329669314529127012267078770800868201897,44542568424457712653901311507502507,1644360053834124851059899494347431228151212,212692057454248473050364196373801211310,372204367044940739490769006057225262513,220668399459952862018772237913366631859,38133366589275718217158620500137397,334986226591504507170974256626002564534,416363076617914997764791393537212502624982666956253239169484690871,4555904682500627811459051951544,30830976061325863755319075577107899,30830976061325863755319076650915262,37321971173552990790660860997408191,2693952182760441666778899551682,329668097554835392831448998308226799044,30506011848044368562085525836174789,4199313873395037688543783949768,218009618434841479800169116966624728522,44542092968426389558421815418262988,37322020676646714446683558369596878,30830530399284353119650679734310352,28558900526089675608296528441284051,30506011848043777671793419247850964,2373977959347879584934389398718513078212055,233954513109726621992815307437795218904,26611551472501694331934218119288281,4476666848432088471460024292826,289791501119667565905134825842042082779,253903155380969617994779963607809234396,249905249059177049409469909313231001054,84044997826681856538151039407935639937595235472866,5031294213457524220588436395491,3486193907448872446047302981092,220668398984575424452448907742681634277,30506011845625926320801133582652903,110356576607101797108096338200095887757124739274218,24015571422417713554258430401975789,43649904659370430398951157337265646,33833218411203021913760687714833903,30506011848043777960030392468936177,180786690877146625427060612515202602482,1644360053834124834132871930343372253206003,180786690887057403723516010550748517876,44217812128272677170821680373274102,281815158995077412869076046160164296183,4199373112531194322840518399482,43486615319706200879726026239841787,43974185499524142786551292382254588,43649666945865716059768136361678333,45272259714157849693683916464559614,44623222606840996240117604423407103]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 47708650500476668915655458236155590705607737550028713112408297079246121987266138483261943126890223293168568103685400752630638778332970300865893661933262029419289285269006131981394832296672854859852295501994118748094614891745111086712287757442801016156741881125827023383886928982699379561210273818355816182244071934178607807163822873328212684669894851404652844108205074981213764820698358220737406579576121057452339723565196880525361631867303850159171629740478225896489885677636943050050473248387727683656600530599547236774333142996839637284670498689496975560601688761067727269389333438428215289667702118416760721520644396915167395540475036808596346818237951290588080302155622755545204942131640819302585822386373725957712101992754481556682975235692058275119296815440228831543544650167622916298465903737210717604427054503228495996835720698936285857139272619023645389320336725343570274633148155871643807891102710020339097823099125059862767552732905832914028346509261825371498061755010698637086027414821495784436613237651288981701274545279396871332418411206821903425076124434758494371720548899802123856372537971680862645250861387445901820975518317406847928508540017001787608128202534380963622612977454778977567959210028168214696917449790944947741704280592184587203668264374953117957328518813647564114582200511908965484161283385555281526605923260218884748815490736933874442008577709215718626369248414548309363070341777931236162563302506717653795142932887097729611095235118154447690894178015615776091025424769432662588920563946554531393824487408362992862192876646757805840079823945811249001606791794376547865122715319338391310379615340385417075135318361931568704041278188534252733800223681142426338665162537002094895471014190591836260936263618565723335489854261519332132052556702146847906655319011522127865461520132378356106981925451267009162665979916386793939333524986331226906827396010114113376136071981491390749826179349555536942240732755307497958983406136810098220039586980631549530684937872785546903612480937862958826948419055618636965793946934150975303858229522838197800741485847402648133855475717475794650429801551498886897337090000368838262896156458197952628344376303805224254554098351624149422168565816179460678978341533593664205705849536513628151617993151590865546575884214046135292062348072389966363879338640018003435831338596443779454692018732948794791024372915426056946364924732710784936133678241906250316001705014639970700367419923535797285967502362019964154012388154489556077002796796970909679099003913925310340768514052474156760384056815335681612206589895630675453759481468252982704199530301376258603231320127378163879949662026320448225401112271781819096555623338975244002588930631093724698419046827715056247534127165320286675265667622123214989941301159085018130761345787377340571289703426952394928977650507773866712471486474730470663031564782744510538050829601144896802686024225134815341607977309292189666612443406026666079642805026416637340837269672790835881059573173397632915826005913497915684549578549082659502854318531657718595759761332496364402941178166849556217691424577628970316573546626506849164758224479138360329157)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [44461201043516497215909047388706304,44785719597174923942692203409282561,44461359499843887198057040104986115,45110475893359959425771834543511045,45434994447018386152554990564087302,138791065095,138791327240,138791982601,138793686538,139867362827,139865789964,145237448205,145237972496,145238627857,145239283218,145239807507,43893055861109536104855503377110548,43893293574614250444038524352697877,146312369686,44217574414767962831638659397686808,142011307545,142012093978,142013208091,143087670812,144158791198,144159577631,144160364064,147384473121,147385390626,147386504739,147384997413,147386045990,147385914919,147387487784,147384342058,147386373675,147387094572,148461098541,148458739246,148459787823,148461033008,44866611522084816285204971438839346,44867086978116139380684467528078899,149531956788,149531694645,149534316086,149533398584,150607009337,150605698618,150606616123,150606222908,150605960765,150605174335,150605567552,150606943809,45515648629401669738771283479991874,45515886342906384077954304455579203,44542112777886345611356556604085828,45191149885203199064922868645238341,45515668438861625791706024665814598,43893095480028267547037878207059527,44866651141003547727387346268788296,43893333193531506056603218662594121,43812342201985809133755960339600970,44461379309302662587322272380753483,44218069680258061298283212308616783,162185288936490540856786329507153974864,413071664370984889262670488379850121305285653974694755045524739665,34401264526974030852492955592595026,25963197756440607443559670334101075,4001278525810229389858139903572,26936753373896771997326899487872597,37159692081219635016118158491752022,309729758638744421959111174731772565079,309729758638744421663963269552419739224,5031294213900534324130001360473,30830976061325863755319075576125018,2931508511770125558515583161947,37159692081219339868212979138926172,4555910727129671834804542805597,3169281252668908119266956416606,3169281252668872081673844430431,4437086614293784211702045218400,4437086614293820249297304688225,30830500683885788332523516058834530,3486193907448908483642562451043,3723878398533908730527935632996,3723878398533872701730916669029,3723878398533908756916214699622,5070913132336810622118589896295,3723869935610413541557664487016,3723878398533908756920510715498,3486156430305742534773857850987,3486193907448908483642564023916,3486193907448908474844321945197,3486193907448908483640414967406,4417277155518394959670354581103,4753961791930654664802058638961,4753999269073784576075503769202,4516285764802221305012859180659,4516285765982939033117443495540,4516285765982939033116906624629,3941811461496542637806823085686,3307908780684068547398021355127,3307908780684086572792720856697,4991683760158784831759117457018,4991683760158820860556136420987,3723878398533908756920509666940,2931567749578026538715247285885,3248480404358026903089242707582,3248480404358026903088705836671,5031297842006212819711761979008,3882421773157893877671758272129,4991675297235325671585865275010,4991683760158820886948710454915,4991683760158820886944415487620,4991683760158820886948711503493,4516285765982812925730270484102,4516285765982939033117445461639,4575694797429831507103957063304,4516266421989107470946063881865,3288099321908733349558586054282,3288099321908679299764377228939,4555904681762703998716461061773,4555904683533645479585176229518,215350837716757361802056450171237144207,4753999269073820613670764811920,4575714142308998702819847902865,4753999269073820613668615755410,4199315081582879438439014733459,4199373110022220940639400629908,4199373111202938668743985862293,4952064843050818288247933376150,4120135278462438794664872515223,4971874301383395579727426819737,4734189810298395324043813131930,4833217761362263787724288038555,4437086614293820240499064182428,4437086614293820249297305212573,4437086614293820249295157204638,3169281252668908119269104424607,3307908780684086572791647114912,3307908780684086572792722691745,4555904683533591429792578016930,4555904683533645479586786842275,2931567749577900431328611145381,2931567749578026538715784156839,2931567748397308810611199841960,3248480404358026903089244673705,3248480403177309174984658392747,3486192702064917763363886339757,34400878289681773813847194585011886,24014927634359034497631122274653871,3486193907448908468247252178608,281816538684205374286563181400411248305,220665883688486002845391156710414390962,34401432955729768767786889899153075,34400789156790314666822143133882037,305742966938750860027394045238614333110,25962722379003041012127721604519607,4555904684271605314527447881400,4199373111055364716153771660985,41216391921713714539212265485670074,24015403004544226530929624579446459,34401264525766285732600836907079356,26936277996459205673996728802875069,30506011848043778176238358955202238,40891843652658051479112226904381119,40891873368057206489992163032307392,40891873368057206489992155247580865,28558900523671823896985485186176706,30506001937269170889557269914818243,25962752096817538851015082238056133,28558890615315806443588754417817286,30506011848043777960030392737830602,30506011848044368562144912617510604,35374939035030261663501614721930960,34401274451047560024702330778982097,30506011848043778176203183173146322,36997412994932974555177245632370387,38944771949623418457329287430149844,3486306342124979222029353883349,36997412994933269703086823033673430,24015403025096113002293316307949274,372202987712335879953086845153663129307,3308021213146746178520291153629,108163253709872121097190598311940256327146248869600,26936753373896771997313699174061794,30830976061325863755319075576911588,359572481838628352907392330193072396007,108679582387246384565439311781967595399858722047480149096109803,91714892801540740355956259979051239932860737853167,30506011840787713996911619969029872,37321812696675042520708286523021044,6155202574516585540812355049533258839207030161288077088503,36997244631460116396829827500611320,37321812696675042628810070742701818,372203474579307724337596985681841821436,5934544170181094982165381018139906357920432018729724385021,38944762012251852933385782236813054,253903155390880393487528392234463106816,2308634438761130556122412227288299329328898,38944762046103104066194100110497539,212690516020761455292052988652118087429,26611719851690145441419647567271687,36348613544294680244246560344676104,30506011848043777960030392469329674,2983763960869636727382828469297625650796299,329669314529127012119036443856387708686,1436853423636523942230274209226442513237515163789596431,28558900526089675608278936253896464,28558900526089675608276736693770001,364228999129663235844817212244012668691,28558900526093217473239471461766937,38944762046103104012139907586725658,37240900967143111301280301044537115,10125621908139062083067630774861919879709693728,10259399148764875065692265552726518547069114145,25962752021863695313050305719441187,28558900489820129916229604101592871,28558900489821163060016115469489961,34401264526975211570229864594413354,26936109645077081523396694264649515,26936109651121710621469840138180396,26611383109028836191610010159290159,37970849813664483122722174388541232,22068687921332918247471179847046962,4516285765982939033100798367539,4516285765982921018718397142841,41216391921715633288841700593538875,37322139533397595678552304642299709,34401432944849288871359028661458751,34238985495089327422093531833014080,37159860451945310204367207345002306,366885183194205914126007423695959201604,3308045391662886267324285261637,221990000596272916234886397713218574150,34401264526974473646414915732412231,28558900526089675518206942095873864,38944732330706457938591391767598921,36997581374121130480728698708563786,212690516010896621932289288684243523403,372204042546194121397460360335843202893,25962752021863400093087530986477390,253903155390880391863926667978708064079,28558900526093807769038834514270034,4991680133381362016668612302676,37322139518890485843187749662103382,34401264547527393225536329593558871,760351718247268165943884143597198641797395445489178458,36997412994932236667391094057834332,4753999269073712500858944395102,36997412994933269703086823031707487,1644360053834124851057981014944960557258592,40891873368057206490011954241607523,7405832655303098032860191660972618321080153553078332102500,7405832655303098032860191661111268814701209764465127921509,4991683760158820886940388956007,41216391921715633288755936536467304,37321971167507623768772758745552745,2931567749430452586125570873195,196739779833653141571135832632496232301,5934523216631897545211412101720762143260371225060806596463,2989173914187923590340669918695144439781232,36348613616830967308897256181634930,30506011845625926573037906215737204,4437086614293784211702042040181,36348613544294680244259755021211510,41216391921714895419063365491627895,30506011848043777833923005833189240,4516285765835455165716335204218,41216391921713714629284258033080187,41216391921714895220887385137387389,5934523215901101945365203602719188686198484578069524354942,212690516020836418285482280756957943679,36348613544294532688325962169227137,2439425823195878592472441344927449115694981,329669314529129426429441249515931178887,108163253709872121097190618865302575331717933471625,2931567749430542671314674816906,281815158925738261787975545995378300811,2931530272730134617810258925454,337644682622688423272516633379289798544,27098388734991847698855393933858706,40242836246231619401088478442166166,2931567750906282192812317611927,3248480404210543035688134416280,24015403015424558925480083706877850,180786690857339584945564070951157766043,22068687851214777970012093631698844,3248480403915305045320213469086,1742442458415276322546730454003616658528163,40891873363216485354801648857946020,329669314529122175530854708355058374566,38944762012251852897356984680978344,88431287059663199561875624992787363496949429114793,25962128096456822748526503732975530,25962128096456232452716146101065643,40891873363220765053538114991789996,5031294213900534264751002130349,7405832655303098032860191580090586048660726147649689098158,329669314529127008725411999445253887919,3049094187148236516265884678856758157973424,253903155380974455616898176337311635377,30830520495764334128664042811561906,30831689113579566440878774853441459,40891843652659379770786331343198132,329669071219445975590504187168913102774,40891804034950016725963358953183159,329669314647975300667699457731209992120,329669071219445975590522201567422584761,110356576607101798487468609130603525259917163534266,92816148832583733570785122053960283383422613133243,3723877189607836898926196955068,3248480404358008888690196355006,88431287059663199562113333663126607758584455468991,36348613544294680208219958858782657,4437086614293658086717048526788,265862476172014912385984982352971143110,156864157617870762744337563727712851911,19148842992262549350840910433327049,364888825666702642486256757220022261707,271182714529760371142857923549102610381,271182714529760371142984030935738750927,1030085803425866628615685380050,9991920881458518703523406581736140438629881811,85507971509219776392542182685097958881253405595604,2337505251030925999026462627799,28558593474646053191757860645672921,40891873363221060147329729265702875,271182714559505990934475874395163989981,41297402677987046171928926058321887,40891873363220765035455546491967456,26449272401930184010181749831210977,3486192698523052831418128275427,28558890586300848794961913619978212,28558890586300848794961922478348261,289791500574969112473386983034631886823,289791500535351403996074101564446775273,180791640716103037802978328794078910443,26611551483382321910427464744835052,615378959296248039395661807,34401432955729768821830085965387760,329669314608361218967827416766899296242,252563623901301425182015823323668027379,337644682622696886934710375181049501684,36348613544294975266037752501409781,25962128096455789640779783964760055,36997502145959058812132676432304120,40891873363220765341772897511544825,110286520431518894177185045504494482933579164513816785898280957,372864761796469047827527525084565182463]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 41522415672009370554530706951883683220959435400325435166341110454535495770724100741140508092480069809279983560836882855980864854656009007533126188199971401793118264115231990467236267322421727872090238174804134087180966397059262090272240318908441283997048512779955691827960408124206538976628917263487032477387178385707666011615014824988344387644320701834638568659717464676473613387907196393376496637669882713336223553027956530909983132970538205434781014004057018120758830738656184458666143414650947733014267735857134653678810965403351894657732349760427957265393642548077137720312235138960413880718656871347906158956954824792049864871718380821472777479445584937465929084443428990400422769616772280718943258565323480933725342532156794899459520272890408538260328282356015593064817815568986958942468434920753619877797845478556553800897116102028616697262247500527924321586017986052088725461135586714141989359133239195952670228178012432289650778705730355670645090610450900343771151520846691667766459976117791972503070966595559476152470766025934049444130197844742011914939103384710977254582967973081828617462467535053651242707768683462817247857720296675642803080189991420579943628314410641513797515873877721846603012147442525086571349861796098477370189750803642857820947313395754908463204187978666337164712130808017157514536571718607255851227231014396489433369714445727213955131570197016086364608005020410993421296901995171103476029861818802441755238375089253352227194395430635608953701540316037724023642347443967515387969910994389168816035903934832908467192038337284529726053877355152334894474678494612792020105267587613354745169805863735289263153848145263990554269582818445345807365939821681076909110693737417634195825965432381315440447192880628334146923240190690754962060176542029361012284359063541296765022536685280854032920032590922305598478361022084721087198957943799042627518511920914471518089016066860705830771173455603169166166460699503719799057912586672907425583410233755358027841487055976672405098283139992967914712720948090074488970390961404371990633600725139445289045733104701143252886173241954149643280800308448185245557786958804470472671327660033695063573657787059441110172510913858183324877028878724481278839769066052491738109822302080517638514240601072508113339108692315637955063892952938993147732063185759375425268209362316235070784361285908725626845348322453823350926344750035846294584185910809152771478035239153299327899192508002756932031791678904281557596108977287277366494973447316213107958785039600475663748926324800949650108836346624614461325132837803409260280348287500511238413897755359447994558985509944101223837884057994414634211938873822781816250540326245783482485707886702865011677339221252234288005795570559904945822735593978717838062218498501933912667606583477297750134908085197722613296065373320361829208642008583219665044381083916319110720156186149249126631465231539864858266542499866515238041355686128462961506911224095565873336892852605472406710239702296799013968041394452739762987720727316148222195283714293885469577474676858941503522129333878519278375642327492070214513707662728871181867436902185122212561610737877137754322686373484176873822975939318974381954015010788625044344871066376502656432583627969300456681183929758605194147198172836055145015700586485092422874063838791051679130257659008820433255665140818278555327634810742580063670258979460753856359991545268729374392727115259636001315070752102078541967142619094341844882919672896822048680564874863564482519355205645423450490265707125709109601952145875697068527933736439078426773601650923649634696067504307326710584078982780107700390469915317618097648521365437623920671386372031911455685969065866542597067472441952528122930965380974683770687341033565875518623868675057183053809862518003618025825840557593561856042476439177762551583196829218706401916274005671572360239589024461297097899204556719217128248036576965687078899459534799405750257782425297685379107913966613879351834996668385650252638320731641946166627811004098049634050873097893640512309597218256868843932734759221451623313678251611197840556955971277254972987315480756336254313526946318981651388244554350440619666220748855438702518226672314337313917070115759523133309960872225260825642967683614585153447003661516019245831490687264563347882527622852716588299642551944993541179973249986713721498418823524221289480250648098079263675637697134448199611335696887383335388210)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [25962752096817538851017280993007626,200727545634048443732645679314963470349,7400923369115981050262534844500032091759692650620798788935593358891027,148885219146673329360382239084967925780,36348613544293647100473241506715669,36997502145959059028320866741262358,25962752096817538850997489246410776,329668097554835392536229035534836045850,30506011840789780536655439535544347,30506011845625926573000522282571804,34401353679210074144911539691100199,5715906953953554294455848865191881101574859230505790150402963722049580,24014917728420868575359661779753010,4199335634355046747838459713588,281815159054502161532197105640876185656,3723877189608053087101741963322,24016086405474498940258565040117820,372203474579310141894088338353777875006,2700651024622628291533423876722973665040447,271180037271499730046202059479529035842,291120891097433160043116065561255811139,36348613616830967308897254302586948,26936109645077081469344695127152714,366884615009415469799334831305714669646,3723878398533908730527935535184,289791500624483086086589599843102627922,30506011848043778176200975827376211,35375028196935940409237765856303196,30505942512518736502702754286442593,329669314529129430709572300759698511970,44461557635541760560065977710483555,37808808427581106160151766300727399,3288119872614595078127415236716,85173405657670801068590528758367931139139952064577126544283761,24989711416483701102559725712349299,4991680133381109777697224824951,3169280052597579692217973643386,41216391921714895004714603023603837,329669314529122172874523561740882942083,25962752096817538760938691644266631,4555904683533627465186666748041,372864193641412137723679599581704329355,3723877190198438993646545803409,364226159017851685929270266100464588947,3307908780684068547398826662039,30830520495764333570149508827224217,281815159004973679185611412434631170204,6204293319849893417429793817512894948761965077322581776541,34401432944848993723449451261204638,413071665327232167900784751913473271559840805666805331450218518688,36997502145959058920225662143010978,1393964077189935845054017558618799544211623,40242836246227044608562604036069544,4199393671353677495840957208747,2693930422095688636439908980910,162184233775764140360870569237741705397,25962752021862366931282220647487671,30506011840789780320504644432992440,281815159173344404860799690075618580665,4437082995780556760637812775100,2931567749135250637747737106621,28558900526089675482178146687523006,36348613544294680064089377620138176,30506011848043777960030392468412610,28558900526089675608296528709916867,3723877190198438969444136556742,28558890620151509686007478711490759,30506011845625926320768148233296072,38944762012252443193167342312888521,31885869375747747213878730615789770,37971087498152026168042080826955982,36348465030176330186136438178617551,3723877189607710771739761481936,2931588303825807262225699215569,24015403025095965428340726094665939,40242836246231619959596413208762581,249905249059177049409469909313231001814,233954513109758058639134019448673933528,364228999129653564438260295210615019740,253903155380969617994779963605929924831,36348613544294975410161736666749153,4437086614293820249295156975843,26286993318060046896767398479763684,3724005335744968292979558848741,28558890615315806281448172446292198,30506011848043778176238367545792743,253903155390880393487528392241174223080,253903155390880393487528398838243989737,329669314529122176121204561909292472557,40891873363218994328232227413596399,4991683760158820860555331115249,3486192702655213573723934169330,38944762031595994230822947792099571,3142353079578882588599792645624789783940044808060379603677013560044333899482503415,34400957517844730800042557158234363,34401264523347696187571032771795200,40891873368057206489992154441357569,3169277634155644630609611987204,40242836246230291289558373325347077,289792230989302851790598324310127548678,34401353679210074289035525202155783,271179956122054274515680266722927712520,34400759437766595860423767918647564,196734181581587359190634474882099353869,3169243775968373949579543353617,4199373110760162767775937894675,24015403025097441311990608369850644,329669314529127012267511116365095770390,4991680133381109799686920509720,112497825749077833014159028712106342599877551807005324033399066,25962742190879372838667234101860635,2700651024622628283070057119235482987174173,38944762012252443103079945596606750,40891873363221060651772470755105056,829421885018197189747188922314487992687526069657001245247674259749,34401353716686922271041619294886182,5934544171277087389336879445195916705476480165948330449191,281815159173343196230200044816904395049,2983740693862845586947964260013600383015210,3248500955949368384789242485036,271180036964461581655187122689432394029,329669071140206931710737561194981759281,30506011840787713996911622384949554,40891873368057206652088755677862198,40242806545342525758679089252145467,40242766921589419978316412020595005,5934523216631897545202769847821143912822148911253030541630,271180036974392908297564157524103141695,33103021987555305858152680596969793,271179956003212031039557772898600753474,40242806545342525866765486751488324,212690516010925636151978058582066207045,3486156430010504537808870349126,34401264547527393171484336630307143,30506011848043777960030401059363144,40567305290751988882081101416896841,30506001937267399876005604162312522,180786691055414826935007816193742739787,1652315302386369409831371695187328361874102111074621774,30506011848043777960023795399170383,36348465030176330186129841108851028,136649414997,37321971167507623768772767603923286,5397724465529006885500142131543,1436889230426796463632891239348912034877925350083238235,28558900526089675608296530587425116,36997581374122901314107782398744926,4516285765982884989921915050336,37971087498152025915734948577941858,4753995645838190642141626112357,37321971152999628327417926403070310,271182714549567408672370972777689913704,133426354537,303082807254484881893733984622384093546,4536115777825355249546074102123,37159692092101738334143883918809453,37808808427581106196180563319691630,19148456740462739592814643741038959,36672854840491326993900825301064048,26936753379942138965160792841165170,4199325962653197797241613719923,4199373111055454801342875605364,4437086614293694133112160033141,25963197755239945819331059543710070,4437086614293658086721343986039,3169281252668745956693143198072,40242806535670677038394628600502649,4437082994599965161911707769210,36672854840491326993900826643241339,3723877189608053087104158898556,41216362206318249093302270859581821,25962752096817538851015081432750462,5476886125610784634690838174079,5556111869978225804651614345601,5516497788721093635854842370434,5358072899601013922925197597061,5397713584015876623325587446150,3486193907448746321066601748871,24015403015424558907461287150885257,4991680133381109799695511460234,3248480405686318590380841638283,10437984803371554735417746909729934941390215564,34401264537855839076652308011030925,34401264547528721337057643718285710,4516296646167723597784045885839,4199313872657059819408840694160,36348613544294975211994556972964241,37322139526144040796913117822327187,2693952182761000181303219722644,4991683760158784763576779053462,40242766921589124632237455900678551,3723877189607836898917606005144,3723877190198438934259764468121,24015571384941455814010702051973531,34401432944849288853340232105466268,26611719832346299201820073306659229,28558900526089675536219141582100894,19798008903380192975681924988672415,10259578825830626402348473134475019734632470944,180786690877146625427060645501893745059,181245115454917082018488752111769658049402578049444,19983776343622017019636671540078572498660530598,204986711719025758528222473478416549060865996462504,1484759985806680734566151157740958848232116860325632425,168093117077052328071880808247320090990790454647210,201698645310836109598556115135171973215076668250539,760351718247338957970025179200175754913277249067784622,1643327064997196478836894500729042973174178612033198511,904032306555553959089378864881746533872071292051986866,904032306555553959089378864863612351303845885512194483,904032306555553959089378686600246694100966922827078068,13731926382360396385415947527518626607452636124319827106230,64492231501395098442167,62721344070318981487032,37159692092101738298115086899845561,26773830569670458164952863059581370,44461359499843887198057044671306171,150883524122283533243702548859871402428,3169280052007283877461758482877,5546251880586926886283386460606,4199335635830786269336103492031,10125594672256211347094341081024692541559773632,3723877189608053071708310247873,91714892801540740355956259979051239862490114398658,10794834846150292915268020629002363706244438467,751366040181198361233567988748171905341772066311477700,110286520431518895649034228607515610245922055599810004455627205,14274088619337862673033919497624092194050939334,2047372673828326108799360798565742073092551,28558890586300848794970709713000904,38944762041267400859782167568882122,3169280043742926342063968491987,2221506863867792269269239825649769678379476,135573314005,25962128096456084878763556424653271,108679582387248942639363106292808206479808244286160801813338587,5031294213900246060768500816349,44542201954304300019425623144569310,37340191655671083145695,38944613459447138651717396495079906,34401264581377316174745946485430755,101209905636,696981374021534851088436015905430244170214,112699796904246073734558489414136740426272603405323899681479143,102823139816,28558900523671824005096068721678825,36348465030176330114072247071152618,329669314529127011234061102679575763436,24130462662916104515560362516477443636002920941,43893184654028370315877685861259758,25962752021863399894898354881599983,4753995644657599039016400853489,35569376273392911096306,13266646359506584293234476151115174969155659321626912725491,4753990808954320580500775770612,271180036964461581656322210144965106166,2221506864029813853147691788967612498319863,3179184781248341409571515668985,281811021314186371730580589602096257530,38944762046105465411571717782903292,337644682622694464507413823329137170942,289786876145961771415217476801295686143]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 421823732530998968849405178899623985792827373095390652455929482184459319597163347459647549258923980890789984915517619464178438654882644474102488461820484261545593990508515736114811890276342425033241638311634117247814407870579241862890019342683285863419597753680702987907537024699379978324290296342174047845410568431002097796759906522698360933394759121673568404392803184585403622086310630090770247411109229452611714534346783698660501755696277858247713820576568017750862564433745310863168681833538286753088169462346228237893474100977553684433606036471926754163520600030962553808664910707487874550216047933421575161234259273657909342859302196717848868650377131839601752038686341320499678968764379067578484261886472685892670368016411059454989180244968277110766328578629577666527290158112985078378516033943319668563483626864206514177376286220748710853606668792377928250548021331017860376220857117092208118762558525905662373974499501970904882581867978629205899609987389029326251557234418936838919780449991029547644843918261850833174530916394881296738638301584154639904791943216320492550563001438355609578868745852634126944835546894695848421194276276089973508233221453415672766636480590223361096536325406772850177378185880346721741444011075681218739635895949458102708595620437422995588507397215622562533617722515872836788963393366274988656526140291655061981659989886346085743212237632305958009186729933267261598264835543579975897200237104875102163195226988873552974563632884966618833732519712925661230563089657424683687076707871480139533220065716183045391161238602210715749836120514097828041914535396225534114208829546745630419514135657687056383744254521624303166360857489797974344551079540950240674593588426566729767121761150350741733501134788405135294663031965273027560767250389714060617455127737238456979802248837197445098136630807628012066157857855251792447907956160409341344247673511857328478452735234610577328703290437950607461920359669655745088419990129393178062070310405961524190963567878884743470969201703202656109865703666596187705754005741501758138846332793267966518294345638314467921538737496226936668241431167918143476664900413303192799569769455973238005792946940625971685597423372990848302806177231276571307184885038663282576403489221707513999159496985207144282708917312154819682147959991581980914235354046991074238063173086642099810737921787443315912795721489737881831332076666597438902700339173280725445538270327455968923621278681584962186577524343841363649639868517613435518373228241571918101515822808243524558875076079744779159186634197893900064556545073359362597725940535821813977717309017169116052530575257897295057219986064915289931175983918228984630380884804546492112963037283621995713283094546086339647913644865471554079339568699185759692598243642229680518945918032217620126011749331582993491420702970121135364400580566412304193573221679830840901166915902206978151684301371180380540643669617842127426476393440422992302115120294544231980682510526105698656939312563997319307079075450976107492767904317449962263062106061953964066722782400808434413952681737569944816833170622843339317317941969137561504493530873615007556666268620748704855604805311161861103978465853275507150740691747185207270338916633176010587539817157114685427142645762773192040231087966765884995024534115578622272023775378737758311223560597878225507920258731432181761600757709330571469401624936481621635844233065742838086118933051349131545925617812158088431810080748931802987407121275712119834211473336582924488066577994229403360582789687133724263643293553163640144698527832484521565563649121777473080415955424407490331272508536747669004269725271572338172156293198297096674856613226328399175970421103418453988729097620564947753108898409715126758813042611403492850070559852702736299544947215911958032056331092987083113517569518757135993273375270895463171985968917165468221487358459119811162825549476742061578010023344476207447134363365064340880212906690189039834022490356952441391176924140150147640647286559851165091828577383464331008712459635841795208593400663779327925131701722364453543476216504664758790590984410562464522713084233034237926930530025404810246868878621553581178420353410)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [102822353408,31436873228929464900098,5709671415984413500140647096613392092544670211,1644360053834293268940765503536097023957511,2945625746589948840991686365456465864006152,25532906195880575080969,40891873368057206489985558176897546,329669071219445976476470443409854175755,36348583891762914426227926929807885,319035490681676629395759824617163299342,30846685513757909162511,35569088038618712873489,33208120996354283117074,32617789144004418968083,37340191668865222679060,33208120860014841272853,37340263730857307118102,33208120983160143583767,35569592367010187680280,37340479798086304635417,35569087902279271029274,35569088025424573340187,33207904783989750733340,32322425044052719802911,37159692092101738279995128829876768,34683608285487542409761,25532834120694351108642,25533122368662688864803,29665913599521821661734,33798056470364287506983,337644439194159096572025925095593187880,319035490681676628510045789747369581098,2700641055169211538070950495338547666065964,38944732330706457668276424519817777,337644682622688421649203181259380595251,303084186616800300898057299273850657332,36997412993724048717539388296895029,366885183194182940403309992635133434422,329669314529129421410845856792834578999,2700651024622568861944482072042191928793656,2700651024622628261305703017232061942045241,2700641055169211530817395577650772617828922,19148843016443869053687161038674491,303083537579696611559932339797715687996,1481023850501630978185743650274614725319229,45434895405768104620070319380077119,337644682622688419878315750183263640128,2700651024622568840183817318978866784082498,2548202530643225197354451471632005702720067,22123733193708570964241803674649159920400308804,329669314529091945006090111626037008965,303084186616814806974820963500683795016,41216362200270815513598770016787017,319034273459790959834652666715211143754,38944692706953794195363376463977036,36997412994931203487450418257697357,319035490681695972651595413098894826062,303083537579692983010721373705619479119,329668746621658110020739245842059762256,39593719901079664444592429204675155,337644682622688423272246417401647569492,908408510449643334136139104302980209035766980789348142884040841813,28558900523675365833977211120032345,5709649635920062280498360201058381828137949787,34401264526974473574346326309706333,36348613616830967416990247798217310,34400759436557670040780546878184031,30506011848043778176238358954809953,2700641054682186082098605347102739718052450,3724019843740301385481531464291,26936278024267008336379222115621476,253903155390880393487528392232583797349,212690516010925636151815924593944468070,3169272794910591327533938547304,1643315738047225945515640153126960071086684966662806121,116933333969616434252208668891460359412122296523370,3486308759976618446889656785515,271179956122074826550266030353585805932,271179956122054274811332581657615800941,2689760659490863553443295628137639561337454,904032306555553959089378854978226219589029092858796655,2700651024622568802706673684664435073456753,11329720546860989221661848876446249963960146548,40242806535668758018520627474340470,303082807244581361578370069700687796857,28558900526089675536219130575755899,36348465030176330060011458282920573,38944762046103104012139896580643454,4437082992238781898485578635903,303082807244580152652856706443244051073,329669071140206931710863664183571389058,9817409272856838612226288759904899,25962742186043669650285107191519876,271179793743933992605226861512062933637,3724019843887875384255261186694,81963746943000833152497434319157708075148220962056636469975688,303082807254483672966833501668752595595,303082807254483672966833497270706084492,12359349148265372008060918864127908967869342491816001706640,33103358707245695955364507380619921,4991683760158784831759117425299,25962742118342052648240021454494357,41216362206315444395499133776534167,3169280052597579674625787304601,18418339508705483100053110328531613,11062487347334487942603347811156493484757686942,757360023860510168089579859809052980194415648904419999,1043088755346391191489336145575997575498300672936245831458367462696687858646457566174938503844,2373964665282911193225364101751031268514470,17850580627670784019371763130014375,2337482280554747354984036801192,2337496788550026446072191752873,2337496787664582730534133275306,2337496788550134532463248644779,168164624139949414139414454985749535404,2337502833917084354158994758317,2387005926754846318955273493166,2337488326069397230059025701551,17850580620416196084015860346886832,20528027062451702244878707438754481,20527908220208668718135265504893618,20527967641331439860103998721333939,2337496788402452493482515339956,167352598515650383520173945803895060270851409156789,19148773691802555110586853605612214,38944762012252443301271327436413623,11083714219521195158409661097672291418471925804463238519482,88431287059663199562053905286800548102070016776892,421300192867089358820026939442735044227398416965033676640900192961,3451291179967637419100350554684566004725150501649156795913636483275463,92815390520116748962412667223870686440741725149900,4922313169478949761892550810318,19148773691795766096273781121718992,298429941084437560161376266220387015381,20122537347257945199905438701460183,921533980346104919433972309404026715353520756485741682867797859037,13658306728175888440451684103284810846951407529731690175198,40891873363220765215667701577128671,92816148838031574836047961670136702106548391320288,329669314529127012709926804134576003809,36429624379151879446610879682550500,18256278336133659118347871094151910,1676351158447707021379429871965142916111817388424501991,200237143482908529048974384255157272050238021540585,17850580627667980114272559278168811,146231956214627402597357637595424201453,337644682622659405658518898293504318190,1679253699004284626604915870267971656987377222189423347,5546274849882225553863759469300,11419353708376821648148335770136212436941380343,28484673504443902827258,30506011848044368562120718799248123,196735561092470088985931060166139615996,44866740315001141342709766756211454,7401176769384763697263766444526672762768237055365068545441563268455172,2940196514354526195087186641675912173165318,2373971310124390039708249346692825772104455,167353133733535149228704822766300546411685747464970,138853182630759479176638239588758405814068258970379,291120647708517916223070978194240379660,5934523216631897545207424093165297446475443219634330376973,30506011848043777960028201499138831,398258307931727567176948364730504633402876630637808046195861986064,24978152348558735113423779307128925251919518482,140912934930180958468654495019331001111,2941563158437869562961677032222,140912771720077915987149649561845799714,11419359170177009375143014542651196351712762660,319035490681676628510298094680595340069,1679253699004284625940139613098684507172082114038962982,281815159173344406336611280158658566959,150885228102207156482906656400770439985,204985953417470412298690804401400174058477997103929,1393964076459769102956566077935074203507515,170160007765086287672575442036093197117,25742260169479206296930497462216653679831044499975552363150549616251283586369664424789,34401264578959464535507890432219991,2297891170954439507351533886296,337644682622694465540305390667305687897,18256278336133068678422324312644443,1679244930395917617550144853392937194804968439681751903,1393934830847366773858646100395923018980195,1393961418003945892970163009980745885784933,282481720757956802662868950435412679528,2337496788401443546426616945513,36997412991305311526497230684724074,303083537579692983011009641465166535531,30506011848043778176170189234281325,10125594672256211376804902023873819139138755438,1393961418003945913521901943429441855789936,337644682622694466278175153615687752561,1487686276389514534842249716874403010519696007903157118,2700651024622568832930262401291091735845759,766329989535098797594815535810925010195856121616669570,364889393821759552590104682722883115908,7401176769384493957092832776606066115927261680019764987993671594515335,168165597626245850748294194696632769417,17201286002218911280770969779346314,38944762012251705233330202360159115,17363545279048421071257150572764046,112491818297709584037130106434107558729649916969038770103491472,38944762012251409959220845788896145,17363525407934428845555467163048877,119640661855513133598888466599236901847,17201266103293869729780190409169881,20121952985144014852780750177344476,6470808499706026521696419577833794035326921993251689174065705703283685,6470808500309314978007474048593357213552605275902819853179952938195949,238730696606605448505911700764935245883418509875426211303328845963214673032247821300341753,250674104576770247772148279194225260488361642074513183279266343755785975532508184993799167]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 30224864757725003147644906658046441824178351246762030346823899169387524071476615895924720722491711292091231047317119050483219567820453179976275106383130641395285115859553179759939996634655102807251561363155284415497249020043390169159777831935992511094718495875182749376480490663741583700617073635549932880029715196390157820086037324146191016064291005657804068180014958072859847587757309957058862983862373044863468668124771675968384530088218868801297540578338376087095982553544922877273838940437526368368764062994700247663604873168062634843796578971865898988163252804641040627834677496286207245141794908612905701246692174445121263068318669063984049106583929662394640362728165295925326440235927683817556240761058006501235559765085493811158778006990576912581484425908598713804505190537874686067368304534981418684435415386565906929425191918668693499478731111183863418610297131029918211434557109928876331956188448602417849132817815751279175436658018545346341382284221613384285536359198754138805289534378181477684018276141526801364047113620212187148305611921682473172649280308061496688035567158575014475074820429751942049352632978050765731110900795022638549665434482425872927031863159745081448538670738569251839895971233175760269188842144407127200231486822920196328225648662008610771662418417185162899465970927528549796565019653630124879955182751294994865792465824063886528610501524990133375705856148414381458001291525233361985304442481022507780571843728892959477649600691192386605538350771062536913113205266748842665076877460712917392186802705483066758487773976939167943517014879610617081180085691895720263331306262905798575989522078112912177017799799235516069900811142642230869650159375371617638624819448098290043951924165749772973010265706781212776139930300713124735128129922101114410262120213359607610223144087139789373801906489285840198074738090533908169307023039930391386170491180471670874514732678453520503274867675717257056172315696812983612251192705082197125691394762458905311403590264876822577535996914260301168812843993638649111852374175551434856800068701621362521637655975452836224657439498418774218278484475092545766597118425624916867049472346054873719376858830554475394589778834759977891988042803866404970188276543536095727919711402810326919482910889964059209986049732447153095229562003966209720820911662940449473374788473384396113458729965804135093959648065798526122217576477837848559981521921973313737381502527728310967880844827879248543161904748765885493114989948934358404701367265017288255875300520913289609206037592046439011052038135764486116445137065883481204627851348061980939290898860107948647045539671524228912768745418279174653688637908829527206945750376551705231761225064755621276423272851207145510522825535129081355976805064113976590178380647810923714650909257064716549080097664695872426832148787621899848656815871904901118121246196513902369488888655619468571838416651497733712956306553017647044807319259741016715068834828444562069496377777147885661115618617530555286026756546527553129003358538067535854540151643562822082704390775962848263048207005269190689483023632847821164358686730758540029077313138504916815695184042623752618533449293852742423974046613056596588857806565697659254586178132575717681740804465708891469028086627302324702015007953491307516475405714428808850912029232168108410780606032978635428413031247512802091375907387613483643525759991596217975375700638006330030619494135418576692342635764930526078083770726221437932051747719818314409553534983956204186093644720148776023140409665648535619990424321811291037250022258142279583669016205952423083523403743653196418460169846235455349596040590550890245949144508126368866241366136030396947185020036698510706852419050933148162283221129718105815674347894125048159317917656947248471400729205654674063917518392341174045641842)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [421299992171542176174130124064488070818450296730283092899244121140,19554154459808751045490203254070331,6470808497697525659752612387196115909194171968211856349532308200070252,339010099181149720020123656959663800208654837786456189634320309365,4050803381822042048363567357047,28272802091830200608572237516802210341353831429301123251953264295882104099,3723877190198438969452727541048,163707095725272496357966734084392388259893162188142,8544983082801533062410520739094396187730564961361847120627400492207299624136921057212058575150464,1644360053834124834132871930343372253207939,7405832655303098032860191580090586048660726147649689099653,1955681867451422182400974386810170824622178504600998195281286578977687056239905565173638274500,6277853105445857475259577857656606764516650426424602762699,6471140892631285042804653488922539465306373029454615917189506288688591,2661936218707031085419920042777977430608973553456261770107009190303085379380083146421495711291244081200427672277703501181885704871423]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1517820890793493279510111197106886229805450769171102635693065555256992284043634025504743854462986650700682790744510448902864520173318026596477219261872780616777127868978319310738461592411764187893384359892607525784129741070156880526387527114394351145963208727006949087051254747301220548499672588390367710939939523175102808901139954698345869129082595916907870506718784895036601738756020327046672596283231568451722568891556067480674555224565506870105435689465770135033877145260073697190824881268253430125087264188661471834605801843999478463966153002675140541755957375068370179522738888111044661025433361498147551167800853634437586682468263482001573756428910140595868105302278201062208089258570794984417276695984492678242576972994855061193394589077457254327386790275569041558256364588347891259290898913776027825877085962983871861999237394854986467179921957631812743990284455243357275167630073709704663552809952950423420198271549791299274508536741455246061462154612389416909488749238366964820583384237830590541726391963509502536033373916987514735134725760128212505219741470695629744716618165151383552240741566288440018402016486572983698079716674716098894188654432452452776991036406217088651297822033647206108417841469394389579481523707588634400488124131511348850968408710920943772965054609037142863458152690486961468177607600490478989395950941822773159962102409483378184839910518569603700977517607058089966219346176929268535798190731097888191875293920729624986455333409149282510394314177860386138536642041662054990871543393788581233437436147197307049789803460158078571502526553560743958601240536521481321750302399634717495890618896908561045671006649431724882417256495349059720310339421418344894587317660384359119900058191681892756426707668140839761651785345456985026396840978915100000314721484893384655072071680660698709430217636656970472556040166332322262481162388869675130539880678643906255895355590158522764320424304515810088031536127521544453800260007917328787304102511479120300633717424442949349965970228373019132135310652633236475697768963730470612064424466824717259121182324548001039252175114760367003196696831952057235982313241894931756625843315407347649529072806429903495986074118458365426669489478384022207278024671372337114395909138397750345314991534128843496078342583548297523865506977839756376878198026572775545809807597933576129283883347003278540139431885364710623383932125808218428037888317205115880583706195168721862449931223621414962300743955010097139245298544029497080231564724426417177431643175695844161228536291354908096447352874442102793988499988085220607287144703686511921665634622812066989721779583516454643216960702246607506472658467506793358432762710328872704315630077364759522501051523957518798698381362377051948450245629880222184061904459272888140912629371287696644314286551286753867261441480289325420340)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [38944762031595994212790944479878671,38944762012252443265240331392655064,1075147476746760331226419502355105159203029271812414967367321659489112475829178933651314517745131805843199,36672854840491326993900829864468224,1075147476746760331226419502364151968314402342824984445351594384452185389469899876347821554497687923040050,72151925796941501976124067758083727585668402098528883083464733358163781966260917347250055325718407818548118396914,74560943355702071446814116896970715052041214244911249052280519103902203520528933033762182610149101489411007291387,923227893961049284864905005725177065996420366849253850070539051007]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 61683358471605957521456476711617451942993903845893301644317165331547016210643118701586487803068325653698091368439267499477465357636554186915932798082948311139901480531024462717130564585662397120165472266493054568143384189284538292522490604869059431695442485160229445387001928456805857725870595713455346549311673846416342035814085255536725668571060372723880061272625908039203760493931061001850754946916329380992694680519293009213719449742042597029637318598684467570155305647178287420131380756338454281529187910571883376721249472471028413602967912855778754223624683334278833199171754765472901443847263098514154381403912514405007773697172165938274300907583299406135605552979330895244419137291549503116077797754610707501001045009872170317425699264316701469769162117974915097235054707142080413001904499405672787840314199538396846524404924448356851751605108252659805289429647654976436618911547275677174011464721281805070475019197721208750850511011175272652633377021896523746743397070244586845825226542865146929454662251825898944513962739434017185512308306429163858646683317990694691341238776175478940404063162098136707000745919464751482777585841465642388241527234418073500858803978893849335300276011204637497261918304529472316295280356843890146204506719226744066244319539591973070044655619215098861551920728691055909984807739947372046343260123289824559564172376958227679514827775254457974939414390136355005174664514539690920059319546586319585005112795880438613237634729990840376931178716105964071423075839466806994962929261114738020245100658041474446126452498242980404571825304444044375425288551720569575662014484772199180936813766643848077006810429858238899244193042570994337785402802395763269506982525495149361793140874989353617387465386461827051024092691338802000693064352202754431522123902723066585761187518051349752382530618862814227016853147196246178620765345697652652772143128044781698572663609174664584268143951342954866231836674483428238628605953303442249944568643920609818015111375624632473052358503509197830955205526074993628554596271691830870384281619042755287691054203549340092378758675436807530286306583429803748606217967213432157709613344919988187373135659758102775505880253321586345374996511184642479999227718990585548599545195870269230376432723023707004661485932393923480307751930603732504868890765223547088885461325781696558856091561514589301995603538535327849358369350842499849056530532928525064880916982515895286264316351554424016506786569427622358144661893848518000031690514068459163570388888730946829536770448934717998376227188812580261572052016967074613214141838513675245283793031735820557894356033117646621228365016419728610329291868521043092307499378468416576592940525032480920765910231407405571248591531173760017315516152562748835743479642589190293961143692441763069997913038861713570609435467425658404872274000381893849822769188446611591161658373678564800)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [290171714524713998687182860,271179956003212031039557772901821980687,904032306555553959089378854991526617250136243248046096,126335341539611286975273479072285619329497702269206661033496852799054563531415235602784273,2198832996892690588942999855127,92816550262334183804196178232813431728305295794201,2297891166231496493352251138074,149555026204089692279617155246125064220,36997254528935653899748888864333853,22123733199025726266934592086947026517969444894,652581316120282043378655858684080940340876841853755426,18256278311954552340278507449098277,37970849813664483375029323817426983,4753999269073784573876480516136,203533059726215383577941859745205918734008611086380,170160332283670170573570779131881922608,364228999129560476854984011798878462001,13462710013611495952268221746186056436558116823341902438451,303082807254483672967139746443413790774,2693930422687587763454357315639,337644439114893452634860950338421760057,329669071140211768447159828212205756474,303082807224773112024578889804405121083,319700104679563041374173174479945572432,200600065679593010927202167129755832017164993929297,1377628529330326676726787055228661432885332,1267729188228734577747379724375,416357853603323654432615708330114837339418146724316644457207930986,175755206905435242331559071911362527409238939639915,370207522650437814187655836135850778736,39025822326019093788656047695175795,14767377028224117865181180723208326,6277823170604035631597923543943517250144140228125677691015,253903155390880393044806519076834713751,202922755629625703625850382918335125163549027298371825240152051292452740199426810733764932,126335341702677311637991416558477713810998850940032321712599986762274103163583200642572646,30506011848043778176200983613022567,4199383994044162475220502618591,1305097952986920271863353293975010547155828300413772256,8478221253777267346896532395736625297329532201578112169924984432315780418417248511232735055028709,1236055111683270488197654453512067244204519,156867159731382988894083399462509191657,10142403206371864019307970293244395,170161630466852544761167127295084995052,9411632335020900025727687879401967,28272802091830200608584210138215225098059755985713574927015951535937528307,568963797081648120674520214617083366897447139699129949568679376265623150375947474215220446037461138776568,1393956766030479229647361610314123704803835,4697654129344748103899636199593908491597339585189322477851955880018395645084633992050982792924355519313977855]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 6976040404170424210910717819066378238125965648488455440810020743061288007648940744274228056148830827543053555210220617287531393997923247494575912883997801038505098251140319278772902350200034733910917000835172111247419810184226528488529619296223830676459927951479766515674265409336848226840296480119757207561826808961650077949872965638666289394572370452116856854584140978156724158497161629423342115490252272136690439215333146273578709476657659578919553787312844722481884294800086911928898696921021054306077878660425502478012043027727859504061137790970030332165900960347405577439959650939846528318896520572813501169159248059274828637491398262502279059938188885253397259910454544903090713892081794317819748600969742961899106455720921759398290396462311868283019986638653811580296956222773229864901411080937651422826478719281466289370837453574968551461919754539911713863771332484929335705834600264446366106536176816746173507600528348653097274177697449011222803068587613728805811600754772770845718657649637358744110008952471065967008061497990381395329810711586784161507311412537055621674261564618577368537033556961202244148344216935503841769254834798575805766554721324334751447131404493467225560646808459560491584905871537967571315783319055407388221634225105595722996690875805339381756499684998445357556906718112410084980177388628755575241611084635667587731993020880391742983687301443252040437530439154318500064491697396492363057728412105819114466132632950054398037402575320487830155314006922077394615199379469075329519012648579499109006862528168890245715814976943848361682974275395682633075179654738136490890150879132924612093999698046670017353224101796671399243308258866027460668572502002933258918171408389053056189482995682716750095008812413602587662693412059481895356002791672876215395418183534205656652530408357574246071193211786545886459376845052469711738819624960340021171089820988915389407078595463889469644206677131002085223550827208583443291699420194919428766942905980956344354320959987921304647539351843924199583211296036085384235315965741895556012830511354568875851965059338980748880186277849836013425985001134423891358936585188378431952364796748823987994511262617734897704948605791445984918020191773938115262852389078104233098196443803265989560683867713341595697508339699364659515392700914597296797555412759045684717414505081206955460548944568104606018407089291217734825403075970286975446931983188298101526647182328228629156314371282542342169585546662350879381765400119735053661593467443446118486388214845016937317284632924038513692010031216906769754527923633489001294813652355945381750486361802846366842696235225440820897571708260591268287774476338325802849980968893197780393192758330311031328889462021253599641592915627420104514937127691469689002030115302576091877283329117361901405809027826739103147707702978147220537256821212539082926621226957948723788687023188356855266220086416445880321745828303606079071748441955610050477786043738648019898522001757533248214506467888955215708070346637912441317)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [2314074303036024007701053567077950998290998,170160332283670170573570653771986641467,721435216864196919264669766391084944089572290748588605,253903155390880393487528376845863952964,20447055871897429745295456340288076,2700651024622568861944334498089602252382808,19554233685554594352275836454052442,160190229760514975438565619725319283426,167502281821450163809247602409959170789,160189256095889886306716023978275218166,271179956003210821818590253090073224012,15421794621538115001197242956071211492538568365720658004246185875574697689341839385421,33103031854804450847416890883318606,19554342647247642038417989949465424,2248360270018290800717692248922,941986672533550431836393777442716497486689,9233602981922743530892355866779400481337353068,110281812590240616138058299813334071296500913302383410148909939,2314074303035954681849928360645292072739702,3142363031565749947874079958778632167283914154435007186432292102102706996589994877,30506011848043777960023798083986303,111665537438054549007984188400857621377,3054503475446332511607580072293350515516290,33103031852386599208192030580417412,34401264525765105032823350836503429,116933333969616435631798770112363363417966483088262,11206245008523856228472698297823858834654186691216720634760,1377625206584697282745656124770646485476234,1154352777203310273735715086635880154145676,5716005690454050142784665338996168395790774466833440126076452998783891,1306799277502701634944726445852501304189846,34388352111407866848151,310727142806984033635148697,4763827823146768212953573991323,253903155390880391863800549596955648924,724429103592755469013293907850486674052994440163337117,1301387997877779336116382485652008050729886,1793601395615323627926813462220047222470872905443729901241953712668332379488232354,66263118932471215399846,108679582387248942639412106953644821618546970229630976435790759,1370957602964960963888927704211784861050093034778764200,136925088099204199456487437825173627818,159521964027565905987051476491411923884,18174940631905824673532203854996398,69453588510936909207452613467069435611592304209655389547260998319084759787623450005093467738358260667,13757021001957866378326100066307356415713804786144266265536,38182514079272366577532242260164553827045302116245685290911724291731849741176805088707886388063393953699923600352,69453655358323932248761896896619241928514348199341935246038182307915969313951111355869207110103966719]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 309280172369019010638494893574813209805713906662481997836128906751060131161726093466698255076408088515090869346081908267093674155447776705432486636415228373360461168174820008428793516642726651012791602175653633613964138935501534004135030299242570326586220289418681862490871720837104155861942136962706747218838807837077343757448021938803900976436683380305936588673637193060132424567301781434737354917694002153474472225792781566214897572171002424004935320990493185936065749915081638293694227896481829369388496336994499850108116758797998178862092882409297433096262330326575428031362823577753943369677130144081124569352149644443408546002461971696289206002215505675478599744076608143410577578124254087093163307308942769078155548042389014586042950290899031220832084076768179589793527655658858624517936769206131042587982459459803532626835758303363575960195890070112375935615427186965776607468304645615924639488627524268297738819801710600339681106667188126425043657566689250651777359707003602249937269691575790760171531976818378136535671464247871007290690680668299085449835248902945782536316395030981033669182738368975409202874616171129420018584133084240626691641274036923462901372995396151574957292095415914884043356909642187465694555478400459453343425134977185798667037542958837158712846572914377637057451561421751665522322239657880350276803675926187694509470175133693218143622717779634702404284254300494051599319201298527932887366999898771377386677199902403918575247605381265022377185324464099937523205530466384324725222156707461971326321125774268748592065877227875523452716340551872578778938563911570347793221679906024795616877895397660479603147243797741085515228962064568182852858231765578288742107841193096262430889876100437272658433839171793044352011903610244241477828397773920116991575333847634045619906571337167088212166600248900220051688091289563670500778049783263879550476450999608760677384141596011114620570290152769339967402341002157285102393476713326479301703266667565681018438383536921789369381610952393158870119760650724793800819488176254054839917885500719536247814666447334459965544694255606434154342140587775221447091188008002535177966864379524996812009942932158279348357572657882046559815285209980032240558623093648388724873337598674958613903266666926438074882429915617410986054261194385565438404508333949677100196919796446061053517317493769458521011831802171129871666086831141806851739856323619056669332647613643603344957596363164522267057884794400628531734736779587445652274515850626942117256577044700999831990123901232846470995318836423910391405903800038949026178048456469556874984842562774347068329357912565813649885059298365367616536107586964297122022926364513221182685629295360151464533642056696551354833338359255588161849150238345537585417670585428243442696227082605057997895318404912295698004875380434012193141610259786219735108621827458745449482144182776773230698527879232906146185038409016491355940895357277522974229748356523329645182867241178171807005880988594269989061731238668258194946899341772768)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [2337482271403306670638255154195,7405832655303098032871492533142876955217371206429109068851,110289389263160433858896915871620809599860907503050496974365768,721425716434406665264669570079159141972286243328271465,34401264547526950503678560564978833,33752148201164298569863639559808146,290170532924128617082430611,69453588510936909207452596277855973265752939404288241745177303331090192329618934348164528233315935380,15421794621535464353131202555162136242974686281375070544208890480545769721318648947861,1267796897372854963003372184726,127620492594212726163245535252710433946,27720473598629254560774568806715374905850076888005410027536380186069148830,30587775367369972208587614129759393,86237874556518522852129125224779532046080255042838,16816139509550161353737414041286804366231708960,19797880099580583540143125543134575,4061485376179576703521058979510705212266738334702699959592199326718628524903212442,20446570509929121463339782633432484,706460670686598482357828678672964692722848051684287912,568963797081595157739135614325096853337899774154639294050769095870986554006296547470500364424241194575274,291120647708517916223070984791310149035,89997897851598753604163306962442948911586970863871500351382958,10750129894625374717108004420286932213452875187,88064707252162176451550389738329455886204853134777,27941518226041415789936363242328345573938382680160517928409825769392022981,1030865045939930465772367523812789724235897937654089922717867991533099048092455307940603733461,721433389942505204442236487406980245684425551541544417,1030865046789996329949985407293606631485163251616474104308514343775742150379652374087988782585,28049164676609627305506152180330779068397642180626681413848810385443167360295140697599]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 129653265466612736858571515629067690629412997223743914059937172303651195099569381648505150152092307990948677339169000707379410952694606150096546828784667286679667767610717915849217588803222167941514352755506698879637893184375732198629255499643884232854507278379119118526444563206511734858784616106155085081419080520379278167012234028505398564312924235617845284164316093988668153154282024679757516421463347268737509547916571277234586303302172493149140038149848030617623609174625094421286119467161110870544143874557178648746289156109689643293408150957520450734522140265419500892951640699235963181598513419449151903154493903854150205409819826668053886638790058152553545503491526566605393462003374803582467220506616447542604606327463509249733915743662510921829639163077353862454347003965265892904660708418779429791363823742246517012023001446631013701020898297183052197363494288866870321840981264993814447628149920104842756612723793538873345116708186017845482660462313144762071158848330324846101124953676083368026093318502772144008781823960990958451627168760722081240955575667200647813765697509621467321735944138653962436005046606292285895050700878758208105573389148179471785888367038575612011293634561347103193704861674021957104050848448404631127978203628327521876166819284873912066752429310752790027035600404889225755621706775473481910295778868608837041493165124135675717767951189863926094867559490058079188831066967788795521852446118639153342681994982841171372885817810862835446251105608760672689441076610627406933684596359796686695983002309196808929804765933343468521262262251573885743668227704479026821048793938349906850903897317427027311169995846781152269202670921000159957665327655746332998384935585111441415323777965722924744080595028881338968385958162149356680178003383348724007501489285508955052045580274100626268217859504198705219344433515107592635646766657474643266045463849034982391356326249717080026311174728326871157100536756496037736468279551555673116140844124555600017889321696614898471057662452609259021287470502502014365109387206022772777699095262862007892197307338474175260624363575959505269992193732012553702922127276348878911332678232543404256526382246890853269191772405813804361849342714629837859695685595163984787163596209507731827720873840116208136032661992892571178042884898001661456506925280631815586795509892839276460635579752773343942753912011377369136862267209695116626421595412455633189007260971915910964383251711903390970712919511757389750717685089541861539929422413103006936271642674779055116972226372266629346924551175447838431174677440454753290641912569182465752915563367386510679447666174334439431897566437836273431659421976309282020764848855837404369597461596025586728681915058449204750196561590703149576568381824245845954793848408638349446745408899229027888068736439944316609014541424329084017724678911649810417131575650571923000974096648005361908361266507834662821135629472884726899572991453306445)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [8478221253776478137659066355896188316643547685017090435860413722060034966921360483670562594465753,41216391921710319635653171937388506,8478221253775810137717083677296815108539249646985200375783971472244373603186350961818967130351579,141579090391233515158276838318785800156,136647976925,18418537597247869988723923753773024,10385792183278427856917033696995311,127620492594212726163191481059917735921,19473014841702500154664995919538164,20446887501169835158788653668378614,19148773677288656260898231025248247,616663451791964018386981396879481217062485197264037880,757346138568974212822990858735105020141400696226949117,22123716860154796499911477616964933118232995839]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 667345269282918658288671325049481384945536614837648885332435359175695755422179365321980528848700751840474865002741525952127657403876474802035183012676274465142547145694634730582969833687500094043225266068454999753872957023893802766832073308676298926739316943449549318667975047491534922211412759522900474656790704393701715312402125961066155898100882314103003904466808339297721968716297733810939805680464595799413457524029318146845191764152843453711859631890966481093084965956105098610263612731010560445861003638750330174064834013482071134957692662160075953455631645030709747675062067756109152941993334177115849507179764270333836577418346120606628716737872078802203703356684248373338236959514396846706051572030618813694563107860567007505648390447747154193488045750117925341208133611759361832778491580009935567401042984856581735125910095069706539582049254110149565755809189356237489860578057066771385883731968173968456918370366101837573418433189567765250578611154217374428940402549911104131937644497878250622741426145569786410391519222994944499589462670486040704786667957076494521716065612548763851931508163307493930225547362753587059764956042233418794803115323804077164974764254321888281847725532278272176160537588654611993664653606799005440796647152234838934444466455579562323290809125354991691761869874709710747231532330962795719617758887767757768766036650074871573670672391232199991250644431381432824209388989294663403400058234733914043302295473649112709000767453418140006390124368216397481123559123068270599316619644575750229732790840281566362924956092541721720941833201500049743634732228077320708984370648007829466423510146549169904487234410414493100561225226902357826607447084315596352685239188870653238136108198976134638220622202584893598313271722900126146742824134439581425088389021020893044355314509189701116205551735714657836438985119299019817389640987201731047846087860984702406843309990244291757117614536804027091087301329062890557884765167402786525064537873315322948841007882026566232151421231829676884183984767565439801555448501911766807838828290104783514484522831195749125431592972440499931854955110482712802049223932987406814155124549813774862347823980995449111482614296269911456086698735077962137385731960319352584769995468844019316601765381991807976273377721518349031486554480617983389321123376839913141855270707580063306335671525569986957144878087338965952703324738492083685703704314639290175363666242790083331701969479800229306399863015619676067521226683287605303199962546773518223257948992754637250173647184320347417117483813156709203793545641182222297633605212335437386802490546176101581973064010174375313853773358663392154003806319219404592172058722408838915921885181257301025322941154296651263698128271730626639783785636790753960065899889717581067386932563840701435987472799406671048925610125738035860372665285112407752105711589155903942988828080)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [2700649030780575155558961802774525814351872,421299992245060051018123843902390928327798136961418860837250639968,171370702031571440908024781136967009096705086433396,8478229413857051775481521651910109407448715577789101346947567175593554616949452576701878282332440,568964071288992016603691913788261230638373028675031967525640734100410100791689358127546350046145228679449,37970810195953938909756160974924085,69453588510933924964284619200691117186235212599695639212651990312009145457818645587624602832327518544,15578673360394638670127030957254996,1901672973699865201696784263510,19148654835044884864391840709323096,92083167579989791896280010764055662999913495800155,92807342189007748710077585689725750756316564544994263729482077,2373971310124419751478118015423057409517919,1676326311715512355309649873968977877207032602045294944,721434851354939554551924654263627408503169727943256419,1165254440529590815811067881159222723881363,48149966376903984942661276619433367059607932234068368466272799874024581527,5247803563103999999557884824034729093238472800434162608551,3486192702064917774360881670604,568963797081550329022302042262478743536849886044212643653181982423696137043701139788327052545611429685709,65898505059508038204328399439679444481407446536916140571970328246778637382577537406288420481752377825,34000129600529744146570515530945781514976570629753409894388843668747840810906458565091,20825694253691042946165344202579840287347307162013779586087348381656338929128775257243604598601302842072249112188270729013759]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 64108278669378876159234306543883277700569102583192274778661355122015573974054051838735462931904515847528738589407889442755403673213235998998624091606284254093552504043238121135914470390491783454266178553924017695894660961721208100301551930469440088198647978066993746758578180149251953659180272649036307333322487481707390770000246218239548409397458917530005013622308957452120516574293754445187118931625477263434876866249648861592984307888098411212285066915860135852269930759931603748218212043194566396509176591305690277893703624550116980613436277798483589217752921348684252449336895361561449051791876471818441271089461231952597747060112216852916155973618014176190649771057757968517561767162918267013501025170494708774052316465467409595521966461538434398412713003666343507528455095961419750504737236520578292747035142380388778431390958237837233244326019273928964174365031888737738014523930404150257629169185901676219893880422765496178183770683763487138906702485636854088442430618663113853347971618760741129244350951555095188343037451500844618207981005330922341758762502559227309114508548854491272246194847802587976627091501458368285478389152023866110134251225669908063207381029917369997341715840866642707253551239388012185910670078923640413852723177427314579423811800227853545276539400735324062815357322377615190999028996313809752827544351366044251961064212597304870485478746041452098015686653257482729111559430994153526794096599915811923187010843353380193828531161423559101259911440557500959509073401102617149805294899220503449998974051435713643851193367915235592025770144088587093426764957836835696372685592860998439695316145454643317576843350801440300068760571028431271225170141681001762898265220574010349351818464047467434561083411632791318956748927819014810315083536089431412521602087030463610610252735500952319001348535749001918937110832815861854220783530353531334075456925195370194082184145021915108763343731653729519130393421423551310628261467917859247204032107401507006043230650031890338224509886952906562120725017041546647158703053715029904752788065324546368625199336907356999020345171768278554250097750186824182625651434534848679419930215883084496908087497747675008126572998711757262236843239002106991938918630406792601663512301259133867109100727263189499527392869979351257893225791457191397340152114017090712120530533615860776044983174561397538940239051231201594317670358390421781350045433125223281036555272007524547074057480833318584608731544389311246641016988065447783023382721421778560126551017743665336970970168722855847773235412297642117807485358328718190424579092615451395716357552858995087866342079361325703351912921453089289857298929371790040228306627985190152292995008684211372390432059192430217282058598217499606208901680299421102354170813576537974539661519683402862193712999575932748878807977237828897193098526027562541745135095774112582613100644)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [1034939117892554948451792441076271375554107622922998092747066830018789020134920471659866598272,44461359549411616743750903688964994,2416733410593332912086616517507,2248356640289046589891889736580,4437068485128946540528741952389,4199311454657918706149969079174,329669314529122167855928169017786346375,329668097495384043077317294998222908296,11195665625187754118371030811754408379378936713,3486190284213278512100539935626,3288099322646693184499247098763,4991683760158262372412042161036,38944732321035051381575368764402573,13462135327419767683796714657627266203112629710213337426831,168167545084268393155125295984755387280,10794834846150292915297037800674564365531327377,35537188440981190927180290747739026,85173405657682858903124305701643340555778382575896414732790676,51428221709602057009048320788866080118139421015798198903090069,1679253700565652578519520164907716633543279957078813590,70985485415340860615575,329668746621644803128851341654754962328,1643327066156835229160486904088898699606060563583052697,17850570716893520473617038255434651,28337225423931683941277,8478221253776113679731493947464146274462190821814363251852573368720050645216945938830374423604128,7716841918391328324104661493092513153062316963,11196324490950294882225766679309226676273097640,4660951425692227169337879651314412978124601356283854605446767956001675590076348085196417476841160166097398752,7405832655303098032860193689530530022225754992075382238179,209895912594873998656176513755993234693959111614975090047350953062111082228735]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 30950797909350152899060424664304817252315740413889085454487078160723130810506985050905403882636917305035957052574491574288320270156234914614444779444441804647947901096065259975190571343947308108122211676359043413090872749593353012438508868433033447513761674238406422279624288006468806842233268039363371719461327113172079701551946760226018156898686417082085954182584019157693272705334784480338758279917640934776477955151212489697294972117355901183829024691710039439212234042990677887022231175497272430433572455504866481704972574188906831055954019237641284891015314923113756778329218377746340051562213323086279808273554236053192114394276822278630130491281228634383555076390923082118850410060335735269589413137909814767112770515922823207653936473514199248029743774564545172364687382664320138793512085439779221547756843529937623214292927939951828687815892093435789891984129459485386433887594991848786149209400567169465910561835869575772507125725538850065063708342469028934432985143867316375587233554395507553914854760659514876104112950391935891108991404782696346768644547784713202473028228091703162830379209386965592740930019112266277722078427682829789130117949682716306406313244333100453390791932124597051419277318617905814540550341774534644558086534675797784986871613074859424379556969815944680004806960053350149515229979752878372697206800113290997389257230719460473311303366137347499007038711320764517276049730616849480493563062848425522204802303966305812183757433299320528745382059342060518173474382062585108719369920211158241133365081325114462837975029233256114890935216381333080437395636964477325112922385051499152502459387258829439335351722514782046145882206214261309234553962043587066745790588466673812161596571983327321927353892055664080012227628262178051939951396162946573272559373664890158784344510176607841121702689071495675650509387447261292741320244406252723071977913814963021500326970275613156223716805702515033365874766539976007863075381958969612883559939022704593161418440204092117441810126686581967660097084602124097018680489706612523375299797721602102126390542063731161932099924934079434077367574859460416585014673610996112988448839588181119302878572940580608662202964725585645973293855416344368654771746569677130997882281573354079535609129746265545410620304839402203499575205188735398024545148835694601569247263938042157628300774797931674547077231519487408295064283706123379740811595187850424839834283138972116467243375758290889098820190995978233690371332228054982669227624222832255592447109953169116389302780765604368616584709668717242250867721981063406066898873232527410484371753650095356630653720068305265771707382164029130755834362230030615218282137522342749306661448850417172485281269970603875188997119809819121435895715124124501382987419772444882889774276855696420892728116079633868626820276470343655434801792172083118720722063152632398279554065813726079334799391106400)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [30506001937269170889530877608209414,8478221253774110265382917608418578043828063865161757756753405756427843824462386259511716389956818,3486192702064917745769821252820,539780136482222119623936815371163483948249168793399754888415816918,1034939117892347444504750684621408452615730452290253632416187226126445779353066416022445206743,11419359161535729140109969975728502133705288921,140912772126152476445967750501308443868,319035490404372014490852825457639435485,140912934385429305659331146477365243103,20527908200861723461599677814287585,3496198979155406643385023737060,25962742186043669560208717403040998,19554471407518985271453898510118120,140913745681813451726148126357649239274,160189174966243004940301015799607602411,13266502688049003564606722262290760831247995960821189029101,20384057256266869955131495413005456553571626227,1094475712591382751701828148608720794561782,4753995642296361760984998620407,36997244631460116396829811392294136,3486192702064917774360883244283,26936278010966315509361283783077117,220660610242190475263288186011679862014,56104080789850232588006267099667047951642854767935385052971671528156015882,26611719828719521742976185782545675,3100769087363605781317044851488531118552063755264700993634175084506382,5041087706320465726397387222288,22068687872975442687037827812207903,3486193907448908474843516644641,9078979841781760197617013959430406723000408590718707793930621889742279711304774377607486387629348,1439795790514437123792725385735520513452622420321611054,11196291815866810011968004041531986138970041647,829421885018176231448334187833915222296103708946266840945214106930,40242806535669791162333526314462516,4991680133381271876496947719477,329669314647975300667681436734557007159,409779250558822426930465794279109891296162864961947983560552590650,25962742118342347886217193354472764,1676351158447707014733127633763733895507530537201904958,220665883638968400831200044745595858241,3307908780684068553995091127620,28558890615315806281441562759572806,3248459852176353591022632316232,333656836316633305817552518644018425164,2373975297808347677849115158994580443409742,22068687851214777970012095779482961,249905249059174629048569045480667131218,3248480404210452950499029429588,34401264523347696187571032771702101,28558890586300110781083786020924758,724429103592755464359048563696953020758686058863504727,26936753373896624423361113792884057,12163321420428110762377733169304316075284819795064770702683,25962742157029449979516414812237148,2744202515696201032806389540508839251029342,12163225700840544483583275524155973356643677621773078539622,22068687848796336359231651895094631,40891873363218994328232226607902056,6471137617292096751133777456745589411463418167251852678410321908870510,289786876145964189709578563828674342256,3486193907448782367457418849650,36348613611995264102502930590772595,13732668690003615902810059699139143446690659744077180906870,289791906708468739755433353964437286267,3486156430305616409793156623742,30994037522091017821628415673838977,74375002863876179538930458639607545000051588714234384596232954023694586427687999955813872368158354819,180786691055414826935007816193742941573,271180767448148981525418415401665834375,30507051718886589249097830869806473,181245115454922399173920214842192416816550093696395,1383005125890874026729080467310815207747940216016907663,5716005690453829319751669583890992020991286682318737621145256043425172,36348613544294089822331009730653590,3676087670317873865497905171737518861831927489303325344516338572413979594079186329,40891873368057206435948964282641819,109485920276946245064646931490441543803581073763575958549933469,3268310416200443119517873319328,180786690857339584503274565343962738081,20528185539330978968689959257517477,168166895938199380744525814365227363753,4068696123096243247032124261232866931395616791329499222751110589355383952761269675,36997502145960387247928571922230700,40891873363220765341770686139248045,93547390294867470473851696932787633774436465388974,2700641054682126681528162551687534212656559,37930847710032398233008,28558890586300848794970707833957810,1030033819615623201763149229491,4543804501661414830708755379006900,1742360707242464089926120551930101779508661,8438126190437380159419421460540854,110351135219798266413897229462970828655233421913527,723023481685007148095545912760,1030032611427781456270528720313,1198414217435310199382936694202,8438205418599599203783246497754556,14273418913067031109875621711008802545877659069,8438205430690038063618844810325438,8438037049082849835148826818915775,4199393669582826097960979574209,2700641054925822622827130450251180650638786,1652385454598776658051318198475930470178459816248847814,28485177951590149631431,110085947373209018562980088549697922118089644344286406976843208,11062503686205093290140650945922930095686757833,329669071140206929054262294993610223050,102051551792165944262230071509752554870603486257693726406716880,1634246490042671133872269929938,364228835949253840413778238286907157971,2373951369351664029293851857590384727797204,35569592367023072587221,4437082994599965177304870333911,28558900526093807769041031928393176,329669314529127012710233048909237202393,2700646372324643044323293344299478271241690,15165884347578200970689756589539178204090707420,20528185524822097741389988782255581,13756949157457746607628506504663900384398921009272707460578,246698067519437224757458867516649827027771895846860419672665733202465888462951119908875752,222826552156951507259766359511751501921272536309872669615601472032258529330812904253533682,40891843652659822492663888360484340,38944762046103104120243892710256117,40891883266741374988945834997722614,3486192698522926706437427047928,4991683760158784794366862732793,829421885018176234736712871828446788254394583591065418486873075199]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 72883266870791240501137649313831679663509096770450405932595323063412311533390281419505254127649609367836406739440832777541463764278690604934416719203413421972549805181369611983751568607988354579557289284272903094220080477763618668185683933117689499476453248461490181059745068561047325734652307685058979625523740475410274524365119199976291546052027871852435941730103112620772887758285843543260998296110815262743932677850657188658872648646320751745200059207087496539028003886911471933516246778138366706521468738040207437620881230489420491064681037312517859494164358051822953158685478883525648723446384437944044214713464403286281273766814855740207743269586605562931138560816899487004836350711598257459993646823121538997876247970704459494438563423441726227079687617345717381737343584797265246529104441871226492269618805606907485595414441406550775384584925840881523409610125417486979793282991888401679630288851298967729331037951939176373259548222352511359105683090868453750124095390724343087685363520133199488039350831429957475592732900269308235478670981055754184253861287201297369591614695524466935941421138561747548043310044469185882970505212577651559531286525030248723196222982968843258928180906074294438833351036944957762268364389506029300490750737899433017050830602417615179497299370189235797112342595663676424141255798222671710725207303983054342181611959976549144633358793119901121603039518745610490163812218751053688585564919952168591951346294005209570228708454935145121020615758561149133524188296253264181100209966895946704103675970904439819463516460519302452903343807844868480783688196951909226560939315224860702453099737093225203982164302750181359728378164990761959219795980493491361628746500983396080026129702669495286644489837501821868044620053654640620021986260096343429203024359669481952965992728804175165164627991625849996282073201219456212517732082358777271633885582898006518922426860047156871325270209123393254757862578923636004427362108697552929908421806572786048450447994673789479433589715988527186754612275223632059887376474137985018791016469669392189172825229810445447671634423138163737388095085966780170123498309436440087384823979820073788569587043012879230415933705260627861886616760974934736800696302698870035829091146680525373569752853875470523906513397883160355980734381939217134093445350896819814090913976190701560704899321687949113971182790738399455092351665903832585416689508702485573734287025084379757641160359061185258241686450764616523571801025429140462511683818271578057329393631294170620176111753093384680566070344181482715848077623335609607846743166853483779147939514452000556358018178697787857258176359827301173181496240809927449294420667005780038055426937024793173241688704802493731208386401903296391572762824746672531126637884100933994505976294188234761401427223181791354940221017130758231598405521480294008413651591454852199191019447891706145267441326346206588104221910345580303402511933724799276036198692007797499820158300220755953965003025884837447815021240442574825697566803554316893863016461814379969826191753774286709690276770580884084779767424591185208775876415330834696945824243388413840601074162398516802923137102929977180774347857617367660660512860962368047591902748668064496387869969267719364436580162532772613813212457754255691780757011272251614532533548636442403855541048562486964891289780)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [329669314529129430709013854405904576002,337644682533519256659741178414418734595,18256228812486867714883781174865412,1257893372778368798768207867401,38944613459447137696776123197271562,36750328120520745790987,941986007432299292762016513851182050192908,33208120787447073844749,30506001937267399876005604162711054,32617680861900292337168,126335341539593193909271323806323955229897075618050992683199910324624183134655262987759122,1034939117892347438171708209831628301726654215191265367228989244333785561956868442608994725395,1366734840804053956537292051786639048027669,289791906470745566143690815281185598998,329669314529125802308349581039601462807,3486192702655213575921348292120,289791419692917496797961727574533385753,3486192702064917774358735531546,334985658654321415137498723206645165596,1484780446829603364548063131017383164029153170867793439,204621648563708544540424405741253886809805369191969,448741170693099837096912252409365095438465716930015765537297435138140863573542,2662071610076708926594821670984937430267046879045502036054644765856197626901656549916906888545297145308069911884430225947850092686888,75117556087851800178217,2488288238235496117038286232988698412690987,46205059995704975445822549633510874483399471541541471915716143,1257898209957657029955302305330,4991683760158784831758849027635,337644682583045319678876023686871756340,2221528797671473080157210126990177970433590,37930991930773590355512,40891804018022545899557417688608313,337644682454299560315707180920108330555,28558900489820129916229593095515708,160190229770418496934323093732741197373,37930847780401142410815,24621389435348732077344247130502953082060123712,2700641054682186102650049060615060240051777,2535534551182082530049950068292,20771099040865030415040840741793350,2535534550148938741340634197575,2308645737199094718235925352731246366142024,2535534549853646672587177700937,20771099032401516624012920167706186,2535534551182082512451590008396,19554471383341354376920056386399821,2387020432536660297979678797391,12163153803728328555762579250503818701440654677740519796306,20771653644047997251225896717233747,20771099036028294082850210622058068,337644114596339792437102513166068854362,2700646372324583594187187975295182920330843,184525465712713895385406775583240000645609768463981,34401264526974473646414918148337263,337644682583064662491989857758230457968,329668097495385254659468082639515790961,2466209906473001714268903157362,329669314608361218967845431165408783987,28558900526089675608294327806078582,28558900526089675482175947128745591,289791906777763158809924283651164089976,101443947585965496236774806129533321845420179609845110604934778,141578360155182490362670888586872204924,27894738026043368124029,38944454999495332574027354762489470,36159455849409736715903,2228525418930208686095108517504,45677412808762021742233681305172520718357841948298,40891804032533493234229237238247054,751366040181198355249445651310438463997031452672372367,1640335372617608975415354258397123522393869995114344080,319035490404374432932769771508661333653,36750328256860187635350,36159744079785888427671,36159996281365021175448,8438354007677253774795458509811353,33208120860027726179994,41216391910833382162625612026064539,1267729189557170400021753474716,37044431065241954659997,36750328226073862057630,37045439871558485651103,1030072509964793888298632851104,41216273064960471637612154258566817,41216243335055682440810580035612322,8438354007676810980761347649973923,9817716319468299885399385527561892,7059120438022925444845341832916646,114988607259156993642561879448536854183,2700646372324583592978262155680553745624744,40891804018024022179583439458119337,337644682533533763769576553964515208874,334985658604792935447676625533161549483,40891804034950016725899571167342252,337644682583064668247518231704147439277,37044431065241954660014,14036685339096487350910137165000367,114988526060193936835862850669652848304,2765985239882804286623818176166197327408817,7400923368713731614709378783175899446572966125968778487310688178515635,1030068883187335044397955034804,10385851542738602762302261692051125,10385851542738602924436249813561014,1257893369531381514243792285367,17769450995297411640469968065769144,960720058781252303137454796474,10304702097282629752852117535174331,114988526297878424526265853633073098428,2386981745434548960166161264318,334986226591490000208136304727717162687,1198431146234211974681234812608,329668746621615788908748271388277190337,2700641054682364375687407932254452502343362,37045295756370409795267,1198443233426012505543415475908,334986226591489999765468490154216369861,19554154446509976463669960634904262,38944613459446695713587870778896071,114988526297878423198064222939785047752,2765985239314817513388170656539887715069641,2700641054682364384150036243509446401699530,1257898205234551881967898046155,329668097426052147027198375453375704780,1355841817540826128760945240623721103339213,1257825667914451535548186734286,1370956871143668409307372985643488427214305833385569999,93546631938847002492059333717296017590804294512336,41216391873348564340362195088551633,10304662483201372620683320763199186,625581405164461359577532905580829574691986740533180264332627919671419962203663471827700925419756346831732260634472147,337644682454305604944805254065981861588,40891804028900812204724027772219095,10304107873974219282118315428327129,10304662483202110526468468020719322,10304424798714567589340496897093339,1030071301038974269258257936092,319035490404367179230278131143936683741,9817528144118962236556045080637150,93546631938848998686961087592148020530620287004383,1312278362279337651528174765217810003635936,334986226591486373431037816980103605985,2386981746467566612900733365986,334985658634503497718475150456691207907,12457177434907264756882493581137387314425349610856776314596,1851285632130309276821524684123872390917861,25742245365282101675728399707943731090881748895232340467186885480087092309063241412326,19554352550766775135300547095670503,319035490404370806155329124551461809896,19554154446509976589788342387322601,337644682533547066676319193490296254186,51428123558050982675361160461151084885606560119301927766437611,19554154456181973442515734490623724,2700651024622499515541469763757280699461359,319035490562844057473714137451725631216,289788985486840317511009574420474343154,112498021908509621564995763936722172561809734970092027166437108,19554154446509976463623756718911221,1257893374254216428645799014134,10304662483201372620676722619690743,10304662530355678051965987264769785,127329866706828930369064523427805616242800519362824321739846883908082424665229941669474053,1631363214824352487858413715102197100981522960606670603,93546631900716103347507190240950434397852726308620,290455140977576840694919844423812099854,28558890586301144014940089031896848,10304424798713829827670540131348241,28558890586299815615173006400204562,12359349206360820404413345754521984799793333988055610830611,40891873363220765341790477348548379,7387742870579841270316506197189637090509732748297118561090222990929692,11683460271361666857865580508360477,11683460271359748360446520626261790,11683460271361666857865581045362463,95710906850022042366896361841801572128,11683430591025788356838132527181601,903996499720679947953260317095718662988250992949538594,1594632405096063985765904166691,11683450402902415421315233163259684,138256507139996100391487872223001816869,95712286034069258977738720485677739814,11683450402902415421343821002747688,114989661706785193137358731559469068073,903996499720679947953179296414161696096331192663813930,5787361732127738496781212918785426049963796944753671810859,1034939117892347438171708209810235938914370702933521655695056497845876737052040009897518149420,11683450402902415421328427839958829,11683628666267777296125239923093294,1034939117892347438171708209831628301726654215191265367228989000944870318136823355241979293487,11683430591028739907932126930579248,697754599904536390618824965460161221179717973857168541531033251633,95712286034069258977738720485677936434,95710663401683258218983790083098029875,95712286034068050051793005066936659764,328339924254255804863359223210897256247,137396854330707343444075411871780774256522119655225,289791906153823240990007093419647283003,8438344104156939491753259316817724,941986007432220042838542276452305598983998,41216391910833381586024113912786751,861709037697021438619011362625,10527149620692413974282139140518070785637887812,3288119874385482498208415919941,1050898964319314072901906975591799097405256,1034939117892495662902102935184211895837369565886997318159504217913961104984072286989006778185,170160737753598876621646768634260467531,751366040181198355249445651310438463997038049742139212,20771574425554675808310128072568655,610531448299926967311511378,1366739493994257187089464905262992397545300,90989227102747979093165479984100282184559783325528,2314085603502466859401370217705501828919130,128983095350493317943826121997978807315475684503389,22525015895648040626936576951172477421689089890,95712286034068050051919105856503033699,3142361222093607500735777131177593058291899209425194000704104325639138833502613358,26726743513574058209060181312423044803811600802256549158975012239368105841,165507709651093318032273053469594234739,184522610901532488283720654900727301271740385701751,154930592850900370612168602154591428191341297381242,4502724165079900916670254635451601407335395818265577716839229879267197,90989227119089507262009229034595038769727108919178,1860309399923036067390270322763999379225713562888834987521684656723657947359588247,691536856313177951122771548495704148717486,3142365745222106907178004122127353448572768133785267513634658266960898294029070259,15239654604169511464103879209609206143842856626922614275057491191667253308480823603151,455978176176059118925998403356628197462301545044491243985536293116369435209691,124843250517356637913938965320278296753873507990993529499010724173238060799686791699476473,50021954731517214850070110027032532360542775090977200417648639]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 592933890322180803369162070896919534180748344954656476806106110095043134102711807051090177719629905623920453652584304871477818867151236548887269297226920625475953381279697883462292651176846797753965544483560421335789758883143547075567148034035619648888712290613034854627241713013308177582461495409100367524727174642134851285248075566318383937270283920231671518105198280654726048077412076330542160645930853130323926289311308975299693583573543364591830519812440821944015986476029918496716708831278990870226818651108811925500691425786058809181086263326781241487802102814131547440015130825915925086036734854305708085024789582871152697430740450562047793844664749967443049027744074469604473560827248581308550590242380445755001066931283567391926749718383431959902845979865893825585061892369729991908543352418385296417133376888524294098662296203968643439960188502788569301090358670684192296731623112383788834319522982722052846058953629826615534287716669169587630470483234947057882283489448983954346180001676882168563790607622282643429940788274585168917723221738335836672394358110361710652894601295771059053213814806718114808790010509804602177585499421448417580171421942848978096426566102016752207902475191880317215561887030640929371042853276582438375808655077559949784958458198275723292554489118737521067412326211027238078755908825208088270928778184617758232351181328010735100328649142445813199457686912715121366118366864006684953433613965878921086586921753222056491148329722616584838867233157482541274397201195365114485485450601940886550014458164484614315601329365453308927322885905325565200593830603254812156664115724380444252382374307693774763478931165331712982827477755292251636710969216040002520530922846904133943531684309664281140288257714472609432379443226181140348368983467699783151287681863513504039143361898429927215134898041036373404745253946886153074676841754767562149341366541603127822280798860299036300383148327052510060731891765728535035876030053345836114919107495006231653195388106684007436609510001215767641305487789713600015261158858401926546364722239300177533006053895117243014279143759861244457039031631809929316872120292571181573158891081503743917499319022042575504211196733892630352728378397314162740954842570033672741215768641947947456780115280590098467177326265300606164896570419994112805247546450566927839232246097158620122057671665050430340793105621888405326152801419446515203531073252055428765682296096479658281157127638195581271861439550352825315349478951502969111985826545241046436196640834893248619561752646912891799045894948358737385954620008761357161520634020807489741403725813123168222303008287070350060782146045995533486471954461282151295307808623862971268290259968553645378799176474953657966606881620917202165937962393680532982504434012541155133259940419387841442726760527196301969890013936496872834530281654994937896787651825221320593786285240640167605934037956536524191614728572222458467818700347139766247595257789025206764593621650011370491982993007442567030999416945722680409672816841339546252713663388569366192592918095446446318469386381374342552389120382528624791941564262734138587492294955011896890749073901018798372435531975281370405586303338727806892883368240069087115915639431723322168799277586712166319752595460242283950158481868276450073713234438825586245420700939715149339944242941818897589648285317037658194135445168094431846837387338889009299259130456683807738937657374223609504896549441295142538545582596606317582102591987209539260096204263011694289152268695643996748088518313437753269111891105491237759199541857421193586358525252591814461797855827119490046439228329690447288139783336795979873569300928095260380113608278416449993731996576291576428622923850661723592023201123019617532799118199600730073820875229045712235984639499790836733018665823643521280722285620774380507951787528299521906315775821370971785040835121173951056186396285957312132)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [1860309399923036067390069357380853865934891788932689869485017154601580447418921172,903996499720679947953260485473698188476308764666409186,13063297987193436301779514597880036,20203666946983236215017780137275621,7405539325711810226209852119541531844546620347368524230886,17201464280091974133500795528688019,126335341702689976618351511624124467690508447271818147633357776198708523243399710960103904,1110982845708791469352610008191852130097935207129101111132644953357208411850163495113064136972929847112191]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 133912930849772261330604763409316064170548705671887416451544015158769218960159352784938967354661285566803967255028330790033524827354114563517516880119546130298592220334100659286942475490036916343041148917390894375395858692315597117629095432056969992622573524709760843485054244610391420949260389479666806819364312613940527947418378765565697466049827320323157280944916741231760248581272860711301484255604475545975973369718147152645563855915894371420018385722004836375135906416636854528938025991384595383545836779498607421153703251598057348088125840824522411133359826813681489065527875014807859379473467970772465443293634649080127947511262548969743818076591617645606544483287504293914712882177338508614577722435232252646350272477925076900778642637320727721843569104416771685173945677312683618113205397570947147816080743684231718633582181630910991729276584209415805917476991621220993156894077343750099722483751872429864292746001849830089817759188500633825969829027585969069202004493199226134925746069085667662428368915533703287434132719045387594353097039476549879864297414500363979026604311649590349576871238911170499169721594401248105982029971746340668641615351779385561579405053176338986381382465139391466330895149212278331343847007231279292381047325315290975453097055654703481808686146272057790441559219361842661896415665602057802771940821938976495040972579933687264824331848455583770565934894332431497591448166027045864573724072281696383813422117600769793823746031942514179685147364052798632706413882681415433433506752309687255657495076462844577729594134632736410506205663558725705537721598477393622865391950896459740617968153452164698263780190727528578983625509775841111165493939160711401738330035063086875350299503502565962303632171085450467492294335666391716527071526127196935212537511937918263971835554912131311621963036594677653679699379864935652467054454539829245072705807329436128937785751311783944218158475419110995260914966560874805996512298896115377020199706428172429898668926273381288092927993930631002764315183985039411060378702780643614669135157009411181554150309145147585012994166231828633850569617632539466703936007379594242064206984619051349644712117532355935490319965663656804472104473418040219754272084095654318677181917633226961725058200564060500158110978124004103477441902207344721824771961394560419217514731306290101056759146643241755519478937740556939306327741807379870075571950621493634813170156074794509765044756615996832975995970586033888742119246324007542064670585355633150783434106743039510227431470272535588923853051275324106995483595179931277881630903526161102388699590368551004478572691963486417556939822538194602602514968277770973448404131942092595846961825138536893097960691727793640673981485186887672231102596037815516665584257348071019896092130850228996372300653737862578733540206221068182)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [17363842320580353201711796018229801,634612150500514123453363900120141857857233747414987311,15421794641441647536405051913976058330498883904018992008883673236212113736604089168500,114988526297878423198064207545011581557,170160738060645488229989502140107305590,20771574470294228995766846172541560,20771574470284930701705843309130363,170161387127459739101313575926459118205,20771574459409763918043331665965695,20203667001391982223896323136533120,170160738040829984087668572572074226305,20771574463031375784018068260893315,19554471393010547054224503850250884,19554540724906597173144048697455237,160190797559035482821667109021686542982,76360477402572386522163112148039747182904138738860068609465078485265817676541390784028744289070536290969814413959,1436808116416782445891161829549198528509102099800896136,170160738001215898993613511089726272137,170160738060650322900610714657664643722,170160738030926464658883297902561178251,160191041254976781789565672668124525196,165508440015946932921271102041219510926,20203666956652428604120438751736463,160190797796729642067047675939976229520,160190797796738104695358930933875585681,19554540726118179323931689990337170,165508440015948141847090716670394217107,170161387127459739248887528516135531156,170160737931869496128879178768173347477,170160738040809433234214877007274685078,418007777706226047664017075651938639579518276237516348544478982809,20771574467875786484125730198893210,319032975296434971006585016797335499424,364228835949253840413778244883976925857,733408569652516531889140971059191387795362537435411109,160190797479783141200714668486479688358,903996499720592835666111612283733714231974209595585192,11684024810707568402180503459213993,319035490562834384590336725035862569642,7405539302689234115046694410944387498588414498262496096941,6848239524921139484924763715648209925965392504400971701236765746115255,160190797796695791257772018860118618809,2749625097653597440090985195940519065793220,204985596545651556892991489887617775736952730694345,1393962083348239336165143463247419762389707,903996499720587398462645717524573844734631235656561357,1034939117892347438171708209831628301726654215191265367228989244581375988255879537205874635470,9817716317050595892299058685162191,160191122384636960750709668644456608466,579265013925513260682930495686476041138785588572456795540459631316,93546855011641180779527820121407010100025404011223,35569520300618982994655,1267767879906341064549555876579,3486306341977837621598560236384,1257893374254108302674739442532,20771574415884449915176979909948276,46824696278586258683787229441392360643347669597493547530674053114174747531,33103021987555305858137285286704014,1034939119167727885580119523280600247521108036351672601229345907403637450575403263778766304143,233961328544083335342254958463780139920,35569520432560378327953,1366734173187714668115770106970476267549598,312791155594304664062968164701971140381967201036959003830716592686672128254786903766813424264006665097928520629335002,14632066586654773707242385208026568620903837335017344352952052359754884051910713783282,70000401249181606558506117148019025016002493389743566791563222010591803104917392937847189136338367487]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 310001182391609231413861245785428459536132956133126457666831283284802602450374969217302037808737187705754804938348160539901321944650427377375646577350178167920863978162214325010597180860664503119649250626976461567400234583543818076052689384935160358791466950754893176708548595206104547996366293994588385534688669283854595295256080249042687221061233206461293883253152319242270755090632047942362538242369764432906325453880241543309921574994995323256656525620624560724691077510056853010742353794855419687876445749169784890493923423854185300310287045710235452869894581109574241980676674799016932585389264516878165094657337021571397002459335804112940432935583408744940396498702032637971673194050294149991344325306207234897666769129834441434776328090105184457201626828629573909219511215002629884282049554926733211547427575315435572757566764005757194121690161576631528675537982015776190284212900520748093713800715004401327094430041298741051191032496917535278361224607958824534766053743680700663280478933485576499326955414531071862582976762916311487485857368278707133324803384142679456474101731781155873079834958104310661154205991132595810507199636850924794529623522937858710921976916043832698608464472918585889742278448815763181335045221273981801434870561555003686821575586724107859804886218598509786177113519485913052927050653193568582840408266009930765535088367425959102278969503854449368766189967565451703587274104111267478918387287202097632875884413699814591809931608738091314440996399590316438431734342078263509968559702579024293916580580864259436535256514726513784323377173985226982835715956711719027274677750149551749977276968692532871240252319510782336728514575568398145736288167987921393635940961714664307157681624483720415739120231703411519057697409327082494692289848262707066691132068304119792247594004199820615231924147885919882080477708277165631490860460613676017196398406769284689847967027737302378324218869912232924000734591214439708244494728577175607737738008258690057648778222034648148804227245263292876793575567985213053915956031725605912153455925341122337519480556073546054664103461344227058225199793034506678899710567147061977174997592744310181053352108067464423693108985105355083775246417401493569206163406436773068236748798275515378824067501828121927676687152536592654115850226428963287633572934581428514635918988239800521738324806757700979342605093737722658248256848951189993157197679102475836782684864568707307019838956378697027245821437816207373886203325634674588824579156641780964773877475660679436211082304089939876786744656958060491788140621858876930283128424481408962791770257314548789405150147100228495234309149956767461664953654854844021489387098971906773188094324840284650533604212874268035579899326577166822732809331039850908142188815426143130582314490637009858441091986266196027835533588504906172482092700476332131824099434358515729584907458143763792060839738208558948046883139562759719307635858049785535763122802298743902901180781849073696639317057174602849227578803597244027549601163948385240185148700287913578029814118971661463232237785784292698848659421608742586459641360414217142368590576616100)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [11419266589442883630173454338232898965065020468,717521946129245241443166380227533182870819052695499828446127305816,751366040181198355249445453213432415977655274845090968,126335341695279282907729433994213897402479008343710034329753871686264677016048311891768476,95712285994455177130310741330200245406,126335341695279282907729433994213897402479008343710034329753871686264677016048311891768479,12383294383052428739840673927193186532675471420020750922927,8478221260739914243885264851308350546755247686907882853960359592663499103984061472928618791417343]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 1086401796004152440108998817352276173994447483852244960933436161831374835246016377772937456409291516319401766389295778905627856841867509826545080478223183999770553169745351094723244412945104077597175376107491777698846603333474486071905985779699780768893507438354736479514908725696189908617836530977605037600706036079544522834434282591943687311568540241178401503532898228665932558398060836539960338791795378977982341528979124684777934171459385088661504139366050530884471475314975532020943070217383209847854299392437591347605537613563203443066212158195055537123008363372195263800715200014365117163298818741021355808777918947350708555428498507958858576241555339669016398285009422418328727392491026651834815524431032693412914850964514848783471902302849639956431790722256681292333198073838499865897161880250587335205857931198930429470566325496096368300506088746479392548596069460792810001876693376107874741946728782389060060951833969719413259382311721823237659169185862218314198562089939638041348740962337151726034168223539482422599127605825668921683652950996492564313954977068021997749043619527510507865660192344182352847838576145604015910516974386590225879104391354011640965045766792253212951763614712294885278573177336818936712559305281279077061509654697373271359229994663081497410180777685293180401929640524087575392307531678526086795136688109761759036734708726427847975114953066865865850684817285180839017600148260600347498599386491831773643654695323665073951939831363669357439294825545191266656427256688099365135414436980368932408916639752345256488983269195238475654563070407995926515533778346889045632377063240839469132055110666642121851612588248450475420323048995241956037770602379551755775409622646516509148820755894345325734304588998668073662068211406100341129260197711614493842618697126031032579920137256624194163415737078787364425579569652495935253550817480066228623123755008263611271914367367470287521769398111457445476029414859540278433916930707927967186343293167744111890115595709417077934707425613238780523352243372479793137525944910680911467546275449451298293191256596810932518449342943664841745776855608896886132160716782335789888768973757972886289251194982315209089262825622213340738551221965964270273150863165689780445035353753844255350646566400439551241211675461414967982315616356119966035090733936591987102942920525581148246886795230627069657550543823808179641314823196157712099520974224774296179418740875734918815303758435983697014040386829156036415554391405938656584798750992294643741444164623360108264003406312914689509185800520625784174992299470233941979648997791377747822070004411930324204330716999470290310582983689009453137848254967582730746749846268288877754859732450817373494587100014415936571549700782085405170903096716162002423750712432841736976275918544178748740492305683592529124917794091867743705337493461710528)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [11683430591025788356809544687891979,13063297987193436301779514597881356,1034939119167624087012191114490326435542150642191334208801630233740778676856134121380359812621,27720756735661919148734624285797660999488298139281907457956054125032617603,15421794634203095239942926304150785586738633445414694859237703980232279265269621307079,160190797796698209699707058476099942089,160191122384636959569757625805699659466,19554471370042137145224853465020107,15421794634203095509572012459962926711383340803908018317751469842055053203787426674381,15421794634203095239942926304150785586738633445414692181959636298211783304232451553003,1393953442067944868699178552791432778331896,173312846941661027940870549947234597453446593119901010554599345313297110547133079692376749004023518143737681927332179311039985494,126335341695279282907041925734717250344537024902502736729231389413561341734736908024657897,1393962083348169990972089992218867499907051,581529036347038422503897072,1355833840955193639662123308369816740018162,160190229562420390636512421579944736756,1660190810777826492321684139943808211797311249438730093666819155642950110130255867,3735221242117192787692148408919997148071369959065083494032052998019149407365380095]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 1261890271240234658198686035714142318533146698149907330330552858270427490460504041841895821585168279816768015948037561275392535789894101554343874694610290161047505473208301058031101917480065425851349682507146560712205330642944895184974182451983680944033809882493562660258471357167345560293261126263022659207036831486365204894493508656737848123359967998674830444011633246872534829707690414359289768859844058962100040200121086827623513578497162721285539045698324213827806957447053289251798466063091350642441136758131276655720035235730746704584188110836021903131453627807019072439398362735402406108231570113571866172324553373843506627620852719659567049401061977641161432754675470812308092121182037909445785335596812489952433928478969814695449093108259809319486554163865146401506442124388851368421171741376963430360198043376056058834930986711858060400461489092661233411017260398851400833860246303910272262594105605455419982005522252998955375091913367035414752278853338040388635393836207243622216329761459895163875188738704640405963762710232155075143983137386154300145376317495923527560747175191468692391372047944344893491550990008357389564315389545832028890186226689324829728503957163326276574180737879032525422081278289476165099399512727891395377270432690859206077807034489817522529511605205970708977904650072889564161430400465249743405073293715224148266624989976379552956658080787412244226238778910287621902944938224788553372230341751366548387039918493972377158385623516967677546448452116391125646503626467364612475431883008121529053886996428871728443556294666970747189905247534243496957455240633781515737420353493662281553210465879281667894141391779051472872354181102818131095910684147331824816637435901822210481184346603820097821299447817888001727502668835862289820708711078861640115703901504410739326488523684723502102052768623522867605517698387955660608311622588310018631801971642065596345741134745762674747755221470774553025125632816001301757438148973203110533248273999050235001590847226286442524578840200069462393213430705182202793458438821695192973290110988412474496834664390684951403245260234282551318950673757104755081306180391927351625891103170894376673351718649379300268485711390117520440136505915177448111271092528424486203637972288601187589668861442558947876282037250794752981847262248165633619939564534753393152346773940698876565879406636811634679373917347267180459536067023586797118815773099244730384042487744859491923175435927799796975779609645127289378721942612453355044448804267407287501647246248854068004268112675297345869797798684408945306824388062792054951550753086782348169236229149268503636136110215865736924392788086870252776603419543998037853629309036098531923776409584758356908133147508155465633371858687280171364623617191852946211892191831313382540555614488141954239225063580333141816287799275092639831232051410156720842974169117155897511962877167148852)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [15421794634203095239942926304150785586738633445414693236644935688098645349489518426312,1034939118742665284026253185215424716969543552417832127255355194339989892986440491957250799818,15421794634203095927451185800797843528722074652712293759127208391433926660893385537739,312791155594324831063199075123995514145247132719070656309299745641009138147850341849503556659558334026266878993873407]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 20669394053441818443308482819467401637401759436472207154651111236065740829246904363690316503628220684335346963359571754418822376635729096920690667766157315737780660734588314716923321013255196264842415565116010464213762326548554629270669771901340956631161308578629405370023330228842414540408269045545814404556989467813623304815315452887675572600440527164844610654617930703931140806235922856813709760176428985496588938243121608057145487702840401263151385245508389263708717489140241960776347316503710505467319893330226161696145011492009675991749086703591357983120356706830617549145221310525594133595552733314717850759602089956251848404104819964673097535975152783102658456180005038660534559151123254027458883924648478470881030159873698510533343134372084655562643364128501648808196025955933827080193822709182718229686115074185969288336352839338246031919299472758071186588389882380315009225743967521497311463330810420401314040614655132829827089501723599055136494101544665718740350788671745050484196824136410320390144257893968639863111731158518087249919469642410947610257175348110943435650666740706371511785538079194210729096166176158626594647406792971308352110875690242881646097689981270691417798903491981842166829495912647489903847370619127711762466387053986807176285530594893151231074552108827687371442138004623885586214609058143606511393507944335287795253166108143454519195676997424770389033017322246683583887052258218183781165637053766782329746983417689639351620981285052762090742147612245186803715461325139466507660152076146024788981130165457479511957916346971107773841247443271200107621831563220663558687726760866685344586457371309733820968951014533286345254062920408774863338011230518409922551225240912293210375072389833986528394264944807250670698794499843374811515152931300898535982974923788403409694478535102235088164778125112084195625714558598897317605970807285363138707631930524309459345261389768494586779911227461715875873629690853567817952946512669805418935594779887889365473541193169487143967132590850760250979424699075874661262138502569262691988585001299802300282963928050533208537368644392349706923644924464253580904415720891258338687270186305829445141344960834907049023258878194176533768533715561202412471944614727754925465550940232206173356887415892507817993166308891896445546076705028712162905556136412451670326331962677326719201923207190166167126633515206987827504040392298987899107644198479430664974392945991039944135626147697516310886652052480317388981683675030984297455230632539815146541059159846699359683090708454960435373065369699730844445192081789746868990143834360108408269375483188110649108763575883342504578875442010249646947509906061407955529691650788630739003581126415298324925303079957732400519977855945594777606570867315235604021177221261)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [1882543290307995024407095496112156443693680840504723047894830969342294097693620745,1901693513631441251749557549745,229802647553881499502685341593187392908223778987489960065812394845624680430440,126335341539593193136194849832962439175616969627840010648069976114964057603843870454561753,16020937708525568283276546114823664855188425495507688061411710710120382394790995903441330478627802,126335341643391761948108078666251031244601135332724465928719059062297554991112809321970651,229802647553866686346009745447892718131910660599842763644636977982691277388788,38182514110632893595830333360242704932088845769639847559006397702851256866833125878136277953905447550128977198079]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 315778074299878717197040054861906904381608553690458941698819208206889419459870044293451005580863510416154844250880274284527970377074342167756309861329191909354565046593035003383085683088774755402805499583078542515580741474154584794430032189058152994436369593990006530821647766213446152365452760448744272132521205281936626446104194149407156860010203556888223623118655490629006312764891016325942084779996956548777693432012179793154083008176962172654282129654732164163919683931906693085775005237384884617488438742456289952442107079912717570733346615854672988475526032263646337897892874721179692050496197597061694053652003432119106916413172230851219291708803420310060969588537197353747422217595578356973360527483613862970988443612386878196030949483725771837950852851607119928730837571541254302513742501969641463435401006466164945369809125757455379957177524412192441061319468288589394176670462152118291777034899721074974059543356871375741254639859231852926342070207065620332477223649662827602222228107702335464742957802982108159981146721254032859141665124415596055822110465986727791395807163865377732983355789539079535480974664264812690341571283228647993794138556824074029851377524730871755072918975356444703982808096633609013374396147378806670414786300584609898466470302147273382249640091014221919617487405848381286043626456878376771900312522996729719361170667063628434681657415658715754409894918070627408097769780283745351191339756561728238298428000367896315429220354021285837260570278318603330200143413744940599670946593953455107856624810185968028614750015888477453721892654819600854280835057995766013611324298151154683705489906510109644707893778798184867971481582792423151227401914454242411702356540414914698777723235030165048730430954621711234729323097110376728493426232316257296641567189130489049310052476229083684389636252344724100286809445078998447172844774454335640736719900522557622491284579152806419032680829583472308593659358478580443715055378764116907460541930342775086280775157809757963854063991460630216436444650631877492956699536911294740743019902493776605750055656284288628336615346119729694422031876113732743007895168297134504088234076890765489879174537347155629890621453407317855728923682952256647843896587184835016705256321331975131422743141871080512102589974498812296854140707523944122184180022040626668998852632964024119458640698137320125882117775513458458026794047352568957386706200020848306648501061147160567734829372744267439146922662122021798994152991820182541889233595448233605329146100022715632549158799338136550180543668519568262738186695052272597684647247626337563278734212220237200833864241641360591889897807040856424007948179477925234406506365725373737899549312029647064388286390599477171332193383665928450740947419075552918157268215217221272429935391590462690976419545687354625523513516538203064134470749028537619690943145758931483931996665492742979338081757570529273281659508117952996493494874979476133102800110757625207509906692685917479057335428481796877844197455559420718334428638367294727433658636880123649103259744)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [28052081000227866985596892754869716563519676210086163008780248178816564281]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 58 s22 15360 (Replay.Compact.unpack 58 15360 16872503669584553163063908851386125939236220998898330531748248754529016866636885478553901347248445886721211028068636929280344488692600656802499025756353383072208943730214369859139702457153903553391937194351736257949378126635892891716155199007358539648719032138789250617925329936717487566413085839975413535088970613)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566525313674753300084469863708097705257213329936199802061067337352182628360 := by
  have h := step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))))))))) 15417
  rw [show get s23 15417 = 32566525313674753300084469863708097705257213329936199802061067337352182628360 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566525313674753300084469863708097705257213329936199802061067337352182628360)
    (b1 : f 1 = true)
    (b8 : f 8 = true)
    (b9 : f 9 = true)
    (b13 : f 13 = true)
    (b22 : f 22 = true)
    (b23 : f 23 = true)
    (b49 : f 49 = true)
    (b55 : f 55 = false)
    (b56 : f 56 = false)
    (b61 : f 61 = true)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566525313674753300084469863708097705257213329936199802061067337352182628360 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566525313674753300084469863708097705257213329936199802061067337352182628360 : Nat).testBit z.val → z.val=3 ∨ z.val=17 ∨ z.val=19 ∨ z.val=27 ∨ z.val=45 ∨ z.val=47 ∨ z.val=99 ∨ z.val=110 ∨ z.val=112 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=173 ∨ z.val=227 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b8,b9,b13,b22,b23,b49,b55,b56,b61,b63,b65,b76,b77,b86,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have b8 : total t p u 8 = true := by
    have eq : total t p u 8 = true ↔ (∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 7 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 7 (by decide)]
    exact eq.mpr (j7.mpr trivial)
  have b9 : total t p u 9 = true := by
    have eq : total t p u 9 = true ↔ (∃ i, q i = (fun h : Fin 6 => (8 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 8 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 8 (by decide)]
    exact eq.mpr (j3.mpr trivial)
  have b13 : total t p u 13 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 0) (portPin (p:=p) (d:=u) (t:=t) hp 12 0 (incl (by decide)) (by decide))
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b23 : total t p u 23 = true := by
    have eq : total t p u 23 = true ↔ (∃ i, q i = (fun h : Fin 6 => (22 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 22 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 22 (by decide)]
    exact eq.mpr (j4.mpr trivial)
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b55 : total t p u 55 = false := by
    have eq : total t p u 55 = true ↔ (∃ i, q i = (fun h : Fin 6 => (54 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 54 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 54 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j5.mp (eq.mp z))
  have b56 : total t p u 56 = false := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j6.mp (eq.mp z))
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
  exact block27 (total t p u) result b1 b8 b9 b13 b22 b23 b49 b55 b56 b61 b63 b65 b76 b77 b86 b113 b125 b127
