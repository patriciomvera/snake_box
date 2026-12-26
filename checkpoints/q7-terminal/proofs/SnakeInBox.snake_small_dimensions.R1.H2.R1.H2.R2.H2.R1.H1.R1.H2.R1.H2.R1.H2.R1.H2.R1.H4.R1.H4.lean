import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 4334095)) (.fork (leaf 22541666230281) (.fork (leaf 40133852274697) (leaf 40134926016521)))) (.fork (.fork (leaf 40134926082057) (leaf 57729259741193)) (.fork (leaf 41233498071043) (.fork (leaf 42334217707533) (leaf 43433863553039))))) (.fork (.fork (.fork (leaf 61028197326863) (leaf 18143082831881)) (.fork (leaf 79716807745551) (.fork (leaf 44532435656713) (leaf 79716807745545)))) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)) (.fork (leaf 673482905652448238364382052364) (.fork (leaf 673482905652448230117843501064) (leaf 673482904471784551806394269704)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53331750035473) (leaf 4309265)) (.fork (leaf 4374801) (.fork (leaf 14844816416771) (leaf 14844950634499)))) (.fork (.fork (leaf 28039358603267) (leaf 45631544647683)) (.fork (leaf 46732801155093) (.fork (leaf 84114854322197) (leaf 84116464934921))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [4, 28, 76] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 84118612418569) (leaf 84118612680729)) (.fork (leaf 693273020434023940974270644232) (.fork (leaf 35736342700049) (leaf 53330676293657)))) (.fork (.fork (leaf 53330676293649) (.fork (leaf 70925010083873) (leaf 54428308889603))) (.fork (leaf 54428443107331) (.fork (leaf 29140078370853) (leaf 30239724216359))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [4, 44, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 44] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 31339772715047) (leaf 732911281978543932467369508872)) (.fork (leaf 732911281978543932467369525256) (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960)) (.fork (leaf 66527500378153) (.fork (leaf 4260137) (leaf 4309289))))) (.fork (.fork (.fork (leaf 4374825) (leaf 95110776053797)) (.fork (leaf 95111849812011) (.fork (leaf 95111044505637) (leaf 95111849844781)))) (.fork (.fork (leaf 95115071070253) (leaf 95111849812005)) (.fork (leaf 95110776004621) (.fork (leaf 95115071037477) (leaf 95111849811981)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [20, 28, 52, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95115071168557) (leaf 95115071037453)) (.fork (leaf 61027123585067) (.fork (leaf 61027123585063) (leaf 61026049777679)))) (.fork (.fork (leaf 747768374289135386171611070478) (leaf 69826437963823)) (.fork (leaf 26941189365801) (.fork (leaf 35737416622125) (leaf 26941189365777))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 55] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [23, 31, 55, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 62125695688749) (leaf 35737416605737)) (.fork (leaf 26941055115281) (.fork (leaf 62125695672361) (leaf 35737416605713)))) (.fork (.fork (leaf 62126769446957) (.fork (leaf 62125695672337) (leaf 31339772813363))) (.fork (leaf 99513654485029) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716)) (.fork (leaf 762625468075538427215415115796) (.fork (leaf 762606125262424593148619816980) (leaf 66528305684533)))) (.fork (.fork (leaf 4243765) (leaf 65425170161703)) (.fork (leaf 767577834835439090877182820374) (.fork (leaf 767577834835439091427274178582) (leaf 767577834835412069279418597398))))) (.fork (.fork (.fork (leaf 767577834835439091427274276886) (leaf 767577832769376733023948816406)) (.fork (leaf 35738356228151) (.fork (leaf 35737953558581) (leaf 31339772813353)))) (.fork (.fork (leaf 31339772813337) (leaf 66524279136309)) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 66524816023607)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 58, 60] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 59] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 31339772715033) (leaf 66524279136297)) (.fork (leaf 66524279136281) (.fork (leaf 35737953542185) (leaf 35737953542169)))) (.fork (.fork (leaf 66524816023605) (leaf 31339638497305)) (.fork (leaf 66524279119913) (.fork (leaf 66524279119897) (leaf 35737953443865))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 66524279021593) (.fork (leaf 70926620696633) (leaf 35738221977645)))) (.fork (.fork (leaf 68723839311917) (.fork (leaf 68723570810925) (leaf 35738356211759))) (.fork (leaf 69823350956087) (.fork (leaf 69823350956079) (leaf 69823216672815))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [20, 12, 60] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [28, 32, 60, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70927023349823) (leaf 35738222010401)) (.fork (leaf 792339658304644127970357018656) (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)))) (.fork (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)) (.fork (leaf 792339655980340863884071403552) (.fork (leaf 4292929) (leaf 4325697))))) (.fork (.fork (.fork (leaf 4374849) (leaf 4399639)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))) (.fork (.fork (leaf 46734412161093) (leaf 802244386511814693860875452420)) (.fork (leaf 48933972287557) (.fork (leaf 51132995575877) (leaf 4391237)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 16] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 38, 42, 50, 2, 98] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 47834058006599) (leaf 807196751205662006868798095366)) (.fork (leaf 48934106505287) (.fork (leaf 4391239) (leaf 44535120453701)))) (.fork (.fork (leaf 57730333745221) (leaf 48933166948361)) (.fork (leaf 57729259970569) (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 4] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 52, 4] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208)) (.fork (leaf 812149115899509319876720771140) (.fork (leaf 66527500640329) (leaf 4391241)))) (.fork (.fork (leaf 817101480593356630685620125706) (.fork (leaf 44535523156043) (leaf 4309323))) (.fork (leaf 4342091) (.fork (leaf 51132458688581) (leaf 822053845287203943693542785036))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188)) (.fork (leaf 822053844696854088489839919116) (.fork (leaf 822053845287203943693542834244) (leaf 53332555735117)))) (.fork (.fork (leaf 4243789) (leaf 4309325)) (.fork (leaf 4342093) (.fork (leaf 52232104534087) (leaf 43435743043599))))) (.fork (.fork (.fork (leaf 52232104534031) (leaf 827006209390692394298373619726)) (.fork (leaf 62129856716879) (.fork (leaf 44535523156041) (leaf 53331750412365)))) (.fork (.fork (leaf 44535523155985) (leaf 53331750412361)) (.fork (leaf 44535523123217) (.fork (leaf 53331750412305) (leaf 53331750395977)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 62127843418185) (leaf 44535388905489)) (.fork (leaf 62128917192781) (.fork (leaf 53331750395921) (leaf 62128917192777)))) (.fork (.fork (leaf 53331750363153) (leaf 62127843385361)) (.fork (leaf 62128917192721) (.fork (leaf 64327672045637) (leaf 117105840857173))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [46, 34, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [46, 58, 106] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 841863304062539150880236142612) (leaf 841863304062557166928214507540)) (.fork (leaf 841863303177095435342177665044) (.fork (leaf 53332555800661) (leaf 66528305946709)))) (.fork (.fork (leaf 846815668756404478286534066198) (.fork (leaf 846815668756377456688769843222) (leaf 846815668756404478836625522710))) (.fork (leaf 846815667870933741150711365654) (.fork (leaf 846815668756404478836625522758) (leaf 53332287348821))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 48934106603593) (leaf 66526426882133)) (.fork (leaf 53332287348809) (.fork (leaf 66526963769431) (leaf 53332287348761)))) (.fork (.fork (leaf 66526426882121) (leaf 48934106505241)) (.fork (leaf 53332287332425) (.fork (leaf 66526963769429) (leaf 53332287332377))))) (.fork (.fork (.fork (leaf 66526426865737) (leaf 48933972287513)) (.fork (leaf 66526426865689) (.fork (leaf 66526963769417) (leaf 53332287234073)))) (.fork (.fork (leaf 66526963769369) (leaf 66526426767385)) (.fork (leaf 67626072629275) (.fork (leaf 53332555767885) (leaf 68725987057749)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68725987057741) (leaf 68725718556749)) (.fork (leaf 53332690001999) (.fork (leaf 69825498701911) (leaf 69825498701903)))) (.fork (.fork (leaf 70927023611999) (leaf 871577492225609515379708264480)) (.fork (leaf 871577492225609516479219892256) (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [47, 48, 63, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296)) (.fork (leaf 4260193) (.fork (leaf 4325729) (leaf 4366867)))) (.fork (.fork (leaf 4391265) (.fork (leaf 876496006111077417330701516834) (leaf 4358499))) (.fork (leaf 4391267) (.fork (leaf 64328209031237) (leaf 57731273482311))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 57731139051561) (leaf 66528037642313)) (.fork (leaf 66528037642281) (.fork (leaf 62129453998121) (leaf 66527500509225)))) (.fork (.fork (leaf 67627146567755) (leaf 68727060930605)) (.fork (leaf 62129722466349) (.fork (leaf 68726792429613) (leaf 68726792233005))))) (.fork (.fork (.fork (leaf 69826572574799) (leaf 69826572574767)) (.fork (leaf 62129856700463) (.fork (leaf 69826438094895) (leaf 70927023743087)))) (.fork (.fork (leaf 70926084202601) (leaf 911196409186092209084383756336)) (.fork (leaf 4334095) (.fork (leaf 68727597867123) (leaf 68727597867093)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68727597867061) (leaf 66528305913909)) (.fork (leaf 68727329169461) (.fork (leaf 69827109511283) (leaf 69827109511271)))) (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 66528440148023) (.fork (leaf 69826975031351) (leaf 70927023808631))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [59, 60, 63, 64] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66528440393833) (leaf 931005867666333555936184696888)) (.fork (leaf 931005867666333557035696324664) (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032)))) (.fork (.fork (leaf 931005867666333557036501762104) (.fork (leaf 931005867666333557036501762136) (leaf 4276601))) (.fork (leaf 4301323) (.fork (leaf 4325753) (leaf 4391289))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide))⟩⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69827377979499) (leaf 137997233135739)) (.fork (leaf 137997233119347) (.fork (leaf 137997233119339) (leaf 137997233119323)))) (.fork (.fork (leaf 68727732084829) (leaf 940910596906454227163330347068)) (.fork (leaf 4243837) (.fork (leaf 4268551) (leaf 4358525))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 70927023825015) (leaf 70927023792239)) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69826975227999)))) (.fork (.fork (leaf 69826438225983) (.fork (leaf 70927023841401) (leaf 70927023841377))) (.fork (leaf 70927023841345) (.fork (leaf 70927023808609) (leaf 70927023808577))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 55, 47] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [55, 47, 31] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 48] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 70927023743073) (leaf 70927023743041)) (.fork (leaf 70927023611969) (.fork (leaf 70926889590881) (leaf 70926889590849)))) (.fork (.fork (leaf 70926889525345) (leaf 70926889525313)) (.fork (leaf 70926889394241) (.fork (leaf 70926621089889) (leaf 70926621089857))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 70926620958785) (leaf 70926084087873)) (.fork (leaf 74225961426947) (.fork (leaf 76424984682499) (leaf 76425118900227)))) (.fork (.fork (leaf 89619258433539) (.fork (leaf 107211444477955) (leaf 955748349207967563039883952259))) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 69, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (.fork (leaf 4538755) (leaf 4563499)))) (.fork (.fork (leaf 4571523) (leaf 108311090339971)) (.fork (leaf 108311895646339) (.fork (leaf 960700713901814876047806603268) (leaf 4473221))))) (.fork (.fork (.fork (leaf 83022322917507) (leaf 91818415939715)) (.fork (leaf 109410601984131) (.fork (leaf 83022725570691) (leaf 91818818592899)))) (.fork (.fork (leaf 109411004637315) (leaf 91819355463811)) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 84122371432583)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 92918464454791) (leaf 92919001325703)) (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 84122371432581)))) (.fork (.fork (leaf 92918464454789) (leaf 92919001325701)) (.fork (leaf 110511187370117) (.fork (leaf 110512261111941) (leaf 92919001391241))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 110511187435657) (leaf 110512261177481)) (.fork (leaf 110512261243017) (.fork (leaf 970605443289473469417939566600) (leaf 88520954880137)))) (.fork (.fork (leaf 4456841) (.fork (leaf 4571529) (leaf 85221614641283))) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95117487743109) (leaf 95118293082253)) (.fork (leaf 112711552868493) (.fork (leaf 112711552835717) (leaf 112711552966797)))) (.fork (.fork (leaf 87420906365063) (leaf 113809185431687)) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062))))) (.fork (.fork (.fork (leaf 985452865374135659451705769998) (leaf 114912857825423)) (.fork (leaf 4456847) (.fork (leaf 4489615) (leaf 88520417992845)))) (.fork (.fork (leaf 79724190703633) (leaf 114909770817677)) (.fork (leaf 990414902064898750246514917392) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [70, 80, 104] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)) (.fork (leaf 990405230067978467210733617168) (.fork (leaf 990414902064898750246649168008) (leaf 123709085196433)))) (.fork (.fork (leaf 4424081) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4571537))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 99516339658901) (leaf 99516071190661)) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 1000319631452557347465475424276)))) (.fork (.fork (leaf 101716973527189) (.fork (leaf 119311307055253) (leaf 134704470073493))) (.fork (leaf 4473237) (.fork (leaf 4522389) (leaf 4571541))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 78, 66, 90, 106, 10] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 90, 92] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 106, 108] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 87421443301511) (leaf 100615985504407)) (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239)))) (.fork (.fork (leaf 118209782161559) (leaf 101717107744919)) (.fork (leaf 119311441272983) (.fork (leaf 84122774184073) (leaf 88520954929289))))) (.fork (.fork (.fork (leaf 119307817394327) (leaf 88520954929177)) (.fork (leaf 88520954912905) (.fork (leaf 101715631349909) (leaf 119307817394325)))) (.fork (.fork (leaf 88520954912793) (leaf 119307280490521)) (.fork (leaf 101715631349897) (.fork (leaf 119307817394313) (leaf 88520954814489)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 91, 92] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 108] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 108, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [80, 68, 92] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [80, 68, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [80, 68, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 119309428072601) (leaf 101715631349785)) (.fork (leaf 119307817394201) (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936)))) (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240)) (.fork (leaf 1010224359954776731096469012504) (.fork (leaf 1010214688548219814063071363096) (leaf 106115288539289))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [80, 92, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [80, 92, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [80, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 92, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123709622067353) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393)))) (.fork (.fork (leaf 4538777) (.fork (leaf 4571545) (leaf 1015176725534081272640691126410))) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4522395) (leaf 4571547)) (.fork (leaf 88521223397517) (.fork (leaf 121506840682651) (leaf 1020129090227928585098253926428)))) (.fork (.fork (leaf 4489629) (leaf 88521357615255)) (.fork (leaf 88521357615247) (.fork (leaf 105014166282395) (leaf 122606352326811))))) (.fork (.fork (.fork (leaf 122608365592731) (leaf 88521357598865)) (.fork (leaf 106113677910169) (.fork (leaf 123705863954585) (leaf 88521223381137)))) (.fork (.fork (leaf 106113677893785) (leaf 123705863938201)) (.fork (leaf 106113677861009) (.fork (leaf 123705863905425) (leaf 123708011454617)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123708011454609) (leaf 1030033819615609698666218127392)) (.fork (leaf 4424097) (.fork (leaf 4489633) (leaf 4571553)))) (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 99517413531813))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 100617059377319)))) (.fork (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719))) (.fork (leaf 127005875314855) (.fork (leaf 1044890913106887354177939357734) (leaf 101717107876007))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 1049843277800734667185862017064) (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928)))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168)) (.fork (leaf 1049828770395719859609753681960) (.fork (leaf 4424105) (leaf 4473257))))) (.fork (.fork (.fork (leaf 4506025) (leaf 4555177)) (.fork (leaf 4571561) (.fork (leaf 1054795642494563965795006758954) (leaf 4489643)))) (.fork (.fork (leaf 97318390243373) (leaf 103915728511021)) (.fork (leaf 97318390046765) (.fork (leaf 130304007577645) (leaf 103915460010029)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95118829920301) (leaf 130303739076653)) (.fork (leaf 103915459813421) (.fork (leaf 130304812884013) (leaf 130303738880045)))) (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 4489645)) (.fork (leaf 96218744414351) (.fork (leaf 105015105871919) (leaf 131403384938639))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 131404458745903) (leaf 97318524526761)) (.fork (leaf 106114751783085) (.fork (leaf 97318524526737) (leaf 132503030849709)))) (.fork (.fork (leaf 106114751766697) (.fork (leaf 97318390276241) (leaf 132503030833321))) (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 132503030833297))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 102816619602099) (leaf 133603213615283)) (.fork (leaf 133603213631667) (.fork (leaf 101717107974323) (leaf 134702322573461)))) (.fork (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)) (.fork (leaf 1079557465521065160616904392756) (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004))))) (.fork (.fork (.fork (leaf 1079540540559590555808458506292) (leaf 1079557465668652625655670014100)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269)))) (.fork (.fork (leaf 4522421) (leaf 4571573)) (.fork (leaf 105015642841255) (.fork (leaf 135802505322675) (leaf 100617327796375)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 93, 121] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 121] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 122] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 135801968418983) (leaf 135801968418967)) (.fork (leaf 135802505322663) (.fork (leaf 135802505322647) (leaf 1084509830362490931463398277174)))) (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 1084509830362490931464203714614)) (.fork (leaf 1084492905179650891422031331382) (.fork (leaf 106115691389111) (leaf 136905775063223))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 75, 123] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 83, 123] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 75, 123] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 123, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4555191) (leaf 101717107974313)) (.fork (leaf 101717107974297) (.fork (leaf 136901614297269) (leaf 106115288719529)))) (.fork (.fork (leaf 106115288719513) (.fork (leaf 101717107875993) (leaf 136901614297257))) (.fork (leaf 136901614297241) (.fork (leaf 106115288703145) (leaf 106115288703129))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 124] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 76, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 101716973658265)) (.fork (leaf 136901614280873) (.fork (leaf 136901614280857) (leaf 106115288604825)))) (.fork (.fork (leaf 136902151184553) (leaf 136902151184537)) (.fork (leaf 136901614182553) (.fork (leaf 138001528610971) (leaf 102816351084699))))) (.fork (.fork (.fork (leaf 138001260109979) (leaf 106115557187757)) (.fork (leaf 103916399665325) (.fork (leaf 106115557138605) (leaf 106115557073053)))) (.fork (.fork (leaf 139101174472877) (leaf 103915996946589)) (.fork (leaf 139100905971885) (.fork (leaf 139100905906333) (leaf 106115691405495)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 76] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 76, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [84, 76, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [86, 78, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106115691372703) (leaf 1104319288879598739917588643902)) (.fork (leaf 4456895) (.fork (leaf 4489663) (leaf 141300197630113)))) (.fork (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)) (.fork (leaf 1109271653573455062323789299776) (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [88, 80, 128] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4571585)))) (.fork (.fork (leaf 4596271) (.fork (leaf 124807791796355) (leaf 124807926014083))) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 117111747322053))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 112713432342661) (leaf 125907571875973)) (.fork (leaf 125908377247941) (.fork (leaf 117111747289221) (leaf 1119166712108040132263515553860)))) (.fork (.fork (leaf 1119166712108022117865006071876) (leaf 1119166712108040133912984830020)) (.fork (leaf 114912724066501) (.fork (leaf 119311307448517) (leaf 121510330736837))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 114, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 114, 34] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4424133) (leaf 4473285)) (.fork (leaf 4538821) (.fork (leaf 4587973) (leaf 118211393167559)))) (.fork (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 118210990497927))) (.fork (leaf 1124119076801887445271303995462) (.fork (leaf 114912858284231) (leaf 119311441666247))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4587975) (leaf 119310502125705)) (.fork (leaf 128107668906181) (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)))) (.fork (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800)) (.fork (leaf 1129066605497276867736515969096) (.fork (leaf 1129071441495734758279361364040) (leaf 132506789224649))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 68] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136904835801289) (leaf 4424137)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825)))) (.fork (.fork (leaf 4587977) (.fork (leaf 120410416455883) (leaf 129206509478091))) (.fork (leaf 1134023806189564056888371396682) (.fork (leaf 114912858317003) (leaf 4407755))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4489675) (leaf 4587979)) (.fork (leaf 1138976170883411369896294056012) (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)))) (.fork (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372)) (.fork (leaf 1138976170883411369896697167948) (.fork (leaf 4506061) (leaf 131405532717255))))) (.fork (.fork (.fork (leaf 131406606491851) (leaf 131405532717199)) (.fork (leaf 131406606491847) (.fork (leaf 131405532684431) (leaf 131406606491791)))) (.fork (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535060736335292688089166)) (.fork (leaf 1143923699357457876775989264462) (.fork (leaf 1143928535577249675705230868558) (leaf 132507191877839)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 119, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 119] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 119, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [111, 119, 71] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4489679) (leaf 4587983)) (.fork (leaf 114912858317001) (.fork (leaf 123709085573325) (leaf 132505178595533)))) (.fork (.fork (leaf 114912858316945) (leaf 132505178595529)) (.fork (leaf 114912858284177) (.fork (leaf 132506252353743) (leaf 123709085573265))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132505178595473) (leaf 123709085556937)) (.fork (leaf 132505178579145) (.fork (leaf 114912724066449) (leaf 132506252353741)))) (.fork (.fork (leaf 123709085556881) (.fork (leaf 132505178579089) (leaf 132506252353737))) (.fork (leaf 123709085524113) (.fork (leaf 132505178546321) (leaf 132506252353681))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 133605092925651) (leaf 1153833264669805403740172337234)) (.fork (leaf 119311441764563) (.fork (leaf 4587987) (leaf 134704738771141)))) (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629216065251710269030484)) (.fork (leaf 1158778375661147563935220793428) (.fork (leaf 1158785629363652716749034913876) (leaf 136905641107669))))) (.fork (.fork (.fork (leaf 4424149) (leaf 4473301)) (.fork (leaf 4522453) (.fork (leaf 4587989) (leaf 135804653068487)))) (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 1163737994057491022556762914902)) (.fork (leaf 1163730740281207899548793618518) (.fork (leaf 123710025179351) (leaf 136905775325399)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 121] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 122] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 123] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4587991) (leaf 119311441764553)) (.fork (leaf 136903762043093) (.fork (leaf 119311441764505) (leaf 123709622509769)))) (.fork (.fork (leaf 136904298930391) (leaf 123709622509721)) (.fork (leaf 136903762043081) (.fork (leaf 119311441666201) (leaf 136903762043033))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123709622493385) (leaf 136904298930389)) (.fork (leaf 123709622493337) (.fork (leaf 136903762026697) (leaf 119311307448473)))) (.fork (.fork (leaf 136903762026649) (.fork (leaf 136904298930377) (leaf 123709622395033))) (.fork (leaf 136904298930329) (.fork (leaf 136903761928345) (leaf 121510733373595))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138003542139035) (leaf 122610245066907)) (.fork (leaf 122610245001371) (.fork (leaf 138003676356763) (leaf 120410684874907)))) (.fork (.fork (leaf 138003407790235) (leaf 123709890977997)) (.fork (leaf 139103322218715) (.fork (leaf 121510733455565) (leaf 139103053766861))))) (.fork (.fork (.fork (leaf 123709890928845) (leaf 139103322218709)) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653)))) (.fork (.fork (leaf 139103053717709) (leaf 139103053717661)) (.fork (leaf 139103053652125) (.fork (leaf 141304224555229) (leaf 123710025195727)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 105, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 101, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [110, 112, 126, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123710025162959) (leaf 123710025097375)) (.fork (leaf 122610245099727) (.fork (leaf 1183547452574598831010953281630) (leaf 4407775)))) (.fork (.fork (leaf 4456927) (leaf 141302345490593)) (.fork (leaf 141302345375905) (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 128, 80] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [104, 128, 80] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1188499817268455153417153937504) (leaf 1188490447982663666200514658400)) (.fork (leaf 1188499817268455153417691201632) (.fork (leaf 4424161) (leaf 4456929)))) (.fork (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849))) (.fork (leaf 4563499) (.fork (leaf 4588001) (leaf 127008962797667))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide))⟩⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 129207986053219) (leaf 125909316690019)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4407779) (leaf 4473315)))) (.fork (.fork (leaf 4506083) (leaf 4555235)) (.fork (leaf 4588003) (.fork (leaf 134705812644067) (leaf 128108474425541))))) (.fork (.fork (.fork (leaf 128108474425509) (leaf 1198399711211152762293703704676)) (.fork (leaf 4588005) (.fork (leaf 131407277777123) (leaf 128108608643239)))) (.fork (.fork (leaf 131407143526599) (leaf 131407143526567)) (.fork (leaf 127008828350631) (.fork (leaf 136905372803303) (leaf 132506789404873)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 82] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132506789404841) (leaf 128108608430249)) (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 132506789388457)))) (.fork (.fork (leaf 128108474212521) (leaf 136905372803273)) (.fork (leaf 136905372803241) (.fork (leaf 132506789159081) (leaf 136904835670185))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1208304440340565946931072008296) (leaf 1208304440598833875863278780520)) (.fork (leaf 141303956250857) (.fork (leaf 4424169) (leaf 4473321)))) (.fork (.fork (leaf 138004750229731) (.fork (leaf 131407411962059) (leaf 138004481728715))) (.fork (leaf 132507057873069) (.fork (leaf 139104127639725) (leaf 132507057823917))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 132507057627309)) (.fork (leaf 139104127590573) (.fork (leaf 130307497500845) (leaf 139104127393965)))) (.fork (.fork (leaf 132507192090831) (leaf 132507192058063)) (.fork (leaf 132507191861423) (.fork (leaf 141303419363561) (leaf 1228113899115946189564484649072))))) (.fork (.fork (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)) (.fork (leaf 1228109365533442170262822191216) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)))) (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4530727)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4555249) (leaf 4588017)) (.fork (leaf 138005152948451) (.fork (leaf 134706483716307) (leaf 138005287166179)))) (.fork (.fork (leaf 135805995344083) (leaf 138005018599635)) (.fork (leaf 138005018599603) (.fork (leaf 139104933028083) (leaf 139104664576213))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 106] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139104664576181) (leaf 134706483601589)) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641074869)))) (.fork (.fork (leaf 139104664461525) (.fork (leaf 139104664461493) (leaf 139104664330421))) (.fork (leaf 134705544077493) (.fork (leaf 1238015001726190974494014079092) (leaf 1238016210762704572061983342708))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 114, 106, 90, 58] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 90, 58] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1238016210762704572061983604852) (leaf 141304224751861)) (.fork (leaf 4473333) (.fork (leaf 4588021) (leaf 136905775538359)))) (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 1242968575345848894931856703606) (.fork (leaf 4522487) (leaf 4555255))))) (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928)) (.fork (leaf 1247918824308831417896466317432) (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)))) (.fork (.fork (leaf 1247920940039705221737177874552) (leaf 4424185)) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4497955)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [122, 124, 126, 128] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4588025) (.fork (leaf 139105067229403) (leaf 139105067229371)))) (.fork (.fork (leaf 139105067229307) (leaf 139105067163867)) (.fork (leaf 139105067163771) (.fork (leaf 139105067032699) (leaf 139105066770555))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1257824460501553204927940493436) (leaf 4424189)) (.fork (leaf 4440573) (.fork (leaf 4465183) (leaf 4489725)))) (.fork (.fork (leaf 4522493) (.fork (leaf 4555261) (leaf 4588029))) (.fork (leaf 4432411) (.fork (leaf 141304224751857) (leaf 141304224751841))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide))⟩⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 141304224751809) (leaf 141304224686305)) (.fork (leaf 141304224686273) (.fork (leaf 141304224555201) (leaf 141303956250849)))) (.fork (.fork (leaf 141303956250817) (leaf 141303419248833)) (.fork (leaf 1267728283084220674326203465856) (.fork (leaf 4489729) (leaf 1089541))))) (.fork (.fork (.fork (leaf 1122313) (leaf 1155085)) (.fork (leaf 1171471) (.fork (leaf 1204243) (leaf 1220629)))) (.fork (.fork (leaf 1237015) (leaf 1286173)) (.fork (leaf 1318945) (.fork (leaf 1351717) (leaf 1368103)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 5 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 6 (by decide)),⟨(Wedge.Fifth.gone h fit 8 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 13 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 15 (by decide)),⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1384489) (leaf 1400875)) (.fork (leaf 1450033) (.fork (leaf 1515577) (leaf 1548349)))) (.fork (.fork (leaf 1564735) (leaf 1581121)) (.fork (leaf 1613893) (.fork (leaf 1630279) (leaf 1646665))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 19 (by decide)),(Wedge.Fifth.gone h fit 20 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 23 (by decide)),⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 31 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 33 (by decide)),⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 35 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1663051) (leaf 1679437)) (.fork (leaf 1695823) (.fork (leaf 1712209) (leaf 1728595)))) (.fork (.fork (leaf 1777753) (.fork (leaf 1810525) (leaf 1826911))) (.fork (leaf 1843297) (.fork (leaf 1876069) (leaf 1908841))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 37 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 38 (by decide)),⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 43 (by decide)),⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 47 (by decide)),⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1941613) (leaf 1957999)) (.fork (leaf 1974385) (.fork (leaf 2007157) (leaf 2023543)))) (.fork (.fork (leaf 2039929) (leaf 2072701)) (.fork (leaf 2105473) (.fork (leaf 84122370514961) (leaf 96216998600721))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 53 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 55 (by decide)),⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 59 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 63 (by decide)),⟨(uniqueC h sub rfl (by decide) 7 11 (by decide)),(uniqueC h sub rfl (by decide) 7 22 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 118207231483921) (leaf 137998441078801)) (.fork (leaf 99516070404121) (.fork (leaf 137998977949721) (leaf 138000991215671)))) (.fork (.fork (leaf 138003004481621) (.fork (leaf 9664815120) (leaf 1138707))) (.fork (leaf 11275427880) (.fork (leaf 12214951990) (leaf 14228217940))))) :=
  ⟨⟨⟨(uniqueC h sub rfl (by decide) 7 42 (by decide)),(uniqueC h sub rfl (by decide) 7 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 11 25 (by decide)),⟨(uniqueC h sub rfl (by decide) 11 60 (by decide)),(uniqueC h sub rfl (by decide) 26 60 (by decide))⟩⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 41 60 (by decide)),⟨(jointC h 4 1 7 0 (by decide)),(jointC h 4 1 8 0 (by decide))⟩⟩,⟨(jointC h 4 1 19 0 (by decide)),⟨(jointC h 4 1 26 0 (by decide)),(jointC h 4 1 41 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 15033524320) (leaf 16107266160)) (.fork (leaf 16644137080) (.fork (leaf 16912572540) (leaf 9663832080)))) (.fork (.fork (leaf 105562780467216) (leaf 116557896908816)) (.fork (leaf 123154966773776) (.fork (leaf 131951059927056) (leaf 136349106503696))))) :=
  ⟨⟨⟨(jointC h 4 1 47 0 (by decide)),(jointC h 4 1 55 0 (by decide))⟩,⟨(jointC h 4 1 59 0 (by decide)),⟨(jointC h 4 1 61 0 (by decide)),(jointC h 7 0 8 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 31 0 (by decide)),(jointC h 7 0 41 0 (by decide))⟩,⟨(jointC h 7 0 47 0 (by decide)),⟨(jointC h 7 0 55 0 (by decide)),(jointC h 7 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138548129792016) (leaf 1335315)) (.fork (leaf 11274616851) (.fork (leaf 12080021523) (leaf 12214255635)))) (.fork (.fork (leaf 12885426195) (.fork (leaf 1597459) (leaf 13422362643))) (.fork (leaf 13690830867) (.fork (leaf 13825064979) (leaf 14227767315))))) :=
  ⟨⟨⟨(jointC h 7 0 61 0 (by decide)),(jointC h 8 0 16 1 (by decide))⟩,⟨(jointC h 8 0 19 0 (by decide)),⟨(jointC h 8 0 25 0 (by decide)),(jointC h 8 0 26 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 0 31 0 (by decide)),⟨(jointC h 8 0 32 1 (by decide)),(jointC h 8 0 35 0 (by decide))⟩⟩,⟨(jointC h 8 0 37 0 (by decide)),⟨(jointC h 8 0 38 0 (by decide)),(jointC h 8 0 41 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 14362001427) (leaf 15033171987)) (.fork (leaf 16107044883) (.fork (leaf 16643981331) (leaf 16912449555)))) (.fork (.fork (leaf 11275624488) (leaf 12080930868)) (.fork (leaf 12215148598) (.fork (leaf 12886237248) (leaf 14228414548))))) (.fork (.fork (.fork (leaf 14362632278) (leaf 15033172003)) (.fork (leaf 15033720928) (.fork (leaf 16107462768) (leaf 16644333688)))) (.fork (.fork (leaf 16912769148) (leaf 98967321215016)) (.fork (leaf 100066832859176) (.fork (leaf 105564391079976) (leaf 13087604776)))))) :=
  ⟨⟨⟨⟨(jointC h 8 0 42 0 (by decide)),(jointC h 8 0 47 0 (by decide))⟩,⟨(jointC h 8 0 55 0 (by decide)),⟨(jointC h 8 0 59 0 (by decide)),(jointC h 8 0 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 1 19 0 (by decide)),(jointC h 16 1 25 0 (by decide))⟩,⟨(jointC h 16 1 26 0 (by decide)),⟨(jointC h 16 1 31 0 (by decide)),(jointC h 16 1 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 16 1 42 0 (by decide)),(jointC h 16 0 47 0 (by decide))⟩,⟨(jointC h 16 1 47 0 (by decide)),⟨(jointC h 16 1 55 0 (by decide)),(jointC h 16 1 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 1 61 0 (by decide)),(jointC h 19 0 25 0 (by decide))⟩,⟨(jointC h 19 0 26 0 (by decide)),⟨(jointC h 19 0 31 0 (by decide)),(jointC h 19 0 32 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 109962437656616) (leaf 113260972589096)) (.fork (leaf 116559507521576) (.fork (leaf 117659019165736) (leaf 123156577386536)))) (.fork (.fork (leaf 131952670539816) (leaf 136350717116456)) (.fork (leaf 138549740404776) (.fork (leaf 100067638165556) (leaf 105565196386356))))) :=
  ⟨⟨⟨(jointC h 19 0 35 0 (by decide)),(jointC h 19 0 38 0 (by decide))⟩,⟨(jointC h 19 0 41 0 (by decide)),⟨(jointC h 19 0 42 0 (by decide)),(jointC h 19 0 47 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 19 0 55 0 (by decide)),(jointC h 19 0 59 0 (by decide))⟩,⟨(jointC h 19 0 61 0 (by decide)),⟨(jointC h 25 0 26 0 (by decide)),(jointC h 25 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 113261777895476) (.fork (leaf 116560312827956) (leaf 117659824472116)))) (.fork (.fork (leaf 123157382692916) (.fork (leaf 131953475846196) (leaf 136351522422836))) (.fork (leaf 138550545711156) (.fork (leaf 105565330604086) (leaf 13087719478))))) :=
  ⟨⟨⟨(jointC h 25 0 32 1 (by decide)),(jointC h 25 0 35 0 (by decide))⟩,⟨(jointC h 25 0 38 0 (by decide)),⟨(jointC h 25 0 41 0 (by decide)),(jointC h 25 0 42 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 25 0 47 0 (by decide)),⟨(jointC h 25 0 55 0 (by decide)),(jointC h 25 0 59 0 (by decide))⟩⟩,⟨(jointC h 25 0 61 0 (by decide)),⟨(jointC h 26 0 31 0 (by decide)),(jointC h 26 0 32 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 109963377180726) (leaf 113261912113206)) (.fork (leaf 116560447045686) (.fork (leaf 117659958689846) (leaf 123157516910646)))) (.fork (.fork (leaf 131953610063926) (leaf 136351656640566)) (.fork (leaf 138550679928886) (.fork (leaf 13087801408) (leaf 109964048269376))))) (.fork (.fork (.fork (leaf 113262583201856) (leaf 116561118134336)) (.fork (leaf 117660629778496) (.fork (leaf 123158187999296) (leaf 131954281152576)))) (.fork (.fork (leaf 136352327729216) (leaf 138551351017536)) (.fork (leaf 13826023502) (.fork (leaf 14228676692) (leaf 14362894422)))))) :=
  ⟨⟨⟨⟨(jointC h 26 0 35 0 (by decide)),(jointC h 26 0 38 0 (by decide))⟩,⟨(jointC h 26 0 41 0 (by decide)),⟨(jointC h 26 0 42 0 (by decide)),(jointC h 26 0 47 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 26 0 55 0 (by decide)),(jointC h 26 0 59 0 (by decide))⟩,⟨(jointC h 26 0 61 0 (by decide)),⟨(jointC h 31 0 32 1 (by decide)),(jointC h 31 0 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 31 0 38 0 (by decide)),(jointC h 31 0 41 0 (by decide))⟩,⟨(jointC h 31 0 42 0 (by decide)),⟨(jointC h 31 0 47 0 (by decide)),(jointC h 31 0 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 31 0 59 0 (by decide)),(jointC h 31 0 61 0 (by decide))⟩,⟨(jointC h 32 1 38 0 (by decide)),⟨(jointC h 32 1 41 0 (by decide)),(jointC h 32 1 42 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 15033983072) (leaf 16107724912)) (.fork (leaf 16644595832) (.fork (leaf 16913031292) (leaf 113263120072776)))) (.fork (.fork (leaf 116561655005256) (leaf 123158724870216)) (.fork (leaf 131954818023496) (.fork (leaf 136352864600136) (leaf 138551887888456))))) :=
  ⟨⟨⟨(jointC h 32 1 47 0 (by decide)),(jointC h 32 1 55 0 (by decide))⟩,⟨(jointC h 32 1 59 0 (by decide)),⟨(jointC h 32 1 61 0 (by decide)),(jointC h 35 0 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 35 0 41 0 (by decide)),(jointC h 35 0 47 0 (by decide))⟩,⟨(jointC h 35 0 55 0 (by decide)),⟨(jointC h 35 0 59 0 (by decide)),(jointC h 35 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138552156323916) (leaf 116562057658446)) (.fork (leaf 131955220676686) (.fork (leaf 136353267253326) (leaf 138552290541646)))) (.fork (.fork (leaf 117661971955796) (.fork (leaf 123159530176596) (leaf 131955623329876))) (.fork (leaf 136353669906516) (.fork (leaf 138552693194836) (leaf 123159664394326))))) :=
  ⟨⟨⟨(jointC h 37 0 61 0 (by decide)),(jointC h 38 0 41 0 (by decide))⟩,⟨(jointC h 38 0 55 0 (by decide)),⟨(jointC h 38 0 59 0 (by decide)),(jointC h 38 0 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 41 0 42 0 (by decide)),⟨(jointC h 41 0 47 0 (by decide)),(jointC h 41 0 55 0 (by decide))⟩⟩,⟨(jointC h 41 0 59 0 (by decide)),⟨(jointC h 41 0 61 0 (by decide)),(jointC h 42 0 47 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131955757547606) (leaf 138552827412566)) (.fork (leaf 131956428636256) (.fork (leaf 136354475212896) (leaf 138553498501216)))) (.fork (.fork (leaf 136355548954736) (leaf 138554572243056)) (.fork (leaf 138555109113976) (.fork (leaf 2629771) (leaf 3285131))))) (.fork (.fork (.fork (leaf 3350667) (leaf 3481739)) (.fork (leaf 3514507) (.fork (leaf 3580043) (leaf 3678347)))) (.fork (.fork (leaf 3743883) (leaf 3940491)) (.fork (leaf 4071563) (.fork (leaf 4137099) (leaf 4169867)))))) :=
  ⟨⟨⟨⟨(jointC h 42 0 55 0 (by decide)),(jointC h 42 0 61 0 (by decide))⟩,⟨(jointC h 47 0 55 0 (by decide)),⟨(jointC h 47 0 59 0 (by decide)),(jointC h 47 0 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 55 0 59 0 (by decide)),(jointC h 55 0 61 0 (by decide))⟩,⟨(jointC h 59 0 61 0 (by decide)),⟨(endpointC h 4 1 31 0 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 11 1 (by decide)),(endpointC h 4 1 19 1 (by decide))⟩,⟨(endpointC h 4 1 21 1 (by decide)),⟨(endpointC h 4 1 25 1 (by decide)),(endpointC h 4 1 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 35 1 (by decide)),(endpointC h 4 1 47 1 (by decide))⟩,⟨(endpointC h 4 1 55 1 (by decide)),⟨(endpointC h 4 1 59 1 (by decide)),(endpointC h 4 1 61 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 21543125008) (leaf 32280543248)) (.fork (leaf 34159591440) (.fork (leaf 2236435) (leaf 2301971)))) (.fork (.fork (leaf 2433043) (leaf 2482195)) (.fork (leaf 2531347) (.fork (leaf 2547731) (leaf 2629651))))) :=
  ⟨⟨⟨(endpointC h 7 0 31 0 (by decide)),(endpointC h 7 0 47 1 (by decide))⟩,⟨(endpointC h 7 0 61 1 (by decide)),⟨(endpointC h 8 0 7 0 (by decide)),(endpointC h 8 0 11 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 0 19 0 (by decide)),(endpointC h 8 0 22 0 (by decide))⟩,⟨(endpointC h 8 0 25 0 (by decide)),⟨(endpointC h 8 0 26 0 (by decide)),(endpointC h 8 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2695187) (leaf 2727955)) (.fork (leaf 2793491) (.fork (leaf 2809875) (leaf 2891795)))) (.fork (.fork (leaf 3022867) (.fork (leaf 3088403) (leaf 3121171))) (.fork (leaf 3285011) (.fork (leaf 3350547) (leaf 3481619))))) :=
  ⟨⟨⟨(endpointC h 8 0 35 0 (by decide)),(endpointC h 8 0 37 0 (by decide))⟩,⟨(endpointC h 8 0 41 0 (by decide)),⟨(endpointC h 8 0 42 0 (by decide)),(endpointC h 8 0 47 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 0 55 0 (by decide)),⟨(endpointC h 8 0 59 0 (by decide)),(endpointC h 8 0 61 0 (by decide))⟩⟩,⟨(endpointC h 8 0 7 1 (by decide)),⟨(endpointC h 8 0 11 1 (by decide)),(endpointC h 8 0 19 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3514387) (leaf 3579923)) (.fork (leaf 3596307) (.fork (leaf 3678227) (leaf 3743763)))) (.fork (.fork (leaf 3776531) (leaf 3792915)) (.fork (leaf 3858451) (.fork (leaf 3940371) (leaf 4071443))))) :=
  ⟨⟨⟨(endpointC h 8 0 21 1 (by decide)),(endpointC h 8 0 25 1 (by decide))⟩,⟨(endpointC h 8 0 26 1 (by decide)),⟨(endpointC h 8 0 31 1 (by decide)),(endpointC h 8 0 35 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 0 37 1 (by decide)),(endpointC h 8 0 38 1 (by decide))⟩,⟨(endpointC h 8 0 42 1 (by decide)),⟨(endpointC h 8 0 47 1 (by decide)),(endpointC h 8 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4136979) (leaf 4169747)) (.fork (leaf 2236579) (.fork (leaf 2433059) (leaf 2433187)))) (.fork (.fork (leaf 2629795) (.fork (leaf 2810019) (leaf 2891939))) (.fork (leaf 3023011) (.fork (leaf 3088547) (leaf 3285155))))) :=
  ⟨⟨⟨(endpointC h 8 0 59 1 (by decide)),(endpointC h 8 0 61 1 (by decide))⟩,⟨(endpointC h 16 1 7 0 (by decide)),⟨(endpointC h 16 0 19 0 (by decide)),(endpointC h 16 1 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 31 0 (by decide)),⟨(endpointC h 16 1 42 0 (by decide)),(endpointC h 16 1 47 0 (by decide))⟩⟩,⟨(endpointC h 16 1 55 0 (by decide)),⟨(endpointC h 16 1 59 0 (by decide)),(endpointC h 16 1 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3350691) (leaf 3481763)) (.fork (leaf 3514531) (.fork (leaf 3580067) (leaf 3678371)))) (.fork (.fork (leaf 3743907) (leaf 3842211)) (.fork (leaf 3940515) (.fork (leaf 4071587) (leaf 4137123))))) :=
  ⟨⟨⟨(endpointC h 16 1 11 1 (by decide)),(endpointC h 16 1 19 1 (by decide))⟩,⟨(endpointC h 16 1 21 1 (by decide)),⟨(endpointC h 16 1 25 1 (by decide)),(endpointC h 16 1 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 35 1 (by decide)),(endpointC h 16 1 41 1 (by decide))⟩,⟨(endpointC h 16 1 47 1 (by decide)),⟨(endpointC h 16 1 55 1 (by decide)),(endpointC h 16 1 59 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4169891) (leaf 18322096168)) (.fork (leaf 21543321640) (.fork (leaf 22348628008) (leaf 22482845736)))) (.fork (.fork (leaf 23690805288) (.fork (leaf 25301418024) (leaf 26912030760))) (.fork (leaf 27448901672) (.fork (leaf 29327949864) (leaf 30133256232))))) :=
  ⟨⟨⟨(endpointC h 16 1 61 1 (by decide)),(endpointC h 19 0 7 0 (by decide))⟩,⟨(endpointC h 19 0 31 0 (by decide)),⟨(endpointC h 19 0 37 0 (by decide)),(endpointC h 19 0 38 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 19 0 47 0 (by decide)),⟨(endpointC h 19 0 59 0 (by decide)),(endpointC h 19 0 7 1 (by decide))⟩⟩,⟨(endpointC h 19 0 11 1 (by decide)),⟨(endpointC h 19 0 25 1 (by decide)),(endpointC h 19 0 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30670127144) (leaf 32280739880)) (.fork (leaf 33354481704) (.fork (leaf 33891352616) (leaf 34159788072)))) (.fork (.fork (leaf 18322194484) (leaf 19932807220)) (.fork (leaf 21543419956) (.fork (leaf 23690903604) (leaf 25301516340))))) (.fork (.fork (.fork (leaf 25569951796) (leaf 26912129076)) (.fork (leaf 27448999988) (.fork (leaf 28522741812) (leaf 29462265908)))) (.fork (.fork (leaf 30133354548) (leaf 30670225460)) (.fork (leaf 31072878644) (.fork (leaf 31475531828) (leaf 32280838196)))))) :=
  ⟨⟨⟨⟨(endpointC h 19 0 35 1 (by decide)),(endpointC h 19 0 47 1 (by decide))⟩,⟨(endpointC h 19 0 55 1 (by decide)),⟨(endpointC h 19 0 59 1 (by decide)),(endpointC h 19 0 61 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 7 0 (by decide)),(endpointC h 25 0 19 0 (by decide))⟩,⟨(endpointC h 25 0 31 0 (by decide)),⟨(endpointC h 25 0 47 0 (by decide)),(endpointC h 25 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 61 0 (by decide)),(endpointC h 25 0 7 1 (by decide))⟩,⟨(endpointC h 25 0 11 1 (by decide)),⟨(endpointC h 25 0 19 1 (by decide)),(endpointC h 25 0 26 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 31 1 (by decide)),(endpointC h 25 0 35 1 (by decide))⟩,⟨(endpointC h 25 0 38 1 (by decide)),⟨(endpointC h 25 0 41 1 (by decide)),(endpointC h 25 0 47 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 33354580020) (leaf 18322210870)) (.fork (leaf 19932823606) (.fork (leaf 20335476790) (leaf 20738129974)))) (.fork (.fork (leaf 22348742710) (leaf 22482960438)) (.fork (leaf 23690919990) (.fork (leaf 24764661814) (leaf 25301532726))))) :=
  ⟨⟨⟨(endpointC h 25 0 55 1 (by decide)),(endpointC h 26 0 7 0 (by decide))⟩,⟨(endpointC h 26 0 19 0 (by decide)),⟨(endpointC h 26 0 22 0 (by decide)),(endpointC h 26 0 25 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 37 0 (by decide)),(endpointC h 26 0 38 0 (by decide))⟩,⟨(endpointC h 26 0 47 0 (by decide)),⟨(endpointC h 26 0 55 0 (by decide)),(endpointC h 26 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25569968182) (leaf 26106839094)) (.fork (leaf 26912145462) (.fork (leaf 27449016374) (leaf 28522758198)))) (.fork (.fork (leaf 28791193654) (.fork (leaf 29328064566) (leaf 30133370934))) (.fork (leaf 30670241846) (.fork (leaf 32280854582) (leaf 33354596406))))) :=
  ⟨⟨⟨(endpointC h 26 0 61 0 (by decide)),(endpointC h 26 0 1 1 (by decide))⟩,⟨(endpointC h 26 0 7 1 (by decide)),⟨(endpointC h 26 0 11 1 (by decide)),(endpointC h 26 0 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 21 1 (by decide)),⟨(endpointC h 26 0 25 1 (by decide)),(endpointC h 26 0 31 1 (by decide))⟩⟩,⟨(endpointC h 26 0 35 1 (by decide)),⟨(endpointC h 26 0 47 1 (by decide)),(endpointC h 26 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33891467318) (leaf 34159902774)) (.fork (leaf 18322292800) (.fork (leaf 19932905536) (leaf 22348824640)))) (.fork (.fork (leaf 23691001920) (leaf 25301614656)) (.fork (leaf 26912227392) (.fork (leaf 27449098304) (leaf 28522840128))))) (.fork (.fork (.fork (leaf 30670323776) (leaf 32280936512)) (.fork (leaf 33354678336) (.fork (leaf 33891549248) (leaf 34159984704)))) (.fork (.fork (leaf 2236611) (leaf 2433091)) (.fork (leaf 2433219) (.fork (leaf 2629827) (leaf 2891971)))))) :=
  ⟨⟨⟨⟨(endpointC h 26 0 59 1 (by decide)),(endpointC h 26 0 61 1 (by decide))⟩,⟨(endpointC h 31 0 7 0 (by decide)),⟨(endpointC h 31 0 19 0 (by decide)),(endpointC h 31 0 37 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 47 0 (by decide)),(endpointC h 31 0 59 0 (by decide))⟩,⟨(endpointC h 31 0 7 1 (by decide)),⟨(endpointC h 31 0 11 1 (by decide)),(endpointC h 31 0 19 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 35 1 (by decide)),(endpointC h 31 0 47 1 (by decide))⟩,⟨(endpointC h 31 0 55 1 (by decide)),⟨(endpointC h 31 0 59 1 (by decide)),(endpointC h 31 0 61 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 7 0 (by decide)),(endpointC h 32 0 19 0 (by decide))⟩,⟨(endpointC h 32 1 19 0 (by decide)),⟨(endpointC h 32 1 31 0 (by decide)),(endpointC h 32 1 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3023043) (leaf 3121347)) (.fork (leaf 3285187) (.fork (leaf 3350723) (leaf 3481795)))) (.fork (.fork (leaf 3580099) (leaf 3678403)) (.fork (leaf 3743939) (.fork (leaf 3776707) (leaf 3793091))))) :=
  ⟨⟨⟨(endpointC h 32 1 55 0 (by decide)),(endpointC h 32 1 61 0 (by decide))⟩,⟨(endpointC h 32 1 7 1 (by decide)),⟨(endpointC h 32 1 11 1 (by decide)),(endpointC h 32 1 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 25 1 (by decide)),(endpointC h 32 1 31 1 (by decide))⟩,⟨(endpointC h 32 1 35 1 (by decide)),⟨(endpointC h 32 1 37 1 (by decide)),(endpointC h 32 1 38 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3842243) (leaf 3940547)) (.fork (leaf 4071619) (.fork (leaf 4137155) (leaf 4169923)))) (.fork (.fork (leaf 21543583816) (.fork (leaf 25570115656) (leaf 28522905672))) (.fork (leaf 32281002056) (.fork (leaf 33354743880) (leaf 18322407502))))) :=
  ⟨⟨⟨(endpointC h 32 1 41 1 (by decide)),(endpointC h 32 1 47 1 (by decide))⟩,⟨(endpointC h 32 1 55 1 (by decide)),⟨(endpointC h 32 1 59 1 (by decide)),(endpointC h 32 1 61 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 31 0 (by decide)),⟨(endpointC h 35 0 61 0 (by decide)),(endpointC h 35 0 19 1 (by decide))⟩⟩,⟨(endpointC h 35 0 47 1 (by decide)),⟨(endpointC h 35 0 55 1 (by decide)),(endpointC h 38 0 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21543632974) (leaf 22080503886)) (.fork (leaf 23691116622) (.fork (leaf 25301729358) (leaf 27449213006)))) (.fork (.fork (leaf 28522954830) (leaf 33354793038)) (.fork (leaf 19933069396) (.fork (leaf 21543682132) (leaf 22348988500))))) (.fork (.fork (.fork (leaf 23691165780) (leaf 26912391252)) (.fork (leaf 28523003988) (.fork (leaf 30133616724) (leaf 32281100372)))) (.fork (.fork (leaf 33354842196) (leaf 33891713108)) (.fork (leaf 34160148564) (.fork (leaf 19933085782) (leaf 21543698518)))))) :=
  ⟨⟨⟨⟨(endpointC h 38 0 31 0 (by decide)),(endpointC h 38 0 35 0 (by decide))⟩,⟨(endpointC h 38 0 47 0 (by decide)),⟨(endpointC h 38 0 59 0 (by decide)),(endpointC h 38 0 11 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 19 1 (by decide)),(endpointC h 38 0 55 1 (by decide))⟩,⟨(endpointC h 41 0 19 0 (by decide)),⟨(endpointC h 41 0 31 0 (by decide)),(endpointC h 41 0 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 47 0 (by decide)),(endpointC h 41 0 7 1 (by decide))⟩,⟨(endpointC h 41 0 19 1 (by decide)),⟨(endpointC h 41 0 31 1 (by decide)),(endpointC h 41 0 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 55 1 (by decide)),(endpointC h 41 0 59 1 (by decide))⟩,⟨(endpointC h 41 0 61 1 (by decide)),⟨(endpointC h 42 0 19 0 (by decide)),(endpointC h 42 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 23691182166) (leaf 26912407638)) (.fork (leaf 27449278550) (.fork (leaf 28523020374) (leaf 29328326742)))) (.fork (.fork (leaf 33891729494) (leaf 34160164950)) (.fork (leaf 18322554976) (.fork (leaf 20335820896) (leaf 20738474080))))) :=
  ⟨⟨⟨(endpointC h 42 0 47 0 (by decide)),(endpointC h 42 0 7 1 (by decide))⟩,⟨(endpointC h 42 0 11 1 (by decide)),⟨(endpointC h 42 0 19 1 (by decide)),(endpointC h 42 0 25 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 59 1 (by decide)),(endpointC h 42 0 61 1 (by decide))⟩,⟨(endpointC h 47 0 7 0 (by decide)),⟨(endpointC h 47 0 22 0 (by decide)),(endpointC h 47 0 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 20872691808) (leaf 21543780448)) (.fork (leaf 22349086816) (.fork (leaf 27449360480) (leaf 28523102304)))) (.fork (.fork (leaf 29328408672) (.fork (leaf 30670585952) (leaf 32281198688))) (.fork (leaf 33891811424) (.fork (leaf 34160246880) (leaf 19933298800))))) :=
  ⟨⟨⟨(endpointC h 47 0 26 0 (by decide)),(endpointC h 47 0 31 0 (by decide))⟩,⟨(endpointC h 47 0 37 0 (by decide)),⟨(endpointC h 47 0 11 1 (by decide)),(endpointC h 47 0 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 47 0 25 1 (by decide)),⟨(endpointC h 47 0 35 1 (by decide)),(endpointC h 47 0 47 1 (by decide))⟩⟩,⟨(endpointC h 47 0 59 1 (by decide)),⟨(endpointC h 47 0 61 1 (by decide)),(endpointC h 55 0 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 20335951984) (leaf 20738605168)) (.fork (leaf 21543911536) (.fork (leaf 23691395184) (leaf 25302007920)))) (.fork (.fork (leaf 27449491568) (leaf 28523233392)) (.fork (leaf 30133846128) (.fork (leaf 30670717040) (leaf 31476023408))))) :=
  ⟨⟨⟨(endpointC h 55 0 22 0 (by decide)),(endpointC h 55 0 25 0 (by decide))⟩,⟨(endpointC h 55 0 31 0 (by decide)),⟨(endpointC h 55 0 47 0 (by decide)),(endpointC h 55 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 11 1 (by decide)),(endpointC h 55 0 19 1 (by decide))⟩,⟨(endpointC h 55 0 31 1 (by decide)),⟨(endpointC h 55 0 35 1 (by decide)),(endpointC h 55 0 41 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 32281329776) (leaf 33891942512)) (.fork (leaf 34160377968) (.fork (leaf 19933364344) (leaf 20738670712)))) (.fork (.fork (leaf 21543977080) (.fork (leaf 26912686200) (leaf 27449557112))) (.fork (leaf 28523298936) (.fork (leaf 29328605304) (leaf 30133911672))))) :=
  ⟨⟨⟨(endpointC h 55 0 47 1 (by decide)),(endpointC h 55 0 59 1 (by decide))⟩,⟨(endpointC h 55 0 61 1 (by decide)),⟨(endpointC h 59 0 19 0 (by decide)),(endpointC h 59 0 25 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 31 0 (by decide)),⟨(endpointC h 59 0 7 1 (by decide)),(endpointC h 59 0 11 1 (by decide))⟩⟩,⟨(endpointC h 59 0 19 1 (by decide)),⟨(endpointC h 59 0 25 1 (by decide)),(endpointC h 59 0 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30670782584) (leaf 31476088952)) (.fork (leaf 32281395320) (.fork (leaf 33355137144) (leaf 34160443512)))) (.fork (.fork (leaf 18322784380) (leaf 19933397116)) (.fork (leaf 20738703484) (.fork (leaf 21544009852) (leaf 22080880764))))) :=
  ⟨⟨⟨(endpointC h 59 0 35 1 (by decide)),(endpointC h 59 0 41 1 (by decide))⟩,⟨(endpointC h 59 0 47 1 (by decide)),⟨(endpointC h 59 0 55 1 (by decide)),(endpointC h 59 0 61 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 7 0 (by decide)),(endpointC h 61 0 19 0 (by decide))⟩,⟨(endpointC h 61 0 25 0 (by decide)),⟨(endpointC h 61 0 31 0 (by decide)),(endpointC h 61 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 23691493500) (leaf 24765235324)) (.fork (leaf 25302106236) (.fork (leaf 27449589884) (leaf 28523331708)))) (.fork (.fork (leaf 30133944444) (.fork (leaf 30670815356) (leaf 31073468540))) (.fork (leaf 31476121724) (.fork (leaf 32281428092) (leaf 33355169916))))) :=
  ⟨⟨⟨(endpointC h 61 0 47 0 (by decide)),(endpointC h 61 0 55 0 (by decide))⟩,⟨(endpointC h 61 0 59 0 (by decide)),⟨(endpointC h 61 0 11 1 (by decide)),(endpointC h 61 0 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 31 1 (by decide)),⟨(endpointC h 61 0 35 1 (by decide)),(endpointC h 61 0 38 1 (by decide))⟩⟩,⟨(endpointC h 61 0 41 1 (by decide)),⟨(endpointC h 61 0 47 1 (by decide)),(endpointC h 61 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 4334095)) (.fork (leaf 22541666230281) (.fork (leaf 40133852274697) (leaf 40134926016521)))) (.fork (.fork (leaf 40134926082057) (leaf 57729259741193)) (.fork (leaf 41233498071043) (.fork (leaf 42334217707533) (leaf 43433863553039))))) (.fork (.fork (.fork (leaf 61028197326863) (leaf 18143082831881)) (.fork (leaf 79716807745551) (.fork (leaf 44532435656713) (leaf 79716807745545)))) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)) (.fork (leaf 673482905652448238364382052364) (.fork (leaf 673482905652448230117843501064) (leaf 673482904471784551806394269704)))))) (.fork (.fork (.fork (.fork (leaf 53331750035473) (leaf 4309265)) (.fork (leaf 4374801) (.fork (leaf 14844816416771) (leaf 14844950634499)))) (.fork (.fork (leaf 28039358603267) (leaf 45631544647683)) (.fork (leaf 46732801155093) (.fork (leaf 84114854322197) (leaf 84116464934921))))) (.fork (.fork (.fork (leaf 84118612418569) (leaf 84118612680729)) (.fork (leaf 693273020434023940974270644232) (.fork (leaf 35736342700049) (leaf 53330676293657)))) (.fork (.fork (leaf 53330676293649) (.fork (leaf 70925010083873) (leaf 54428308889603))) (.fork (leaf 54428443107331) (.fork (leaf 29140078370853) (leaf 30239724216359))))))) (.fork (.fork (.fork (.fork (.fork (leaf 31339772715047) (leaf 732911281978543932467369508872)) (.fork (leaf 732911281978543932467369525256) (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960)) (.fork (leaf 66527500378153) (.fork (leaf 4260137) (leaf 4309289))))) (.fork (.fork (.fork (leaf 4374825) (leaf 95110776053797)) (.fork (leaf 95111849812011) (.fork (leaf 95111044505637) (leaf 95111849844781)))) (.fork (.fork (leaf 95115071070253) (leaf 95111849812005)) (.fork (leaf 95110776004621) (.fork (leaf 95115071037477) (leaf 95111849811981)))))) (.fork (.fork (.fork (.fork (leaf 95115071168557) (leaf 95115071037453)) (.fork (leaf 61027123585067) (.fork (leaf 61027123585063) (leaf 61026049777679)))) (.fork (.fork (leaf 747768374289135386171611070478) (leaf 69826437963823)) (.fork (leaf 26941189365801) (.fork (leaf 35737416622125) (leaf 26941189365777))))) (.fork (.fork (.fork (leaf 62125695688749) (leaf 35737416605737)) (.fork (leaf 26941055115281) (.fork (leaf 62125695672361) (leaf 35737416605713)))) (.fork (.fork (leaf 62126769446957) (.fork (leaf 62125695672337) (leaf 31339772813363))) (.fork (leaf 99513654485029) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716)) (.fork (leaf 762625468075538427215415115796) (.fork (leaf 762606125262424593148619816980) (leaf 66528305684533)))) (.fork (.fork (leaf 4243765) (leaf 65425170161703)) (.fork (leaf 767577834835439090877182820374) (.fork (leaf 767577834835439091427274178582) (leaf 767577834835412069279418597398))))) (.fork (.fork (.fork (leaf 767577834835439091427274276886) (leaf 767577832769376733023948816406)) (.fork (leaf 35738356228151) (.fork (leaf 35737953558581) (leaf 31339772813353)))) (.fork (.fork (leaf 31339772813337) (leaf 66524279136309)) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 66524816023607)))))) (.fork (.fork (.fork (.fork (leaf 31339772715033) (leaf 66524279136297)) (.fork (leaf 66524279136281) (.fork (leaf 35737953542185) (leaf 35737953542169)))) (.fork (.fork (leaf 66524816023605) (leaf 31339638497305)) (.fork (leaf 66524279119913) (.fork (leaf 66524279119897) (leaf 35737953443865))))) (.fork (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 66524279021593) (.fork (leaf 70926620696633) (leaf 35738221977645)))) (.fork (.fork (leaf 68723839311917) (.fork (leaf 68723570810925) (leaf 35738356211759))) (.fork (leaf 69823350956087) (.fork (leaf 69823350956079) (leaf 69823216672815))))))) (.fork (.fork (.fork (.fork (.fork (leaf 70927023349823) (leaf 35738222010401)) (.fork (leaf 792339658304644127970357018656) (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)))) (.fork (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)) (.fork (leaf 792339655980340863884071403552) (.fork (leaf 4292929) (leaf 4325697))))) (.fork (.fork (.fork (leaf 4374849) (leaf 4399639)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))) (.fork (.fork (leaf 46734412161093) (leaf 802244386511814693860875452420)) (.fork (leaf 48933972287557) (.fork (leaf 51132995575877) (leaf 4391237)))))) (.fork (.fork (.fork (.fork (leaf 47834058006599) (leaf 807196751205662006868798095366)) (.fork (leaf 48934106505287) (.fork (leaf 4391239) (leaf 44535120453701)))) (.fork (.fork (leaf 57730333745221) (leaf 48933166948361)) (.fork (leaf 57729259970569) (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080))))) (.fork (.fork (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208)) (.fork (leaf 812149115899509319876720771140) (.fork (leaf 66527500640329) (leaf 4391241)))) (.fork (.fork (leaf 817101480593356630685620125706) (.fork (leaf 44535523156043) (leaf 4309323))) (.fork (leaf 4342091) (.fork (leaf 51132458688581) (leaf 822053845287203943693542785036))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188)) (.fork (leaf 822053844696854088489839919116) (.fork (leaf 822053845287203943693542834244) (leaf 53332555735117)))) (.fork (.fork (leaf 4243789) (leaf 4309325)) (.fork (leaf 4342093) (.fork (leaf 52232104534087) (leaf 43435743043599))))) (.fork (.fork (.fork (leaf 52232104534031) (leaf 827006209390692394298373619726)) (.fork (leaf 62129856716879) (.fork (leaf 44535523156041) (leaf 53331750412365)))) (.fork (.fork (leaf 44535523155985) (leaf 53331750412361)) (.fork (leaf 44535523123217) (.fork (leaf 53331750412305) (leaf 53331750395977)))))) (.fork (.fork (.fork (.fork (leaf 62127843418185) (leaf 44535388905489)) (.fork (leaf 62128917192781) (.fork (leaf 53331750395921) (leaf 62128917192777)))) (.fork (.fork (leaf 53331750363153) (leaf 62127843385361)) (.fork (leaf 62128917192721) (.fork (leaf 64327672045637) (leaf 117105840857173))))) (.fork (.fork (.fork (leaf 841863304062539150880236142612) (leaf 841863304062557166928214507540)) (.fork (leaf 841863303177095435342177665044) (.fork (leaf 53332555800661) (leaf 66528305946709)))) (.fork (.fork (leaf 846815668756404478286534066198) (.fork (leaf 846815668756377456688769843222) (leaf 846815668756404478836625522710))) (.fork (leaf 846815667870933741150711365654) (.fork (leaf 846815668756404478836625522758) (leaf 53332287348821))))))) (.fork (.fork (.fork (.fork (.fork (leaf 48934106603593) (leaf 66526426882133)) (.fork (leaf 53332287348809) (.fork (leaf 66526963769431) (leaf 53332287348761)))) (.fork (.fork (leaf 66526426882121) (leaf 48934106505241)) (.fork (leaf 53332287332425) (.fork (leaf 66526963769429) (leaf 53332287332377))))) (.fork (.fork (.fork (leaf 66526426865737) (leaf 48933972287513)) (.fork (leaf 66526426865689) (.fork (leaf 66526963769417) (leaf 53332287234073)))) (.fork (.fork (leaf 66526963769369) (leaf 66526426767385)) (.fork (leaf 67626072629275) (.fork (leaf 53332555767885) (leaf 68725987057749)))))) (.fork (.fork (.fork (.fork (leaf 68725987057741) (leaf 68725718556749)) (.fork (leaf 53332690001999) (.fork (leaf 69825498701911) (leaf 69825498701903)))) (.fork (.fork (leaf 70927023611999) (leaf 871577492225609515379708264480)) (.fork (leaf 871577492225609516479219892256) (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248))))) (.fork (.fork (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296)) (.fork (leaf 4260193) (.fork (leaf 4325729) (leaf 4366867)))) (.fork (.fork (leaf 4391265) (.fork (leaf 876496006111077417330701516834) (leaf 4358499))) (.fork (leaf 4391267) (.fork (leaf 64328209031237) (leaf 57731273482311)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57731139051561) (leaf 66528037642313)) (.fork (leaf 66528037642281) (.fork (leaf 62129453998121) (leaf 66527500509225)))) (.fork (.fork (leaf 67627146567755) (leaf 68727060930605)) (.fork (leaf 62129722466349) (.fork (leaf 68726792429613) (leaf 68726792233005))))) (.fork (.fork (.fork (leaf 69826572574799) (leaf 69826572574767)) (.fork (leaf 62129856700463) (.fork (leaf 69826438094895) (leaf 70927023743087)))) (.fork (.fork (leaf 70926084202601) (leaf 911196409186092209084383756336)) (.fork (leaf 4334095) (.fork (leaf 68727597867123) (leaf 68727597867093)))))) (.fork (.fork (.fork (.fork (leaf 68727597867061) (leaf 66528305913909)) (.fork (leaf 68727329169461) (.fork (leaf 69827109511283) (leaf 69827109511271)))) (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 66528440148023) (.fork (leaf 69826975031351) (leaf 70927023808631))))) (.fork (.fork (.fork (leaf 66528440393833) (leaf 931005867666333555936184696888)) (.fork (leaf 931005867666333557035696324664) (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032)))) (.fork (.fork (leaf 931005867666333557036501762104) (.fork (leaf 931005867666333557036501762136) (leaf 4276601))) (.fork (leaf 4301323) (.fork (leaf 4325753) (leaf 4391289))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827377979499) (leaf 137997233135739)) (.fork (leaf 137997233119347) (.fork (leaf 137997233119339) (leaf 137997233119323)))) (.fork (.fork (leaf 68727732084829) (leaf 940910596906454227163330347068)) (.fork (leaf 4243837) (.fork (leaf 4268551) (leaf 4358525))))) (.fork (.fork (.fork (leaf 70927023825015) (leaf 70927023792239)) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69826975227999)))) (.fork (.fork (leaf 69826438225983) (.fork (leaf 70927023841401) (leaf 70927023841377))) (.fork (leaf 70927023841345) (.fork (leaf 70927023808609) (leaf 70927023808577)))))) (.fork (.fork (.fork (.fork (leaf 70927023743073) (leaf 70927023743041)) (.fork (leaf 70927023611969) (.fork (leaf 70926889590881) (leaf 70926889590849)))) (.fork (.fork (leaf 70926889525345) (leaf 70926889525313)) (.fork (leaf 70926889394241) (.fork (leaf 70926621089889) (leaf 70926621089857))))) (.fork (.fork (.fork (leaf 70926620958785) (leaf 70926084087873)) (.fork (leaf 74225961426947) (.fork (leaf 76424984682499) (leaf 76425118900227)))) (.fork (.fork (leaf 89619258433539) (.fork (leaf 107211444477955) (leaf 955748349207967563039883952259))) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (.fork (leaf 4538755) (leaf 4563499)))) (.fork (.fork (leaf 4571523) (leaf 108311090339971)) (.fork (leaf 108311895646339) (.fork (leaf 960700713901814876047806603268) (leaf 4473221))))) (.fork (.fork (.fork (leaf 83022322917507) (leaf 91818415939715)) (.fork (leaf 109410601984131) (.fork (leaf 83022725570691) (leaf 91818818592899)))) (.fork (.fork (leaf 109411004637315) (leaf 91819355463811)) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 84122371432583)))))) (.fork (.fork (.fork (.fork (leaf 92918464454791) (leaf 92919001325703)) (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 84122371432581)))) (.fork (.fork (leaf 92918464454789) (leaf 92919001325701)) (.fork (leaf 110511187370117) (.fork (leaf 110512261111941) (leaf 92919001391241))))) (.fork (.fork (.fork (leaf 110511187435657) (leaf 110512261177481)) (.fork (leaf 110512261243017) (.fork (leaf 970605443289473469417939566600) (leaf 88520954880137)))) (.fork (.fork (leaf 4456841) (.fork (leaf 4571529) (leaf 85221614641283))) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003))))))) (.fork (.fork (.fork (.fork (.fork (leaf 95117487743109) (leaf 95118293082253)) (.fork (leaf 112711552868493) (.fork (leaf 112711552835717) (leaf 112711552966797)))) (.fork (.fork (leaf 87420906365063) (leaf 113809185431687)) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062))))) (.fork (.fork (.fork (leaf 985452865374135659451705769998) (leaf 114912857825423)) (.fork (leaf 4456847) (.fork (leaf 4489615) (leaf 88520417992845)))) (.fork (.fork (leaf 79724190703633) (leaf 114909770817677)) (.fork (leaf 990414902064898750246514917392) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)))))) (.fork (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)) (.fork (leaf 990405230067978467210733617168) (.fork (leaf 990414902064898750246649168008) (leaf 123709085196433)))) (.fork (.fork (leaf 4424081) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4571537))))) (.fork (.fork (.fork (leaf 99516339658901) (leaf 99516071190661)) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 1000319631452557347465475424276)))) (.fork (.fork (leaf 101716973527189) (.fork (leaf 119311307055253) (leaf 134704470073493))) (.fork (leaf 4473237) (.fork (leaf 4522389) (leaf 4571541)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 87421443301511) (leaf 100615985504407)) (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239)))) (.fork (.fork (leaf 118209782161559) (leaf 101717107744919)) (.fork (leaf 119311441272983) (.fork (leaf 84122774184073) (leaf 88520954929289))))) (.fork (.fork (.fork (leaf 119307817394327) (leaf 88520954929177)) (.fork (leaf 88520954912905) (.fork (leaf 101715631349909) (leaf 119307817394325)))) (.fork (.fork (leaf 88520954912793) (leaf 119307280490521)) (.fork (leaf 101715631349897) (.fork (leaf 119307817394313) (leaf 88520954814489)))))) (.fork (.fork (.fork (.fork (leaf 119309428072601) (leaf 101715631349785)) (.fork (leaf 119307817394201) (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936)))) (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240)) (.fork (leaf 1010224359954776731096469012504) (.fork (leaf 1010214688548219814063071363096) (leaf 106115288539289))))) (.fork (.fork (.fork (leaf 123709622067353) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393)))) (.fork (.fork (leaf 4538777) (.fork (leaf 4571545) (leaf 1015176725534081272640691126410))) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522395) (leaf 4571547)) (.fork (leaf 88521223397517) (.fork (leaf 121506840682651) (leaf 1020129090227928585098253926428)))) (.fork (.fork (leaf 4489629) (leaf 88521357615255)) (.fork (leaf 88521357615247) (.fork (leaf 105014166282395) (leaf 122606352326811))))) (.fork (.fork (.fork (leaf 122608365592731) (leaf 88521357598865)) (.fork (leaf 106113677910169) (.fork (leaf 123705863954585) (leaf 88521223381137)))) (.fork (.fork (leaf 106113677893785) (leaf 123705863938201)) (.fork (leaf 106113677861009) (.fork (leaf 123705863905425) (leaf 123708011454617)))))) (.fork (.fork (.fork (.fork (leaf 123708011454609) (leaf 1030033819615609698666218127392)) (.fork (leaf 4424097) (.fork (leaf 4489633) (leaf 4571553)))) (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 99517413531813))))) (.fork (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 100617059377319)))) (.fork (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719))) (.fork (leaf 127005875314855) (.fork (leaf 1044890913106887354177939357734) (leaf 101717107876007))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 1049843277800734667185862017064) (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928)))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168)) (.fork (leaf 1049828770395719859609753681960) (.fork (leaf 4424105) (leaf 4473257))))) (.fork (.fork (.fork (leaf 4506025) (leaf 4555177)) (.fork (leaf 4571561) (.fork (leaf 1054795642494563965795006758954) (leaf 4489643)))) (.fork (.fork (leaf 97318390243373) (leaf 103915728511021)) (.fork (leaf 97318390046765) (.fork (leaf 130304007577645) (leaf 103915460010029)))))) (.fork (.fork (.fork (.fork (leaf 95118829920301) (leaf 130303739076653)) (.fork (leaf 103915459813421) (.fork (leaf 130304812884013) (leaf 130303738880045)))) (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 4489645)) (.fork (leaf 96218744414351) (.fork (leaf 105015105871919) (leaf 131403384938639))))) (.fork (.fork (.fork (leaf 131404458745903) (leaf 97318524526761)) (.fork (leaf 106114751783085) (.fork (leaf 97318524526737) (leaf 132503030849709)))) (.fork (.fork (leaf 106114751766697) (.fork (leaf 97318390276241) (leaf 132503030833321))) (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 132503030833297))))))) (.fork (.fork (.fork (.fork (.fork (leaf 102816619602099) (leaf 133603213615283)) (.fork (leaf 133603213631667) (.fork (leaf 101717107974323) (leaf 134702322573461)))) (.fork (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)) (.fork (leaf 1079557465521065160616904392756) (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004))))) (.fork (.fork (.fork (leaf 1079540540559590555808458506292) (leaf 1079557465668652625655670014100)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269)))) (.fork (.fork (leaf 4522421) (leaf 4571573)) (.fork (leaf 105015642841255) (.fork (leaf 135802505322675) (leaf 100617327796375)))))) (.fork (.fork (.fork (.fork (leaf 135801968418983) (leaf 135801968418967)) (.fork (leaf 135802505322663) (.fork (leaf 135802505322647) (leaf 1084509830362490931463398277174)))) (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 1084509830362490931464203714614)) (.fork (leaf 1084492905179650891422031331382) (.fork (leaf 106115691389111) (leaf 136905775063223))))) (.fork (.fork (.fork (leaf 4555191) (leaf 101717107974313)) (.fork (leaf 101717107974297) (.fork (leaf 136901614297269) (leaf 106115288719529)))) (.fork (.fork (leaf 106115288719513) (.fork (leaf 101717107875993) (leaf 136901614297257))) (.fork (leaf 136901614297241) (.fork (leaf 106115288703145) (leaf 106115288703129)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 101716973658265)) (.fork (leaf 136901614280873) (.fork (leaf 136901614280857) (leaf 106115288604825)))) (.fork (.fork (leaf 136902151184553) (leaf 136902151184537)) (.fork (leaf 136901614182553) (.fork (leaf 138001528610971) (leaf 102816351084699))))) (.fork (.fork (.fork (leaf 138001260109979) (leaf 106115557187757)) (.fork (leaf 103916399665325) (.fork (leaf 106115557138605) (leaf 106115557073053)))) (.fork (.fork (leaf 139101174472877) (leaf 103915996946589)) (.fork (leaf 139100905971885) (.fork (leaf 139100905906333) (leaf 106115691405495)))))) (.fork (.fork (.fork (.fork (leaf 106115691372703) (leaf 1104319288879598739917588643902)) (.fork (leaf 4456895) (.fork (leaf 4489663) (leaf 141300197630113)))) (.fork (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)) (.fork (leaf 1109271653573455062323789299776) (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760))))) (.fork (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4571585)))) (.fork (.fork (leaf 4596271) (.fork (leaf 124807791796355) (leaf 124807926014083))) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 117111747322053))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112713432342661) (leaf 125907571875973)) (.fork (leaf 125908377247941) (.fork (leaf 117111747289221) (leaf 1119166712108040132263515553860)))) (.fork (.fork (leaf 1119166712108022117865006071876) (leaf 1119166712108040133912984830020)) (.fork (leaf 114912724066501) (.fork (leaf 119311307448517) (leaf 121510330736837))))) (.fork (.fork (.fork (leaf 4424133) (leaf 4473285)) (.fork (leaf 4538821) (.fork (leaf 4587973) (leaf 118211393167559)))) (.fork (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 118210990497927))) (.fork (leaf 1124119076801887445271303995462) (.fork (leaf 114912858284231) (leaf 119311441666247)))))) (.fork (.fork (.fork (.fork (leaf 4587975) (leaf 119310502125705)) (.fork (leaf 128107668906181) (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)))) (.fork (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800)) (.fork (leaf 1129066605497276867736515969096) (.fork (leaf 1129071441495734758279361364040) (leaf 132506789224649))))) (.fork (.fork (.fork (leaf 136904835801289) (leaf 4424137)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825)))) (.fork (.fork (leaf 4587977) (.fork (leaf 120410416455883) (leaf 129206509478091))) (.fork (leaf 1134023806189564056888371396682) (.fork (leaf 114912858317003) (leaf 4407755))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489675) (leaf 4587979)) (.fork (leaf 1138976170883411369896294056012) (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)))) (.fork (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372)) (.fork (leaf 1138976170883411369896697167948) (.fork (leaf 4506061) (leaf 131405532717255))))) (.fork (.fork (.fork (leaf 131406606491851) (leaf 131405532717199)) (.fork (leaf 131406606491847) (.fork (leaf 131405532684431) (leaf 131406606491791)))) (.fork (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535060736335292688089166)) (.fork (leaf 1143923699357457876775989264462) (.fork (leaf 1143928535577249675705230868558) (leaf 132507191877839)))))) (.fork (.fork (.fork (.fork (leaf 4489679) (leaf 4587983)) (.fork (leaf 114912858317001) (.fork (leaf 123709085573325) (leaf 132505178595533)))) (.fork (.fork (leaf 114912858316945) (leaf 132505178595529)) (.fork (leaf 114912858284177) (.fork (leaf 132506252353743) (leaf 123709085573265))))) (.fork (.fork (.fork (leaf 132505178595473) (leaf 123709085556937)) (.fork (leaf 132505178579145) (.fork (leaf 114912724066449) (leaf 132506252353741)))) (.fork (.fork (leaf 123709085556881) (.fork (leaf 132505178579089) (leaf 132506252353737))) (.fork (leaf 123709085524113) (.fork (leaf 132505178546321) (leaf 132506252353681))))))) (.fork (.fork (.fork (.fork (.fork (leaf 133605092925651) (leaf 1153833264669805403740172337234)) (.fork (leaf 119311441764563) (.fork (leaf 4587987) (leaf 134704738771141)))) (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629216065251710269030484)) (.fork (leaf 1158778375661147563935220793428) (.fork (leaf 1158785629363652716749034913876) (leaf 136905641107669))))) (.fork (.fork (.fork (leaf 4424149) (leaf 4473301)) (.fork (leaf 4522453) (.fork (leaf 4587989) (leaf 135804653068487)))) (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 1163737994057491022556762914902)) (.fork (leaf 1163730740281207899548793618518) (.fork (leaf 123710025179351) (leaf 136905775325399)))))) (.fork (.fork (.fork (.fork (leaf 4587991) (leaf 119311441764553)) (.fork (leaf 136903762043093) (.fork (leaf 119311441764505) (leaf 123709622509769)))) (.fork (.fork (leaf 136904298930391) (leaf 123709622509721)) (.fork (leaf 136903762043081) (.fork (leaf 119311441666201) (leaf 136903762043033))))) (.fork (.fork (.fork (leaf 123709622493385) (leaf 136904298930389)) (.fork (leaf 123709622493337) (.fork (leaf 136903762026697) (leaf 119311307448473)))) (.fork (.fork (leaf 136903762026649) (.fork (leaf 136904298930377) (leaf 123709622395033))) (.fork (leaf 136904298930329) (.fork (leaf 136903761928345) (leaf 121510733373595)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003542139035) (leaf 122610245066907)) (.fork (leaf 122610245001371) (.fork (leaf 138003676356763) (leaf 120410684874907)))) (.fork (.fork (leaf 138003407790235) (leaf 123709890977997)) (.fork (leaf 139103322218715) (.fork (leaf 121510733455565) (leaf 139103053766861))))) (.fork (.fork (.fork (leaf 123709890928845) (leaf 139103322218709)) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653)))) (.fork (.fork (leaf 139103053717709) (leaf 139103053717661)) (.fork (leaf 139103053652125) (.fork (leaf 141304224555229) (leaf 123710025195727)))))) (.fork (.fork (.fork (.fork (leaf 123710025162959) (leaf 123710025097375)) (.fork (leaf 122610245099727) (.fork (leaf 1183547452574598831010953281630) (leaf 4407775)))) (.fork (.fork (leaf 4456927) (leaf 141302345490593)) (.fork (leaf 141302345375905) (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952))))) (.fork (.fork (.fork (leaf 1188499817268455153417153937504) (leaf 1188490447982663666200514658400)) (.fork (leaf 1188499817268455153417691201632) (.fork (leaf 4424161) (leaf 4456929)))) (.fork (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849))) (.fork (leaf 4563499) (.fork (leaf 4588001) (leaf 127008962797667))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129207986053219) (leaf 125909316690019)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4407779) (leaf 4473315)))) (.fork (.fork (leaf 4506083) (leaf 4555235)) (.fork (leaf 4588003) (.fork (leaf 134705812644067) (leaf 128108474425541))))) (.fork (.fork (.fork (leaf 128108474425509) (leaf 1198399711211152762293703704676)) (.fork (leaf 4588005) (.fork (leaf 131407277777123) (leaf 128108608643239)))) (.fork (.fork (leaf 131407143526599) (leaf 131407143526567)) (.fork (leaf 127008828350631) (.fork (leaf 136905372803303) (leaf 132506789404873)))))) (.fork (.fork (.fork (.fork (leaf 132506789404841) (leaf 128108608430249)) (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 132506789388457)))) (.fork (.fork (leaf 128108474212521) (leaf 136905372803273)) (.fork (leaf 136905372803241) (.fork (leaf 132506789159081) (leaf 136904835670185))))) (.fork (.fork (.fork (leaf 1208304440340565946931072008296) (leaf 1208304440598833875863278780520)) (.fork (leaf 141303956250857) (.fork (leaf 4424169) (leaf 4473321)))) (.fork (.fork (leaf 138004750229731) (.fork (leaf 131407411962059) (leaf 138004481728715))) (.fork (leaf 132507057873069) (.fork (leaf 139104127639725) (leaf 132507057823917))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 132507057627309)) (.fork (leaf 139104127590573) (.fork (leaf 130307497500845) (leaf 139104127393965)))) (.fork (.fork (leaf 132507192090831) (leaf 132507192058063)) (.fork (leaf 132507191861423) (.fork (leaf 141303419363561) (leaf 1228113899115946189564484649072))))) (.fork (.fork (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)) (.fork (leaf 1228109365533442170262822191216) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)))) (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4530727)))))) (.fork (.fork (.fork (.fork (leaf 4555249) (leaf 4588017)) (.fork (leaf 138005152948451) (.fork (leaf 134706483716307) (leaf 138005287166179)))) (.fork (.fork (leaf 135805995344083) (leaf 138005018599635)) (.fork (leaf 138005018599603) (.fork (leaf 139104933028083) (leaf 139104664576213))))) (.fork (.fork (.fork (leaf 139104664576181) (leaf 134706483601589)) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641074869)))) (.fork (.fork (leaf 139104664461525) (.fork (leaf 139104664461493) (leaf 139104664330421))) (.fork (leaf 134705544077493) (.fork (leaf 1238015001726190974494014079092) (leaf 1238016210762704572061983342708))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1238016210762704572061983604852) (leaf 141304224751861)) (.fork (leaf 4473333) (.fork (leaf 4588021) (leaf 136905775538359)))) (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 1242968575345848894931856703606) (.fork (leaf 4522487) (leaf 4555255))))) (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928)) (.fork (leaf 1247918824308831417896466317432) (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)))) (.fork (.fork (leaf 1247920940039705221737177874552) (leaf 4424185)) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4497955)))))) (.fork (.fork (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4588025) (.fork (leaf 139105067229403) (leaf 139105067229371)))) (.fork (.fork (leaf 139105067229307) (leaf 139105067163867)) (.fork (leaf 139105067163771) (.fork (leaf 139105067032699) (leaf 139105066770555))))) (.fork (.fork (.fork (leaf 1257824460501553204927940493436) (leaf 4424189)) (.fork (leaf 4440573) (.fork (leaf 4465183) (leaf 4489725)))) (.fork (.fork (leaf 4522493) (.fork (leaf 4555261) (leaf 4588029))) (.fork (leaf 4432411) (.fork (leaf 141304224751857) (leaf 141304224751841)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224751809) (leaf 141304224686305)) (.fork (leaf 141304224686273) (.fork (leaf 141304224555201) (leaf 141303956250849)))) (.fork (.fork (leaf 141303956250817) (leaf 141303419248833)) (.fork (leaf 1267728283084220674326203465856) (.fork (leaf 4489729) (leaf 1089541))))) (.fork (.fork (.fork (leaf 1122313) (leaf 1155085)) (.fork (leaf 1171471) (.fork (leaf 1204243) (leaf 1220629)))) (.fork (.fork (leaf 1237015) (leaf 1286173)) (.fork (leaf 1318945) (.fork (leaf 1351717) (leaf 1368103)))))) (.fork (.fork (.fork (.fork (leaf 1384489) (leaf 1400875)) (.fork (leaf 1450033) (.fork (leaf 1515577) (leaf 1548349)))) (.fork (.fork (leaf 1564735) (leaf 1581121)) (.fork (leaf 1613893) (.fork (leaf 1630279) (leaf 1646665))))) (.fork (.fork (.fork (leaf 1663051) (leaf 1679437)) (.fork (leaf 1695823) (.fork (leaf 1712209) (leaf 1728595)))) (.fork (.fork (leaf 1777753) (.fork (leaf 1810525) (leaf 1826911))) (.fork (leaf 1843297) (.fork (leaf 1876069) (leaf 1908841))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1941613) (leaf 1957999)) (.fork (leaf 1974385) (.fork (leaf 2007157) (leaf 2023543)))) (.fork (.fork (leaf 2039929) (leaf 2072701)) (.fork (leaf 2105473) (.fork (leaf 84122370514961) (leaf 96216998600721))))) (.fork (.fork (.fork (leaf 118207231483921) (leaf 137998441078801)) (.fork (leaf 99516070404121) (.fork (leaf 137998977949721) (leaf 138000991215671)))) (.fork (.fork (leaf 138003004481621) (.fork (leaf 9664815120) (leaf 1138707))) (.fork (leaf 11275427880) (.fork (leaf 12214951990) (leaf 14228217940)))))) (.fork (.fork (.fork (.fork (leaf 15033524320) (leaf 16107266160)) (.fork (leaf 16644137080) (.fork (leaf 16912572540) (leaf 9663832080)))) (.fork (.fork (leaf 105562780467216) (leaf 116557896908816)) (.fork (leaf 123154966773776) (.fork (leaf 131951059927056) (leaf 136349106503696))))) (.fork (.fork (.fork (leaf 138548129792016) (leaf 1335315)) (.fork (leaf 11274616851) (.fork (leaf 12080021523) (leaf 12214255635)))) (.fork (.fork (leaf 12885426195) (.fork (leaf 1597459) (leaf 13422362643))) (.fork (leaf 13690830867) (.fork (leaf 13825064979) (leaf 14227767315)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14362001427) (leaf 15033171987)) (.fork (leaf 16107044883) (.fork (leaf 16643981331) (leaf 16912449555)))) (.fork (.fork (leaf 11275624488) (leaf 12080930868)) (.fork (leaf 12215148598) (.fork (leaf 12886237248) (leaf 14228414548))))) (.fork (.fork (.fork (leaf 14362632278) (leaf 15033172003)) (.fork (leaf 15033720928) (.fork (leaf 16107462768) (leaf 16644333688)))) (.fork (.fork (leaf 16912769148) (leaf 98967321215016)) (.fork (leaf 100066832859176) (.fork (leaf 105564391079976) (leaf 13087604776)))))) (.fork (.fork (.fork (.fork (leaf 109962437656616) (leaf 113260972589096)) (.fork (leaf 116559507521576) (.fork (leaf 117659019165736) (leaf 123156577386536)))) (.fork (.fork (leaf 131952670539816) (leaf 136350717116456)) (.fork (leaf 138549740404776) (.fork (leaf 100067638165556) (leaf 105565196386356))))) (.fork (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 113261777895476) (.fork (leaf 116560312827956) (leaf 117659824472116)))) (.fork (.fork (leaf 123157382692916) (.fork (leaf 131953475846196) (leaf 136351522422836))) (.fork (leaf 138550545711156) (.fork (leaf 105565330604086) (leaf 13087719478))))))) (.fork (.fork (.fork (.fork (.fork (leaf 109963377180726) (leaf 113261912113206)) (.fork (leaf 116560447045686) (.fork (leaf 117659958689846) (leaf 123157516910646)))) (.fork (.fork (leaf 131953610063926) (leaf 136351656640566)) (.fork (leaf 138550679928886) (.fork (leaf 13087801408) (leaf 109964048269376))))) (.fork (.fork (.fork (leaf 113262583201856) (leaf 116561118134336)) (.fork (leaf 117660629778496) (.fork (leaf 123158187999296) (leaf 131954281152576)))) (.fork (.fork (leaf 136352327729216) (leaf 138551351017536)) (.fork (leaf 13826023502) (.fork (leaf 14228676692) (leaf 14362894422)))))) (.fork (.fork (.fork (.fork (leaf 15033983072) (leaf 16107724912)) (.fork (leaf 16644595832) (.fork (leaf 16913031292) (leaf 113263120072776)))) (.fork (.fork (leaf 116561655005256) (leaf 123158724870216)) (.fork (leaf 131954818023496) (.fork (leaf 136352864600136) (leaf 138551887888456))))) (.fork (.fork (.fork (leaf 138552156323916) (leaf 116562057658446)) (.fork (leaf 131955220676686) (.fork (leaf 136353267253326) (leaf 138552290541646)))) (.fork (.fork (leaf 117661971955796) (.fork (leaf 123159530176596) (leaf 131955623329876))) (.fork (leaf 136353669906516) (.fork (leaf 138552693194836) (leaf 123159664394326)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131955757547606) (leaf 138552827412566)) (.fork (leaf 131956428636256) (.fork (leaf 136354475212896) (leaf 138553498501216)))) (.fork (.fork (leaf 136355548954736) (leaf 138554572243056)) (.fork (leaf 138555109113976) (.fork (leaf 2629771) (leaf 3285131))))) (.fork (.fork (.fork (leaf 3350667) (leaf 3481739)) (.fork (leaf 3514507) (.fork (leaf 3580043) (leaf 3678347)))) (.fork (.fork (leaf 3743883) (leaf 3940491)) (.fork (leaf 4071563) (.fork (leaf 4137099) (leaf 4169867)))))) (.fork (.fork (.fork (.fork (leaf 21543125008) (leaf 32280543248)) (.fork (leaf 34159591440) (.fork (leaf 2236435) (leaf 2301971)))) (.fork (.fork (leaf 2433043) (leaf 2482195)) (.fork (leaf 2531347) (.fork (leaf 2547731) (leaf 2629651))))) (.fork (.fork (.fork (leaf 2695187) (leaf 2727955)) (.fork (leaf 2793491) (.fork (leaf 2809875) (leaf 2891795)))) (.fork (.fork (leaf 3022867) (.fork (leaf 3088403) (leaf 3121171))) (.fork (leaf 3285011) (.fork (leaf 3350547) (leaf 3481619))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3514387) (leaf 3579923)) (.fork (leaf 3596307) (.fork (leaf 3678227) (leaf 3743763)))) (.fork (.fork (leaf 3776531) (leaf 3792915)) (.fork (leaf 3858451) (.fork (leaf 3940371) (leaf 4071443))))) (.fork (.fork (.fork (leaf 4136979) (leaf 4169747)) (.fork (leaf 2236579) (.fork (leaf 2433059) (leaf 2433187)))) (.fork (.fork (leaf 2629795) (.fork (leaf 2810019) (leaf 2891939))) (.fork (leaf 3023011) (.fork (leaf 3088547) (leaf 3285155)))))) (.fork (.fork (.fork (.fork (leaf 3350691) (leaf 3481763)) (.fork (leaf 3514531) (.fork (leaf 3580067) (leaf 3678371)))) (.fork (.fork (leaf 3743907) (leaf 3842211)) (.fork (leaf 3940515) (.fork (leaf 4071587) (leaf 4137123))))) (.fork (.fork (.fork (leaf 4169891) (leaf 18322096168)) (.fork (leaf 21543321640) (.fork (leaf 22348628008) (leaf 22482845736)))) (.fork (.fork (leaf 23690805288) (.fork (leaf 25301418024) (leaf 26912030760))) (.fork (leaf 27448901672) (.fork (leaf 29327949864) (leaf 30133256232))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30670127144) (leaf 32280739880)) (.fork (leaf 33354481704) (.fork (leaf 33891352616) (leaf 34159788072)))) (.fork (.fork (leaf 18322194484) (leaf 19932807220)) (.fork (leaf 21543419956) (.fork (leaf 23690903604) (leaf 25301516340))))) (.fork (.fork (.fork (leaf 25569951796) (leaf 26912129076)) (.fork (leaf 27448999988) (.fork (leaf 28522741812) (leaf 29462265908)))) (.fork (.fork (leaf 30133354548) (leaf 30670225460)) (.fork (leaf 31072878644) (.fork (leaf 31475531828) (leaf 32280838196)))))) (.fork (.fork (.fork (.fork (leaf 33354580020) (leaf 18322210870)) (.fork (leaf 19932823606) (.fork (leaf 20335476790) (leaf 20738129974)))) (.fork (.fork (leaf 22348742710) (leaf 22482960438)) (.fork (leaf 23690919990) (.fork (leaf 24764661814) (leaf 25301532726))))) (.fork (.fork (.fork (leaf 25569968182) (leaf 26106839094)) (.fork (leaf 26912145462) (.fork (leaf 27449016374) (leaf 28522758198)))) (.fork (.fork (leaf 28791193654) (.fork (leaf 29328064566) (leaf 30133370934))) (.fork (leaf 30670241846) (.fork (leaf 32280854582) (leaf 33354596406))))))) (.fork (.fork (.fork (.fork (.fork (leaf 33891467318) (leaf 34159902774)) (.fork (leaf 18322292800) (.fork (leaf 19932905536) (leaf 22348824640)))) (.fork (.fork (leaf 23691001920) (leaf 25301614656)) (.fork (leaf 26912227392) (.fork (leaf 27449098304) (leaf 28522840128))))) (.fork (.fork (.fork (leaf 30670323776) (leaf 32280936512)) (.fork (leaf 33354678336) (.fork (leaf 33891549248) (leaf 34159984704)))) (.fork (.fork (leaf 2236611) (leaf 2433091)) (.fork (leaf 2433219) (.fork (leaf 2629827) (leaf 2891971)))))) (.fork (.fork (.fork (.fork (leaf 3023043) (leaf 3121347)) (.fork (leaf 3285187) (.fork (leaf 3350723) (leaf 3481795)))) (.fork (.fork (leaf 3580099) (leaf 3678403)) (.fork (leaf 3743939) (.fork (leaf 3776707) (leaf 3793091))))) (.fork (.fork (.fork (leaf 3842243) (leaf 3940547)) (.fork (leaf 4071619) (.fork (leaf 4137155) (leaf 4169923)))) (.fork (.fork (leaf 21543583816) (.fork (leaf 25570115656) (leaf 28522905672))) (.fork (leaf 32281002056) (.fork (leaf 33354743880) (leaf 18322407502)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 21543632974) (leaf 22080503886)) (.fork (leaf 23691116622) (.fork (leaf 25301729358) (leaf 27449213006)))) (.fork (.fork (leaf 28522954830) (leaf 33354793038)) (.fork (leaf 19933069396) (.fork (leaf 21543682132) (leaf 22348988500))))) (.fork (.fork (.fork (leaf 23691165780) (leaf 26912391252)) (.fork (leaf 28523003988) (.fork (leaf 30133616724) (leaf 32281100372)))) (.fork (.fork (leaf 33354842196) (leaf 33891713108)) (.fork (leaf 34160148564) (.fork (leaf 19933085782) (leaf 21543698518)))))) (.fork (.fork (.fork (.fork (leaf 23691182166) (leaf 26912407638)) (.fork (leaf 27449278550) (.fork (leaf 28523020374) (leaf 29328326742)))) (.fork (.fork (leaf 33891729494) (leaf 34160164950)) (.fork (leaf 18322554976) (.fork (leaf 20335820896) (leaf 20738474080))))) (.fork (.fork (.fork (leaf 20872691808) (leaf 21543780448)) (.fork (leaf 22349086816) (.fork (leaf 27449360480) (leaf 28523102304)))) (.fork (.fork (leaf 29328408672) (.fork (leaf 30670585952) (leaf 32281198688))) (.fork (leaf 33891811424) (.fork (leaf 34160246880) (leaf 19933298800))))))) (.fork (.fork (.fork (.fork (.fork (leaf 20335951984) (leaf 20738605168)) (.fork (leaf 21543911536) (.fork (leaf 23691395184) (leaf 25302007920)))) (.fork (.fork (leaf 27449491568) (leaf 28523233392)) (.fork (leaf 30133846128) (.fork (leaf 30670717040) (leaf 31476023408))))) (.fork (.fork (.fork (leaf 32281329776) (leaf 33891942512)) (.fork (leaf 34160377968) (.fork (leaf 19933364344) (leaf 20738670712)))) (.fork (.fork (leaf 21543977080) (.fork (leaf 26912686200) (leaf 27449557112))) (.fork (leaf 28523298936) (.fork (leaf 29328605304) (leaf 30133911672)))))) (.fork (.fork (.fork (.fork (leaf 30670782584) (leaf 31476088952)) (.fork (leaf 32281395320) (.fork (leaf 33355137144) (leaf 34160443512)))) (.fork (.fork (leaf 18322784380) (leaf 19933397116)) (.fork (leaf 20738703484) (.fork (leaf 21544009852) (leaf 22080880764))))) (.fork (.fork (.fork (leaf 23691493500) (leaf 24765235324)) (.fork (leaf 25302106236) (.fork (leaf 27449589884) (leaf 28523331708)))) (.fork (.fork (leaf 30133944444) (.fork (leaf 30670815356) (leaf 31073468540))) (.fork (leaf 31476121724) (.fork (leaf 32281428092) (leaf 33355169916))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,⟨bLLLLLRL h sub fit,bLLLLLRR h sub fit⟩⟩,⟨bLLLLRL h sub fit,⟨bLLLLRRL h sub fit,bLLLLRRR h sub fit⟩⟩⟩,⟨⟨bLLLRLL h sub fit,⟨bLLLRLRL h sub fit,bLLLRLRR h sub fit⟩⟩,⟨bLLLRRL h sub fit,⟨bLLLRRRL h sub fit,bLLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,⟨bLLRLLRL h sub fit,bLLRLLRR h sub fit⟩⟩,⟨bLLRLRL h sub fit,⟨bLLRLRRL h sub fit,bLLRLRRR h sub fit⟩⟩⟩,⟨⟨bLLRRLL h sub fit,⟨bLLRRLRL h sub fit,bLLRRLRR h sub fit⟩⟩,⟨⟨bLLRRRLL h sub fit,bLLRRRLR h sub fit⟩,⟨bLLRRRRL h sub fit,bLLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,⟨bLRLLLRL h sub fit,bLRLLLRR h sub fit⟩⟩,⟨bLRLLRL h sub fit,⟨bLRLLRRL h sub fit,bLRLLRRR h sub fit⟩⟩⟩,⟨⟨bLRLRLL h sub fit,⟨bLRLRLRL h sub fit,bLRLRLRR h sub fit⟩⟩,⟨bLRLRRL h sub fit,⟨bLRLRRRL h sub fit,bLRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,⟨bLRRLLRL h sub fit,bLRRLLRR h sub fit⟩⟩,⟨bLRRLRL h sub fit,⟨bLRRLRRL h sub fit,bLRRLRRR h sub fit⟩⟩⟩,⟨⟨bLRRRLL h sub fit,⟨bLRRRLRL h sub fit,bLRRRLRR h sub fit⟩⟩,⟨⟨bLRRRRLL h sub fit,bLRRRRLR h sub fit⟩,⟨bLRRRRRL h sub fit,bLRRRRRR h sub fit⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,⟨bRLLLLRL h sub fit,bRLLLLRR h sub fit⟩⟩,⟨bRLLLRL h sub fit,⟨bRLLLRRL h sub fit,bRLLLRRR h sub fit⟩⟩⟩,⟨⟨bRLLRLL h sub fit,⟨bRLLRLRL h sub fit,bRLLRLRR h sub fit⟩⟩,⟨bRLLRRL h sub fit,⟨bRLLRRRL h sub fit,bRLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,⟨bRLRLLRL h sub fit,bRLRLLRR h sub fit⟩⟩,⟨bRLRLRL h sub fit,⟨bRLRLRRL h sub fit,bRLRLRRR h sub fit⟩⟩⟩,⟨⟨bRLRRLL h sub fit,⟨bRLRRLRL h sub fit,bRLRRLRR h sub fit⟩⟩,⟨⟨bRLRRRLL h sub fit,bRLRRRLR h sub fit⟩,⟨bRLRRRRL h sub fit,bRLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,⟨bRRLLLRL h sub fit,bRRLLLRR h sub fit⟩⟩,⟨bRRLLRL h sub fit,⟨bRRLLRRL h sub fit,bRRLLRRR h sub fit⟩⟩⟩,⟨⟨bRRLRLL h sub fit,⟨bRRLRLRL h sub fit,bRRLRLRR h sub fit⟩⟩,⟨⟨bRRLRRLL h sub fit,bRRLRRLR h sub fit⟩,⟨bRRLRRRL h sub fit,bRRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,⟨bRRRLLRL h sub fit,bRRRLLRR h sub fit⟩⟩,⟨bRRRLRL h sub fit,⟨bRRRLRRL h sub fit,bRRRLRRR h sub fit⟩⟩⟩,⟨⟨bRRRRLL h sub fit,⟨bRRRRLRL h sub fit,bRRRRLRR h sub fit⟩⟩,⟨⟨bRRRRRLL h sub fit,bRRRRRLR h sub fit⟩,⟨bRRRRRRL h sub fit,bRRRRRRR h sub fit⟩⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [281815159094112616011870430550123876353,43893531317140859200334999466348547,29856974738307892275596510602104837,29856945013238511299420266272559110,36348583872420101510567642270797834,249914984625695158228834904699001540620,337644682622688423273183280481670402061,26611551472501694385986224773140495,36348583872420101510567642270568464,28558890620151509595946479669252117,305741587804228498985678562294759821334,204715715923834479875035254791665913881,38944762041267400733681391961640989,252573765106100831984798803976665862176,180786690887057399296261375476134842402,4536095224758256227553485590563,36348583891762914624401709066096678,329669314529127012267222960764056244264,252573765135816229811517976824885186602,334986226631124635566015799560618381355,249914984625695158228618696732784169004,265862476152207873675736159834155257902,38944762046103104174287087970193458,22068687851214777970012097658523702,40891873363221060489675871935041592,28559851377678873860151590677123129,41216391921714895419008368163852346,204715716399240931661029344854877540412,329669314529127011234061109276645527614,36348583872420101366445856051204159,252573765581478272060221599536183152705,196739373710084838569004015051107209283,4753999269073820604872522731588,180786691055414826934773596026428461125,3169205089899514502266808700998,34400878286054996355003299541553226,271180767299607057586199107654264819788,334986226631124635566015735788138664013,281811994949082763079942993026049380430,140940972112,110339657810,36602664120129122504791,2439314167801031911181859215795346656301146,297766625527204496884829708158133866587,281815159004971260743622292214492958813,337644682622688424010962916457897136222,41216362200273177183272971102195808,252573765135816230549585931148931764322,337644682622678749505226878858565652580,271179793743935201530920368754601496677,24989711405599679413259709092335719,147387617384,111951057002,149531234412,129667010669,28558900526093217473228474466439278,146314006639,139865002096,149533528177,136650199155,212692057483959033993285391561339703412,212692057414605377573633345066795798645,281815889647099266063709255949037604982,310722272073888647323062393,310729355623630548272943228,32027168942542960988287,329669314529122173022097514330559352960,129667797122,146311647363,334985983202574757716887362800646361220,281811264772426257750606996552715341958,142013272199,27304225998921011302538,3288099321908733349556975440011,30506011848043778176203174583111821,3268289863133344097525284802702,304677643984648196863725713,28337441763843861024915,28558900489821458316007685877665941,34388352219162156208279,249914984615784383621548223609961156761,249914984615784381850534671952799076508,212692057929625910616795628322530791582,2003742097826675095728249056986936615800991,233962301564951795799709967101868380321,233962301564954213651349200758264303778,39674790119581311752153971198857381,212692057483959033993285395959386706086,281815159004974887521045144715237003431,3169281252668872079474821173416,25962752021863400093072131648688299,25962752021863400093065534578921644,212692057335377215059369014069516308654,28559851264039846780347651235778736,265862476112590165051119559366939250867,196739374185455023761037313553412001973,24016036828635119678110564402598071,265862232723678546680097515606527971512,265862232723678548598829126245079847097,334986226591504511007951067149359648958,3169205088866370713557492830399,34401264525765547754731697400451265,265862476172014914599720371987679809730,297767842154862020708459745344818778307,43162096766047774152942870219264196,271180036964453118732863071963556090053,206045106198743160141951853787515392199,180786690857339584946068513693184037064,1807715528375983369304425462182405211590859,144701558988,1426203646406453473859202191566,40242836255903469238386607994998992,244597423595527731132124822060070867153,206045106198743161470135459087714554077,93547390142371118606861993944387049581243877396722,289791500574969112473387018223030505715,6204119691625423548256776906192198458473402358862373294563,2545510607487165268896250434021,23079658458190283075429308892807554395787866492849924688520559198560481636372213176822271891460514271721978652527441943684941933634425343]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 599376630823817642772632267103945567106246721322141374514774723012314250208978602802255663183711789532597697727472464757580033842574413674646390802786179181919068384156656326725710797717968724273794778482698165285253737827523811116103687923024192280556928168606004647697734597496466913390428399721227268715103587388749157011750009886386925684841285459583258720904404407946279332711651874514832913881457997045182204442085529440515787804633204760932109540941888408812976478672740564139619169996100567588877148228678036284407731099053401109526571795145468762687409447355664021275367406771664537350977213234347124565050874147596331418785288953226519602706992730725260096482688042766339305604690472641805720001842714448579861027155835580923756760884244119465743190481591374238667221362133317962358077902302551120137701741965893194565752985326278019785783111197052043372553310596632892381938910823909220353309032672387768399951600209949983505074936847404494514091006090663986284383771101481181462104669002613115896258282107420598643934148332880921756815154315675632946054953558570432170368897547326961491426561211799904849535726462438221929545172953950860923841679915642146701016002211519842374526794532362812040117438422554028609328683185467689133912616140812042302307589642202375017754651632462158681066966993971317108789461313848596714411357229702717963671671613009145392784586768660602034740034277998028188414007016949702586540861727394069872182223072245819651887568836559983924039066012706404926458478170587768324258001735849060954418855699513278021109302819078600177909882446216506641907291708932761862372708429100206191939748405758263070615313366852854148958703195184125426352025652364936987295852849750404867052739587058701519908001288532979347922926639618512759667882769858221285949651647587348608341206230982851603582390616714194814005460447778984230373915202776681179992723293286751945176993012073370312854419450790335086418416952568248847698160869575467503855292746403148197009889103444933916298446353891924841731213792051940384273664917133732957057284928551396874795828419783656078208348160178977660398776919338043744625767739567654330737665664399856400762680986533119728667941122229773832260915017932878801727830694103216149914154566279652316804212219143136199008793901021650751998820638023248591058430992083002231987290967839081751578762983170550735294390801293734958246822084189368495379590846434217788243610627264497304956424429710806676225791841379044873776826408405719153672648614657896788723781264370913485907674318867932275606679210210548599696090514140264185864110007903058775319600514203176955129746307589180948682001610798407684064948347941556199791811832233766401816017215067717942968798752888659437385517148187232121898707581427787256513577881911098551204473164518474874371806023775757800380998406599218098568597967708982369767481225505863773867175307778973563513106530058992795710434841673534640194358559199260615891534785303023232226898783413847206502396905669987497801833315132439974975652688614670122739756752025722331624496084395226459817290552786219795581997996229748713265553539789483436667539498607272047966007661203018164503954863059330216391508136232908247111047347474947731045293057983387016308443151034017534461323075966831263220762)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [204715716399240931660975290657521898024,93547390322087401046699689491932422394316163486278,35537218121318102535912649942209139,2384862337841872043820618311883674622726772,162180745052741368800293712649786069650,24989711337899243128920736365384342,2308629782568754283408842667279402754741046,757331521857526469377727583625215523291581327173849967,85175269229135618345452019654565571764527731690616360675152771,4242453559203745855533869724301538763402797566927329924006,58832265627578303850227347603861820825397738181553,6106013038612184097486287935774029004602900380982347666368,5983380469172168841538742393326386830528636976067151762392,169105018372546732372829811694700147013939554019396759013438424837041127566388836709274623]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 4262701528849563763848121049076777401352153394981165459550273642111806234229695902990681395199133851816427097892431851545594642079308532537378194426805204388367232534407053750680151801670943625990056133917706584406152411817513049906609868862522931657716718627192717729572149664824116984511964646970317799918484388768200924419306608706865804419237984602584111215332314274101478925824850602720784131615724529966082543513158887860845024819088011347838373454005453527629548576237147622207708645935394827826357701055801408007497779854063402686452793648430647229429672978488217305019165788331343805025986101864567309758700696407876719504646854600905800684078242204831121342489052054285325703343920602301180149061546508178676828437319942581463568443597927697726030853263183640820101968100788774848341212870338380975539785291411577087767135887416534701277244515584119270467439040725502443493811829859456653375375372353395365436344030816542110135741807180925204870658644542029062057137284781532222155427647876467733561510139945486772182622078578718160606616001603503830379621569392716794301886079192153865120626344021095605143966204071023435084955532606403480609423832608308198441808470404390611770660773038241227072041953319695745345973050552248155071383719897691298196799327178891028485822394739212513835192297113351520339431085802311151274126297633588779212988958287546731221589650961465805038661635557035216231008145989974469285384325641725960770168831149118839759005286602749249156190485661986403389211823587928247673722662298775072584768172159615677866417290874496780329551140151106158687584769269458513493789116343966940469838530716057472921781141341455389316251117695521418105472249076232182340457252232211246452405974559150788377973128832350593580964555767235020862090341256397725747525707521691201365184345748658869979687228107188554739515016019878593642791539376478686073270766954354173782902619201169420291575200761756423298647325851492160327167373225634068825893004975112640953944436142613511102193715204236270169976751113159067221877311682133014841865445243417110531945451916218319026347765459248025212577692526620392203367898215193874352162849590893485015948302526979309306890778884427674656944416519597960493206204121117213582223648937706064611604424451116814857413271025514670773879505051595858192955887061712296056939352000730374842217997768280709358568421015689930786994466588057691373899473015006159440802670107694728332293344570209896098875861358700891379001365986420098637562589780837119837550628616341553749880407679072425490615423128253450549470935738063426887499321130477268114329582438728678361681039569686462756051973362520247621278034117464383852578625946439446402252686821537122021705123125434531607742195253469823627191614908273384243204)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [517877631738738507755599331579777681079443062368867369,119644556286174483091781704285918696494,84775704011189137230735408142052303391589549741114,271180037251692689122488069898568995899,271179793743935201531046476141237638204,30830530399284353119650688324736061,2376999633872701353405465596991,19472826683277828616282529069634625,27304442171685406872642,8564493512351015825575549011590100192613471305,41216362200273177273388948142855244,19554233687972445991505091044676689,233346445348441851943294038,16876995224699094920691357011416152,4199373111202938668743448073305,2486016949462823025128113804382,1782706200384914396352170005634,32778473683437399161717882312299680,33265310942300775141890164678825121,31317961906845500442008207579780258,37808808416700183469757949964555427,1782712243390789063004150404261,14766852084827947504147050811987114,3723878398533908730527130326189,18823898572721727370108983445132463,2545508197900856370166179140785,265862476172014914599720371986606068914,25151990491887668039765141536478387,14766762881815838998141544949716152,20040823282645565698019474991584444,14605048363886200681223671378973937,116986100641256888372692623271815386356,35420036694237241775349,337644439194159098196006006725696951543,15659842680598024281787054619727097,165503815071903326696741732516450899199,329669314529127012267078777397937968384,36749247195021419582721,334986226591504507318584238012697941406,50423787139691809952538939896060622384508998277826765633197555,20203270781989344379749825904219642,27928474199339246044823768669205809251266208842039544514489781903247215746612963415551]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 269984635169343771317666818354708293530284489859329840590679006423242431434690464531693615848211688451088672381378714679618760828239546839080101580538134710149434366448393512739174537375989839776416827316016664121704030422932396685241407681636004776174153140662948046433191433033457787619090766427152045796144403363417197307218896660183248936416251947751897489310132409101600750652681073078187804576449753869093403257180969996300295000887726584130770768485440163093095570217840845037457302457555748314955206622760955568431319710070002536146713466700909946240953236456505433835425989001175778242178583300118610929437637776099282165553815213958806730194851476995019591295743500348905364998042886499233127905064715506461303802342175320735443744431321813870735158920714923405886768410194629104034332994725416573824399020068857909096862127289681287592310597361058765181295045288538124838503753231830011487054415630406336494334655084099703734543603928965245409941090662379323088710310589771041330068082682044976218130455371490492343673292992518030365186047125272940805283560716114989672664966423400717338956583338722610720211250922754562145388033161627936399632843727635607634262129955102849041360458018737250965515231189853241923808936929628704736634075567282809543368879842506792143684020449051137445437941375105148647095198748796323911909383283655742306851004878763320042391790124347757629584952608298587212527665735920502772149836704648740129494526067791937849000441211164310114011229444547924308752240913514876914462883855894761646569901286463860031827205999137018355623625963125871298384783076427891239622994610241045425051809588713454538482753421412759611591069185470567367857516083792333734631364938318272154788368107006670906249860614277045636938916887210501006596026384772659384494533862605618487652035873687758207015550581238760181520407038693879918333428894835502970926848083222617526751924852876640548533079034202030209599594876095064963171380341379869731237830761437042487998598016218502860867803731692156768832251296084416986598833316857768759344208391687262432070245849114169172359257524431905436781163703458326777309247310503182296521079084623524329266128367932935360707305905547399520671236597278049825013705503488969704857584489566216832420164947104390379408654827174274429872482663768253675135772258531081926471072046831462986447236746304054752437789851415443456834208773082129712189293492032293859583707226924922268884969618680434472657355802573559702574276872701211957782533445607202819246095085585675326974834589070230756364047299583527677229931539887780195381683002594823343742101145625341587955156594736867202555875130827103292363736726812868846298204532716218509857416776923712310791535475393330605171107383266419463345610349922749903081905547286125300149385384335548791269137256605356043329116847762525865465356315156203021085632703992189472618215784684460765447669992934676187307946367122031801540597)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [165508926308408199436049346892853777994,17363000510473306802512033401116237,319035490681676628510171989515533555417,165508926308408199435779130915211548432,17200721424185612963590821013198628,35420036694237241775947,29856945013238511299349896722159605,1355849126834053394039625986704252833208311,751372979860490766345201801834180931581222222787876859,957903625628495094676371502928458580591211667815766015]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 1172152983135327008732109655307136672666003494773157823953082786865173532182907963361710625889900637874517848693968213787920931688065102825266116387360343284821002612289511528111965984343837706579746715418688485501279101378287337353182105909678255482876305284272617291272980991424838693750389343292794161380786452710738980827090670474816483966951400952634119318387335325260837249117334212625573762067213381367446438567553751836580535246122641339493398345477759448762109721610120463600123063650656349116145969302498675540425109262837593316281771898892497405260504382776295150668682205153210004805656862128659555897450857073270646575590396976779789418454615595921391850029428790299178488152120132853929169188654959787871958647902539489253126647075326245187867555221266476438482866531764130318232706570938592484055789112967683082204205485190315749035662658986312831898279394432569132597161486433715884950684318799506587924350069934795005364633361763318218440537939430680626737076521367822376396446336204513306063996023289233863930617425618159059511404503359517401066689889203844739064310578320602093417426881271487871025192555756156586861524491867781548628680662873528289577759261024862827034103337565843632161150941404121060590689645815913261021175579853685117797300527863034239753357344341637787659952956556881784847496465133416560096237778501696923816833590971450976708925052706222956631414803293221808344024641919050298742012160367265340467793023958537787221008193157308496078235391247533596275736856033431406677718692505110449126575982746162238471438357004287558670925416915614837076448629146455204736483317793533268248684824820137412723176100733939483523284590803257489417965231223525475150681263267301081128058097135881789296764998444094236124065495016475400040623612699280190136421551314138695168717976874294721370045789024542241522593044880364054479963545632410357656382219833812878515399047271729402841358410153512176061865322017786250574627553679417526664362111463912870661335171717184662634159398843558239002532506115902257838690232526918748037225515676224196469602264243868576456598674105511963247161081429258511011807097493007796114660252630962291813802756088851458000789781317779638803247084209189277968107158437965450762883922544441096835214816316945027034940198716509311646179709651785995961805201107265354940326803109090168692027452584678440571940362424689719870812075541756284205348306784364605113705965148005894712001307062090904973447053456521580791798072458886248709669507044703675721022855488528057396263149734140153896618179069937034004012871655547895800006282326202713243454156135842483900954952591174989876829265716356041310284360858623405999637042051847804073617121439520196538259750551701914016785320687199679101996394473000102968158154716460580605337651303072544420324913703312412827606047987155278549217066543466381024700663476)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [212690516010896621932307325074059302921,114991934178446731835314865152853121082,6155247451017140357899893160952426361884712854850040338593,311059148824479106846075963685976283311,5934523216631897545218722287661325828012691576040091916465,244597423605431250413191978365706737843,265862395022569459364472591800288680116,265862475835286759219624245176182511798,265862232723678548598829143839681812664,416362473108740403188079969248201624048486459872701829161974602011,222464489045832191170943263,32454242362093741088905258800257323,25069906410780137209659383688835307453756783981095897906910517106695051723,87697814994675569126062324065239191384107497593303,14605048363887233698891799113865690,20203112337738224212161092577761757,38944454997077333360948870497737184,16876995221071727490333667347667427,29856974723800044570451421764786661,64313788933500051540466033222965315145145535011325,14273522389479387420480579019343163655597758975]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 4923351633270633579165493614643272517794341365224591201666920095529889163285921755126465683555501016113432956234181476293730167944152690021253654774351870631745752006977111670897340665059400360101215029873994401271399841184967935725121951476032235486207931324585068414431811972632993819808543767276551877255377077361101979988964249773906666056120479992973757929117913545762962639124890592523956916398079206430114734204044986327748235729084401638697973223563476063729910996637486344970541896920797549339483498832267473047513309668729917867471157627042549352625731667898685868995594183269909433426847623302451242325593497457501307525731284840773407631030891412882828429531014008119869016009726512732253217231277307782281064796337878599137734742409778154966792950504998093210441442165520262753769715620975810631758723297110027157826227172207619718004172626553216891924108022211039873977178291798625909394849472700239261748596171686160191119064545617521643151690028101209651063666792571885918328511650441400811349168329300300955816836550360416515808418370907603357852266258491722312283010942934911322813107907722476112011642679264835726284222024966453584030371478893279724268000356606756213441905212179861507046699154322448162676712034347337612267929060818415158854747900885991554815233878698968946266124644027817438484776198120302904782755962749747303132653356473513890867890854741844493321752023210611323495716622104213673359650063856730117129999678167394276687317477318281551971851571716436756019075346123811468905070371981446714560836818299502014861647522251842475814528130570782700599950148022626771898129765500846036739074598418269958938918109351729283305699627130592303264151974794614588200509524960234748737292327291164772810390751478970562944318171834557976119747267225027344306074320101890150614094775856801348886642961518521077652458387207053537570861054794964746858735040178919231774649662622159474340451664190119941994104407309351761793978016295873209647586326197803107475035575259239093209149390568447353512947532848393691397745256689499432528994607555012339420044127530239101630692499019922592471453115962198380659168455198660584670570480860024945618638514416630657206402406663611162968004302976603639024807172734222376275760670217581565601269123663822650203759840150336308319488010185015766827043365547733140300376035985017396441751118145860224212758805818036325323990875910203534745486427317457148545620564352754787660731816589812583950326743215054511091951831538730293403633038166468271650362567129030366035434424333424021986528728803612609788725955937977398177133148588454153953275173905699454529668115345103475052762817993100056585894184394783566006328918465105057893143834959014121283606231884663910647516433594747716206244724527807740771833210778257428165700719195108393637056032078526879145429565230433337458247206229)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [25962752089563983969351706162403864,1312278362197861317354473556595408277445159,17363000514100084261355920925235755,41216362196644038415075866221910572,289791500535351403257753963260164872750,67235766237759807610492904681076135683576425978420,225985959678009861941595997354538441312,3383869918324227349794891447970698622603279977167513859865326777375359,3060291309909684717975998985453528741913669919567370349964662732331655,517871784215564271449336933400769104612221751010630314,88431287059663199561875595973254363853903457000108,271179956122054270383555546618413193979,4912455596463784758257670167299,35420036694237241776900,9501211922974179072391135325337717798412491529,25962682735907564155164629111151371,37321971159045143031472553543998221,29856945013238511299404873109773070,17200444091763938610147833189342038,15239491514624359440389647060793750528448652170774809232512905212243028316250267818886,4437082994599965164110731025287,19472380995848433136921143002373001,36348465030176330186136438178847627,2099697440213652494260746951570,1094470395679528357798880095760357503114132,8965901482736573340009680955503106046667889588,15239491514624359440389647060818282430455116317063901523566110094821751392205092789247]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 1393516194718720602348906635904089449619071360005923933286171952437781617645510562629303188811038619894573350731996404991866920992959672712518964564751825416119663886958625329924054599676132430391082714622516073915585867288103816567423481839455531450322890613280725770991292282397033099828276231417958765751568243479784095695767682540433385740080343351350566338576980352757428391238394336374902334715138573238109182054201174078728853026087473863519221511828151180647198013525243385973379247168037874376343482475776778291936956575255352826479246226751900436934120134699918961696828248182578587858445924488461445600495914111178589512010480708338589542757675041694935087948770755789182160352861323244981678727169802949419396543362513060773981488679952937566769027382155864764992101738470044775027992041493219575713341400003753056671707876363362725652209104949561484301997530405580315892990149060329806275857813825793494470629973051465705220298951778371048335328938990055290810661631460586127051580097042560219985673356773938878939898224462023725203348197092951161707091823157428183819809219563171559045992408059963019623516467038064716593670530386332533131454582653911372178204169386024394305998247521499565026321606658540715965513921860856541875305739748742123897564696432312617052459544981781721792284104746567687668061576814006620939387798992688203565435298159368377841866743629823666419561676257027146064261389496035871414037028243852160992814204605821276628648166520737757198429153626338674291030812435658939849506733887124975645204718555165572304356645443981649210907428009662412210839175299598084917778737924156149283264074156729097419344259261511081105289611162894259667633427312366530522108994083176128583626894803218674203089966427682021555784263379029521910809577847144195694971527400520752022890464364532742122613498345560061558441251045528678204433982004704454542508594588833935656656011174975526147956988015081289254644280976635783029893109887813725548318119202125404298562079535886303058131119308683607775771733459367708659080546697962572231989788570085851833163596410707341395756718075308424568916307740266320815556876730190296228243506191936676528966031127834795455414721715912473106484763717308584022741153629798135739143454192819205850927052035311674977148908920502646732563607693889613146362212849178698055722029992218628961783743150869741396205502457731524774629457268951756215495248280001178177418802445155222574816156100245584818051273685945291938678091282953602912079984749881948801342319983263572506475633463201265688506028328157888843605096997603638293787199594006874037199555171331071551212101359764491609823161099322238632507717971438216518818370017331622352125579975451026812717695250420663765211281200051325786044234552402962730028672088519584114048947902145417828582420656577181508355558704057653401800887828661179887107703553)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [3383846871015753462044930575885130739976438070968415007738165568052306,79660492936459243168279190775188774686678399425620,16795826000000407525639988059413594,35420036694237241777244,289791500822561956476607493682885172317,38944762046103104066176506045406303,337644439194159096572332202881644895328,27720770215644091373768364371500744766172744981064223428378474000414776423,311059879228909325849004238567654431848,311059148824479106845913790120268012649,25962752089563983807211123655056491,4952060006904763897976056323180,22068687848796335998934887491476590,35374632025900666463176820036082803,4575714140242945341170752363641,4912455596463820795857493040250,45191130075743243011988127459417213,44542568424457712653901311507504256,38133366589275718217158620500139144,416363076617914997764791393537212502624982666956253239169484692620,40242687689799242288995239051304081,30506011848044368562085525836176530,4199313873395037688543783951509,44542092968426389558421815418264727,28558900526089675608296528441285788,30506011848043777671793419247852701,2373977959347879584934389398718513078213792,233954513109726621992815307437795220641,26611551472501694331934218119290018,4476666848432088471460024294564,200727545019992707546707028258212486310,265862475864968302991017218532130725032,249905249059177049409469909313231002794,5031294213457524220588436397231,3486193907448872446047302982832,24015571422417713554258430401977523,33833218411203021913760687714835641,265862475865002157194043504385235360955,30506011848043777960030392468937917,25962752089563983933327306921516223,44217812128272677170821680373275845,43486615319706200879726026239843526,44461201043516497215909047388708043,44785719597174923942692203409284300,44461359499843887198057040104987854,45110475893359959425771834543512784,45434994447018386152554990564089041,139867364562,139865791699,145237449940,145238629589,145239284950,43893055861109536104855503377112279,43893293574614250444038524352699608,44217574414767962831638659397688537,142011309274,142012095707,142013209820,143087017182,144158792927,144159579360,144160365793,147384474850,147385392355,147386440932,147384999141,147386047718,147385916647,147387489512,147384343786,147387096299,148457954540,148461100269,148458740974,148459789551,148459920624,44866611522084816285204971438841073,44867086978116139380684467528080626,149531958515,149531696372,149534317813,149533400310,150607011063,150605700344,150606617849,150605438202,150606224635,150605962492,150605176061,150605569278,45515648629401669738771283479993599,45515886342906384077954304455580928,44542112777886345611356556604087553,130279110805469487187167224528493485314,44461220852975272587126889360792835,44461379309302662587322272380755204,19148456740462739700920832449977605,19148456740462739700920826275929350,156864157677295512735930502871948926215,37192095212952838642953,6155247455402983565072275525031239383693382726014656945418,34401264526974030852492955592596747,25963197756440607443559670334102796,40242836246231619887554211526122765,4001278525810229389858139905294,26936753373896771997326899487874319,37159692081219635016118158491753744,309729758638744421959111174731772566801,5031294213900534324130001362194,30830976061325863755319075576126739,2931508511770125558515583163668,3644646608061341711345616723221,4555910727129671834804542807318,32291636424574613711617968346078487,3169281252668908119266956418328,3169281252668872081673844432153,4437086614293784211702045220122,4437086614293820249297304689947,30830500683885788332523516058836252,3486193907448908483642562452765,3723878398533908730527935634718,3723878398533872701730916670751,3723878398533908756916214701344,5070913132336882697304813870369,4952064843050818288247934426402,3723869935610413541557664488739,3763492480381300689683561192740,3723878398533908756920510717221,3486156430305742534773857852710,3486193907448908483642564025639,3486193907448908474844321946920,3644650234838872628229737815337,3486193907448908483640414969130,4417277155518394959670354582827,216680227991626147812073671582868938028,4753961791930654664802058640685,4753999269073784576075503770926,4516285764802221305012859182383,4516285765982939033117443497264,4516285765982939033116906626353,4912455596463784758257938603314,3941811461496542637806823087411,3307889435804919377075756277044,4991683760158784831759117458741,4991683760158820860556136422710,3723878398533908756920509668663,2931567749578026538715247287608,3248480404358026903089242709305,3248480404358026903088705838394,5031297842006212819711761980731,3882421773157893877671758273852,4991675297235325671585865276733,4991683760158820886948710456638,4991683760158820886944415489343,4991683760158820886948711505216,4516285765982812925730270485825,4516285765982939033117445463362,4575694797429831507103957065027,4516266421989107470946063883588,3288099321908733349558586056005,3288099321908679299764377230662,4555904681762703998716461063496,4555904683533645479585176231241,215350837716757361802056450171237145930,4753999269073820613670764813643,4575714142308998702819847904588,4753999269073820613668615757133,4199315081582879438439014735182,4199373110022220940639400631631,4199373111202938668743985864016,4912455596463820795851050589521,4912437462133768681051288771922,4952064843050818288247933377875,4120135278462438794664872516948,4833217762395335503453115129173,280485769175771770241790212776003837270,4971874301383395579727426821463,4734189810298395324043813133656,4833217761362263787724288040281,4437086614293820240499064184154,4437086614293820249297305214299,4437086614293820249295157206364,3169281252668908119269104426333,4555904683533591429792578018654,4555904683533645479586786843999,2931567749577900431328611147105,2931567749578026538715784158563,2931567748397308810611199843684,3248480404358026903089244675429,3248480403177309174984658394471,4496476307207549781085215989096,4476666848432160529054062222697,4476666848432160535651939327338,3486192702064917763363886341483,24014927634359034497631122274655596,3486193907448908468247252180333,220665883688486002845391156710414392686,29856974723799454148540266781777263,305742966938750860027394045238614334832,25962722379003041012127721604521329,4555904684271605314527447883122,40242836246231324739633639013784947,4199373111055364716153771662708,220668399459958907385740074008964406645,41216391921713714539212265485671798,2931530272877618485211369184631,24015403004544226530929624579448184,30506011848043778176238358955203961,40891843652658051479112226904382842,40891873368057206489992163032309115,40891873368057206489992155247582588,28558900523671823896985485186178429,30506001937269170889557269914819966,30506001937267399876005612752739711,25962752096817538851015082238057856,10170375857001016433112958637201111468789570945,40891873363220765035519318435798402,75275987959132319964838033264057550741677002923395,30506011848044368562144912617512325,26611551472501989533895802172480902,35374939035030261663501614721932686,26936753373896771997313703469292946,36997412994932974555177245632372115,38944771949623418457329287430151572,1484759992229295328477018051158059450253077572833779093,22124647872710854139793449706969817852291751321,265862394982955378107340423002442964378,265862476172014914599450145013847563675,30506011845625926320801142173080988,36997412994933269703086823033675165,37321971167508361692587715123879327,24015403025096113002293316307951009,372202987712335879953086845153663131042,108163253709872121097190598311940256327146248871333,26936753373896771997313699174063527,30830976061325863755319075576913321,359572481838628352907392330193072397739,91714892801540740355956259979051239932860737854895,265862395022569459364706811967606889906,1481023850745307100354381416260042961984947,36997412993724048735567014506143157,37321812696675042520708286523022775,36997244631460116396829827500613048,265863855375867962913309200399693520313,37321812696675042628810070742703547,372203474579307724337596985681841823165,38944762012251852933385782236814782,40242836246231324307301269732040127,29856974733472188510733840984481216,38944762046103104066194100110499265,212690516020836410021178806148493483458,212690516020761455292052988652118089155,30506011848043777960030392469331397,2983763960869636727382828469297625650798022,25962752094399687247816819930996167,25962752094399687247816819124772296,25962752094407951443202838046875081,28558900526089675608278936253898186,28558900526089675608276736693771723,364228999129663235844817212244012670413,416363076421755568533957488977645265887514107243790423416812182992,28558900526093217473239471461768658,38944762046103104012139907586727379,212686865177201814554580206593533058516,25962752094399687139712835882327509,760351718247355291523637453562597436421744269416046039,10125621908139062083067630774861919879709695450,10259399148764875065692265552726518547069115867,28558900526089675536236735647194588,10170294183915800006116259172785885638703029726,25962752021863695313050305719442911,38944762046106646003185838929747424,28558900489820129916229604101594596,28558900489821163078034912025484773,34401264526975211570229864594415078,26936109645077081523396694264651239,26936109651121710621469840138182120,26611551471292768566375994720820713,26611383109028836191610010159291883,37970849813664483122722174388542956,24015403015424558907461287151803885,28558900489820572728165963821751790,265862475865002155865607695309296115183,28558593474646200891813440521248240,116933333969600480352114218839570596634801348812277,24015403003335005581428613681815030,4516285765982921018718397144568,32453885830526723783090145503747578,41216391921715633288841700593540604,265862395022569459364706811967602957821,37322139533397595678552304642301439]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 3296928130995511806417497408430977536380544967492403938228935186403265760684756613391856314869022855154166139961223202623539426845699048139969547918660267488684048719948015349620585630246573003448766203232784248341051351679192102530051507189160573071997227093982920965374109211266282760936442976699987610757483695840718363448955045338394069965780714869651313027900903331487385384550714716926532636310821023472695418331378548219700220841380864803030347512907039669008901048553540899872141420263381152102037903641670666304743112494857795425444858649119681529492089557763215043873413174969127592255608776440360382488611737249996954455908722592372398510589061981435195497372296938298494585855478723575559426783100860593692840946522471272431746970829181709398174179532534610325434655895129212921933652096968158935425012908731625917031465297099315225827803755864279985035888430308216270536859294396522176957974677482556623639298038860754997981888656178872973210340836778364406257902511320958816763844113360476399177424702076822143356529766812022178707649611036509263017466232916936859094364654369853762955683541060018963766088242071443025557363214474153131096697523734097497035423286365989049212901233320171555321667116833500324451272212189162546874012651002085561524082371942109543502591585989611022277608902231560214339495345023566403112734548136400044338869715851190878052994178405009426975146431801891283148911337635544431784400711776863129207297835320180405544952598309167658017618887177385871611363479722422901796084677381759583189355472702570204721883981601676208795631277614456463977000962456423328089518376107122573110338012907721832291902929156173094646377552861649310325259146799273952165206389287040455237452563188818996479003256936037630633323351453301135880055932823551618289010944944083658627937078791968068840429804139632231250547716211623023588154323759947777912893671102567383592637382772783386495901541106061294605558193686321956279489076463902329988564397884882803303060111706130202301840156749938661247225662010548659477751730170721849573341596401162893804472614073671066908691978309044140893569792080001466919890804986092679037220168030122202827622383440605467897253256778677089586069996838379077076126021058565768756632617870145497415413815471979335344200172511979119292665938793063958773354491876382059217969166071348666615713361616536425861052633653041291698742629461239167249265346600585161540120810098135557339878645375221510490390086632694886284021560884101544928165909345528870470841086240233938580571210016080669700174089793977553448640999014416713239779942744929050121606897727447586749552461506704946268857121793817645099147055201959347292575398213917636796117321792944122542750630149817538357933974625076826698952856640223665769215618182099889113311941478393155572580439445309189047168607905340018485274133861497649192412253565639150193544096574013869666035329971858148401314553632743561508366169315997884922781140019177234592226296665439263671950619147564082845396871488636743312724680473697584701714854496214574626317527509545832855066749344978267439234037132257456241679514519662838856121788270870960004755615464820264620511578151696507419660641353082358121547579612935403358319252715667541244907650318278751762566220263361983776715486813212940745181822525017226800873114855110751832335590340787911453370756421445449178495931153917233149699766137340828485926705443210036883817294166156062865003170315805235575871519953181163586502611502342557532366562749698045137456861448058589180907556410312834657602674679987663590348255852514681268062399844384593731377670817123240149920914318047852739743347613858007739525722806125356866725586752333691994100935384605738495481181435088113765752213061084831395078805538697808700291852819365550570061234248357227242907420276537395861642483328397160187838850723649737691550338709126653932319368986801003152512410544138846800992943066547208570362710014285587887553977635401775110373201374306082360845504436069963105108067514950064781900713139657212922112880648741799356037751315713591456096471659275794768776818934347055807940416014128342671852569072)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [34238985495089327422093531833015808,366885183194205914126007423695959203332,10259508055075054223774977960131115539600350726,34401264526974473646414915732413959,28558900526089675518206942095875592,36997581374121130480728698708565514,212690516010896621932289288684243525131,372204042546194121397460360335843204621,4991680133381362016668612304401,37322139518890485843187749662105109,34401264547527393225536329593560598,760351718247268165943884143597198641797395445489180185,36997412994932236667391094057836059,41216391921715633288755936536469021,2931567749430452586125570874912,5934523216631897545211412101720762143260371225060806598180,36348613616830967308897256181636647,30506011845625926573037906215738923,212690516020829156466243086382749720108,28558900518836120564490371102416431,4555925234239507208155616026161,4516285765835455165716335205939,41216391921713714629284258033081908,41216391921714895220887385137389110,36348613544294532688325962169228857,40242836246231619437187652528807483,329669314608361220295993045049566207549,108163253709872121097190618865302575331717933473343,2931567749430542671314674818624,2931530272730134617810258927171,337644682622688423272516633379289800261,4912455596463820727671933410889,3248480404210543035688134417995,24015403015424558925480083706879565,180786690857339584945564070951157767758,3248480403915305045320213470800,1742442458415276322546730454003616658529877,40891873363216485354801648857947734,40242836246230734317731287641005656,28558900489821163060005120084581977,38944762012251852897356984680980058,40891873363220765053538114991791708,40242836246231324307301269463539293,40242806545342526317200218160275039,40891804034950016725963358953184864,40242836260739172444787531461336673,40242806545342526317202417183530594,3723877189607836898926196956771,4437086614293658086717048528488,265862476172014912385984982352971144810,19148842992262549350840910433328749,364888825666702642486256757220022263407,29858202820766044518222501761293936,271182714529760371142857923549102612082,271182714529760371142984030935738752628,1030085803425866628615685381751,9991920881458518703523406581736140438629883512,43895105889814592694590736326827643,138253991962742876746046859520825106045,364888825597367118773307309445687647871,2337505251030925999026462629508,265862476172049973448723401007897779847,40891873363221060147329729265704585,271182714559505990934475874395163991691,41297402677987046171928926058323597,40891873363220765035455546491969166,26449272401930184010181749831212687,3486192698523052831418128277137,28558890586300848794961913619979922,28558890586300848794961922478349971,289791500574969112473386983034631888533,289791500535351403996074101564446776983,180791640716103037802978328794078912153,26611551483382321910427464744836762,1742442458415038590909604812374814252605087,615378959296248039395663522,40242836255903469112283620210810532,337644682622696886934710375181049503397,36348613544294975266037752501411494,281815158995070158871328370235706613416,27098398634884351487360183437860521,25962128096455789640779783964761771,36997502145959058812132676432305836,372864761796469047827527525084565184174,13462710013611808217151497037671869543427146709141792857780,36997502125406139395156257620663991,25962752096817538851017280993009337,212686865177196978851373818865549483706,7400923369115981050262534844500032091759692650620798788935593358892736,18174465227865396650437285044559554,36348613544293647100473241506717379,36997502145959059028320866741264068,25962752096817538850997489246412486,40242687689799242252957645939318472,30506011840789780536655439535546057,30506011845625926573000522282573514,34401264547528721391100839246733004,34401264537855839094671104567025358,3169205089899388377286107471568,34400789156790462168706140703268562,24014917728420868575359661779754710,281815159054502161532197105640876187353,3723877189608053087101741965019,24016086405474498940258565040119517,372203474579310141894088338353777876703,329669314529129430118826156826532683488,9456572320287570972196649049058566634117635810,271180037271499730046202059479529037541,30830530399283615249872344632401638,36348613616830967308897254302588647,37322139546697403061859105378803433,26936109645077081469344695127154413,34401432907372293315395946845314803,366884615009415469799334831305714671349,29856974723800487364426160070467320,289791500624483086086589599843102629626,24015095995414188626730668753362684,30505942512518736502702754286444287,8653636594143071885992098474903933357184884483,85173405657670801068590528758367931139139952064577126544285448,24989711416483701102559725712350986,291120891117240200523801915211908849421,3169280052597579692217973645072,41216391921714895004714603023605523,25962742190879372856668437665586964,200727545178487716135410009928720916245,372202663164052316589805480618274987799,40242836246230733993472114470330137,40891873363220765341737700790411035,25962752096817538760938691644268317,4555904683533627465186666749727,4437082995780556760633517317921,3723877190198438993646545805090,364226159017851685929270266100464590628,1377018815095212671564847581162046186099149934054973221,37322020685109933053746711951351594,6204293319849893417429793817512894948761965077322581778221,265862476172014913714006429475520651055,212686865157322237048653658938628546352,6155247469652178405236970661771350299938014535916319776562,36997502145959058920225662143012660,170161630516349590460695502751419080505,2693930422095688636439908982588,528324492566132183431487295,162184233775764140360870569237741707075,25962752021862366931282220647489349,30506011840789780320504644432994118,4437082995780556760637812776777,2931567749135250637747737108298,28558900526089675482178146687524683,271179956003212031039719917882912284494,271180037271499730046202059476307812175,271180037271510610378578591138880167760,40242836246231324739686423089127249,40242836255903469238423998906769234,3723877190198438969444136558419,28558890620151509686007478711492436,38944762012252443193167342312890197,31885869375747747213878730615791446,37971087498152026168042080826957655,36348465030176330186136438178619224,3723877189607710771739761483609,2931588303825807262225699217242,24015403025095965428340726094667612,4912455596463820795849171541854,249905249059177049409469909313231003487,233954513109758058639134019448673935201,137396854330707343444075411873551787808179012771683,271179956122054274515806374113321951077,36348613544294975410161736666750823,4437086614293820249295156977513,26286993318060046896767398479765354,9188963373917519526957767732428900237021126507,3724005335744968292979558850412,28558890615315806281448172446293869,30506011848043778176238367545794414,36348613616830967290882855793106799,13732644744760477662857886165045544297675492750495447064433,40242836246230734389795478748700530,38944762031595994230822947792101236,249905249059174631115108806890540539767,34401264523347696187571032771796857,40891873368057206489992154441359226,3169277634155644630609611988859,4912455596463658604682418626428,289792230989302851790598324310127550333,271179956122054274515680266722927714174,271180036964461581656105927390750482304,34400759437766595860423767918649218,196734181581587359190634474882099355523,3169243775968373949579543355271,4199373110760162767775937896329,24015403025097441311990608369852298,40242836246231324739686415571918732,25962742190879372838667234101862286,271180036964461581656322212317681590159,271180767418438420582623331999615295376,3644646608061341673967591006097,829421885018197189747188922314487992687526069657001245247674261398,2983740693862845586947964260013600383016855,271180036964489387983389212711083319192,271180036964461581655187122689432395673,10691910169163352806344408622477431478374183553507003211675,957917871879097844684758795216991301447990069074075550,40891873368057206652088755677863839,24015571384941455868053897580421025,265862394982954168886372903193915432866,4912451970867007538901256019877,265865153450081387399248813215248293800,4912447133983083493446827646890,271182714549567412066698020513477566380,265862394705648344612942549387177369520,265862475835275876673440246468148993970,33103002145452433817909320525553588,271180036974392908297564157524103143349,271180036954558061341822885191557488568,33103021987555305858152680596971450,271179956003212031039557772898600755132,717521946815716441880821705164445294881978920020289562225969373118,244587769029904690242607232778732314559,4912451970867007552095396339649,212690516010925636151978058582066208706,3723874771756197643273661882309,3486156430010504537808870350790,212690516010915964745421159140854603719,4753995645838190659735691206600,34401264547527393171484336630308809,30506011848043777960030401059364810,38944762046103104066176495039061964,40567305290751988882081101416898509,30506001937267399876005604162314190,180786691055414826935007816193742741455,30506011848043777960023795399172051,36348465030176330186129841108852696,37321971167507623768772767603924953,5397724465529006885500142133210,36348613616830967290882857672155100,271180037271470711399096540311254212574,36997581374122901314107782398746592,4516285765982884989921915052002,37971087498152025915734948577943524,1652407377123336621595091204228402381448951977514475494,4753995645838190642141626114023,37321971152999628327417926403071976,133426356201,303082807254484881893733984622384095210,4536115777825355249546074103787,600858713775606005546721260,513822105097239502980227053,37159692092101738334143883918811118,37808808427581106196180563319693295,19148456740462739592814643741040624,36672854840491327065958419338993649,36672854840491326993900825301065714,36672854840491327065965033857064947,26773830558788354846927137632526324,26936753379942138965160792841166837,220668399459958907385686028606895661046,4199325962653197797241613721591,25963197755239945819331059543711736,3169277634155644652601455583225,4437086614293658086721343987706,3169281252668745956693143199739,4912451969686361943163406819324,3169280050826692261144004304893,4437082994599965161911707770878,36672854840491326993900826643243007]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 964421640916430999408407303069210743355333361744733188618034886235385400093248302982914676703324185819414336362186425639690744875380545932994899734745633102863467423043004003194587518063897011880276735860437343371735773218173871821146710803884076391762374331822314723211950089227111718213403300405885494386622191993259266737292861793244100142838746451038869130487906290030302933207750419329690189840245253120417804712518732600093702858746136137836896553533857953817789560676670766912681006848301398657403724259345034934855572735774008754852412848920933533772379277593525375416297727501578995301433749370487380538348820380940532803972953278535863001683416573605530719461151848632582596527336773228125948427359768430411947346718186101903240620987462321271772927743790054638178889839581319770639380465101908801898693057091415780123130889659680963192214140364809646036942364803568815267297015434667542636076642164056702511033546021265729695606837597621681166392433284439925000517317329140283414455374512850065958442549443609093726005586306044770976540693079501862007164734937437223435283031484148883458516151502027278647351650930620315830796734734063743269643440386626408770230338371677525714894736487013954271556784067287414951980204937131253662558687866862697926373754674816189027930958977615015324998065937114794137465903902213762431561811924122534533496460528666512875770414711216726700567376349751926452503880392865550884739093934622812092757229786160556460927123926068604049754799736957945127084189125615036394121105860067022114471103723435956843718588779229450793851366170130550350993761427864848230828964744285107238711816166619015415184614815016169219318772955651594662536874870597028494854740566210344160643957671298048715399268243347228917319694831870480875092868724876206658891318995376553964728274463677418657145770032959619942375437713528431212998595460829095320890062049652039186840612986744734843233218491148055205477566871886974043863725252269888795437829214523644038311435120051783462146908485794530515589928458638033640865489988716933623460270142099191507858186694962260537981133165997268995277970868883101689573444094325287348503042599863655634738698560697297632919106620308030048919121438720253088314498258992759778778450520930948802111845395786638823220948220929053406196189092294457615069074108851178924986948674508926713668106906644124464281233287542622484692742703777495129205718037515498982261351502483263167029286619067800601204415330857321822510172896970349993774264384220709772578458497517043680830812618836264931809191682675892139830071846011323865863834053822518190052636497609772381282900318384750544754953602937437633356246383389391389473730741079610070772540951935811249686566435245689940131492656813028960875267072746691996975158902116542052765036220084146701869266511344810966866335008253193881391658246199102458788622753771530541106641674417868842614199748704623698324702831015689979917463108984814783588544477324545353490769951223609263106500747891898612806386152110799039714234044855910650423776832401584525585944487059633985633772540332974516557150881732199433913116578331374952762023887744026461612179439735279561305131281637769377816285295205170440906674536226386679837396188218022296781683717226216823702603648144052425087839686255092912439198343665203941538665955543988011658979535033209227962789626979200152115550429837875706027245733826393007845816075907192115076548229167828744532055291583735415442878277793263277523411002268071945881625684402736376204483360393231845762545946718368915684560477616888667579370424893184228853577176852612704505589816280509178435543389349389166542314047457232505079007050782034097036124885474723591713500087028048218692767279401647595789024688322521070176528925710842407999536576369506321103918628285652801151270046921631351712132627145786502323024769442482175785073502340839918756302616201571777967576815356082289745964267779917819473771141903060372042889124758226099202258855514459094732896615492575573852643760122182243390393140377466801274701364842956468823992543729295329920711653185975642)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [3723877189608053087104158900224,25962752096817538851015081432752130,32453915507237153225034192329908227,5427395123654208079483262869510,3486193907448746321066601750536,24015403015424558907461287150886922,3486193907448872443848012636171,3248480405686318590380841639948,34401264547528721337057643718287374,4516296646167723597784045887503,4199313872657059819408840695825,36348613544294975211994556972965906,4991683760158784763576779055126,25962752094399687139728229582413847,4912447133983047440458673823768,3723877190198438934259764469785,244587769029904690242607232778732216347,28558900526089675536219141582102556,265863855375866753692341680591165988893,2700762679774274186986505037130841026109470,15903211768245787010152249087959071,10259578839124853719101545651851771107510689824,10259578825830626402348473134475019734632472609,265862476172011286936547585587996532772,181245116238927652401969836634248923741556356685865,760351718247338957970025179200175754913277249067786282,1676260544721728074391595157167801099542558120644517934,87588128273402520507124119655136813270384987553759181552394287,64492231501395098443824,62721344070318981488689,26773830569670458164952863059583026,44461359499843887198057044671307827,150883524122283533243702548859871404084,3169280052007283877461758484533,3723877189608053071708310249528,91714892801540740355956259979051239862490114400313,14274088619337862673033919497624092194050940986,2047372673828326108799360798565742073094203,28558890586300848794970709713002556,38944762041267400859782167568883774,44542112798440445962242664922521664,3169280043742926342063968493636,2221506863867792269269239825649769678381125,135573315657,24989711405600417246976269611573327,33103021952493062383989320865030225,29856905399157844589200000361734235,108679582387248942639363106292808206479808244286160801813340255,271180036964489387983281088936362647650,37340191655671083147364,28558900523671824005096068721680489,36348465030176330114072247071154282,40242836246231324613532849448198252,24130462662916104515560362516477443636002922605,25962752021863399894898354881601646,4753995644657599039016400855152,35569376273392911097969,13266646359506584293234476151115174969155659321626912727154,271180036964461581656322210144965107829,2221506864029813853147691788967612498321526,101210693751,337644682622694464507413823329137172604,30846685390612606853245,289786876145961771415217476801295687806,31436873228929464901760,39593719909542588444285720059879554,25532906195880575082632,40891873368057206489985558176899209,31436801030597938618506,8632008733584817291020948266179414315251158416903778181260,2177945404801116451703865372547618703941773,36348583891762914426227926929809551,319035490681676629395759824617163301008,30846685513757909164177,35569088038618712875155,33208120996354283118740,32617789144004418969749,33208120860014841274518,37340191532525780836503,37340263730857307119768,33208120983160143585433,33207904660844448424090,35569592367010187681947,37340479798086304637084,35569087902279271030941,35569088025424573341854,33207904783989750735007,30846577304221549961376,32322425044052719804579,34683608285487542411428,25532834120694351110309,25533122368662688866470,34979152441463406174377,36672854840491326939714692990804138,36672854840491326993900825030860971,29665913599521821663404,2177940749988112413646683830274003208511662,265865153113343558693827989165887201455,319035490681676628510045789747369582769,329668097554835392830926574128340770995,265862394725460220944642957305797255349,38944732330706457668276424519819449,337644682622688421649203181259380596923,303084186616800300898057299273850659004,265861907927817856972708107699985326269,36997412993724048717539388296896702,366885183194182940403309992635133436095,40242836246231618824566134962495680,329669314529122175530332284175172346049,329669314529129426428918825336045150402,329668097554835391945482858590282293443,265862394725460219911625157221366112452,19148843016443869053687161038676165,303083537579696611559932339797715689670,1481023850501630978185743650274614725320903,10170375857000772697545489007246954660583022793,45434895405768104620070319380078794,329669314529122172874001137560996913356,2548202530643225197354451471632005702721741,2700651024622628291533423300048898119803086,319035490681676628509307166423131988177,303084186616814806974820963500683796691,2706085567765806937787731991388655788237012,766335836433808616186208505792775893294391925796249813,175756099038706969950359742076466681280298733904086,2177967334548028111962961260883252571906263,41216362200270815513598770016788696,319034273459790959834652666715211145433,38944692706953794195363376463978715,36997412994931203487450418257699036,319035490681695972651595413098894827741,303083537579692983010721373705619480798,40242806535670677110522600779948255,337644682622688423272246417401647571168,908408510449643334136139104302980209035766980789348142884040843489,5709649635920062280498360201058381828137951459,34401264526974473574346326309708005,36348613616830967416990247798218982,34400759436557670040780546878185703,30506011848043778176238358954811625,30506011848043778176238361639624938,364890367080297991561821740133039841515,329668097495384043224927410525336871148,30830500683885788332490530710003949,3724019843740301385481531465966,26936278024267008336379222115623151,4516285765540217175348414259441,212690516010925636151815924593944469746,30830500683885788332508126117273845,3169272794910591327533938548983,2177967334547750791632758604657053888159992,1643315738047225945515640153126960071086684966662807801,116933333969616434252208668891460359412122296525050,271179956122054274811332581657615802619,30830530399284353119635293014466812,359572319579349105842389698361596420349,329669314529122168299154502512848511231,4912451969686127687807693791489,303082807244581361578370069700687798533,28558900526089675536219130575757575,29856974723800044570458016686973192,36348465030176330060011458282922250,271177440786321753299694849295800606987,38944762046103104012139896580645132,4437082992238781898485578637581,40242806535669791468611287131791630,9817409272856838612226288759906575,25962742186043669650285107191521552,271180036954583449817358817478283370770,2221512845718281976917255872349210439065875,3724019843887875384255261188372,32454083870705731396463146419364118,26611551483382469574447648922149143,25962722369331634455210688206872856,81963746943000833152497434319157708075148220962056636469977370,13462805794583781433795650441534215368645070671339993014555,303082807254483672966833501668752597279,40242766921583958967374465425056034,303082807254483672966833497270706086179,12359349148265372008060918864127908967869342491816001708327,33103358707245695955364507380621608,4991683760158784831759117426986,25962742118342052648240021454496044,41216362206315444395499133776535854,3169280052597579674625787306288,18418339508705483100053110328533300,138253991913213185178547718289151762742,11062487347334487942603347811156493484757688631,28558870808275177769400370908373304,757360023860510168089579859809052980194415648904421689,2373964665282911193225364101751031268516155,17850580627670784019371763130016060,2337482280554747354984036802877,2337496788550026446072191754558,2337496787664582730534133276991,2337496788550134532463248646464,168164624139949414139414454985749537089,2337502833917084354158994760002,2387005926754846318955273494851,17850580620416196084015860346888516,2505848170378668872755913007429,20528027062451702244878707438756166,20527908220208668718135265504895303,20527967641331439860103998721335624,2337496788402452493482515341641,167352598515650383520173945803895060270851409158474,19554421889920217617165332783931723,19148773691802555110586853605613900,38944762012252443301271327436415309,11083714219521195158409661097672291418471925804463238521168,319035490404370806155329124538576904529,421300192867143239636273261069893311123675598345844335421227114839,4922313169478949761892550811993,19148773691795766096273781121720667,298429941084437560161376266220387017056,20122537347257945199905438701461858,40891873363220765215667701577130339,40242836246231324793692236832842084,36429624379151879446610879682552167,18256278336133659118347871094153577,1676351158447707021379429871965142916111817388424503658,200237143482908529048974384255157272050238021542252,17850580627667980114272559278170478,146231956214627402597357637595424203120,337644682622659405658518898293504319857,1679253699004284626604915870267971656987377222189425012,28484673504443902828918,30506011848044368562120718799249783,196735561092470088985931060166139617656,7401176769384763697263766444526672762768237055365068545441563268456830,138853182630759479176638239588758405814068258972033,688508681012107687256783789454078533125814532312768898,24978152348558735113423779307128925251919520132,30506011848044368562083334866084229,2941563158437869562961677033867,140912771720077915987149649561845801359,11419359170177009375143014542651196351712764305,319035490681676628510298094680595341714,37808838138142049045307160898675091,150885228102207156482906656400770441628,1393964076459769102956566077935074203509150,329668097495376789669973557613827826079,170160007765086287672575442036093198753,181602328660822099263834232422471317837627230101926,25742260169479206296930497462216653679831044499975552363150549616251283586369664426427,34401264578959464535507890432221629,2297891170954439507351533887934,18256278336133068678422324312646081,1393961418003945892970163009980745885786564,282481720757956802662868950435412681159,2337496788401443546426616947144,36997412991305311526497230684725705,303083537579692983011009641465166537162,30506011848043778176170189234282956,1393961418003945913521901943429441855791566,337644682622694466278175153615687754191,1487686276389514534842249716874403010519696007903158748,364889393821759552590104682722883117534,7401176769384493957092832776606066115927261680019764987993671594516961,168165597626245850748294194696632771043,17201286002218911280770969779347940,38944762012251705233330202360160741,112491818297709584037130106434107558729649916969038770103493095,18743927850024674370024,38944762012251409959220845788897769,3723877190198438932068793885170,6470808499706026503734564053667143062925771663943776987439990429032947,319035490681676626295697895170171838964,51428197159737099786515406433497030536121901642686483709665791]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1156315555401052303453857006223497504193380047934170313550007770301526381411887331402878451229612749207997226026486639402636819596544301005417084514542453443318525446077832517837081772310931177584739559778407010713406280362501432926650613098153503160796061993560920250344492219999609881490006033768497786121482518287096006315638999832984058958495664935164702979019558941828216361259684661491680064481027539345591434376723955791229013721458238506358731724609854226972454048027704121919970011033781241535385282544835320008023447354914879762649043401383197167167410224405915065355183200360767511038618189999298039515703917168070836540973750417637636680993475584429452238967987452319533553328331307547988714934461067636073139836745462888989999170143146808303255491635181686160825111788341070291258745929833179845342327202632784110096858275285915990568221674385193322056698792712333654243269879902672571111212083853097949723280402969045480483047204084045022744767926282283157858296325770375115641262682535196847814249381089789304290846398369773170864049228185738610855525514280717039511600606541042371288926685387587964084901172332957747394915236530955765305412166481724256397129971906248578947604662835024243556561281478020372169586538201364921970652148629945976880897678419354283817701626023470620832422510924866299719069967898206490608977825121454491603796551049176908358089077241946951733245075238040951841656057487635410270529163020112070849976806989147009075641905559338807324473049104636041550267961782907944116405404926345914628590488554104464486975404363922563814161888230980733114579547731366933668940594334052305887207238499482575073947990406045451421301168333853977087276596882199573856713345481624874316023657462514485013269167719909449016560115168038707172086100637258575600627390581450154497430290782531873330765012533859451817289780536196180892848917191027139785429668339968831648775141779081011552292921035527845909259995213619030365832777425498563891757905275797681846146106999681418937020724563433341482023395394808835996013085438477908846974020769359217599608087965900467059804021941841195393243835599607656949640758266329479513988988344101295272522422216734830607941216513943141488989950332089989067814715215123695503555068203522039001142456285944000458395806372949173942497735760850272908951954414691219634087621926635215052057725054102228297829759052830795225752846512510619517749992554847960944347705156784335150433770846303463194416344340890692240407878004150876746046747908321730947795334506972593395869545774689279836839082516467600003759231162994991264910887863982536351461309558241683532205626338315878544555023591536018828114648799637412612571916457453645451972088598994668440823626727535861485212460566059996397825745753109317809933091332001619849880651247428800184118400162046684457991506118312818350080223658514413181102037387907669056420428252629585231130688292738127489986837274496670176477334865223589958857760877059293523311884985589533329145752598037302533855931523487241412071534012606278019561016515867107689147380729925973718747230814999010978295723241069637594255929494627007887693792921034877182669697948197999901324308861380627289474389413110861878291994287251704775776439195348092790820933250114036483672229135296080907394679448471809455463843580499784601466939982579725174927958890625787891807499355231753544649323548105735067502119920199086935689693070887959715456126496373808196918768289659693781475311266749858334107279566586895573808869706958292910480811357260473520010030571787456631930450928064836256575438011442762277912339791770598404954292273572015851915550117386625842053968157412336926136606662256780645357728793242137351556414676589408804771411405889610718214809079679787195132003997819702116357341854530016308873324931730478095052385324471023620857993738644442461415145462319993024847289168112752109560483177830364711769049880517877732046631643538706529460355117417883942280213732204588524832212366218371313662091485961111708761473502859153077259412861151387076346448107134597343786298311498237498675963209027875407376550007545371646398185021782866803111208973240127440692113864300149766176607989618487230828213792666056186)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [17363525407934428845555467163050500,20121952985144014852780750177346101,51428221700627707052506118660215828957326816496504466255225433,19554154459808751045490203254071904,6470808497697525659752612387196115909194171968211856349532308200071811,28272802091830200608572237516802210341353831429301123251953264295882105589,3723877190198438969452727542539,163707095725272496357966734084392388259893162189620,127329988012459811374388207878584818407113990333337961277194993973712879794632991172567879,36601943491407890391884,1393956765137805609406242769970475517453137,766339490410871273835397687702222505434146028057633624,38944762031595994212790944479880029,1075147476746760331226419502365057698533648566874731959648609282806136974467622930140450910546130980938675,991021896624371153384918047787958693045204,8807608129509460633406828563374543619578362443820637926091507604946184716913480807421099621544833591541867493,751370059176711423789083614833324495969381352542413800,804520856390443554712209705123607799337197120549097637759194453643136552570701640156157900775091076421912445181584172742646566426373706422674586736359744511]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 266523797353878899902913509771578420715332822023205219993405984985266718358987684137520340372351179717281019221497071746234642775163110159191823051053245524634774472274434893417158231861140498236013410551018435902063832915889797662213811032642137091365254886916721167821875057028441875748852560239436087075581512145695606693221930250410886024902772039679419140618378137126061808948096620420085761723384579709684283279926093682239786080119100002028994310415774229246222545174193605206364117829274308759285320684334985536935993668537013924743710518090415521015476701924571125842690543341451579548140056165646264695911427151476386209481434749606717959859547338903491062895002074930508811484202372453690770951090249745993472201343418752830799666237308660201805027216508498451665764701023801248917261015865718250698828155613621486388339493498399190207690546032780573195824562339351524962114800304858690946401611091259475626427074818027793922157667111241812389614105627250880577978231173605755393985280766245937120670338750436700781735001315064937748633313272851365114177793743817726969798521467933520951873772150679036165382009019324935792074155259136124228829796661206948963205253939237380534503592979037181120420897822391240194280672770746865742522980610664380480475503874496964947729313264916159102019770118305149246156862158927047457553078477659550818527335199922642784008791930764502830858801647700173700899858007248768171673299422919996030009647140997682365087173041806954116990800305407207927746631859739401173850647028537100646047860693237033740991181509185584339135377031723531491521997789225711903561088618476684273793855440422891488353851674770328680283273183978635892513845531841852901769717299981828912821401901514697947796319643448444656072926440339653125692452757179087127834393210485793923481324701723175193357000172615681073666993779054407947177480705750616666315093476134247308469944179893651342784344818365332852822683096871153997490118958860341273120388010776882202812130716637773813798427195769427093214222206884378218041799876572556527299475533912673683140474774804767332755740039337044697682152258485272282761541516249172188422178423002724975777328202671783309922387780166427914341031834222591013540125348520598434934739527868434614894695590317066972625844110899960109762798566021487183424766176639222521672457145175519030609519126999680042736438964133502971111868025993799882413010331633972667663626013488404638132026027119476563940480905517881811299076728943802335311541596506908666749838839037505065642084105159993485130218274602453096747914317387673127122028485139916842127566771424693335084727087351321388488928781645564251319163591261629166790908944932879939077068267822941038997941054344429548437118597274467179399179884624873251695646506885220634597297407770056823625160529491401270874387591338253714213129854815288221171091398115245300147051514404028828793269905363686893377870875986477)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [299849024616298727953704143,271179956003212031039557772901821981906,15421794621534580929598813363316115640807824978582187371141680626982178679548939445459,319700104471595153943091194796018607318,6277823170604035631597923543973270124524035808443786437847,2297891166231496493352251139288,149555026204089692279617155246125065434,36997254528935653899748888864335067,136925250427825018553661136607278277853,1393961417435949322606314791787679911093471,30506001937267399659799836700091619,652581316120282043378655858684080940340876841853756644,1393946130583682472150159805107421611402470,18256278311954552340278507449099497,163699245775824403481954046416558546626973734118642,37970849813664483375029323817428212,2983742023496489556683610820526993813644534,170161630466852544761167226254355080440,170160332283670170573570779131881923834,249065579588062061226829051,164064755065878159770423506893786774291160005977341,364228999129560476854984011798878463230,13462710013611495952268221746186056436558116823341902439680,303082807254483672967139746443413792003,2693930422687587763454357316868,337644439114893452634860950338421761286,40242806535670381890522439967319303,303082807224773112024578889804405122312,319700104679563041374173174479945573661,200600065679593010927202167129755832017164993930526,1377628529330326676726787055228661432886561,903463961106505609996639076165794573021610428796602204403614197026,1267729188228734577747379725605,416357853603323654432615708330114837339418146724316644457207932216,175755206905435242331559071911362527409238939641145,459577795813662277167482711605867615212919320449104713965885101929903216502077,370207522650437814187655836135850779966,10005052861550576072360632763586792032583479489544934532416,754364310433310894367804280153960951422227940547077443,39025822326019093788656047695177030,18743927850024674370887,6155175625520065983711811395618476972708369111482752410961,299844005786754031960958290,204715716161567328730473668216618263892,766335836255375443310293401360292633074156694531581272,3557364592165089796415486181349279728888784513898306279087176652285737933889709417,202922755629625703625850382918335125163549027298371825240152051292452740199426810733766123,126335341702677311637991416558477713849911332212433464524797944997117964509150588946195949,127329866699413713529350011052231889137530375654756123648163028847485458579787542753289727]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 2891298639977466541864018408943942718558015322602534102683368166175707419118114915790948827926100003303777623979937082516282853168900918332615214083695728925329657217977990961497268804424737290974646615051812665933324200441921025803705049313266080551186612930072920548820697884598528341846491778155202298479759279675591202049815986571668154801503939668945709217400678072814637125441406796704943945076563375535898114872584159985676489755219985294546770491812590575906905148686938953132505355812390197664713324992479941709729938659921045327086875597078195509885154650240182344393418959761364155705588972484979865621812077827383567582555393614978612817340711762546660721041260016620079471739850437198997956840589272300913904512602948494465326352094655475350123415676067492411872137003306428620390754747902869515466707029393437268946843992109231099757778000610833652038450336049505822682246078775346277812122258232581520404364001578175215119155504619926741860730403128551437300388691758458674247537102420538361735989978938105373678315835774208246810959894018469420546816002892983611099654476095339669015027640513240259763756322447206989082027016238761556656978619161473012377364704935874091763341995930329990362979735564316687500627151992218531322352744789739736276952303170054192700977606599193258857132210383585888222739626472089779077644377591231464953995729681182931824757507465859067732393300688058566593543755199792322047725175262523870396610137842526471001900467657644899470164708387024841643529862669386288383510921185454022673962929532462649780276876161320371137825226348320922048572800831711393720807073816834191791553477499642410559770236349449934335658895222080097568719184818479323674281447262193076675488195139596752873698537677451643179055862847293023635718600544116485501869722191714205101367222526571013497137160133081982270489240732886846965465503990221241507765944073521878660713983180015472786965821590433253625956667979011519937296231007375286903789897430125854671481352646073051322879646018894423519005339262022498472646205741640406019428257756581999524775461424336322997269231432091629026440168812912095761992941745728217439552888578793102488693365285272455725150346211092184625711403982245651516735675995681898984944503998479271497120800679209804071191986599853997644998442699650663569492452070761137500856348404793227775662973608812535566628654066110951972196652140913933094761905854398782235287566982600499333169707308050029097645709972717694731968841665991452136514542931314467458630302396836366791999705150224007983379846289170785955359393284150169418125282160399489486606868476144329758727851378931506418386901864882029765793124121980894564050506328179199410151253726112356758421679219435677011041273303749317141017858642249814369185575423745283371102634782316151011974427180583955596832861181915189529479333526836923922613616788816500889499388652373579754669630885128256930264154556481785330027189669824828230118534339443807500419903171475009277003156939185620797223786828701049433864237130713400)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [15421794641440101518309499091611049049194195671390664352687253986173344679624844617231,30506011848043778176200983613023760,1350400622172083952077447678711702598821441,4199383994044162475220502619716,49820989348373161945505365198895849228898118509159063845643848,1236055111683270488197654453512067244205647,9411632335020900025727687879403095,28272802091830200608584210138215225098059755985713574927015951535937529435,170160738040829984087812696571548313187,1393956765137964052431169055688251681646199,1312262408946893165550257775783507915450019,2314074303036024007701053567077950998292137,170160332283670170573570653771986642606,721435216864196919264669766391084944089572290748589744,330333928368538962083078478170904176307,303082807254493344373696663476811441844,3379645445208662999340630301413051322734403836911662766012576008284353180876777149,20447055871897429745295456340289221,25962742190887637160160638316095199,19554233685554594352275836454053601,1312278362522766205029849224712799660910322,4050774360518389174611678439220,19554471406312863212715522234001267,36997502122987254053606150090893172,167502281821450163809247602409959171958,160189256095889886306716023978275219335,13462805794584272093750813947016186719743396006410446284729,15421794621538115001197242956071250405019840766863470202204420719436043256730143008698,1312278362522657240918949899323797240653755,1312243798051051477638320682212213301815257,271179956003210821818590253090073225178,84416120135548528907913288764925454302,140908553404766791459242502928016517087,8478221256761328360042996932504112972824110150286891288609880947596009666782547035681903089919997,11196324490280325605140607485558349210998908927]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 6992247598523984444517851934090620965010250985303906421600170394655075375807467860511460123930839013326152598539121301906450910755467231419317833492720264195474526919254367399012410616828461839019136097493909857460407188715450534873901590002300919584539020833935184818820918109600533562735522293040325439244240092839950679776924140456679664878087864075358522014731661830469490610987470029089364121159838633881393314894225719647762018700143116520108928344491228183519676676001140959732619450764534078961872647222922783042713118917974600740332440155016052558967489551490249681930003966560133690329121621044548311848322566650632994478025148649300530967080472731063650993937098590949216574444036695325905295457164371533935121580200900867435121717407441436553557749815233730863792151398380834115264753440116701015608515606011868233181975537122666159738448523312116283319225182495109860988679733126477306977524111215862668788609109116563150489632884939923925172581722131048295834628861288869847659184189078972644884464043537635769928699305787966044768911394380337535571263051297693038819833284309500118423947912416325277704485104641056160936881504093280932773887959980101610984480950322743924504986764963631233980035501682124023903337628071973582731684887495848050019118503949883902097386099269186593400492467412260477762607541671457845122049781065629865686766786329233985146531953168723986990007767421725485693158226393517903742407242286211087040228098086551267756649418875655020177369874777826265431711939621019487589690311067516542454495241171757936836686336420728670445161557065552756420155990526763565802238046651908301599475835733360750032765939514493701555894383520497967188404667899022838722810837777499884637164178096098438905125359030763041218536436506802472292208198141825675459448539426905113396373374491682574680337310980522458488438562223242959444474335508742076840533362449405458655723178953651839790376895208825801664430878368582265244523930264526071676489062026538783230589142565415187970625821463296261609288713879774745956266338314598898474524314909884499111686118126816399620765818375942124118660727921301462476926175739282840397003192386365754506249903721065877552304471123067002569401071387811310509849064260311270795646784266958321625148449895748679117766128552309143308173290385039755012090193937251662929366241031167258571420832552750203008105351349228341016002473987492086552124180434611736861729699153783434593315303088394293594182930469749631891918582238155745443011236163119961144402560619184075743189277748963551776716598775713160777275834425012847757658546854138931655391139505537702998869984700650236710384500001503453080968079870745703924338262593117160528457792936801198317917164857351613814243527421448044876705029523870660552604719299688944534611221420257834625885574670505918985874401104246088619200889589246530758800276486750118444463223811972222642393467617234408085570484513407244172392070835116165747699169319958583570016518888016531876064020119541414165108571335908924468)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [33103031854804450847416890883319879,126335341576695518547791428851339288250958165575155457118793914479100786934099713256958133,15421794621538115001197242956071211492538568365721322618244078333511401812043835222279,19554342647247642038417989949467013,126335341539640238089915683702288272849232594668869007902943849603907117227074528141748628,568963797081648120674945306831554791954501112831723549244567351752374301091105539805673460850184436165119]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 18115216523621625465660138984252056981842235235193587791648946712574901800265176470774047146966391687456767933497362475056549481151855135346657858864470958663271415980388757197459147899745422779487660717330394842745380452035266688725715470986880259374766575705904724594560845655375492134277695912463975698965963826750026288573776773151080045190157115820959766485021936064961370626567290776701417475781608633423676348748841677558046713209803202138917916424289174359572399777521075677844522814063489703603216265959872328643846462689295197696121565184516957154471502868505167409532054098133520002751138456402789824108283364935777512309158798746350895207366273142957717561908505159019987136125327243807550429625744979271417945220960347171214704178040763453393618877221427253151075964206231269608935939926914981263375660049714189482347908122499598534513814283754881483509584001443468598376260434321115564576299034617903652587415040087648479044190393211212501061882623428270391669317329764279017041230163252786462343848083778222307614929281668153843547620655967273472867680560438606472249792345019885985035327590828380163873289813000080160376899941168363453158845826194882672054832786883997441988596952312486804946392421781519337845496532107255283261509039444213586880456486992436027928830649570351652953963554000954041326422666205542949209765372393605429606763728697423797415300312556881287197968586329921330575912794903220379884985931284377667608645594184517991454608674090488298171967802361140825390522440852360676119834935559392185592482831866275602724248589812668993381212249472212693655848204069352082962977168429104799602432590391107016147993596102224174976226298249962244692991683257739793481863308303294355544349999880106643732080900430165259205282140773662493325663463019900602297346737424875229956762473795019611346236450635683467004262019254719421128252370794597825072444232082207484626988643444921303682978495988142718963068493854875851138155382457254413127470874922444888107004984554786433978853503907855909414582723818251653105001049528696857660862405288573737334517839434664729182276704334407503635550723735790840910751781432481033635182734969255833742977401520615035112683129304095557162625151297004643179952393076577123102326505828729207832924981800841751447852889496013655660977876915240911048004164668522393355270752270947465126409917268903996886735707484121353108995359909045850648845894729720754161982069918899608977837059670816664215103382817571473694396846438751106737663291881949689410630609989754876675488149357615472409772159842761613159370767138767514404860312795105440775446214459987091858511425049086206264387573327921153055191664582568144437352020036513316322714306788590368029997151014864655777994676511097303813309927387216893461558707214895278542309617245158416372)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [2248360270018290800717692250697,30506011848043777960023798083988047,18956809556914932354425459292418501417097603666,111665537438054549007984188400857623124,229802647553952261823374673069584540911593561772537641424916168708856869923413,33103031852386599208192030580419159,34401264525765105032823350836505176,116933333969616435631798770112363363417966483090009,34388352111407866849886,4199393665450719392253900008032,310727142806984033635150434,59747663943399769294310542410107051855536138158760969973266962541078751845,5437253912680417963442908179046,1301387997877779336116382485652008050731623,159521964027565905987051476491411925611,18743927850024674372219,2337482271403306670638255155896,1306799277583831273359333271667879921593053,35421207493800379329247,18743927850024674372323,127620492594212726163245535252710435558,30830500683886526202271074499341031,3383846874832672681870151000228937222010287933368732187044692592012008,30587775367369972208587614129761003,19797880099580583540143125543135991,4061485376179576703521058979510705212266738334702699959592199326718628524903213819,1034939117892636491413460248522483925371526817018687797345576402779425567190316103184867764991,41216391921710319635653171937389312,1034939117892554948451792441076271375554107622922998087295237069492018762926412072873961302785,136647977731,18418537597247869988723923753773830,10385792183278427856917033696996117,19473014841702500154664995919538970,20446887501169835158788653668379420,19148773677288656260898231025249053,757346138568974212822990858735105020141400696226949922,3262538640996700573072817827945258346393274619135890658479470667213609,69453655358316968144744625372447616265819878013248318234194475746981893037038132678292140816177670978,421299992245060051018123843902390928327798136961418860837250640762,69453655358316968448494150062802014841628874781876555128803264423101399300541522710728969878457396104,171370702031571440908024781136967009096705086434190,566724052339421430586170131815919910236475278545354232507107770827451027127529912964907234605029237304315,1048269719187655113031419612809916206623177051373375799835789943424065083366299338548495368927909159480319]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 3740479492747708195385803649155172957619238975753466442137341075679266521257556644083759640970235508566167595843646625144764679689620026982938646739126462831391729241274559499567166857975160607164195470403870447577702117096919041273172219444634756150482675380758468870482222552618380082595624827086658246769406005276328798625568198690780334383919256475277358464819627395508479341218974936427297870379692298060583844591372006792845840929659018798416271542287065747071769133739671197226645475933387894504123580156216723368046331823810745914901942533730400712400168280913212911844988841497657781547822793651685655851901407724455026028789008711078079872189870910767177879766819644820135115385007471339019828384324100207619305888894986031023375879837552088493893205095020744453823113814937526106327006435859844109613621146900771681744165906231008893894755788272466282165519369680154495188944311172437919277238221277011605286303226634888614790870121298095604666557180951098552743881211869553227697139916919454257461973548014010015797506544635723708511914075517871364712487862775019972349923634046878762125772421998818318377873036523655519259061786293374059559711128710168664261468176737314870004257878487939115028490070370923234932193234056875338967393138479641235290317205813573204595321054562229319914905680773812531057023861373072014377633441586718127649230850382918868616321006633086376670024884820973541209496640742902660583567270458688833488910809797978859041646663545677072377780426862670706675489388018780525785703370400296342875282352574677945036045779517399673100827978356102864391924907990320950159172270133174103650769187356067388545857862125187208421682145660954224813455738568044345119916343440767796446959964480559967909335828434798780892672045884735961281314913645822115696930327428802006767779594142090580039831685685080406982315095681819893143907220141179364958535809370787134781228552831923707891787374390500371070527405440225511842429300888052022949425181169046739696991372322723792680264013358635382525601252505155799313808332501338061236036251490294251066391797915292479106290082980555915646414084280086362661683723636642648574696091633081593716602109835375447058535855586430754399419053087026818884638762792929714335781441270232895968577627904277810648775403133447068751885153899423664429946262469351558437499517546408852570312342382111160255632772127757826751811208719278595863441075330651036793282122102733601924285460297755889244231680419865982394582589463250744889235894518430137600801038863865582689186725356519779403809840783635155825372064297819277597699908667685178847921106698851796948581212697525881055721700121254484674030359337580435255773173297624608983065095650870446800213535586162745638020129082508606432112346582951768202592661091045758945256309753245810895143484484588049007215758964905460851430279775725461152419421466949111769166447259865899915251666890405515177041802399648958832661686803144797648350817402676005299818759734946348094540507373154167701230430582564163578459118339925584)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [1034940113996222140561709186024183277276454538304333660515394939587716540094135938759979543603,69453621983519533276817860569856107255660770101932613223300154792277363176695201531689240437616389172,37970810195953938909756160974924880,8478221253776113887241774804771864890897853100548784083575681745627277157848894933674099451473004,19148654835044884864391840709323892,6309394370839125345018887163113828534194294603188429959954287532027009,88065777753288519842764240022415455139537420397700,3486192702064917774360881671405,2495977285452462128078141304047,69453588510931436648230229768368987248150620855006426227195060761999603873246928065528123703987121392,78196047268619290537486386700549192252206153477513,68544527687101069539649136529373000613572492691436573999151809110457507592440261651405995206293192363763159903677,6179596772374379237716145201307109918273386610077628378562,167497332031996843532411393868174732740,1496748683559338275923789573420080080966150396565925319,516033066813770280407450431435552928769048812092429335351089753497960484043053509308567596974536808719020678470076361185361613927301102285830446731276470122318301081087]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 949420986858596126480384386843865041578476653097359505928154770115925990965665776471821500971763180483177289448722806712763425175912291811147779889738168080564157547687997925055651856263391251704433355485809421061938236852144913820811956982065344201163506331466247844534784117572534642163606969990198809554365842518596975310992078882254535406413112311508851959398303972275441325623763088545658060271075180040907311638926722121691953940399243672676333524817022393289116786613551970807684719375209850514635016949704007030514546711062872857085999229887642760073745211961770248023143614514476356429912715413216913109671812030419290662273762768211234981653313193096212774837833361410789573456503031348041233146701006212308002536344677208858609573184928899446370610216559735281664927601433556556661999693836441819794685467709076299072320916639135752634311361660158709282816523877143082463880942645454202530723607967498989425145426882676525618388119086125181417152652558871162869101305744681464075872690347909485405668881786084119949352736731579024816968158026739725133187423065450934098932644133286168900969203822115853697695458241618160957109984953399691924383877069569269021809557735153683578884119936666976208548126971250508253534199957000250965600098074194449038917454501857758624089448719998401970837009008339119551713601908664802847340451505556897146036024668473258591924502718034014336127324057540456752161310379855232241905037708609050619825194434135691437807341180983264215507200312296468542088852114409851314052933923694632952161106223668796524220621608064547685358242601595957710354820995092260517948028935552071920509570331068896926336376134314998639219331477413140820186094060834390449744202945649477786517876592967972989155785306284608835769801965384022291638911455989849585142532521109807040070906054158494480307994352497382084905834128044484727345573862299863432196970970834751475497952455060409933841891125964620944937289088858315820857706787740797580454696093124042768766806219038840415188087015730422589359835216159740248010790797861092773270362621607125307097857279925451981700836304627614283095374398576727861538223607554293974306886728756656617763819873242795972533623382252690243674432819792655952358590468875163941185557992254683112860574674465612736175191611573940270478038936055569881861000369637590108314280482841241527321307770943758546838751725013059065167167122386186215881262821614825340430426874423621035411327117941893059003364680352115032052364562319221042368315750606529596808179163444560443658724732108826593868210060316765289065500151171132474125149482461878733367608214390143171786301565009075216475167001072182527251707350181487373701022636924082993057756604882187633184898403812686723875775106262604127886366459815378681017428568736016701326880650081290665012601286242527934888017821137185673395407646363364)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [126335341539618523980931694467318283148694778188842539953031779667732973857904552189210305,2308629781838557822278375221195153876627140,44461359549411616743750903688965830,2416733410593332912086616518344,4437068485128946540528741953225,3763488853013203693685460872906,4199311454657918706149969080011,3169277632975053034082530242252,40242836246230733380850596904021710,40242687682541997445961574196555471,11195665625187754118371030811754408379378937553,4991683760158262372412042161875,38944732321035051381575368764403412,3486190284213278512113425329878,364226321158264507312301188384276721367,168167545084268393155125295984755388120,1053712003611427891970330598895226623591085397726834393,85173405657682858903124305701643340555778382575896414732791515,60360160828884158885598,2060145019191591904061881331423,2060145019929749903983484874464,1643327066156835229160486904088898699606060563583053537,28337225423931683942118,11196324490950294882225766679309226676273098481,1034939117892347444504750684621408452615730452290253626964356735145725283128279491741841731518,3486192702064917745769821253568,539780136482222119623936815371163483948249168793399754888415817666,126335341539593193909271323806324274000943658726837600947797453020718418098400883288158147,11419359161535729140109969975728502133705289669,40242806535669791162333527121768390,1676260544721728074391595157166590254937294052482658247,271179956122050645967460099145922785225,3496198979155406643385023737804,122050016572272969576960012746510266573359180885967,38944732321035051327637748905193424,40242806535669791468540917581393873,25962742186043669560208717403041747,19554471407518985271453898510118869,3763488853012987520906568314839,271180767438244250514482370692709625816,19554342647246460563966401247981529,18956809556914932562407850881928941622910365660,412534940250687651064188508821729906035344206991484284292777272953120957771752,13266502688049003564606722262290760831247995960821189029867,20384057256266869955131495413005456553571626993,83086567264701361609020360454845116405,4753995642296361760984998621174,36997244631460116396829811392294903,3486192702064917774360883245050,890299924917700079298153135493712032557426697087294250055369338875,26936278010966315509361283783077884,220660610242190475263288186011679862781,364888988044835015278616128166884978686,281815808517447552682427716716369424383]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 3591800296455522495017080530683712608247455051391651101338632977810479824293031900407862971004403956484137400357545268744672165591631668854767783429661524893184833935718610356429081099287834543589999796808793785421854782928449898272482857447525857318093307609160888996311794242260278938023382930884980681444521914492975722484463510828094335908933792636590902951737450437665487973337584229298687427327772050721055519109776810006510675963688535145327699116267759800576244961490047316799125410687798934335304011808829744691302401459622431966470978105943752269193551611090489478927828154778284664144488636082478902121903994226322698255737927233791999134504782372508952195830409881121460423292495713637647067686537599449562888841751683312906906146140392997735544906542839637493650892460090706284146179119980062497619038181218436924821080618923749376088080454438330794528153170106440964409428399287435883604445555628209077792771265212929451398256950068376862476783299380282863191911002410186636604656722017752504292363959586157030877700871521865156223785189298009857605673534542899975205562023199870965820887046777339636468536743112463269067523741247202938737024474060358298799405066545625644416946847098620422388252900300544640588858905264290070574577257226509049852111949298067440885995497800957787478840715141881316331118140915635456517050376881753745879387760458538964145354927287094364324053804355856512457769101465403872009428627049864599419697795111146854057673638535776076559894908662483699500571115949392846754743777441840598979849469453658725491439104347457274998835627864315982224129426523168379474836141971842700492766635109659095951289633911960783331696650625799685860827675816274195331468590421547091469046374467521363229988907724146771175006584896641543338783071932623440105748938794351274451497466999352931580084296794072011635080900766695928354495204440862305013671488822995339723224368613259380474547704882510444818339601150944322834507484799105819686600603880305921086808245576002827480540929786304584040712305979023940921549182272721596794983377007325341807648928725355620801058039218474271572608265078048627469140243809702133815307164005867723845035431336417140901895758457731077259172552712342217182158607081630591041430771295346329995204254394690752644547932320102306749736701922193120264342501129736781793329257460851543210164390679456023748939135309868967387745521415486496278059805720490925154454055416636405543502916406949045313613817026817757222521033526387707017486171781375455275456434122132913614513648732750590349135770978465085419082495982019188254354972738779425301086000238566321307954055865685893088373672502562704922317069616488473882114154336277437369276408787973967192454768076316203627824299303304821466483035889605888113171518088444311543953872866766816931157558868371621028666096397337470635144107156645781158303490415138391193197417181207528716385554340063537788186480889539469961158039263842352880573731518827576776968478586302111385727118131450332575190043318405382601344928539862908244654755932445780079617927025832464)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [19473411045387626820619936936374272,202061255046598114444108502867928004715675845767172,271177440786321753299694869087009910789,1306833841974327220991909158584722452656149,1306833842055575701650287236786901236854807,4040897443360881755720910549021,1439795790514437123792725385735520513452622420321611823,1137487099211262991619707323668681674467907830341546040,4991680133381271876496947720252,212690516020836410021160787351937495103,3169243775968500065764688539713,220665883638968400831200044745595859011,28558890615315806281441562759573577,3248459852176353591022632317003,3169243775968500050368572731470,333656836316633305817552518644018425940,2983762630748937618919482424037314317103193,1643320122552094376099902903026013479918860896867823707,3248480404210452950499029430367,34401264523347696187571032771702880,28558890586300110781083786020925537,26936753373896624423361113792884835,271180767448148981820602349378037624932,33103358709663842742498945082863719,25962742157029449979516414812237931,25963197756447100751516811624722543,34400779250852296318503275804766321,212690516020817067208064954489512505461,289786876145964189709578563828674343030,372864193572076614010730151807369719930,289791906708468739755433353964437287039,271180767448148981525418415401665835150,30507051718886589249097830869807247,1644360048803780263850434452009890031644822,2177973983284185192088931761632634967273630,2177973983284185192088931905767614252429471,4068696123096243247032124261232866931395616791329499222751110589355383952761270440,36997502145960387247928571922231465,37930847710032398233771,35374374528327423139978554136735917,131250264122144495341465723677510635685454590554444329892896520949863883269436941065258654997837623479,3248480405686282557185776169144,1030033819615623201763149230265,4543804501661414830708755379007674,544757697290793406114646208699,1742360707242464089926120551930101779509436,8438126190437380159419426024304829,8438126190437380159419421460541630,723023481685007148095545913535,1030032611427781456270528721088,1198414217435310199382936694977,1742360705294966518592864328780792443023555,8438205418599599203783246497755333,8438205430690038063618844810326215,8438037049082849835148826818916552,329668097525124831888077447530761793737,723035570943167256793375682763,28485177951590149632207,110085947373209018562980088549697922118089644344286406976843984,29856945013238511299404872841343185,1634246490042671133872269930714,364228835949253840413778238286907158747,2373951369351664029293851857590384727797980,35569592367023072587997,20528185524822097741389988782256355,3169277632975053031883506987237,40891843652659822492663888360485098,38944762046103104120243892710256875,3486192698522926706437427048686,4991683760158784794366862733551,12359349206360820453414006591137123539552439241546044027127,40242836246231619959596417774170360,37930559479656246522105,34400779250852296318503267751670010,2109692846564936687389403361531,180786690857339584503274569742009250046,1257893372778368798768207868162,38944613459447137696776123197272323,36750328120520745791748,941986007432299292762016513851182050193669,319034273459787332318729569348214173958,33208120787447073845511,30506001937267399876005604162711816,32617680861900292337930,59179569208166747582731,1882543288761545523632667646889174272559548947580833419328818435910910483342930188,15421794621535464353141075984780063860924655540630192865360324666471310285388738834702,15421794621532372303377847144326654691149545363530949811121695508316148946322648576271,265862475835275876230610102189967290640,22068687848796335998934887491547409,32454242323406195967356131177148690,32453915507237153225007773449203987,22068687851214777970012097658597653,32453846182594953243587034772680982,22068687848796336359231651895161111,22068687852419423874728468601385240,32453915510862602157996980765733145,32453915510862602194034573877719323,22068687852419423874728469138387228,32453598578867075655665925619200285,265862394982954168886372883371299189024,265862476172011286936457502569194336545,265862394705648344612942538359580406050,180786691055414826935007816194279616804,265861907957533253618979808002338992421,32454083870705288638567752871194918,265863855068855204179034262163801256231,2177945404801116462586411340155808840692008,289791906470745566143690815281185599785,265863855385767855564563571357214322986,32453915510861569176366446142828843,265865964756390814444975775839269269805,180786691055414826935007816194279813422,40242836246231177039593454716760367,265861907957533252585763981490999800112,3486192702064917774358735532337,181245116238927652401969836634248923521647051813171,1851304241647729460772657519299194056716596,204621648525601571581005268208812286973050129789237,181247613138379316961433487673020405765277484495158,11419359161535729169855591981099876800440971575,15701543306736213938657874880458371687776727352,101247788698507840752970481913238579829062753855411125547184442,401546504414265233750728806486720291108749008760762729844435333435,6147249642769612145689827091135402688626204114722762967331138578264380,33207904783974449819965,75117556087851800179006,135287342098083499038472979656315268805075002822741351917099333502839679087405639695184191,2488288238235496117038286232988698412691776,9321889358229426172398744858737066523103041104684415538910253061078910804260393748762294779605363381678223682,28558890620151509722053869528691011,2177967337063046902814440101578488660111685,281816538684193284142797183596667253062,2221528797671473080157210126990177970434375,17841962866413126341924649908977894431908278600,37930991930773590356298,1053678749320159694678235250339215557217030836318744907,20528185500640629870074217584243021,112691631118475743554229235782326936076889099780895284891496782,26936278010966315509361283783242063,20528185500639449206411301445284176,37930847780401142411601,24621389435348732077344247130502953082060124498,329668097495384045733648566969608810835,121319355060043456867103959883122723962839407636820,2535534551182082530049950069077,20771693258128516459573154268426584,20771693258128516459588547431215449,2505882019121206667235688034650,2387020432536660297979678798171,20528185500639449206395906135011676,20771099036028294082850210622058846,2505882019121332768023375360351,12457177439293018619502659234793907259870142043677623169376,337644114596339792437102513166068855139,329668746621653270774803219640522223972,6277859094679656634524377340962860769398362075331701649776,184525465712713895385406775583240000645609768464757,337644682583064662491989857758230458742,40242687682542145344173349928546679,2466209906472713450907402613112,40242836255903469112285819234070907,125340695066820666904153745401951333546862924794141966748435018958466201117372976143643025,6228816243851843943456050391402514908238593153195037012372,28558900526089675482175947128746389,289791906777763158809924283651164090774,101443947585965496236774806129533321845420179609845110604935576,44866987882458735513103107973296537,29856974733472188510733840716050842,29856905399157844589162622336020891,18743927850024674374044,34400779250852296318503270167589277,2177956703239100446246630029734704784617886,27894738026043368124831,38944454999495332574027354762490272,36159455849409736716705,2228525418930208686095108518306,20528185500640629870089612894515619,265862475835286758186372143544739049892,32453846206774059805589187406082469,265862476112590165051119548339342291366,265862475864986436286952663737428259240,1439783732233632563167309332183215121861121670832992686,40891804032533493234229237238247857,3971523233579271012425745969588,1860250592736770647208901851199314893244514053284595258751734969879099481160004050,29856905399157253861000102333034988,227084131909198004972017402569807654401770277525568761153372110932281955824119,29856974723799454148540271345185272,5877847628007054726560361844153031231596510604066169910487523149853177,1776506258759210608015809701354270803363532426300367455585440920263508340878607560277207134719]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 4913582876563883005144436387213040118852288670033998111569188560875774592086508232206484732021514758965908327954659583990036937747718614413469093592540184837621091972677434045909239712490199651604488660638425297506881973450914782106889980457072141781944204095838667958888156809744497856112954839559500683678480599283144692704231438989581706042717613228757946996113825093230643452644235203682466806614872175499970537294682672268228224978446868693150034497939711020571372731039279324184429052998713447637948688777846963230466096530364526013347450306381317337661984771799029134862066285749520633223711161511445172814439256109744917535694160772856787725013213704989620643711342416275336631872005618332347378141229936602140673022169215488694832884011719810320448539108207351508839557068114807985779221715039517403951531263636068969695677956164330073869432991198196373442758929896361148524158257366690394088660076181697459005335624055427524918301707953275798927490844658999880851557851430386756857426237409905976911747889577352378502009055339507249683929485506096488361123032126082554795000311315881082759622819053954159166323013414727559984402589697468581664424844896427369984528665993330997107781137508405351667095547311928547972282420753875040195791016677753282156542373805243092378993223725971244869595913813883798231847187683352952534804089279071030469522795372668180928817005357750072622307627138321400039178902200026174323478604094319980200764107831721837236692291305008267689749092281843974755818379671993168867752928795905050334663197060702069080584114604344194490693545712906768581066153200221007831997431377446504167291021113448835510113497884740532903064415127139918057225878031395127337547915108675747288084676235979264037281344804556955229762572983552490044115668481648863198277134737052744985613973951394635109965785889630489062758958161888127452137593372386358505197936378130378789174304949892533830879810143810163802266767622086824979753716174750659716508985257174893386753230909728046309508544281785937230709432798366178524254248908799425718040130780661932176135893712003924515160140060188013919132233600431768652995014501479503685218217890005811464518616265411535182803911464861512897127551862115304554019033597111498148809648430867237311397792274931506663826271902251603334980052839507598768794706704625765886569911684588860919297497788026684459975927600464185098083385805294480095999496529922037129272042698605210148931373644170722031319705650067127715098204308568792141958335998608086045429831247099740619637863278895149806339641221064213866640145994798493946049694556134126749329026307608233130672509027862036792186232928305126831571822592496531479230338669684918291339620394160942437153321999430571865877658764620062335484700018777952349511262812395431554471391537803617451464258266614389400461259870508188908432178221139927316174880405312018209238572301256201430873483224412831203386391951398486850173150335911823562365790836936716176811719839220533377286642299938311711086034439835711392593030611570734417796337378499756004643445442040513831039279011252132681122656173473515097941872930555727758687667440926407611562876899882488657368741895046356916399885325317815790188147002965463629797529893525417709134408909795104742542415876010416744731105735450201497655426537083288820211603270427101232969893729092669889660658616799397588865877740186889508401883083839394937361848895756001446229898570703396525282260013287423669240406043104763192798969105206673939213266500856227350030999899436000573470680246069173329052659294712073226940344997416631960350481033716130870362884652913473321881606793510898818780396193922934263270700277075850576738303317299076549308993402496024314211366004028521416207466274865625859958723067702084554154479012493935456085991984095996666698174312230620498556)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [1034939117892428974801658650853029510156699054018908030571124779286190355384405605859195466569,1882543288761976882782154247770142999105024771185738449238799209087455499477693289,9833170918678406273228326443301253409782751674294692590462,109370914238233340693605840495441359992181665011206177035065350922506485620435979657747468641200878495,730809013632742687946034203579265348414455645523124765036126528525077334827129801737477929420950843326635507229318488454179327364901072095191697825882190847]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 18522270648019858267756875963047034415554725579595478575249322609317124971119028220826188104063534898740521585903768124416764115372048607938214977209806003012107985149181542215583443611731989126545844255025043665625608449248102907127306543851710956996666331151333225531269310724240468855688127690356028924472877370497525502924404994060753059733172073741391298052694061165247868210208393982796904850825634508541501764705256316069307277808232008860646991494068079366424424294215671900366778501900043789327446041577586197753615592661047620563487282549750521668066085494263492937943713836601437618511685617186823264084033995202216416861966148863568585240360357008674856316548126483697221649868593912516635292126302857974127600526496297980613632198915874615439882767977688383726770599878725809085919133352089330679971728356313499770277113545065105862706493058594918090436797274620568587556524612171821281350100993064851161793995252520512007446840818641642933283643932704401844075551164778119122550785701487425637230805528456026264675768073987983666279301613782374617775976373091137968211858621939947253675390579260129489599383805729979200550327672417578595021682262491450282068508086836064185815994102830064184500073332423145248821837116312909599171755160215040016676606052709458044698875036190108424412144323172753505902432922469697324733367984535864833160720290456826015618386050187701386544534430932418191926007705372559305345888228308276958947004850458287449775535659173133824457038338282346150151364354316517364146245229506140687155076149474687444276555011558527419263338204342055309584726323159304907907167432036332757692013533987105693178710211625380356850296331489838483891553990928869262450115751426477546920389360746358314328709377132566136037804176320991668241590636166910260871441929600987701910024907999872418891812916983052643597789886327592892069591513402032542705237760083739937720861149354387651467274069362849769700596941792817362584724140671272588446310387153542203945037298602549273520674523066767133295900882536350690674726680939504341303976823790164925000387028266601086434412734353246267723997200595681938473626916321912990714451687136627381456604593290986812261139537746538476840370568892531038141956152295177605868916633514170751423342404101207863889002614983687152792485523834298855465870180077692848101956783161889735410374217613984107484624945242802519209428995003261870218036999283041658611489242270959967607851765923961637223186984790235693007860456612754093795985887330705053453337289768072244056322356083446939769546936004022348940212000524252723245902188176874024625563793601020003924132856292536763699698000394961816328665129622636939833137468969857535733246925316065058000972771525119647577791746753160280019968911775323434378613360436)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [751366040181198355249445651310438463997031452672373890,1640335372617608975415354258397123522393869995114345603,1882543288761275894546512178000112383944221964029123321438854451920658527366001797,14036695174916513031689732054693002,319035490404374432932769771508661335179,36159744079785888429196,36159996281365021176973,33208120860027726181519,32617680934480944673936,41216391910833382162625612026066066,37044431065241954661523,37045439871558485652628,37045295756370409796757,1030072509964793888298632852630,41216273064960471637612154258568343,643795319170742810499586045080,1267729189261932405253372228761,114988526060193936983616956040517104794,10385851542738602906417452183827611,10385792121616717208168656146117788,41216243335055682440810580035613853,8438354007676810980761347649975454,413068652465683404802341196886737935416797089748729770946830382239,364228836791055485127356282627592664224,37045439871558485652641,7059120438022925444845341832918179,114988607259156993642561879448536855716,337644682533533763769576553964515210406,337644682583064668247518231704147440807,37044431065241954661544,14036685339096487350910137165001897,114988526060193936835862850669652849834,2765985239882804286623818176166197327410347,7400923368713731614709378783175899446572966125968778487310688178517165,1030068883187335044397955036334,10385851542738602762302261692052655,114986659761585660386338730139200369840,1238086328902851458642425263281,114988607486937961018789917805312062642,10385851542738602924436249813562547,1257893369531381514243792286900,10385851542737865000632304926307509,1257898205234695997158389822647,10385831735697384044527094212441274,1257883698124860639201553134779,960720058781252303137454798012,114988526297878424526265853633073099965,114988526218650262012145631227605005502,2386981745434548960166161265857,334986226591490000208136304727717164226,37045295756370409796804,1198443233426012505543415477445,334986226591489999765468490154216371398,19554154446509976463669960634905799,38944613459446695713587870778897608,2765985239314817513388170656539887715071178,1238076657496312551606000923851,1257898205234551881967898047693,1355841817540826128760945240623721103340751,1257825667914451535548186735824,93546631938847002492059333717296017590804294513873,41216391873348564340362195088553170,10304662483201372620683320763200723,337644682454305604944805254065981863125,40891804028900812204724027772220632,114988607486937960871179936418616685786,10304662483202110526468468020720859,960720059814269966866069435612,14036695228109691816591184771003613,10304424798714567589340496897094879,1030071301038974269258257937632,319035490404367179230278131143936685281,93546631938848998686961087592148020530620287005922,1030083391035112247087541269732,2386981746467566612900733367525,334985658634503497718475150456691209446,12457177434907264756882493581137387314425349610856776316135,1851285632130309276821524684123872390919400,19554352550766775135300547095672041,319035490404370806155329124551461811434,1238076657496294537207491441899,19554154446509976589788342387324140,51428123558050982675361160461151084885606560119301927766439150,19554154456181973442515734490625263,289788985486840317511009574420474344692,19554154446509976463623756718912757,10304662483201372620676722619692278,93546631900716103347507190240950434397852726310139,290455140977576840694919844423812101373,2228525420406020251993724531966,903996499720598282181556334052946714358931788159988996,28558890586301144014940089031898374,19554154458599824955626611087619335,12359349206360820404413345754521984799793333988055610832136,7387742870579841270316506197189637090509732748297118561090222990931209,1426203646406453473859202200842,16876678292701649848690133898376460,2060145019929515718971820094733,1426203646406453473859739202830,1426200023318577680278092363023,16795548665170032181126303511491860,11683628666268220090055996152755477,1426202441760548757488259413270,114989661706785193137358731559469069591,1990816752280565271432715056408,16308800550079038218395946270078233,5787361732127738496781212918785426049963796944753671812378,138253991814171936815566651898286683419,15421794621532372209008160380000297750929805862772773293131787900295899996561550193948,1426200023318937977042495976733,166834990347385767644068111977202431262,11683628666268220090055996152952095,11683430591025788356809543882388769,1366707588627828696075290859205227123946786,160188769040736648842614015172106794275,16876678303583605610731488670135590,16876678292700762765607156067054887,8438344104156939491753259316819243,14199400225020072074659448826213676,941997306357516664009661872411491338663215,861709037697021438619011364145,19553956360373929328864350234260787,10385554437128141217330561565635892,10527149620692413974282139140518070785637889335,303084186428627369263987295463271937336,3288119874385482498208415921465,128283564980385018664783566356420506941,19553956331362808765213609090987327,15421794621534580929608686792615233299693011729224810850055940527422635249407566656832,751366040181198355249445651310438463997038049742140737,19797880133432277628952412336829764,90989227102747979093165479984100282184559783327050,128983095350493317943826121997978807315475684504909,11683628666268072516103406476342607,1366739493993920462556877825276936962291025,17363842320580353201711796018230611,634612150500514123453363900120141857857233747414988121,114988526297878423198064207545011582298,20771574470293638699949872411948379,2535592586705838500459817055580,2387036154918914060811007276381,2535592586410618535487403046238,170161387127470619434140467533783348577,2535592586704703454788411045218,20771653702082487683265817370801508,2535592585377168447026770851174,2466267944505857205065466099047,20771574467875787366965415567275368,20771574467874753916951730047268201,2535592586705838485066654266730,2535592585819259739250352567659,2387020433717107794705136596332,2466267939044846263118873605485,2387028897083324850227645101422,1137859782614892520340727450669404077275159042162598201773540355045584107504629497126460429888659266844015,175391615773533013414448465521142398499628266403184,20771574470294228869703456376075633,20771574466665828205430090072962418,19554570465695407933296581236340083,20203666994134147085116101320357237,2466267939044485913588917712246,2387036154327915611930659239287,19554540746672131920820181995730296,2387028897231223062003377091961,20203666994134294659068690996770170,20771653702082487701280215880283515,20771574454573913101669821623940476,418007777706226047664017075651938639579518276237516348544478983551,2535592586410618467291375449472,3451271433912802474994417948705582982161461642073737668320782744827269,7405641093360489753164850888352133350643607872183462278535,319032975296434971006585016797335500169,364228835949253840413778244883976926602,733408569652516531889140971059191387795362537435411854,19554540707981340478602855676753295,16772076944666423760263111800754489044178089360,319035490562834384590336725035862570385,60666178018533942567928139216693892462773340982829931137906068,19554540746666966706270988730480022,2749625097653597440090985195940519065793953,1366712241574851034881663821143466886935971,204985596545651556892991489887617775736952730695080,170161387127470622090471614147958781354,15421794621532372209008160380000297750929805862772773293161528684679459451661887583659,131250264122144495220034076623993297721882510070570690145980647195971085183433363549909781327764370860,2109658992509538397338682897837,24942610376724702672302,22581427135289880065455,7405539325711096515221304198563362002402326485698003547569,60666178156225302652692923994631130849531279645802417248220594,7870218727580943131299157283288499,30845568350569387111861,14199400225018742864237818748089783,9817716317050595892299058685162936,20771574467875786430155100827268537,412556142739025492308721388608816187369887061425620591520896011110556107388357,459588729271796219973626184883559976401475443321205009052336798886098201327056,1771369313819150802861703882825603437837010933975948269981013843070960193363359189,11419293824663230075625954604663862489441220056,2386991416545957991819200017881,35569520300618982995418,1267767879906341064549555877339,394444524626995669228809697000002683134865810742485715570776606986631159330275,3486306341977837621598560237028,1257893374254108302674739443173,1911588587403604474133458990566,19554233674671162562282486300685800,5715905307444611655735745781419965898846151073912786563802984996255214,33103021987555305858137285286704625,1366734171564923811279626523036606687458804,364223157023122458659001745705519396341,18824324462786328815595410224690679,233961328544083335342254958463780140536,35569520432560378328569,6147447104320826986038243732503272997636131460505931166033692827629055]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 156240552729744619433742029770945826350002958629067573770431570940231424475424673304622805446252493596850056364624206170105003489935069302409055555953596459820573961634526830226381221421335348795556635626909017691870650417134350396749286244922303710439259057013903655775446161298421022831351238200355067596135091636777489822679339230159882746361284733586699542169386281242372566302060113972048108422989912653352954602390814803946379662200493610649602984825669701329558508803633197911021333428383161615033194624651861102657486264145664020426919337422221145499568880195974788700178246423141253514897005653042837529313651124230122505271036055353772366478456708132336839568121713562799140838933660066752162735188007214496360965170894911715214659276649814596680974822343691234048906040805462336427512597288967313046014691946618526680630977395166406263921017122396847688354251901378528144146093978950520341712891189848636539866592991557295288773284913286623421212796042508828237550381128427134070097977188137673424371167963927650674949623525930033281322756578474279300468481179177307515832624637832841987849685831556746740129569813871651220352357897344628960700937216330363710745783242854811454887184500614283758678883035838236591477240898841076888296374298055697205512436098085994847510765046971980158946916923733479855062874977939613123178696282021043797346533996311185405128096672894423456197983467351439846865467213816762488352534514031459464977920817539489470441393918860099009881810987716696163426799572464191281684869974681448612512279248884032049514776891118958857037248506677966491657544011998082087902649136147603705459838281408099702264610210790807590637231488793602685990613604469795732638284423972337506631504452511877929056861557575758808231692847405940388129238853886969743928928923462486088685027975594453154783147040756319430702936809720198276992460439322832778704087390564611459181323479878983067051515052368361711156255066713141791875359573678131542765301629319025262341154344102624532727437256086073634685548577181516862864161826454252039337967853932058455654490276934866899703134135557603057704931285277002637273886267093898820320641711544084269626895646773458813327555440859299679887874098389301083935282644241711908065417182240957027543566545219971025159548187255010364207735462549517001482484752281222841994839301608305033214780393981501329078130330470401765208422449158675693759453033766668178876596782836338472316444004926330195778410799917332302683247691555156023737555589867883714604312706607990111487432128292761870908161138234214922058976946419640543966964580286890568644934905868425253597184998342450453527085850837209160214458744933900512422715102177725769342630988112169708369909556249132761660093144915249827702804543407248032014262991128909021940755962395805674294421472903996943502311248514176345673832463930784857012973621729077328625691773278126849363614495126921698968457081959170709711976670381277386107278779636026711066201070446147563370144646205267623079624192296934786334788800000321695222948152795860277976267445365436315403913125287200618695709675503426549278272598880444958977272687866949632954787028594542017624137718387063246150825493653023575952383178354919175108263824972982925722185065402061891397787063024898521033221865139906771971494188141755745560437853510752832436760064564801688500427909945345506373338521374114098748718871602617600630363674659414913186254310584023700856654714973395819855653460675600689058691744575597667804493123896378087111758170662182094718012774205404264362843617720087422214872285351218229162662271071049633003882841394245226936203707048408018459892801147227102260695647558033108135291417068575800864618159466504333077722366965822966253786024115985452022930546182464163521671701270509136456029130618501868545688528923182175130016345145482984)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [11419266589442883630173454338232898965065021060,717521946129245241443166380227533182870819052695499828446127306409,751366040181198355249445453213432415977655274845091504,1882543291081179423745415121230690142549261575098404027481615801577320225267889843,11683628661432516739539885416134326,1882543291081179423745415121230690142549261575098404027481615801577320225267889847,165508439847594342166538919526330545851,12359349206360820453414006591057871196306353852875601983176,1882543290307995024407095496112156443693675388675936195633837736981006261285926602,12383294383052428739840673927193186532675471420020750923467,12358789425290507450342471026019957976765437489478839678779,126335341643391756205612452286415475195707374171041455968692935746238520987980744655747066,312791155594324831063165671797609789692979119394905806700379886164761294936586846137669668815579402116740138697603071]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 29899318572425582136165932323591339958467357516776134577342629421903714513626693298601700841995194207235157869131906118310426551275010817541458580248727674681833201178290392753903418479646811966449565975455026660315673221799687715886906137414338723193785194321673121441643723822068104788815438573571791421037611031762415332917633337757460709406429247539700282242151621882759597779102278473255565971344791148259412414201352173362494649404675584198271612943771844407204373316529999834159006234426557528774041607306958721501865722930336189851415894551243013234754933539142804429785063063636618782745137471549609386755324311024288642036372952953321724175354823837028201126298349586368814485567739084180695383145218764028594521335932224137698093846673327477095302104565331514121496961440368530503007939793707423794384601564716262867682507592614612311941516609036346785436958801046811397999776247322332092073673818736873334784129538046512078920669540680867552167867061982658239620451240321165121951172377491728254262311327551098270042970134852347424126015961549590071510200244076571253623303569818039157910843935505498658052540874978487368805784726939910322956586622179955794293706365418617146457648696632682187014403151683142493837530488391428890376547497908776738670754367941451436166707500708861114287700236137363309120021232349045914655106455671089493014002210341863938971358086623738345543971937923398606652656954307414894889880557686381945301734029831182699140287972331360244700573077192606714185941385041803657000403719646303415333172831474582073480201131609231849168044284584732012931635431775622667990415972200359962868048067725172540333560634254545073615530348602651733899176914960409022555030426813854640307989022165577444255668983213568938239787816565312517695077737592974837780578824903294140198382036188618103398840867942419749626639926635344870874297789053266180944964450776592109854045982799125342094391391947068547279491348282929080414422339256052349847229649604030516973368381107334390528068620344445772805364976085982390439146736386001380691086568564466628030237463063171116047911911024185442831162924661505373042272610328567225098439011318253689287190348170866367181106366090713700062245312580490090632482216451655974132054628838779924905244053019937614468818710932857338083455355060464193755015775931849613558795804698018771473192928639405821851834557663616229984937465735702780549971595086004309879533143318110665013650109351237695472512853782558299039506138873166191933288660958897551574028690929113679179074825384835598764696762662352929209430649488839019685256900501798408517043831636179657573566262433727572399446949987444943438828187112854543742961559712975557079431127761431709859728175552044235037061561995506617897427385093356287071830530979396344853791944544224140156410051287625216601680773148)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [1426200023318577680274602539134,1594640867577323767307069667455,126335341695266612184105360655557426213641435814366399829864272421688524482083166112299136,3383881437458730370830118710077855079552043884740455582804729223297277,229802647742675173877819274427753472130575608969230478123235966920684176783686,19554471370042137145224853465020744,229802647742675177895605749785347680917133998847844986318008778702415810640202,229802647742675173877819274427753472130575608968903661952864626528110807988584,114988526337492505783542137617920932201,1393953442067944868699178552791432778332531,3723877189607836872532012284293,126335341695279282907405914634208089724943004162714800087121086578443634187958844276193692,19554471393010546621878939354249632,48012791678836406834063350437443604707198329304059285346990502,981964246628767669564409485222905273820764525444625314295154015330985521499145914120287664602,3383869918928104314339442307078602452345730709954357531232709726812662,591098637510300267109866894320493651187672169521711829328367444730105134377808490479933149055267335436552267333483007]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 3105307035277089365854646802662185499069805676439681135997194016101990317477872838026252683509432590815445973504619756857725633861475386296750272504641980134685161713094310224743362217939732496643955991964926669735252444376141597952666593747721804861492131950504996430753557193737360267173172806307123355185905742197062986723207792888060165203307016529814290738043933113751696333357956641534860943620109238594029041006867760822457756904013817597142341779123504246154127049510916868225784611784829074066425722400430764367228724062409802177912059212517193791551904606627697479032668335829277429682715976891874995002690923163196792046470037759599046646289015869568871125222822501501768511293416330838256399486196219104286650418636736970026746534696021209550031388430392698328874603474358597627505847957100963306147859775288666560986607507644808892231138273796225607592028919911747846346688731304519625236334233485304494849071582216141222843178022573572133588451690817617938594896355805388388732240977738682505797378379538631653470408322122457616130606391065914874215916369706936376339394885147521075352860928015693208479056564372758338503019521187393965283471490315430968798339656362488650599899476472011792714822446564297297129624565029488049789405637666952912038482892075095245314005965205321858528353684081245172182771911108124379298484883997077183078070262302258131677648192079055097399263075696263823945043499671369046575306385445741455810900439912221193371345503384630194287147335105352708141939751310621893832465444104649940566471615349562429217203767517995088851985767954655237340639320674444664950051638103735835548044213991738873760705692452185339443082230557812301559563542204068255173777191753157766135172462447503836330017308743005650525771161461447218760793448920138587404987821305080899590337244179867235034378591088652939752944930636722002934810037791849205131628443240934564964186506920744955830284754807010553282162392463822897475523247947216512543474883428204331899026119606074541823413659433338852503130750854097907625210639283441213280995965360695421320110880383480687757292237366943105358833739962903602895936781926361958139488717632774045479658253347187740064503117251780971513382354116996701045582822344822637160204341545532401823720664271512339256655866422116601345543573825288269396856912837380320944348185874168990672150616361498084278095321186330608146276291624693111169724462117129032010543848355832959470344740664226769719032410555858400492002821857929096084966074435265206928465842782974439924200405800254072345413942787786900371350400090264807120157866528386535431450437858112178433794654330423506686219678608349607889476083426383441835245825859300063757242215516127116410985479257161872487899789107361464788704309619098285614432033749035676874718378926318238267728544457726153639211521737038055614397311452912068644248295239215220660)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [1034939119167624087012191033607193818037547581733048980274495222153854474181979085307730049794,91719977747162269585076155192832754408290721053444,28052081023275778061257235647919125015939405391697364949239338350418181022,34401432883192596205320257680292767,15421794626061463965467168779507450962757827190880425061899670234294524782160128359331,138253748662956897164265377849879935909,7870218727580943113280360727296934,24989711405599679413222321402002343,4991675296940123685818729282472,28052081036439814519826883985158883923575509832704537599208053715647970226,36750256177261958511542,8118413265522240329216083730537981940565916600,1350389320245119387620970065155448862522298,36749823655775870499771,36750111921336394300348,35569087754943639174078,23466870864023688690623,35569376273391837363136,35569520436958424841153,35569628523351092345794,35569628532147185368003,262359483833059698100779972,170161387127470614414410086366770215878,36997502125400383037957234825477064,281815159004971260743586283215930375113,303084186616800300896886231428265262026,1713513346447682839760635182027,14280529863435858267098835233291212,30845568346171340602317,36997412994930759648567999171509198,2387020429584964965630153964495,2466267937863894141124943133648,36997502122982531398723578429553617,281697426862290332350528466,229802647553952256198650153453000056583073079552552551945637140799632649075667,103902887648453806321856223422115252603244109241674372656276053869093497451528612388547656907359370196,40891804028897860221205290345413589,128622894204102445015527627693650370109188858297302,20771574470294228725544260723129303,334985658634503497718150761527189814232,166833773204714962560801475732135590873,160186010504255773761485285351513144282,2466267934911910791726265646043,38944613459446694974918353094294492,2387020429880184928405155331037,303084186428627364541026205500344744926,2749625096193244116198960733310068602813407,3451271433912802474994417368771865634163519201777733129089819209120736,18824324462785442254846409906437089,1366712239546451609727806831041043403226082,19553956360385292577325120567655395,6147280910168808683742523311693821368195996867193792198476874639850468,281816538179117375482170728862402067429,15421794621533366222241778224114047052429918449288783010693724370084454941535951240191]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 223756203486080065174412008297316182102878260559011633118418662787219334505875954230652852441552357821334805936811861210878877298739968781591401303912782219317724665619573261199853500217090458747766502378746247896372768177626064853849828653914480701484786231143126116417901504778917428948349141031874691746184021070902077691691910269883071064612725928105225998013802238514731647495472561201975173097237568792917752573232537268846557514589261915196053937045991339447372199300456982139414119790493486937638686559905439401494602947314012803330499720437870071026051077121327587398861456437822865594395973196590357589504676846876783431426636844189110803043889405212233779012008737009943007931126878102915427977418789628938705336254803845373643959337516148691660049774240307063151697802018552199821797006976560337740664071522745682805671070229068385357432204743996404586172620066653057114265958315615546415067931944867548273682145951874239117610243051604340437824872443392291136866684330478475112728647289229667603707961629200904838942621600360089610801858300417814667950798284677567009844143761838708818942702269698899232472075890375306799349536224007676446224977840373816449044667452775299133174169587926430013939453174878948217124703081904669043860043114364788251889980234023045300194683405011859740219002679775656374116685656978751524098677930583958834244114887538595665420826195471336255807058873332311127462787441486734979806088959270725744554134240888832740536091209085091260266635642628690468906374954932694344694799115499257510829153259411141628592340472530301049409315905650388599674672841580052166189779594812850832474385255024868718920739831502408433493627285711309105592421023477426976493396501709577517305253751444065362317008868659468162985514829598662998200467544108428501192856079897343148501043496866502809712455294604442107898616942489543281064343899711038632948140008923352527492082303247506879695305337386824910386665750560093363647295329237551531219433191058024021859870574576531707170316443558868844542486321902458535765630755885364027006374042380496102090949836152394471041927548342183419396340942786348049641401702753630240780842256685121680363395351494213147603599212223088123582219233589314371592745103629555831368818933578883120065185657501948580838753175069974802740259906460257419113685876687871074576689577184602141093862802990293632704590862611936867192460953663048643254187226044799265933746384058556480981207420842261647776364563713623492079172527825787419112781073264713190431112860480140802762541698417755709797133512015783216377967162058799214449765829602594975827260369929700088419783239049620855908839259089439453770662194872776645888212599610603839207774841654157824858885789355228557938614487899533635611563238894198595161861715964390224634305425915608528067318650823416027934014915738608495623026391213320728174044525857249649428462462631628804750019366989919961128677890937536572020485696104714697422026439671467810694095673555368188598249125040396469345951053560983629939869034070926039405621192627451833352716)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [10385851542737865000625706782800941,1034939119167624104200631419479057009087188313245858628742531262706137536155178903676897050012,229802647553881499502685341598302827066628909764234536603070156659240818818531,126335341695266612184105350782128151615911204481891944093364179360689278657642538840735205,126335341643391758303985984523367275020696234425999446517814093903653399497921029306695146,418008580880991073283141789010826659569981981391341247747165109741,1034939119167624104201625513595810283263983857971050490241785899271758538444782850251555978751]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 74110676643316777666200457312404515770044759736933770284162477792382007205522295648233838205790430664526261005885728271017628652956938468667207831811180463880150456335731173468890884276681841562055595487239604401852648547760777388879596843839495367833479644415521016757366814919284475104191023791259710329890165656743592553722704224217226481700605701391168208086362034358877202582861513179836389745952257339988722850725086987308746989113763655178028959451216817443827669808458395853145295417649742881192090693178020414939722065438385913791581185126955201499386993187305774988138000723065633906038977213168213978788939209316558227726498795474615766947513178756751897736174414516960255326954122161541530868643903675553192634128409244732705837073976832716835775054105077966041230869400498802573952260582801406397180018005294974719737206829756989449963033274611764529294161471169122805975488824658434043251044102950177745961911704802874224599141600416861581507311437048438148475725170507451621992380851947586070104787342485029542003253174730186814793888220626224698312320033258628331942915119938968144244540113819204359581531977102208837067884652910771782687906402610437381948376781706851279791287568413385223656099170808494504073039483737010049167656888155107015984242028080277082815417898741276217702123032247140904130443656482401583848151628217601641528739734513908937421658366551771218758507928304296055985892743334661995050373645459355994990165360156525957268991405997658000611887396565586044066107044588566893603684265364132372631394531238025469061150224667979014437025576624126349373806123080456251762948129274340754574150069212120869020379803169300914896089443893322129335763978534606655016242208106990176904104379414460675355871121687082075969938250574698933357024520126996719802648939860667145812973676858262140948697251442587411656599504402363597482061804644793219321768384176327721664448570116227549448550658172902523567674545905683863766027518531793178830751636905055841971543706808002430274709309747328817950745008202293716281986658198446194856617406389705972311862641221761752670013930460051723394339197190701374796769978861510540933686731402877549323977391456940390583665213382699451497007247333752068007275848217929680198195690174031461027581929207481699075246829070730918520447025723531245320007219448788747476990763201780178024054265264631580005485987315247331175037230445626444831074000432970966308780624486081872532582769681878763361629868039554928364172879476695452039360318278448024360277430270320034240522581427267891258445683461808607158291200617211319376587150122264434386061918352045296984469568816302065712238183119610937869345867955118673571307771024247840079208774847589928007562963502011477400825465456001606052731029365931062584705144352461388974760514448340920633656940096886195940951847529630209403584212185832272428358292693899441182170678701738411090717072876078263489902144660972033510)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [418008580807266637468291711134757348341556925642276816785290412011]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 492 s23 15872 (Replay.Compact.unpack 492 15872 1316461500543618574369163660453319183400575911917414638868077757564355844876697306527569049737331278948589309768795064233452343191202329963945629790481867564050097366674825133060276597900430296154716678758611832556182467012917836140552600898202580998424675691602961481235421068392825349260189767404873851957827275490132582786662738846740134915145725022487320184436079448782293328085823321591908792235638172869096989256149059800407519626231159582470996230721448441630859239932549266655532157602164582302772369566641703675794190065479332259828771758641049749578369442418841178285170305786715526985687719796214289338426818625272429146511596089433460379100449391485498621756812937070501257806423590810388851951210475826832679160954867702793972719986253740625670354233951878425679488887707830830518468484850484201680369395588849457924114950172724986433198435060609461239662975585209449679013480873394839985284405039529031720357099035898660050638765595617280927605315728036245567184858294130489775013154187595243063810625329788552102916203780285336884202390377638490463690537322264787444020949323767781442468653346251212795555713170999496832820610016107833273182069872368812671705714964582799994736019988879111357613504545374580801263253879741898964944719377222564069971699695460332880837629182346967117476272839280115535026955965854442817686524708006289986670476280568441927659829867347544344001255912578707371816361804530479238726501674407636984829872263837465476636042636378517226775883547951397667684350627904583052558329692392572455615581362208128869245043225376294331723760037456339325212621547443270029292082708365682734905095874573870229001982900503447966953869530682926323951606264229995153645078389353829089932429010003384462581762795662548235495463344350124515876309741549697839137784985608142651649412764354755737931565208314819940002796527436925827986922100067217434274138330432558527461735296433110916326103043718683430977948472647605505207854183623145296666589606817496758035845018406391552341487078646739739177814869477954744113451625491340141501691806801362413878386500905574469449425218189108069872467893943810314529624873883546342977306055904738986882280540354184216364572423692775463229947228546024806697063896936677616766040479342028212500731221614387238433997971672067238046848133861300511177208985253577072724654682483248442186186266001726683336685685180316390498295561586180499769271198780268040230099151584370730129245902726773117489940026682554684280783685965912061338484507850112779841642293986394651300178546113670184162654139239313234097210406307414325178477183950839134312960162740480199571049435784218702286800743242333088961191540968625564943158727261380730074282176272297106756079262406599939479028609462358881535112689937896008201132401266286072320992173731232190129260128259791982180642582091166)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566525313674753300084469863708097705257209435713555900940345939479935582216 := by
  have h := step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))))))))) 16363
  rw [show get s24 16363 = 32566525313674753300084469863708097705257209435713555900940345939479935582216 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566525313674753300084469863708097705257209435713555900940345939479935582216)
    (b1 : f 1 = true)
    (b9 : f 9 = true)
    (b13 : f 13 = true)
    (b22 : f 22 = true)
    (b23 : f 23 = true)
    (b49 : f 49 = true)
    (b55 : f 55 = true)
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
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566525313674753300084469863708097705257209435713555900940345939479935582216 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566525313674753300084469863708097705257209435713555900940345939479935582216 : Nat).testBit z.val → z.val=3 ∨ z.val=19 ∨ z.val=27 ∨ z.val=45 ∨ z.val=47 ∨ z.val=99 ∨ z.val=111 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=173 ∨ z.val=227 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b22,b23,b49,b55,b61,b63,b65,b76,b77,b86,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H4 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has j0 j1 j2 j3 j4 j5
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
  have b55 : total t p u 55 = true := by
    have eq : total t p u 55 = true ↔ (∃ i, q i = (fun h : Fin 6 => (54 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 54 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 54 (by decide)]
    exact eq.mpr (j5.mpr trivial)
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
  exact block27 (total t p u) result b1 b9 b13 b22 b23 b49 b55 b61 b63 b65 b76 b77 b86 b113 b125 b127
