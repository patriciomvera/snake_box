import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
def pivot (x y : Nat) := ((x &&& (y >>> 1)) &&& ((2^1004-1)/3)).log2 / 2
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
namespace Replay.Compact

def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 40 v)

def revLow : Nat → Nat → Nat → Nat
 | 0,_,acc => acc
 | n+1,v,acc => revLow n (v/2) (2*acc+v%2)
def heapKey (i : Nat) : Nat := 2^(i.log2) + revLow (i.log2) i 0

def runHeap : Nat → Replay.Store → Nat → Nat → Replay.Store
 | 0,s,_,_ => s
 | n+1,s,i,c =>
   let w := word i c
   let a := Replay.get s (heapKey (w%32768))
   let b := Replay.get s (heapKey ((w/32768)%32768))
   runHeap n (Replay.put 15 s (heapKey i) (Replay.combine a b)) (i+1) (tailCode c)

theorem runHeap_sound {f : Nat → Bool} (n : Nat) {s : Replay.Store} (h : Replay.Good f s) (i c : Nat) :
    Replay.Good f (runHeap n s i c) := by
  induction n generalizing s i c with
  | zero => exact h
  | succ n ih => exact ih (Replay.insert 15 h (heapKey i) (Replay.sound (h _) (h _))) _ _

def run (s : Replay.Store) (i c n k : Nat) : Nat := Replay.get (runHeap n s i c) (heapKey k)
theorem run_sound (f : Nat → Bool) (s : Replay.Store) (i c n k : Nat) (h : Replay.Claims f s) :
    Replay.Sat f (run s i c n k) :=
  (runHeap_sound n (Replay.init h) i c) (heapKey k)
end Replay.Compact

namespace ReplayFast

private theorem lsb_pow2 (m : Nat) (hm : m ≠ 0) :
    ∃ j, m.testBit j = true ∧ m ^^^ (m &&& (m - 1)) = 2 ^ j := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hodd : m % 2 = 1
    · refine ⟨0, by simp [Nat.testBit_zero, hodd], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 0 := by omega
        simp [Nat.testBit_zero, hodd, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 := by omega
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv]
        cases (m / 2).testBit k <;> simp
    · have heven : m % 2 = 0 := by omega
      have hk_pos : m / 2 ≠ 0 := by omega
      have hk_lt : m / 2 < m := by omega
      obtain ⟨j, hj_bit, hj_eq⟩ := ih (m / 2) hk_lt hk_pos
      refine ⟨j + 1, by simp [Nat.testBit_succ, hj_bit], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 1 := by omega
        simp [Nat.testBit_zero, heven, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 - 1 := by omega
        have hk_eq := congrArg (fun v => v.testBit k) hj_eq
        rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow] at hk_eq
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv, hk_eq]
        simp

def evenMaskSmall (n : Nat) : Nat := (4 ^ n - 1) / 3

private theorem evenMaskSmall_succ (n : Nat) : evenMaskSmall (n + 1) = 1 + 4 * evenMaskSmall n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMaskSmall
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

private theorem evenMaskSmall_even (n : Nat) : ∀ k, (evenMaskSmall n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMaskSmall] at hk
  | succ n ih =>
    intro k hk
    rw [evenMaskSmall_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMaskSmall n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMaskSmall n) / 2 = 2 * evenMaskSmall n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMaskSmall n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMaskSmall n) / 2 / 2 = evenMaskSmall n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def evenMask : Nat → Nat
  | 0 => 0
  | n + 1 => evenMaskSmall 64 ||| (evenMask n <<< 128)

private theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true] at hk
    rcases hk with h1 | h2
    · exact evenMaskSmall_even 64 k h1
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      have := ih (k - 128) h2.2
      omega

private theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Replay.Sat f x) : Replay.Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Replay.Sat f x) (b : Replay.Sat f y) :
    Replay.Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact Replay.correct a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact Replay.correct b a (j / 2)
    · exact or_sound a

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Replay.Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Replay.Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def fromStore2 : Replay.Store → Store4
  | .tip v => .tip v
  | .fork (.tip v) (.tip w) => .node (.tip v) (.tip w) (.tip v) (.tip w)
  | .fork (.tip v) (.fork b d) => .node (.tip v) (fromStore2 b) (.tip v) (fromStore2 d)
  | .fork (.fork a c) (.tip w) => .node (fromStore2 a) (.tip w) (fromStore2 c) (.tip w)
  | .fork (.fork a c) (.fork b d) => .node (fromStore2 a) (fromStore2 b) (fromStore2 c) (fromStore2 d)

theorem get4_fromStore2 (s : Replay.Store) : ∀ i, get4 (fromStore2 s) i = Replay.get s i := by
  match s with
  | .tip v => intro i; rfl
  | .fork (.tip v) (.tip w) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    by_cases h0 : i % 4 = 0
    · have : i % 2 = 0 := by omega
      simp [h0, this]
    · by_cases h1 : i % 4 = 1
      · have : i % 2 = 1 := by omega
        simp [h1, this]
      · by_cases h2 : i % 4 = 2
        · have : i % 2 = 0 := by omega
          simp [h2, this]
        · have h3 : i % 4 = 3 := by omega
          have : i % 2 = 1 := by omega
          simp [h3, this]
  | .fork (.tip v) (.fork b d) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    have ihb := get4_fromStore2 b (i / 4)
    have ihd := get4_fromStore2 d (i / 4)
    by_cases h0 : i % 4 = 0
    · have : i % 2 = 0 := by omega
      simp [h0, this]
    · by_cases h1 : i % 4 = 1
      · have h2 : i % 2 = 1 := by omega
        have h3 : (i / 2) % 2 = 0 := by omega
        have h4 : (i / 2) / 2 = i / 4 := by omega
        simp [h1, h2, h3, h4, ihb]
      · by_cases h2 : i % 4 = 2
        · have : i % 2 = 0 := by omega
          simp [h2, this]
        · have h3 : i % 4 = 3 := by omega
          have h4 : i % 2 = 1 := by omega
          have h5 : (i / 2) % 2 = 1 := by omega
          have h6 : (i / 2) / 2 = i / 4 := by omega
          simp [h3, h4, h5, h6, ihd]
  | .fork (.fork a c) (.tip w) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    have iha := get4_fromStore2 a (i / 4)
    have ihc := get4_fromStore2 c (i / 4)
    by_cases h0 : i % 4 = 0
    · have h2 : i % 2 = 0 := by omega
      have h3 : (i / 2) % 2 = 0 := by omega
      have h4 : (i / 2) / 2 = i / 4 := by omega
      simp [h0, h2, h3, h4, iha]
    · by_cases h1 : i % 4 = 1
      · have : i % 2 = 1 := by omega
        simp [h1, this]
      · by_cases h2 : i % 4 = 2
        · have h3 : i % 2 = 0 := by omega
          have h4 : (i / 2) % 2 = 1 := by omega
          have h5 : (i / 2) / 2 = i / 4 := by omega
          simp [h2, h3, h4, h5, ihc]
        · have h3 : i % 4 = 3 := by omega
          have : i % 2 = 1 := by omega
          simp [h3, this]
  | .fork (.fork a c) (.fork b d) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    have iha := get4_fromStore2 a (i / 4)
    have ihb := get4_fromStore2 b (i / 4)
    have ihc := get4_fromStore2 c (i / 4)
    have ihd := get4_fromStore2 d (i / 4)
    by_cases h0 : i % 4 = 0
    · have h2 : i % 2 = 0 := by omega
      have h3 : (i / 2) % 2 = 0 := by omega
      have h4 : (i / 2) / 2 = i / 4 := by omega
      simp [h0, h2, h3, h4, iha]
    · by_cases h1 : i % 4 = 1
      · have h2 : i % 2 = 1 := by omega
        have h3 : (i / 2) % 2 = 0 := by omega
        have h4 : (i / 2) / 2 = i / 4 := by omega
        simp [h1, h2, h3, h4, ihb]
      · by_cases h2 : i % 4 = 2
        · have h3 : i % 2 = 0 := by omega
          have h4 : (i / 2) % 2 = 1 := by omega
          have h5 : (i / 2) / 2 = i / 4 := by omega
          simp [h2, h3, h4, h5, ihc]
        · have h3 : i % 4 = 3 := by omega
          have h4 : i % 2 = 1 := by omega
          have h5 : (i / 2) % 2 = 1 := by omega
          have h6 : (i / 2) / 2 = i / 4 := by omega
          simp [h3, h4, h5, h6, ihd]

theorem good4_fromStore2 {f : Nat → Bool} {s : Replay.Store} (h : Replay.Good f s) :
    Good4 f (fromStore2 s) := fun i => by rw [get4_fromStore2]; exact h i

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 131071)
  let w := w >>> 17
  let st := stepTok depth mask st (w &&& 131071)
  let w := w >>> 17
  let st := stepTok depth mask st (w &&& 131071)
  stepTok depth mask st (w >>> 17)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Replay.Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Replay.Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Replay.Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Replay.Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 131071)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 17) &&& 131071)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 17) >>> 17) &&& 131071)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 17) >>> 17) >>> 17)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Replay.Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Replay.Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Replay.Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- Existing packedGroup decoder, adjusted from 60-bit words to 68-bit words, no change to Prog.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 295147905179352825855
    .w4 (x &&& mask) ((x >>> 68) &&& mask)
      ((x >>> 136) &&& mask) (x >>> 204)
  | d + 1, x =>
    let n := 272 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast


namespace CertH5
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
end CertH5
namespace Q7.OrbitH5
open Wedge
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
private theorem subsetCount (s w : List Nat) (p : Nat → Bool) (ns : s.Nodup) :
    (s.filter w.contains).countP p ≤ w.countP p := by
  simp only [List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset
    ((ns.sublist List.filter_sublist).sublist List.filter_sublist)
  intro x hx
  simp only [List.mem_filter, List.contains_iff_mem] at hx ⊢
  exact ⟨hx.1.2,hx.2⟩


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 12 z).toNat + (adjacent 48 z).toNat + (adjacent 60 z).toNat
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def allowance : Nat := 1

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 12) +
      (l.filter w.contains).countP (adjacent 48) +
      (l.filter w.contains).countP (adjacent 60) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 12 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 48 z) with c|c <;>
      rcases Bool.eq_false_or_eq_true (adjacent 60 z) with e|e <;>

      simp only [a,b,c,e,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 5 w d)
    (sub : [0, 12, 48, 60] ⊆ d) (b : Bool) : PoolCut w b := by
  have nine : missing w (columns true) ≤ 9 := by
    have a := (h.capacity.2 true).2
    rw [List.countP_eq_length_filter] at a
    unfold missing columns
    rw [List.filter_filter]
    simp only [emptyCols,cube,shade,List.filter_filter] at a
    simpa only [Bool.and_comm,show cap 5 = 9 by decide] using a
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 17 := by decide +kernel
  have bound (x : Nat) (hx : x ∈ [0, 12, 48, 60]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 0 (by decide)
  have h1 := bound 12 (by decide)
  have h2 := bound 48 (by decide)
  have h3 := bound 60 (by decide)

  unfold PoolCut
  omega
end Q7.OrbitH5

namespace CertH5
open Wedge Q7.OrbitH5
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x s : Nat) := 129+x+64*s
def digit (x s i : Nat) := 257+12*s + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 12, 31, 48, 60]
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

def eligible (x s : Nat) := x ∈ columns true ∧ s<2 ∧ mult x ≠ 1
instance (x s) : Decidable (eligible x s) := by unfold eligible; infer_instance
def satisfied (f : Assignment) (x s : Nat) :=
  if mult x = 0 then present f x else f (slot x s) ≠ true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (f (endpoint x s) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x s i, x < 64 → s < 2 → i < 6 → f (endpoint x s) = true → f (digit x s i) = true
  conflict : ∀ k, k < 12 → f (257+2*k) = true → f (258+2*k) = true → False
  forest : ∀ xs, cycleOK xs → (∀ x ∈ xs, f x = true) → False
  unit : ∀ x s, eligible x s → allowance = 0 ∨ 3 ≤ mult x → satisfied f x s
  pair : ∀ x s y t, eligible x s → eligible y t → x ≠ y → satisfied f x s ∨ satisfied f y t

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

namespace Model
variable {f : Assignment} (m : Model f)
include m
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| pos (endpoint x s) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with b|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
theorem bitC (x s i : Nat) (h : x < 64 ∧ s < 2 ∧ i < 6) : Valid f (neg (endpoint x s) ||| pos (digit x s i)) := by
  by_cases a : f (endpoint x s)
  · exact right (posOk (m.bit x s i h.1 h.2.1 h.2.2 a))
  exact left (negOk a)
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (257+2*k) ||| neg (258+2*k)) := by
  by_cases a : f (257+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
theorem cycleC (xs : List Nat) (h : cycleOK xs) : Valid f (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply m.forest xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))
def atom (x s : Nat) := if mult x = 0 then both x else neg (slot x s)
omit m in
theorem atomOk (x s : Nat) (h : satisfied f x s) : Valid f (atom x s) := by
  unfold satisfied at h
  unfold atom
  split
  · rename_i z
    rw [if_pos z] at h
    exact h.elim (fun a => left (posOk a)) (fun a => right (posOk a))
  · rename_i z
    rw [if_neg z] at h
    exact negOk h
theorem unitC (x s : Nat) (h : eligible x s ∧ (allowance = 0 ∨ 3 ≤ mult x)) :
    Valid f (atom x s) := atomOk _ _ (m.unit x s h.1 h.2)
theorem pairC (x s y t : Nat) (h : eligible x s ∧ eligible y t ∧ x ≠ y) :
    Valid f (atom x s ||| atom y t) := by
  rcases m.pair x s y t h.1 h.2.1 h.2.2 with a|a
  · exact left (atomOk _ _ a)
  · exact right (atomOk _ _ a)
end Model
end CertH5
open Wedge
namespace Q7.OrbitH5
open Wedge CertH5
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
structure Physical (t : List Nat) (p : Path) : Prop where
  ord : Good p
  sh : Wedge.Sheet p 5 t ports
  ne : (p 0).1 ≠ (p 51).1
  dbl : ∀ x ∈ ports, Double p x

variable {p : Path} {t : List Nat}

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
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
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
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))

  have a : i.val+1=j.val ∨ j.val+1=i.val := (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩)
  apply (h.sh.ports _).mpr
  rcases a with a|a
  · exact ⟨i,j,a,rfl,eq.symm,dif⟩
  · exact ⟨j,i,a,eq.symm,rfl,Ne.symm dif⟩


set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 1 := by
  unfold layer; exact if_neg (Ne.symm h.ne)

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
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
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
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ t := by
  rw [present, cell hx (by decide),cell hx (by decide), h.sh.seen]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.OrbitH5
namespace Q7.OrbitH5
open Wedge
open Wedge CertH5
variable {p : Path} {t : List Nat}

set_option maxHeartbeats 1000000 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 1000000 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 1000000 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 1000000 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    assign p (endpoint x s) = true ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ((atEnd bx bs).mpr (by rw [←li]; simpa [layer,endCol] using ci))
  by_cases hi : i = 51
  · subst i
    exact Or.inl ((atEnd bx bs).mpr (by rw [←li,h.endLayer]; simpa [endCol] using ci))
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := Wedge.close h.ord eq
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.OrbitH5
namespace Q7.OrbitH5
open Wedge
open Wedge CertH5
variable {p : Path} {t : List Nat}

set_option maxHeartbeats 1000000 in
theorem Physical.forest (h : Physical t p) (xs : List Nat) (ok : cycleOK xs)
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
          unfold CertH5.near at edge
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

set_option maxHeartbeats 1000000 in
theorem Physical.failure (h : Physical t p) (x s : Nat) (hx : eligible x s)
    (no : ¬satisfied (assign p) x s) : bad t x := by
  have bx := List.mem_range.mp (List.mem_filter.mp hx.1).1
  have cond := hx.2.2
  unfold satisfied at no
  by_cases z : mult x = 0
  · rw [if_pos z] at no
    have nw := mt (h.present_iff bx).mpr no
    simp [bad,nw,z]
  · rw [if_neg z] at no
    have yes := Classical.byContradiction no
    have hit : present (assign p) x := by
      have := hx.2.1
      rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
      · exact Or.inl yes
      · exact Or.inr yes
    simp [bad,(h.present_iff bx).mp hit,show 2 ≤ mult x by omega]

set_option maxHeartbeats 1000000 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut t b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ _ => bits,h.conflict,h.forest,?_,?_⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
  · intro x s hx free
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have b := h.failure x s hx no
    have pay := List.countP_pos_iff.mpr ⟨x,hx.1,b⟩
    have one : allowance ≤ 1 := by decide
    have expensive : 3 ≤ mult x := by omega
    have occ : t.contains x = true := by
      unfold bad at b
      split at b
      · assumption
      simp at b
      omega
    have e : costly t x := by rw [costly,occ]; simp [expensive]
    have more := List.countP_pos_iff.mpr ⟨x,hx.1,e⟩
    omega
  · intro x s y u hx hy ne
    by_cases a : satisfied (assign p) x s
    · exact Or.inl a
    right
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have one : allowance ≤ 1 := by decide
    have sub : [x,y] ⊆ (columns true).filter (bad t) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact List.mem_filter.mpr ⟨hx.1,h.failure _ _ hx a⟩
      rw [List.mem_singleton.mp hv]
      exact List.mem_filter.mpr ⟨hy.1,h.failure _ _ hy no⟩
    have m := List.Nodup.length_le_of_subset (by simp [ne]) sub
    rw [List.countP_eq_length_filter] at cap
    simp only [List.length_cons,List.length_nil] at m
    omega
end Q7.OrbitH5

namespace CertH5.Sinz
open Wedge Q7.OrbitH5 CertH5
def badCols : List Nat := [3, 5, 6, 9, 10, 17, 18, 20, 24, 33, 34, 36, 39, 40, 43, 45, 46, 51, 53, 54, 57, 58]
def kCap : Nat := 5
def holeVar (i : Nat) : Nat := 281 + i
def sVar (i j : Nat) : Nat := 303 + 5 * i + j
def multE1 (z : Nat) : Nat := (adjacent 31 z).toNat

theorem chargeE1 (w l : List Nat) :
    l.countP (fun z => decide (0 < multE1 z)) +
    l.countP (fun z => !w.contains z && decide (multE1 z = 0)) ≤
      missing w l + (l.filter w.contains).countP (adjacent 31) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,multE1,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 31 z) with a|a <;>
      simp only [a,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false,
        if_pos (by decide : (0 : Nat) < 1),
        if_neg (by decide : ¬ (0 : Nat) < 0),
        if_pos (by decide : (0 : Nat) = 0),
        if_neg (by decide : ¬ (1 : Nat) = 0)] <;> omega

theorem badCols_bound {p : Path} {w d} (h : Sheet p 5 w d) (hp0 : 31 ∈ d) :
    badCols.countP (fun x => !w.contains x) ≤ kCap := by
  have nine : missing w (columns false) ≤ 9 := by
    have a := (h.capacity.2 false).2
    rw [List.countP_eq_length_filter] at a
    unfold missing columns; rw [List.filter_filter]
    simp only [emptyCols,cube,shade,List.filter_filter] at a
    simpa only [Bool.and_comm,show cap 5 = 9 by decide] using a
  have paid := chargeE1 w (columns false)
  have cov : (columns false).countP (fun z => decide (0 < multE1 z)) = 6 := by decide +kernel
  have deg : ((columns false).filter w.contains).countP (adjacent 31) ≤ 2 :=
    Nat.le_trans (Wedge.subsetCount _ _ _ (by decide)) (h.degree 31 hp0)
  have sub : badCols.filter (fun x => !w.contains x) ⊆
      (columns false).filter (fun z => !w.contains z && decide (multE1 z = 0)) := by
    intro x hx
    simp only [List.mem_filter, Bool.and_eq_true] at hx ⊢
    have hm : x ∈ columns false ∧ multE1 x = 0 := by
      have : ∀ y ∈ badCols, y ∈ columns false ∧ multE1 y = 0 := by decide
      exact this x hx.1
    exact ⟨hm.1, hx.2, decide_eq_true hm.2⟩
  have nd : (badCols.filter (fun x => !w.contains x)).Nodup :=
    (show badCols.Nodup by decide).sublist List.filter_sublist
  have le1 := List.Nodup.length_le_of_subset nd sub
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter] at le1
  unfold kCap; omega

def prefCount (w : List Nat) (i : Nat) : Nat :=
  (badCols.take (i + 1)).countP (fun x => !w.contains x)

theorem prefCount_succ (w : List Nat) (i : Nat) (hi : i + 1 < badCols.length) :
    prefCount w (i + 1) = prefCount w i + (if !w.contains (badCols.getD (i + 1) 0) then 1 else 0) := by
  unfold prefCount
  rw [List.take_succ_eq_append_getElem hi, List.countP_append, List.countP_singleton]
  have hg : badCols.getD (i + 1) 0 = badCols[i + 1] := by simp [List.getD_eq_getElem?_getD, hi]
  rw [hg]

theorem prefCount_le_total (w : List Nat) (i : Nat) :
    prefCount w i ≤ badCols.countP (fun x => !w.contains x) := by
  unfold prefCount
  have hsub := (List.take_sublist (i + 1) badCols).filter (fun x => !w.contains x)
  simpa only [List.countP_eq_length_filter] using hsub.length_le

noncomputable def extAssign (p : Path) (w : List Nat) (n : Nat) : Bool :=
  if n ≤ 280 then assign p n
  else if n < 303 then !w.contains (badCols.getD (n - 281) 0)
  else decide (((n - 303) % 5) + 1 ≤ prefCount w ((n - 303) / 5))

theorem ext_hole (p : Path) (w : List Nat) (i : Nat) (hi : i < 22) :
    extAssign p w (holeVar i) = !w.contains (badCols.getD i 0) := by
  unfold extAssign holeVar; rw [if_neg (by omega), if_pos (by omega), show 281 + i - 281 = i by omega]

theorem ext_s (p : Path) (w : List Nat) (i j : Nat) (hj : j < 5) :
    extAssign p w (sVar i j) = decide (j + 1 ≤ prefCount w i) := by
  unfold extAssign sVar
  rw [if_neg (by omega), if_neg (by omega)]
  have h1 : (303 + 5 * i + j - 303) % 5 = j := by omega
  have h2 : (303 + 5 * i + j - 303) / 5 = i := by omega
  rw [h1, h2]

structure SinzModel (p : Path) (w : List Nat) : Prop where
  ph : Physical w p
  bound : badCols.countP (fun x => !w.contains x) ≤ kCap

namespace SinzModel
variable {p : Path} {w : List Nat} (sz : SinzModel p w)
include sz

set_option maxRecDepth 32768 in
theorem lift {c : Nat} (hlt : c < 2 ^ 562) (hc : Valid (assign p) c) :
    Valid (extAssign p w) c := by
  obtain ⟨k, tk, ek⟩ := hc
  have hk : k < 562 := by
    by_contra hge
    have h1 : 2 ^ 562 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : c.testBit k = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt h1)
    exact Bool.noConfusion (h2.symm.trans tk)
  refine ⟨k, tk, ?_⟩
  unfold extAssign; rw [if_pos (by omega)]; exact ek

theorem holeEC (i : Nat) (hi : i < 22) :
    Valid (extAssign p w) (pos (slot (badCols.getD i 0) 0) ||| pos (slot (badCols.getD i 0) 1) ||| pos (holeVar i)) := by
  by_cases hw : w.contains (badCols.getD i 0) = true
  · have hlt : badCols.getD i 0 < 64 := by
      have : ∀ idx < 22, badCols.getD idx 0 < 64 := by decide
      exact this i hi
    have hpr : present (assign p) (badCols.getD i 0) :=
      (sz.ph.present_iff hlt).mpr (List.contains_iff_mem.mp hw)
    rcases hpr with h0 | h1
    · apply left; apply left; apply posOk; unfold extAssign slot; rw [if_pos (by omega)]; exact h0
    · apply left; apply right; apply posOk; unfold extAssign slot; rw [if_pos (by omega)]; exact h1
  · apply right; apply posOk; rw [ext_hole p w i hi]
    rcases Bool.eq_false_or_eq_true (w.contains (badCols.getD i 0)) with ht | hf
    · exact (hw ht).elim
    · simp only [hf, Bool.not_false]

theorem scInitC : Valid (extAssign p w) (neg (holeVar 0) ||| pos (sVar 0 0)) := by
  by_cases h0 : (!w.contains (badCols.getD 0 0)) = true
  · apply right; apply posOk; rw [ext_s p w 0 0 (by decide)]
    have hp : prefCount w 0 = 1 := by
      unfold prefCount
      rw [show badCols.take (0 + 1) = [badCols.getD 0 0] by decide, List.countP_singleton]
      simp only [h0, if_true]
    simp [hp]
  · apply left; apply negOk; rw [ext_hole p w 0 (by decide)]; exact h0

theorem scZeroC (j : Nat) (hj : 1 ≤ j ∧ j < 5) : Valid (extAssign p w) (neg (sVar 0 j)) := by
  apply negOk; rw [ext_s p w 0 j hj.2]
  have hp : prefCount w 0 ≤ 1 := by
    unfold prefCount
    rw [show badCols.take (0 + 1) = [badCols.getD 0 0] by decide, List.countP_singleton]
    split <;> omega
  simp; omega

theorem scStep1C (i : Nat) (hi : 1 ≤ i ∧ i < 21) :
    Valid (extAssign p w) (neg (holeVar i) ||| pos (sVar i 0)) := by
  by_cases hb : (!w.contains (badCols.getD i 0)) = true
  · apply right; apply posOk; rw [ext_s p w i 0 (by decide)]
    have hs := prefCount_succ w (i - 1) (by simp [badCols]; omega)
    rw [show i - 1 + 1 = i by omega, hb, if_pos rfl] at hs
    simp; omega
  · apply left; apply negOk; rw [ext_hole p w i (by omega)]; exact hb

theorem scPropC (i j : Nat) (h : 1 ≤ i ∧ i < 21 ∧ j < 5) :
    Valid (extAssign p w) (neg (sVar (i - 1) j) ||| pos (sVar i j)) := by
  by_cases hs : j + 1 ≤ prefCount w (i - 1)
  · apply right; apply posOk; rw [ext_s p w i j h.2.2]
    have hsucc := prefCount_succ w (i - 1) (by simp [badCols]; omega)
    rw [show i - 1 + 1 = i by omega] at hsucc
    simp; omega
  · apply left; apply negOk; rw [ext_s p w (i - 1) j h.2.2]; simp [hs]

theorem scIncC (i j : Nat) (h : 1 ≤ i ∧ i < 21 ∧ 1 ≤ j ∧ j < 5) :
    Valid (extAssign p w) (neg (holeVar i) ||| neg (sVar (i - 1) (j - 1)) ||| pos (sVar i j)) := by
  by_cases hb : (!w.contains (badCols.getD i 0)) = true
  · by_cases hs : j ≤ prefCount w (i - 1)
    · apply right; apply posOk; rw [ext_s p w i j h.2.2.2]
      have hsucc := prefCount_succ w (i - 1) (by simp [badCols]; omega)
      rw [show i - 1 + 1 = i by omega, hb, if_pos rfl] at hsucc
      simp; omega
    · apply left; apply right; apply negOk; rw [ext_s p w (i - 1) (j - 1) (by omega)]
      rw [show j - 1 + 1 = j by omega]; simp [hs]
  · apply left; apply left; apply negOk; rw [ext_hole p w i (by omega)]; exact hb

theorem scCapC (i : Nat) (hi : 1 ≤ i ∧ i < 22) :
    Valid (extAssign p w) (neg (holeVar i) ||| neg (sVar (i - 1) 4)) := by
  by_cases hb : (!w.contains (badCols.getD i 0)) = true
  · apply right; apply negOk; rw [ext_s p w (i - 1) 4 (by decide)]
    have hsucc := prefCount_succ w (i - 1) (by simp [badCols]; omega)
    rw [show i - 1 + 1 = i by omega, hb, if_pos rfl] at hsucc
    have hle := (prefCount_le_total w i).trans sz.bound
    unfold kCap at hle; simp; omega
  · apply left; apply negOk; rw [ext_hole p w i (by omega)]; exact hb
end SinzModel
end CertH5.Sinz


namespace C5Format
theorem layer0_iff (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool) (i : Fin 52) :
    Q7.OrbitH5.layer (fun t => (s t, q t)) i = 0 ↔ (s i == s 0) = true := by
  cases hi : s i <;> cases h0 : s 0 <;> simp [Q7.OrbitH5.layer, hi, h0]
theorem layer1_iff (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool) (i : Fin 52) :
    Q7.OrbitH5.layer (fun t => (s t, q t)) i = 1 ↔ (s i == s 0) = false := by
  cases hi : s i <;> cases h0 : s 0 <;> simp [Q7.OrbitH5.layer, hi, h0]
end C5Format

namespace C5SharedInput
def rootMap (g : Nat → Nat) : Replay.Store → Replay.Store
  | .tip i => .tip (g i)
  | .fork l r => .fork (rootMap g l) (rootMap g r)

theorem rootMap_claims {f : Nat → Bool} {bank : Replay.Store}
    (h : Replay.Good f bank) (s : Replay.Store) :
    Replay.Claims f (rootMap (Replay.get bank) s) := by
  induction s with
  | tip i => exact h i
  | fork a b ha hb => exact ⟨ha, hb⟩

def unpackIndex : Nat → Nat → Replay.Store × Nat
  | 0, _ => (.tip 0, 0)
  | d+1, x =>
    if x % 2 = 0 then (.tip ((x >>> 1) &&& 32767), x >>> 16)
    else
      let a := unpackIndex d (x >>> 1)
      let b := unpackIndex d a.2
      (.fork a.1 b.1, b.2)
end C5SharedInput


namespace Packed34Bank.R0

def H1 : Prop :=
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∀ n ∈ ([0,12,48,60,31]:List Nat), ∃ i j, s i ≠ s j ∧
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(59,false,true),(7,true,true),(59,true,false),(45,true,false),(31,true,true),(55,true,true),(7,false,false),(38,true,false),(41,false,true),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

def H2 : Prop :=
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∀ n ∈ ([0,12,48,60,31]:List Nat), ∃ i j, s i ≠ s j ∧
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(59,false,false),(7,true,true),(59,true,false),(45,true,false),(31,true,true),(55,true,true),(7,false,false),(38,true,false),(41,false,true),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ (s i == s 0) = false
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed34Bank.R0


namespace Packed34Bank.R1

def H1 : Prop :=
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∀ n ∈ ([0,12,48,60,31]:List Nat), ∃ i j, s i ≠ s j ∧
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(19,false,true),(59,false,true),(7,true,true),(59,true,false),(45,true,false),(31,true,true),(55,true,true),(7,false,false),(38,true,false),(41,false,true),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

def H2 : Prop :=
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∀ n ∈ ([0,12,48,60,31]:List Nat), ∃ i j, s i ≠ s j ∧
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(19,false,false),(59,false,true),(7,true,true),(59,true,false),(45,true,false),(31,true,true),(55,true,true),(7,false,false),(38,true,false),(41,false,true),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed34Bank.R0.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ (s i == s 0) = false
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed34Bank.R1

namespace Packed34Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611)))) (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9866092675))) (.fork (leaf 10939834499) (.fork (leaf 9866109059) (leaf 9866141827)))))) (.fork (.fork (.fork (.fork (leaf 10939883651) (leaf 13087367299)) (.fork (leaf 10939949187) (.fork (leaf 955748349207967563039883952259) (leaf 1089541)))) (.fork (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 20341569134595))) (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20341837570051))))) (.fork (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 90718904295555)))) (.fork (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 90719172731011))) (.fork (leaf 90719709601923) (.fork (leaf 117273036364967636236304517) (leaf 1105927))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731)))) (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 78624276406403))))) (.fork (.fork (.fork (leaf 83022322917507) (leaf 91818415939715)) (.fork (leaf 109410601984131) (.fork (leaf 91818818592899) (leaf 91819355463811)))) (.fork (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567))) (.fork (leaf 1122313) (.fork (leaf 13745036271623) (leaf 22541129293831)))))) (.fork (.fork (.fork (.fork (leaf 40133315338247) (leaf 22541666164743)) (.fork (leaf 40133852209159) (.fork (leaf 13745036271621) (leaf 22541129293829)))) (.fork (.fork (leaf 40133315338245) (.fork (leaf 22541666164741) (leaf 40133852209157))) (.fork (leaf 22541666230281) (.fork (leaf 40133852274697) (leaf 40134926016521))))) (.fork (.fork (.fork (leaf 92919001325703) (leaf 110511187370119)) (.fork (leaf 110512261111943) (.fork (leaf 92919001325701) (leaf 110511187370117)))) (.fork (.fork (leaf 110512261111941) (.fork (leaf 110512261243017) (leaf 1138699))) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 85221614641283)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 15944059559941)))) (.fork (.fork (leaf 24740152582149) (leaf 42332338626565)) (.fork (leaf 24740957921293) (.fork (leaf 42333143965709) (leaf 42334217707533))))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 81000834017453136196747268)) (.fork (leaf 112710479093893) (.fork (leaf 112711552835717) (leaf 112711552966797)))) (.fork (.fork (leaf 119690002524450360552145028) (.fork (leaf 119691183116071077963448452) (leaf 1171471))) (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 25840603766799)))))) (.fork (.fork (.fork (.fork (leaf 81605370723245044522893318) (leaf 113811198697607)) (.fork (leaf 113811198828687) (.fork (leaf 120295719821861886777966726) (leaf 82209907429036952849072140)))) (.fork (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 1204243))) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 85222151577731))))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 15944596496389)))) (.fork (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701))) (.fork (leaf 46730922074117) (.fork (leaf 29139004465157) (leaf 46732801187861))))))) (.fork (.fork (.fork (.fork (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371454885892)) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317)))) (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (.fork (leaf 117108525670533) (leaf 117110136348821))))) (.fork (.fork (.fork (leaf 117110136283269) (leaf 122108149311589196837830788)) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447)))) (.fork (.fork (leaf 30238247673863) (.fork (leaf 84023517546408279781031942) (leaf 87421443301511))) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823)))))) (.fork (.fork (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 118208171532423) (.fork (leaf 118209782210711) (leaf 118209782145159)))) (.fork (.fork (leaf 122712686017380005652349062) (.fork (leaf 1253401) (leaf 48929945346069))) (.fork (leaf 48929945346057) (.fork (leaf 48932092846103) (leaf 48929945329673))))) (.fork (.fork (.fork (leaf 48932092846101) (leaf 48932092846089)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)))) (.fork (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 123317222723171364021371016))) (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123318403422882320981590152) (leaf 26)) (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378259)))) (.fork (.fork (leaf 6107144219) (leaf 2080595987)) (.fork (leaf 2080595979) (.fork (leaf 3959676955) (leaf 6107160603))))) (.fork (.fork (.fork (leaf 3959644179) (leaf 6107127827)) (.fork (leaf 6107127819) (.fork (leaf 698225385127853240133640929290) (leaf 10537361555)))) (.fork (.fork (leaf 10537361547) (.fork (leaf 12550643867) (leaf 14698127515))) (.fork (leaf 10671579283) (.fork (leaf 14698143899) (leaf 12550627475)))))) (.fork (.fork (.fork (.fork (leaf 14698111123) (leaf 12550627467)) (.fork (leaf 14698111115) (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410)))) (.fork (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 33537051025429))) (.fork (leaf 33537051025421) (.fork (leaf 85837127663781805736230924) (leaf 88521223397517))))) (.fork (.fork (.fork (leaf 86322065875085) (leaf 121506572230805)) (.fork (leaf 121506572230797) (.fork (leaf 124527476834463938610626700) (leaf 1302559)))) (.fork (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351))) (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 52231030431771))))))) (.fork (.fork (.fork (.fork (.fork (leaf 86441664369572614550765582) (leaf 125132013540254747425161358)) (.fork (leaf 1318945) (.fork (leaf 53330676293663) (leaf 53330676293661)))) (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 106113677910169) (.fork (leaf 106113677893785) (leaf 125736550106432867944038544))))) (.fork (.fork (.fork (leaf 1335331) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699)))) (.fork (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853)))))) (.fork (.fork (.fork (.fork (leaf 24741763391493) (leaf 29139809902597)) (.fork (leaf 88255274378863047984037892) (.fork (leaf 88255274414891845003001860) (leaf 88255274414894044026257412)))) (.fork (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437))) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181))))) (.fork (.fork (.fork (leaf 125906229502117) (leaf 125906229436549)) (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 30239724216359)))) (.fork (.fork (leaf 25841275035655) (.fork (leaf 30239321546759) (leaf 56628540153895))) (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100617059377319) (leaf 96218610196615)) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855)))) (.fork (.fork (leaf 127004935774343) (leaf 127550160291368085226799238)) (.fork (leaf 1384489) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308))))) (.fork (.fork (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (.fork (leaf 97318121824421) (leaf 92919941079177)))) (.fork (.fork (leaf 128104447402121) (.fork (leaf 128104447385737) (leaf 128104984289417))) (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978084) (leaf 128154696997156145060937864)))))) (.fork (.fork (.fork (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)) (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)))) (.fork (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 33538124898317))) (.fork (leaf 59926403964941) (.fork (leaf 59927477723173) (leaf 59927477723149))))) (.fork (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421238059478307602444) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)))) (.fork (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408739961713229964))) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 34637770743823))))))) (.fork (.fork (.fork (.fork (.fork (leaf 61027123585067) (leaf 61026049810447)) (.fork (leaf 61027123585063) (.fork (leaf 61026049777679) (leaf 91276186993368266130636814)))) (.fork (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726))))) (.fork (.fork (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)) (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446957)))) (.fork (.fork (leaf 62126769446929) (.fork (leaf 106114751783085) (leaf 106114751783081))) (.fork (leaf 106114751766697) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)))))) (.fork (.fork (.fork (.fork (leaf 131177380490087439629828242) (leaf 33538661834773)) (.fork (leaf 33538661720085) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))) (.fork (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420))) (.fork (leaf 93091568025198314593222676) (.fork (leaf 134702859460787) (leaf 134702322458773))))) (.fork (.fork (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452)))) (.fork (.fork (leaf 34638307581975) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93696104730988573316399126) (leaf 135802505322675)) (.fork (leaf 135802505322663) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)))) (.fork (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)) (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558581))))) (.fork (.fork (.fork (leaf 35737953558569) (leaf 35737953558553)) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 35737953443865)))) (.fork (.fork (leaf 94300641405253634983526424) (.fork (leaf 136902151184567) (leaf 106115288703145))) (.fork (leaf 136902151184565) (.fork (leaf 106115288604825) (leaf 136902151184553)))))) (.fork (.fork (.fork (.fork (leaf 136902151184537) (leaf 1531963)) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924883483)))) (.fork (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979))) (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645))))) (.fork (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901)))) (.fork (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589))) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207)))) (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703))))) (.fork (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (.fork (leaf 192) (leaf 4362592317)))) (.fork (.fork (leaf 4362592313) (.fork (leaf 4362575929) (leaf 4362543153))) (.fork (leaf 4362543137) (.fork (leaf 4362477601) (leaf 792320313167227029817276104736)))))) (.fork (.fork (.fork (.fork (leaf 12953575613) (leaf 12953575609)) (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295)))) (.fork (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 12953559201))) (.fork (leaf 12953526449) (.fork (leaf 17248559289) (leaf 12953460897))))) (.fork (.fork (.fork (leaf 17248559281) (leaf 17248559265)) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395)))) (.fork (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 124807791796355))) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1613893) (leaf 46734412161093)) (.fork (leaf 55531042054213) (.fork (leaf 97926681115941660810297348) (leaf 97926681115943859833552900)))) (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765))))) (.fork (.fork (.fork (leaf 125907571875973) (leaf 125908377247941)) (.fork (leaf 117111747289221) (.fork (leaf 136617030250594996665729156) (leaf 56629748359175)))) (.fork (.fork (leaf 98531217821735768159698950) (.fork (leaf 118211393167559) (leaf 127007486189767))) (.fork (leaf 113812943986823) (.fork (leaf 127008023060679) (leaf 118210990497927)))))) (.fork (.fork (.fork (.fork (leaf 127007083520135) (leaf 127008023109831)) (.fork (leaf 118211393151111) (.fork (leaf 1646665) (leaf 57730333745161)))) (.fork (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608))) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 114912455614661))))) (.fork (.fork (.fork (leaf 114912455614601) (leaf 137826103698209809360273604)) (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103662177163849269384) (leaf 137826103698205960868233352)))) (.fork (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233317385788735498))) (.fork (leaf 138430640403998419151503498) (.fork (leaf 1679437) (leaf 59928551661581))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)) (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939109294114947084) (leaf 130306960662733)))) (.fork (.fork (leaf 130306155323533) (leaf 121509793800333)) (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500))))) (.fork (.fork (.fork (leaf 139035177109789777520525452) (leaf 139035177109791426989293708)) (.fork (leaf 131405666967695) (.fork (leaf 139639713815582235803861190) (leaf 139639713752531290929283214)))) (.fork (.fork (leaf 139639713815581685712470158) (.fork (leaf 1712209) (leaf 62128917192781))) (.fork (leaf 62128917192777) (.fork (leaf 62128917192721) (leaf 114912858317001)))))) (.fork (.fork (.fork (.fork (leaf 140244250521373594172883088) (leaf 140244250521373594038632592)) (.fork (leaf 1744981) (.fork (leaf 48933972254741) (leaf 134704470319301)))) (.fork (.fork (leaf 134704470319253) (.fork (leaf 121510599237781) (leaf 134704470204565))) (.fork (leaf 141453323896930263275028676) (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628))))) (.fork (.fork (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940)) (.fork (leaf 135804116164807) (.fork (leaf 135804653068439) (leaf 135804116066455)))) (.fork (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902))) (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 1777753))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53332287332425) (leaf 53332287332377)) (.fork (leaf 53332287234073) (.fork (leaf 103972048106303450790821912) (leaf 119311441764553)))) (.fork (.fork (leaf 136903762043093) (leaf 136903762043081)) (.fork (leaf 119311441666201) (.fork (leaf 136903762043033) (leaf 136903762026697))))) (.fork (.fork (.fork (leaf 119311307448473) (leaf 136903762026649)) (.fork (leaf 136903761928345) (.fork (leaf 1794139) (leaf 67626341195803)))) (.fork (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771))) (.fork (leaf 138003407790235) (.fork (leaf 139103053717709) (leaf 121510330736797)))))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 143871470702081848601313436)) (.fork (leaf 1826911) (.fork (leaf 69825498701855) (leaf 105785658223678075989245982)))) (.fork (.fork (leaf 140202699579599) (.fork (leaf 122609976598687) (leaf 1843297))) (.fork (leaf 53332690018385) (.fork (leaf 106390194929471084095537232) (leaf 106390194929471084095471648))))) (.fork (.fork (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483)))) (.fork (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307))) (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035))))))) (.fork (.fork (.fork (.fork (.fork (leaf 7718330435) (leaf 7718330403)) (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)))) (.fork (.fork (leaf 16309330147) (leaf 15369789603)) (.fork (leaf 15772475619) (.fork (leaf 16309346531) (leaf 15772442819))))) (.fork (.fork (.fork (leaf 15772442787) (leaf 16309313731)) (.fork (leaf 16309313699) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)))) (.fork (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 57731139264581))) (.fork (leaf 57731139264549) (.fork (leaf 64328745918563) (leaf 59930162520133)))))) (.fork (.fork (.fork (.fork (leaf 59930162520101) (leaf 130307497681061)) (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 146289027247455171178430628)))) (.fork (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267))) (.fork (leaf 57731273482279) (.fork (leaf 65428391780451) (leaf 61029808365639))))) (.fork (.fork (.fork (leaf 61029808365607) (leaf 108203214782563847118569510)) (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671)))) (.fork (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 1908841))) (.fork (leaf 62129454243913) (.fork (leaf 62129454243881) (leaf 62129454227529)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129454227497) (leaf 62129453998121)) (.fork (leaf 108807751456828358694338600) (.fork (leaf 136904835915977) (leaf 136904835915945)))) (.fork (.fork (leaf 128108608430249) (leaf 136904835899593)) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136904835670185))))) (.fork (.fork (.fork (leaf 138004616012003) (leaf 138004750229731)) (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 1941613)))) (.fork (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 62129722662957))) (.fork (leaf 68727060930637) (.fork (leaf 68727060930605) (leaf 62129722466349)))))) (.fork (.fork (.fork (.fork (leaf 110016824868412175078228012) (leaf 139104127590605)) (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 148707174052606756505026764)))) (.fork (.fork (leaf 148707174052606756505026732) (.fork (leaf 148706731317236538923385004) (leaf 1957999))) (.fork (leaf 69826572574823) (.fork (leaf 62129856897071) (leaf 69826572574767))))) (.fork (.fork (.fork (leaf 110621361574202983892762670) (leaf 140203773452495)) (.fork (leaf 131407143362735) (.fork (leaf 140203773255855) (leaf 149311710749391465442230446)))) (.fork (.fork (leaf 1974385) (.fork (leaf 62129856946281) (leaf 111225898279995991998988336))) (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 1990771))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67627817787491) (leaf 67627952005219)) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179)))) (.fork (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157))) (.fork (leaf 68727329300533) (.fork (leaf 68727329169461) (leaf 112434676557187077582389332))))) (.fork (.fork (.fork (leaf 112434528969722038816768052) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973)))) (.fork (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461493))) (.fork (leaf 2023543) (.fork (leaf 113039213253971786519593046) (leaf 113038991888536552793096246)))))) (.fork (.fork (.fork (.fork (leaf 140204444672231) (leaf 140204444672215)) (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055)))) (.fork (.fork (leaf 136905775308983) (.fork (leaf 140204310323383) (leaf 136905775554793))) (.fork (leaf 152334099125940578825339096) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992))))) (.fork (.fork (.fork (leaf 152333840858011647692439736) (leaf 152334099125940578019901624)) (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250)))) (.fork (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8523833459))) (.fork (leaf 8523833403) (.fork (leaf 8255332443) (leaf 8255332411))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)) (.fork (leaf 16980599003) (.fork (leaf 16980598971) (leaf 17114816731)))) (.fork (.fork (leaf 16846315755) (leaf 16846315739)) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171))))) (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)) (.fork (leaf 68727732084845) (.fork (leaf 68727732019261) (leaf 114852675792886373586534460)))) (.fork (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007))) (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243663455)))))) (.fork (.fork (.fork (.fork (leaf 69827243663423) (leaf 69827243532351)) (.fork (leaf 115457138711701987074490430) (.fork (leaf 154147487882384119948886206) (leaf 141304358969537)))) (.fork (.fork (leaf 141304224751809) (.fork (leaf 4210947) (leaf 4235779))) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483))))) (.fork (.fork (.fork (leaf 4301323) (leaf 4309251)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867)))) (.fork (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4210959))) (.fork (leaf 4260111) (.fork (leaf 4227345) (leaf 4260113))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4342033) (.fork (leaf 4227349) (leaf 4243733)))) (.fork (.fork (leaf 4210967) (leaf 4260119)) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505))))) (.fork (.fork (.fork (leaf 4325657) (leaf 4210971)) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659)))) (.fork (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741))) (.fork (leaf 4210975) (.fork (leaf 4227365) (leaf 4243749)))))) (.fork (.fork (.fork (.fork (leaf 4210983) (leaf 4260135)) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521)))) (.fork (.fork (leaf 4309289) (.fork (leaf 4210987) (leaf 4292907))) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4309293))))) (.fork (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4210995) (.fork (leaf 4325683) (leaf 4227381)))) (.fork (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4210999))) (.fork (leaf 4260151) (.fork (leaf 4276537) (leaf 4227389)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243773) (leaf 4292925)) (.fork (leaf 4211007) (.fork (leaf 4260159) (leaf 4227393)))) (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4227397))))) (.fork (.fork (.fork (leaf 4243781) (leaf 4211015)) (.fork (leaf 4260167) (.fork (leaf 4276551) (leaf 4227401)))) (.fork (.fork (leaf 4276553) (.fork (leaf 4211019) (leaf 4292939))) (.fork (leaf 4309323) (.fork (leaf 4227405) (leaf 4243789)))))) (.fork (.fork (.fork (.fork (leaf 4227417) (leaf 4260185)) (.fork (leaf 4276569) (.fork (leaf 4211039) (leaf 4260191)))) (.fork (.fork (leaf 4325727) (.fork (leaf 4227425) (leaf 4260193))) (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4342113))))) (.fork (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499)))) (.fork (.fork (leaf 4211047) (.fork (leaf 4227433) (leaf 4276585))) (.fork (leaf 4309353) (.fork (leaf 4227437) (leaf 4243821))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211055) (leaf 4260207)) (.fork (leaf 4309359) (.fork (leaf 4227441) (leaf 4260209)))) (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4358513) (.fork (leaf 4227445) (leaf 4243829))))) (.fork (.fork (.fork (leaf 4211063) (leaf 4260215)) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987)))) (.fork (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453))) (.fork (leaf 4243837) (.fork (leaf 4325757) (leaf 4211071)))))) (.fork (.fork (.fork (.fork (leaf 4260223) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183)))) (.fork (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4530727))) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424069))))) (.fork (.fork (.fork (leaf 4440453) (leaf 4473221)) (.fork (leaf 4407687) (.fork (leaf 4456839) (leaf 4473223)))) (.fork (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4456847))) (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4407703))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456855) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4522393) (leaf 4538777)))) (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4538779) (leaf 4424093))))) (.fork (.fork (.fork (leaf 4440477) (leaf 4489629)) (.fork (leaf 4522397) (.fork (leaf 4456863) (leaf 4456865)))) (.fork (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4407719))) (.fork (leaf 4456871) (.fork (leaf 4424105) (leaf 4456873)))))) (.fork (.fork (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4555177) (.fork (leaf 4407723) (leaf 4489643)))) (.fork (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645))) (.fork (leaf 4506029) (.fork (leaf 4407727) (leaf 4456879))))) (.fork (.fork (.fork (leaf 4489647) (leaf 4407731)) (.fork (leaf 4473267) (.fork (leaf 4424117) (leaf 4440501)))) (.fork (.fork (leaf 4473269) (.fork (leaf 4522421) (leaf 4555189))) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (.fork (leaf 4424133) (leaf 4506053)))) (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4407755))))) (.fork (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4424145)))) (.fork (.fork (leaf 4489681) (.fork (leaf 4424149) (leaf 4440533))) (.fork (leaf 4538837) (.fork (leaf 4407767) (leaf 4456919)))))) (.fork (.fork (.fork (.fork (leaf 4473303) (leaf 4538839)) (.fork (leaf 4424157) (.fork (leaf 4407779) (leaf 4440547)))) (.fork (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4424165))) (.fork (leaf 4440549) (.fork (leaf 4473317) (leaf 4407783))))) (.fork (.fork (.fork (leaf 4456935) (leaf 4473319)) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4456943)))) (.fork (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440571) (leaf 4489723)) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573)))) (.fork (.fork (leaf 4407807) (leaf 4456959)) (.fork (leaf 4489727) (.fork (leaf 1204235) (leaf 1138707))))) (.fork (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723)))) (.fork (.fork (leaf 1335435) (.fork (leaf 11543863340) (leaf 11678081070))) (.fork (leaf 12080734260) (.fork (leaf 12214951990) (leaf 483339)))))) (.fork (.fork (.fork (.fork (leaf 1531915) (leaf 1138747)) (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451)))) (.fork (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635))) (.fork (leaf 13422911560) (.fork (leaf 13691347020) (leaf 13825564750))))) (.fork (.fork (.fork (leaf 745483) (leaf 1794059)) (.fork (leaf 1138779) (.fork (leaf 1794187) (leaf 1925131)))) (.fork (.fork (leaf 1925259) (.fork (leaf 942091) (leaf 1990667))) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 10200743955))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10201751576) (leaf 286739)) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443)))) (.fork (.fork (leaf 11543085075) (.fork (leaf 11543928876) (leaf 11678146606))) (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635))))) (.fork (.fork (.fork (leaf 12215017526) (leaf 483347)) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051)))) (.fork (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291))) (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096)))))) (.fork (.fork (.fork (.fork (leaf 13690830867) (leaf 13691412556)) (.fork (leaf 13825064979) (.fork (leaf 13825630286) (leaf 745491)))) (.fork (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 1794195))) (.fork (leaf 1925139) (.fork (leaf 1925267) (leaf 942099))))) (.fork (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (.fork (leaf 10200834072) (leaf 10939990040)))) (.fork (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 10201030680))) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 109961363914776) (leaf 112160387203096)) (.fork (leaf 113259898847256) (.fork (leaf 10201292824) (leaf 14698086424)))) (.fork (.fork (leaf 15771828248) (leaf 10201489432)) (.fork (leaf 16308699160) (.fork (leaf 11543085091) (leaf 11544059948))))) (.fork (.fork (.fork (leaf 11677319203) (leaf 11678277678)) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651)))) (.fork (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939))) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475)))))) (.fork (.fork (.fork (.fork (leaf 1335363) (leaf 13422362659)) (.fork (leaf 13423108168) (.fork (leaf 13691543628) (leaf 13825064995)))) (.fork (.fork (leaf 13825761358) (.fork (leaf 745507) (leaf 1794083))) (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 1925155))))) (.fork (.fork (.fork (leaf 1925283) (leaf 942115)) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819)))) (.fork (.fork (leaf 95669054717996) (.fork (leaf 11543207980) (leaf 12550766636))) (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 109962706092076))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112161729380396) (leaf 113261241024556)) (.fork (leaf 14698250284) (.fork (leaf 15771992108) (leaf 11543666732)))) (.fork (.fork (leaf 16308863020) (leaf 98967723868206)) (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246))))) (.fork (.fork (.fork (leaf 13087653934) (leaf 109962840309806)) (.fork (leaf 112161863598126) (.fork (leaf 113261375242286) (leaf 14698266670)))) (.fork (.fork (leaf 15772008494) (.fork (leaf 11677884462) (leaf 16308879406))) (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180)))))) (.fork (.fork (.fork (.fork (leaf 12080144436) (leaf 13087703092)) (.fork (leaf 109963242962996) (.fork (leaf 112162266251316) (leaf 113261777895476)))) (.fork (.fork (leaf 14698315828) (.fork (leaf 15772057652) (leaf 12080537652))) (.fork (leaf 16308928564) (.fork (leaf 12214296630) (leaf 12550848566))))) (.fork (.fork (.fork (leaf 12214362166) (leaf 13087719478)) (.fork (leaf 109963377180726) (.fork (leaf 112162400469046) (leaf 113261912113206)))) (.fork (.fork (leaf 14698332214) (.fork (leaf 15772074038) (leaf 12214755382))) (.fork (leaf 16308944950) (.fork (leaf 548923) (leaf 1597499)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1531971) (leaf 1597627)) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13691740236)))) (.fork (.fork (leaf 13825957966) (leaf 1794107)) (.fork (leaf 1531995) (.fork (leaf 1925179) (leaf 1925307))))) (.fork (.fork (.fork (leaf 942139) (leaf 1990715)) (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 13422362691)))) (.fork (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772))) (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 745539)))))) (.fork (.fork (.fork (.fork (leaf 1794115) (leaf 1597531)) (.fork (leaf 1794243) (.fork (leaf 1925187) (leaf 1925315)))) (.fork (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851))) (.fork (leaf 112163608428616) (.fork (leaf 113263120072776) (leaf 13422518344))))) (.fork (.fork (.fork (leaf 14698479688) (leaf 15772221512)) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 14698512460)))) (.fork (.fork (leaf 15772254284) (.fork (leaf 13691150412) (leaf 16309125196))) (.fork (leaf 14698528846) (.fork (leaf 15772270670) (leaf 13825368142))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16309141582) (leaf 1925211)) (.fork (leaf 1925339) (.fork (leaf 942171) (leaf 1990747)))) (.fork (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 1925235))) (.fork (leaf 1275125763) (.fork (leaf 9329221763) (leaf 9329238147))))) (.fork (.fork (.fork (leaf 13087432835) (leaf 13087563907)) (.fork (leaf 81922811273347) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791)))) (.fork (.fork (leaf 40134925950983) (.fork (leaf 40134925950981) (leaf 118482109776547054372307076))) (.fork (leaf 23641312026627) (.fork (leaf 28039358603267) (leaf 83417800140907063963435012)))))) (.fork (.fork (.fork (.fork (leaf 84023517438318590189256710) (leaf 100615985488007)) (.fork (leaf 3959660571) (.fork (leaf 1812094987) (leaf 3959644171)))) (.fork (.fork (leaf 6107389979) (.fork (leaf 88521357615255) (leaf 21442960056323))) (.fork (leaf 55528357437477) (.fork (leaf 55528894308389) (leaf 55528088969221))))) (.fork (.fork (.fork (leaf 99517413499013) (leaf 126945623549545180858433668)) (.fork (leaf 126945623585573977877397636) (.fork (leaf 56628003282983) (leaf 56627600613383)))) (.fork (.fork (leaf 100617059360903) (.fork (leaf 127005875364007) (leaf 127005338427527))) (.fork (leaf 127005875298439) (.fork (leaf 127550160255335989672951942) (leaf 57727112241189))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57728185999369) (leaf 33538124849165)) (.fork (leaf 59926403915789) (.fork (leaf 34637770711055) (leaf 131403384938639)))) (.fork (.fork (leaf 62126769446953) (leaf 131177380490088539141456018)) (.fork (leaf 1482805) (.fork (leaf 33538661834789) (leaf 34638307680295))))) (.fork (.fork (.fork (leaf 34638307680279) (leaf 106115288703129)) (.fork (leaf 67623924949019) (.fork (leaf 140200686117023) (leaf 4362592289)))) (.fork (.fork (leaf 4362575905) (.fork (leaf 17248559293) (leaf 12953526433))) (.fork (leaf 42336097181701) (.fork (leaf 55530236715013) (leaf 97926681079912863791333380)))))) (.fork (.fork (.fork (.fork (leaf 98531217821735768226848834) (leaf 127008023044231)) (.fork (leaf 110514274869385) (.fork (leaf 128106595147913) (leaf 128107132035209)))) (.fork (.fork (leaf 138430640403999518663131274) (.fork (leaf 139639123456720932223631502) (leaf 139639713815582235803861134))) (.fork (leaf 139639713815582235803828366) (.fork (leaf 102158438020456222074355730) (leaf 102762974726248130400632900))))) (.fork (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)) (.fork (leaf 102762974726246480931749908) (.fork (leaf 121510330785941) (leaf 134705007206597)))) (.fork (.fork (leaf 119311441764505) (.fork (leaf 140202699579551) (leaf 106390194929471084095537184))) (.fork (leaf 15772459235) (.fork (leaf 15504007331) (leaf 64328209031205))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55531981545509) (leaf 130307766132963)) (.fork (leaf 134705812644067) (.fork (leaf 128108474425509) (leaf 57731273482311)))) (.fork (.fork (leaf 56631493189671) (leaf 131407277777123)) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 147497805479605312215908520))))) (.fork (.fork (.fork (leaf 141303956283625) (leaf 8389615707)) (.fork (leaf 8389615675) (.fork (leaf 8523833435) (leaf 4210951)))) (.fork (.fork (leaf 4292879) (.fork (leaf 4309263) (leaf 4276501))) (.fork (leaf 4260127) (.fork (leaf 4276517) (leaf 4276519)))))) (.fork (.fork (.fork (.fork (leaf 4358441) (leaf 4309291)) (.fork (leaf 4276531) (.fork (leaf 4276535) (leaf 4260169)))) (.fork (.fork (leaf 4342089) (.fork (leaf 4243787) (leaf 4211027))) (.fork (leaf 4276563) (.fork (leaf 4243797) (leaf 4276565))))) (.fork (.fork (.fork (leaf 4292959) (leaf 4505987)) (.fork (leaf 4456841) (.fork (leaf 4505993) (leaf 4407711)))) (.fork (.fork (leaf 4506027) (.fork (leaf 4555181) (leaf 4522419))) (.fork (leaf 4555191) (.fork (leaf 4489675) (leaf 4489677)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4538829) (leaf 4473301)) (.fork (leaf 4506083) (.fork (leaf 4424169) (leaf 4506089)))) (.fork (.fork (leaf 4522491) (leaf 4489725)) (.fork (leaf 4522493) (.fork (leaf 11274616843) (leaf 11275427880))))) (.fork (.fork (.fork (leaf 12080021515) (leaf 12214255627)) (.fork (leaf 13690830859) (.fork (leaf 13825064971) (leaf 11274616851)))) (.fork (.fork (leaf 11275493416) (.fork (leaf 92369177608216) (leaf 98966247473176))) (.fork (leaf 100065759117336) (.fork (leaf 11274616867) (leaf 11275624488)))))) (.fork (.fork (.fork (.fork (leaf 94569274638376) (leaf 95668786282536)) (.fork (leaf 98967321215016) (.fork (leaf 100066832859176) (leaf 11274772520)))) (.fork (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776))) (.fork (leaf 109962437656616) (.fork (leaf 112161460944936) (leaf 113260972589096))))) (.fork (.fork (.fork (leaf 11275034664) (leaf 14698217512)) (.fork (leaf 15771959336) (.fork (leaf 11275231272) (leaf 16308830248)))) (.fork (.fork (leaf 98967589650476) (.fork (leaf 100067101294636) (leaf 12080341044))) (.fork (leaf 12214558774) (.fork (leaf 13690830907) (leaf 942147))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13690953804) (leaf 13825171534)) (.fork (leaf 77524764762243) (.fork (leaf 120294539230241169366663302) (leaf 88520954912905)))) (.fork (.fork (leaf 87421577519247) (.fork (leaf 128104447402149) (leaf 99517816152213))) (.fork (leaf 134702322573477) (.fork (leaf 135801968418967) (leaf 106115288719529))))) (.fork (.fork (.fork (leaf 100344827939109294114897932) (leaf 139104664461525)) (.fork (leaf 139104664330421) (.fork (leaf 134705544077493) (leaf 140204310323415)))) (.fork (.fork (leaf 140204310192311) (.fork (leaf 135805189939383) (leaf 4522395))) (.fork (leaf 4506085) (.fork (leaf 16643981323) (leaf 16644137080)))))) (.fork (.fork (.fork (.fork (leaf 16643981331) (leaf 16644202616)) (.fork (leaf 136349643374616) (.fork (leaf 16643981347) (leaf 16644333688)))) (.fork (.fork (leaf 136350717116456) (.fork (leaf 136350985551916) (leaf 136351119769646))) (.fork (leaf 136351522422836) (.fork (leaf 136351656640566) (leaf 16643981371))))) (.fork (.fork (.fork (leaf 16644530296) (leaf 16643981379)) (.fork (leaf 16644595832) (.fork (leaf 136352864600136) (leaf 136353133035596)))) (.fork (.fork (leaf 136353267253326) (.fork (leaf 16643981403) (leaf 16644792440))) (.fork (leaf 16644923512) (.fork (leaf 16643981427) (leaf 16644989048))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [9, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 23] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [17, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [23, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 43, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 27 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 29 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 15 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 39 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 2 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 18, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [57, 63, 51] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 3 (by decide))), (sz.lift (by decide) (m.bitC 9 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), (sz.lift (by decide) (m.bitC 18 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 46 0 2 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 3 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 3 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 11 1 [9, 15, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 3 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed34Bank.Shared0


namespace Packed34Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed34Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x69b029b404da1c6c0c6d811b021b400da1fac0fadc0f58375a0bad01d60ed6c1b580b5a09ac01ade1eac0ead035686ab02ab602ac1cad06560256e08ac00ad0f9683cb01cb61b2c0b2d01960e96f834b014b4125a012c1e2d838b018b4145a022c1c2dc1858085a082d00160fe6c1f980f9a1bcc0bcde03cc1dcd06e681730273601cc1ecd07660366e1acc0acd016687330333604cc08cd00660fa6fc1e980e9a1b4d05a601a6c3a981a9a054d04a600a6e1e4c0e4d03268293009361c4c0c4d02260426f00260fc683e340f18371b05c601c687630363702c604c6806343d181d1b03460d4682a300a37c3918191a048d04460046c3e181e1a070c1b0dc1618061a1d0d06860286c1218021a1e0c0e0de060c0a0d0106870303036040c080d00060ffae0ff407f50dfa82fd00fd61df40df502fa04fafe01f41ef5077a81bd06bd60af402f50e7a833d013d7047a007a87dd41ee80eeb0dba05ba80dd075d7835d015d412ea01741e75839d019d434e814eb809d071d418ea04740875801d07ed41f680f6be1bb40bb501da876d036d605b409b500da0f5ae0eb406b50d5a82ad00ad61cb40cb5025a045af005a0f9a83cd40e68366b059a019a874d034d7029a049a804d43c681c6b031a051a808d070d7e0c340435041a800d07f560fd407d50dea82f500f570eea06ea8175413a803ab0f6a076a81b506b5782b500b5439aa0cd404d58235003543ea81eab81d506d5416aa03541d5583550155412a802abe1e540e55032a8295009561c540c55022a042ae00541f9507ca81e506e560b9403950eca06caf02ca04ca806543d281d2b034a0d4a82a500a570e4a064a812541128012b0f8a078a81c506c57f82c500c543a2a0d1405158245004543c2a0e140615c1428042a1c15060a020ac1028002a1fe40fe5e07e41be505f280f9077960de405e504f200f2e1ee40ee5037286b902b9602e41ce506720272f8239003943eca0f64076586d902d9406ca1d640d65c0ac812ca01650f320732c0cc814ca02641c65e0c6404650432801907e960fa407a50dd205d2e03a41da506d281690269601a41ea507520352fc3548154a02a50e520652c0948114a00a50f920792e07241b25059280c9074960d24052504920092f0f120712818941448044b0e12061281090209700120fe283f140f88378b05e201e2877103717c0b88138a01c50f620762c0d88358a0ac402c5c3988198a04c504620062c3e881e8a07441b45e0b4403450ea2835101516094401450f220722e06440a4501228711031160444084500220fc2fe0f8407850dc282e100e161d840d8502c28261006170f42074281a143508150b01420e428321012178221002143e0a0f04070586c102c1406083a0b834101414120a01041e058381018141408040be1c040c0502028201000161ff80ff903fc0dfce0bf803f90efc837e017e609f801f90f7c077cf037c0d7c82be405f039f3067c027c823e003e70fbc07bc81de436f016f301bc0ebc835e015e7e097801790f3c839e019e61a780a79013c871e031e7023c043c801e43f701f7303dc0ddc82ee00ee7876e036e40b7209b801b987ae03ae40d70357382ae00ae439720cb804b9822e002e43e701e73e07381b39059c80ce074e60d380539049c009ce1e380e39031c828e008e61c380c39021c041cf001c0fec83f640fb037b305ec01ec87760376702ec04ec807643db01db3036c0d6c82b600b67fc39b019b204d9046c006cc3eb01eb207590dac05ace03581d5906ac81560256601581e59072c032cf052c012c8716418b008b3042c002c87e603e6703cc0dcc82e6407303b3306cc02cc826600667c3d301d3206990d4c054cc053039320c99024c044ce00981f19078c81c606c660b1803190e8c068cf028c048c804643c301c33030c050c808607067060c020c8206400303fd307f403f486fa02fa7e03e81de906f4817a027a601e81ee9077481ba06ba705740174873a419d009d30474007487da03da781da06da416d203681d69835a015a412d002d3879a039a40cd20a680269871a031a408d010d3e00681fa907d481ea06ea60ba803a90ed406d4e05a809a900d487aa03aa606a81aa905540154f0e540654812a4115001530f94079481ca06ca705940194874a41a500a5304940094878a038a7f03140514808a43850185302140414800a43f901f9381f206f24179203c81dc983720172413900393c3d901d9206c90d640564c059039920cc804c9c119001921f4907a403a4c3690169203481d49f06a402a48252402903c93072403248292009270e24062481124109000930fc407c481e206e2782e200e243b120d8805898262006243d101d1381a206a24151202881c8983220122411100113f0f84078481c243610161301840e84834240a1012138042078241c1206080a0980820702418100813c101000121ff107f803f8c37e017e203f01df1c1be00be209f100f80f78c1de00de21af00af1f01780e78833c409e011e300780fb883dc01dc70db805b880dc43ae01ae302b804b8805c079c7839c019c434e20a700271871c031c408e010e3801c07ec41f6207b01bb182ec00ec43b601b63fc0b60136201b10f580758c0d6035620ab101580e58e0cb004b10458802c07cc60f3007310d980598f01980e98834c40a60126300980f18838c018c705180118870c4186008630418001887f403f47c0fa037a20bd101e80ee8c1ba00ba209d100e80f68e0ed006d10d6882b400b461cd00cd102680468f00680fa883d440ea036a305a801a887540354702a804a8805443ca01ca303280528809407147e0c5004510428801407e460f9007910dc882e400e470ec806c881644132003230f48074881a406a4782a400a4439220c9004918224002443e201e2381c406c44162203101d1183440144412200223e1e100e1103088284008461c100c1102080408e00101fe107f081f806f860be003e10ef006f0f02f004f0807843dc01dc303700d7082b800b870e7006708138411c001c30fb007b081d806d87f05b001b0875841ac00ac304b000b0879841cc00cc382980098438c20c6004618218001843f401f43c0f4037420ba101d00ed0c1b400b4209a001a1c3d401d4206a10d500550c054039420ca004a1f0450005087c841e400e430d90059080c807487069002908248402403c430710031082880088787080308408420820002187f003f040f80378382f000f043b820dc005c18270007043d801d83f03600d6082b0405803983066002608230401803e8383d001d0436820b4003418750035040a801283c02803c820e4103200520c048038820c400441c108000821f8107c003c0c3700170203801d81f06c002c08260403003d030740034086a002a0701400e40832040900110300400f8083c001c0786c002c0406021d000d0181400240402003c03838001804140202001c0183000100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3da9848483a34103935a9851d825ea4b530801058e8392414921fb106f882e025d530c87051d8381a4d5308e705294eaa6159a3b2904d64caa610760a269154c5fac1ae60e1b11888bf2249530a491c54c23cc191528a9840085fac18360d730579825cc141637489d94c8f84144d2b298bf58306c1ae60af3070d87d6c14b635909c94c292415d2083c9894c7d0c6c512129850582bcc18363c489b14c2fd41b3a0ecc9d14c380c17092a29860082de41af21759069c82d0268530b710fa4490a62ec20a1910e44a0a64d121fd49814c300416220e1105a04bf26147a081b060d823cc15e61f4b052d8b7227b9308e907144b72613720db904b18398c160609fd06de48726180209110b8882d043fb6083b04e38209c6892179104988282c15e60c1b05fa830f4123a1f43158885d326e930e3104988274410a20b8099a4c2b7413a523498705899227a93080104648386c1a36171b06b9823cc3de61ff306c585bcc4c930e3104988214414a22a109124c8c446b213c49858e830f2589308871ff04d12617ea1f2c9224c30042e920e7b06bd820ec1a761fdb0bc38351c1a0e0bc705a085d0455122e8905d685eb43f5a0d7f063f87fd41d993e89843a8254a5d1327111144831fa4d13090504da8281255130e4506a288fc2451337f11404829bc6a1208010fea828f41b06178306de87d141c36171b04f7835cc3de60a190ff985bcc64113509850c820043faa1f4504f78b0243f360e5b06b987bcc12e60e0b1904c2e041ba20ce107184b02612c60e630be18208c78e12809846287f5260130d730ff9824c27fe30a0b17f8cbf84187937f19d98824d4186a0a3516f888fc614de3df186ac82de25be33fb11f784d7c63fe60e0b06b987bcc3eb60e5b1ac84fbc6100239710fcd8216c1ae6177304b982f2c1c361f5b04ed82e041af20b791b3887b642eb209ef0b8f8c2c4147a0d53055183a8c1b7a09d30be18278c1165397184b18398c2f8608231e38827bc6ce30d7905bc828e42eb2085f0bb285c7a78e30a3d06a982a8c1d46387186de8274c1a3608f3066d4fec610020a3d06c185e0c1b7a0d7905bc8386c1236171b0f6c82e642eb20d730bb987bcc2e3e1ff3076585fac3f3617cb0b7985d941702085f051c827bc41620c631858c3744170920b18bfc8298c110a0e310fc6830f276630a3d05bc82e642eb20d5906bc85c7c1d8a0a6f0f6c832544ba20d830bc1836f41c360d1b06b9823cc1d960eab0bf587e6c1b160acb066d8f744166a3bd10bfc8298c3e0a1f789de8c354c104609d30fd987f727ba308c90ff4820641c5125d184648b3443fd2081907148fb461d160d8b0bc5835cc11e61ef30fcd8346c2db635909668c2004147a0d531b48835cc12e60e8b066587f2c1c361f1b0fad82e046b22085b052d85dcc15e609cb051582eac166a095517c88f1442f86082306de8274c161a17b30b814f14611922fc10ffc87de41aaa1f550562838a43f520bc497c8c354c16260db307328274c10be082306aa87de45f813591851e8354c12c60e630be18208c7d230dbd06518274a6d2308c906a983aac2fd61f9b059a8258c1cc617b304118274c11b617730fee837ac5e2309e90b6e4dc462dba1fdc9388c3034199a2b118f86823fa66230d73075548c46147a0b8316304b4463faa0b7904bc87d143e7129118bb9833aa622317eb0ff5835cc2ee60b6b06758273414592a118714827441701221196d08386a78230d730bb983a2c16d60ceb07148c046139a20118728820b27fc32be10fea4bf8615e60c1a9bf0c23cc103527e1855c822841b712be1852a8381267c308751c3048f86107609c69ef0cdb8452420953070985fba73c31f7106904a78612e60b8098f0c5d2416c20e7b041d82aea6dc30b5314908254c1ca61fe30549834ca79c317491670c39ec16f6083b0b9d8279c3dce2aa09070c2004147a17d905ec836f417022b618b8d87bcc2de52361849d82f9c52412d61871e82cec62c2173b0fd382df262c30b530fed838ec4342083b049d82a4c11ce0be7069987f8c12a52c618fc1836f268c31f491230c7dc41681386186c98394a50c30cc90ba487d241812097105d44de8614120ba893d0c35cc3f353ba1868483a742e9133a1857082f8417013da1849d82a1a5b430d730bf54d6862e760b3a92d0c7d642eb229a185be8c6862e720b4090d0c7f6c1c76083b049d8239c17ce2aa194908394a65430b7d07308369c538217489a50ca48412a524a184e6830b271430a3d05e58386c1b7a0c030701826126e430e1b048d8ec861ae617730bf5837ac7a4316dd041e4b4862dc217e105c049486166a0af305d54a4863faa0b530739829cc1a652e218fcd8258a6c4317590fac8b0827443093b0bd34a88618020e3d06ac82d6458430b411a10c2df448430b3b0b9d87e9a5043083b06d34c0861ae60e1a9010c281c1af13fc1841d8281a5f8317f904b18272c2ee6085a95e0c33243faa177b04c382ea417aa178492e0c24242e9139c186d38a70610760e7a98e0c2a8c1cc609850fcd835cc179526c1841d85dea758317491560c2024175132c18b9c82df245830e3d0ba18250c16f934c18731828f4129a0e4d0f7a883061a060dbc9fa0c38e41af12f41841d87f6a6e8308c906a9831743fb92b418664838f4182a1fb706678257c15be0bdf072182d0c16fa0da70bd3820ec12760e7b047d8c9062e921f49050482dc4175134418464828f41aa60e6304b18ae043dfa0dbd065187f7418ba16dc95c0c28f4149a0d030b864f606147a0dbd058183ae413720ce5072c4c60611920d53056983b4c1c513681846487efc2ebe0e289540c20543fa93281871e8350c14860b7c9640c5eb4184609629240c2d0c1c860b7c9440c35ec61030d3b0683482061c7a1fdb059d820ec2e760a070fd382de416860b7c9e80c2d0417520e3b049d823ea72030801046487b7c197e16ff19004b8061c7a0b53046183b0c180a0a6e9900c2e041c521f731600c23cc1b15340184008232412e60e8b05c082cfc1c51) (ReplayFast.packedGroup 6 0xa3904ac839e246ab0ce71eaac28ec188d2d55873d82dec1076173b04f387b9c42ab292106294f95671d20db8972ac300419921f31045882d241c6d3255871e839ec1af6083b069d8369c1a0e0b7d049c835e240ab0a3906bc4fe5610020b55047289a524f2b0e3d050389f9410760e9314824f65619060b7c96cac38f42ef608fb067d820ec1276173b047385e9c2fce31e4934ac2fc4174a0de9075087f62452b0a3d06de8310c1c360d73044d4e256199a1fd506ee8284c12a60a530739837b411ba2314958acf4541c7933158639834ca462b0a1306764f456140e0b07041d85cec1b4e17c705be8203419993e1584098239c12a5361585bc8baa410093a1584098254a542b0c9306994c8561b4e2ba5041d839cc11ce0e52920ac2d4c2ef60cfb041d85cec11ce17e7139287e4a4fcb0a071c928341a57cb0e3d05a98238c450a0bef0529838e42dce308106bc4c79616fa21e594908f4927dcb0c0117b289194124617f505ac82de441020e070583828ec2e760c270be3822b4199a1f5112744bd9612720e9305468ed961af21fed050388d96107608a69eb2c248c16b20b7917548301272cb0e9305be4a596650a0bc698b2c38f416a609c705e3820ec1a760da704f385b9c16fa3c6586998a48411260e529232c38f416fa3f451d928369a40cb178306c1836f25f4b231115b0895a24f4b322505034ee9649d20ccc95d2c2d4c1b4e17a7041d824ec11ce0be715524e69618020e5310d085b9c1a760d0705bc835e41ab231a09552ca484654b0d3306498394a794b0e3d0bbd823ec504a083b049d8281c2f4e0b7906bc82d64658127258409834ca764b083b071c88082664b09531192c284c16f93d2587498394a5a4b2e2505be4d4962faa0d329292c33f41b793925841d834ec13ce16e715504f89616ba0cb29712c2d6416f136258bf587f724c4b0a5b1d12c2bcc544b0c1b0fee4c89610760d469112c33c42ed13c258751823541b0934258664825fc11be0ba89412c30042ef608fb041d824ec140e0e3b1d824ef161ab20b4095e2c28f41b862b4504b14f7167ba2083c96e2c2ecc107935c585e18ab124b8b1f9b052d835cc15e60e8b060d8f744187936c58fcd835cc66d13ac5908285dea558b178304b14cb161a6a3dd118628398a598b0b6b04e68a312498b170907324e3161ae61f0a9462cf914187930c593d083a2a418b2da1041e4fd161c7a2a2105be82de47f820da695a2c23f41165334586a98332c17961f5b0bbc8274c1d46098494a2c3a8c13a5314584e6835cc16d53e45851e85fac3fd60d730bb98386c19d60dbd05e1828b2588b0b7906bc824e454413845871d82cec1276173b1ac24fe1618761fed1bc2c28ec194d27858fed838ec1676083b049d85cec11ce358585f387e9c5309398599348386a530b0e3d05a98868452420e9306498254c750b0b7d1542c7f8c1a653285869d85b9a450b0c01071e82d4c11c60ce304b78294c11ce16e7041d834ec3fb60d071d82cf7c416812b05841d824ec140e0e3b0bd382de44a0b0b41046c82df2520b0da705be4c4167f820b789082c20ec11cd3e05851d8339a5c0b1fd50fa282314155d3a0586008ffe41c0a0b410443838e41076098704224e01614760c869402c20b414d20d6d04fa4ffe63faa1fdb061d820ec1476088706c3838142e6a0c4496fcc2bcc1bb535f98501821ca4bf31fd5051c83b541af221790fc24fbe62f8209f4977cc2004147a0d830bc1836f41c36171b06b987bcc3fe616f30518838c43e8220f9867082e027ef31fc304e94bde63eb60cdb06b9823cc3fe61f731b34838c27af30d950bfc4b5e656d20e309abcc5e2c1c512579851e8318c116608fd0621485e67f8209869f3cc90a478d2179113d48ed6444f20b8e993cccf64126122798600833243faa0e9d195c829bc3ea208d116dc838641752177b047d820ec127609c7071d896e416812db9965c8e6e44b730e8d1e5c4e6e618020cc905a087f6c1c76083b049d839ec11f62ab99bd085d2265730af9139c48ae6198a0da49e5cc2fd43e992cb9860083324138e0bc7041d834ec3fb6177b06bd8eb0416812739866487f54727229d907348386419a20ba91360836ea72730c01066487f543fea0a210ba88f0e41c320ba90bbd820ec138e38389e1cc7d241af60d3b05e38e0e656221f4c941cc25cc3ee616f306b9823cc3de61f9b066d85c6c6b2133d98b90828c247b3080104b987d6c170235910b9089da253b30bf505ce8eb641476097b06e38ab643e993ad991748332255b30c01066485d243e92096104b482d0419a21fdb041d836ea41b30e6106bc4fd661d9a1f4905e389d661a760d7a9dacc306466b12b598b9d85f1a66b33c991e2c829bc3ea20c010fea823143e86312904e385f1c1076173b0fed82c1c16820d7905308efa278b30af9142c8fba412623d491af84a16618021fd50bc08388412623d490ff98382c1ae61ef30fad8396c6b2209831b1483674138e0bc70be3820ec1a76173b040385b9c160e2d1119f082de279330cc90f7087d846cd209730fb985bcc1ae608f30f7987fcc3f1617eb0fcd8336c2e360a3107688d0643ea2175105378d6441306362904e3820ec2ef60ba90fb48e404187a099506c4829a268330c010fea8c7a414de08c50fa18d8a477d209c717a082d0277d30c010fa18d8a41b3a17c70b9d82c1c1af20d611d54823fa63d30af91ac88fba6130636e89774c2c7454d136e9866482fd46c520dc7051d88ba617760c27066882da4165924e9874682d0271d333a104004a3a658020d1a9874c7d04170120e9855183a8c1b7a0dc304e949da614620e5b15b4c7bcc1c15336984648354c1d161f5b19a4838a24ad30801047082784170131698613828ec1b8d3e69956082d025cd3083b04134d9a610021ee10fb082e0254d309731934c35cc44d317eb061e4f1a617ea1f2d0613828ec1b8e31289434c386412320ba89034c30042e921f4904b0891824f531fe50fea4eea6176609d295d4c38a417620e4891d4c29441261)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb4b075583a6c3f360db9059a8258c13f20a229241cfc0c68060ae904d1898941cc53f0385aa826925e070c01066487d242e921f7105b88282412123d009681c300419920da70bd387e9c1076093b0b9d839ec11f60b3b0fa485d24141209091e01ccbf417512c03841c83a12680709d907524900e18020cc9071e8ee3440fa1f490ba487dc416e20b4104048b9f267fb0e3d073d82dec1076173b06d38279c3dce292107298db845dfb099305be4dbf63e92174904848a3f465fb097105a048bf61d163b2104c54b3f61a120d931e70493f61c260b7c9c7ec39541a6528fd8600833241412090905d48cdf41681277d87628399276fb17eb14b68306a66fb177b067d8b6541076173b05068acd272fb08c91d6e89574141636dd059a4b9f61752177b047d833ec1076093b0b9d8239c2f4e17e7123eca48412a60a1304098f6f240fb0e3d073d82dec516a083b0b9d8284c10260da71edecbe3416f92dbd84d18298a6b7b0db904dc8398c10b209a306ec82e027d7b080104648eb744aba1ff304058302c14160e0b06b985dcc11e60af30f79825cc1b361f2b0fa58306c1cb60db904dc87f741cc609e904d182cd44a7b0dd918f64e4f6647a1fdd0b6e884f613d60beb06b982bcc16961f9b0bcd880f2647b17eb040d8306c1ae608f305798366c3e960a5b101ec26e41cc60c8504d14df761ae617730bf5837ac6e2133dd86118b2043f36085b06b985dcc1d160b6b06758c604139a0d5105164db7615e609e915124eb76100208c919c6838c43dd209d11a6ec7f74170217eb146ec35cc12e530dd871e82dc43e920e7b05bd8d6d41076173b05098204c1b4e0b7d1fda8be324abb08c905d585eac15e61ef305058286c6cbb0e31132ec7ba43fb93a5d84008300419920eb10fb882dc4104a0ba91e06823ec1702093b0590838ec1681379d84008262c1b160b8b0bb9823cc15e60b9b0fb987dac134609cd06ec82e043f8209c104164da762ee60b72934ec200412e60e8b05b58c604139a0e5104988202c18160a0b0bb9823cc15e60e4b067587d2c1756082d06dc82cd43f820a951ff64d4761ae6251d84f585b72723b1773148ec37ac2db9311d847d824ec1c7617a7186a8fed479493a1d840085fac18360d7305798312c14160de9051887c8461d1301d86f4835cc18953fed840082e041cb23a6c93f6c317c77db08f10489834241b262f749ef6c23c412262ef51ada8c3543e9129ed854a82cd263db3c0d05c0487b6166a331104b94bbb613560bab1376c5dcc15e6099b052d8288c12c53ced840d8306c143608f3057987bcc3e960a5b0bd5836e412c609f9059a4edb6174e17a7051d824ec1b0e1f07047c87e124adb0dc50bca4e5b61b420b8094b6c35cc15e60e8b05058c6041ca209309336c2d8416813a6d93f08200254db0d7307454c9b63e9217490bb88b1b612120b409a36c81941479246d861e8e1b66fc20c8a9436c21241c9208e50ff84feb619260c7297d6c5dec5b2a083b04068271c164e09a704738e2525b5b08e5040082324147a1f19064c87d3c185e0e2905aa82fc415493aad86b98d002555b1fd5076a828e418022df506c98e3541cf2082105a087c242f420d65052285d1c765b093b05c34acb63faa0d9304ea85c241ac92d2d860087f541c7a1f4505bc835e412720e3912824b8b63faa0da715d2820ec1ce63e149916c30341681222d91b28271a785b0cc90fea82ad41baa09d5120a82ea2605b09f5050087fc27f9b16f104524bf36539a21051bea49f3617b217f106d24af3610020c010f6c821841b4a0b410bf885d04170129cd871e8294c1ca6081305098a484574a0de705be828ec151a34cc9e66c2d54599b0bf104d24d33612ce0e829266c30042e22091105a04c33618020e7b06bd8c95410760d3b040687f6c1a0e0bc7066682de41d1a08d905a04e536140e0d07041d834ec2ef60d7b12268d0a417513a4d8fed838ec1076093b073d823ec7742244d86648a1a43fa9284d981482cec5d1a3b8c9fc6c7c7410792f8d85a987b9c2fce3c649dc6c7f54471a0e3c99c6c31441261238d8fed82cec63aa21a1041d85cec14e60893047387e9c66492e8d8b9d87e9c6501268d8fea838f4761a0e1905048e5d42e920a130409839ec16f62ba5041d85cec16fa09e70f7388792761b0cc90fea838f46c1a0a1304098b654574a0ba905be8246416e20e93167087d226c1b0cc90fea8e5d418ea0919125a488365dea30d49e06c7e6410b217949a06c5d94192a0b349c06c7f541a120d93076a828e41aca0d4705a3820ec14760a0705d38fed471a92df585038341c4f2a083b069d8284c13ce16e71a504bbd61c7a1fdb071d82cec1076093b0b9d8239c17ce1fa714908fed41ca631d504a98224c46492f7596aa835226eeb1795059a49dd619921fd51fda8ad042f4e0e19048c824ec11f60ba89cbaca2d44b822ab498bac38f416a62fb51fda8d1d4107609e71490834cc192627e51cd28b49268eb0e3d05038239c16f20a5305ac8e5927f6b2481071e4bed616a60da70bd3820ec127608e705f38a484756a0d329adac38f41cf628b5041d82d0c1c8629049f5ace89414152eb593c28c3526d6b0bd906ec82b52756b0c9306294aad618022785145a8d182796b3f4116224b2d63faa08150bc7492d612a63ac505d44a2d61cf60b7b041d85cec13ce1ee71a5049cd64ad20e309d9acd6a4188d2b3584e38239c2fce0ccd149085fb41ca525358be385cec160d293594888216a626b0d530fcd8216c1ae617730fad8276c116609d2991ac5e943dc9223584648354c142a0e15059a490d610021fcd06e0828b2606b083b06498279c1a652fd58618829126fab0e3d06d38399c16fa0a8d074148f563e3a0c5b047987baa6bab0e9505e2497562dda095314eacf8142e4d31d585a987f6c1c76083b049d8239c17ce2ad586998a484742922d584c98b58279ab0d9313f24b3567aaa0e069a6ac364c4fca38d58fea87d1440a930d586008344414220b4097aac5dcc1ab609db0bf1822ca56ab) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe8b06458e3ac3f3a0e369d8dc906c163a0e370fea838f4118a1f11172a899cc1cf60b7b145a85ff41076173b13ca8369c13ce1ee706bc82df452420c8307294906e3faa0e3d0462830f42fd6081b060d835cc11e60af304b983a2c19160a0b052d824c412c6179104e18e3ac1c6e1f11172a899cc1cf6097b145a85ff410760a3b192a85c1c190e3ec29c75c23244b522ba89875c7c4416ed20eb86098ae927ed71ee905d988bf41c51276b868e830f456d717eb040d8306c1ae608f305798386c1ad60a5b1a604c5ae2ffa3d9490b5c20ec108d3e6b84b68972c116e346b0bb08b9547b56378b103e4f1ae16720b7c9635c2fd45ec5346b8400823247a9220ab1ac887d6c19b616db06b9823cc3de61ff30fb985e2c4c913dab8400828f44656207d172a85d843e223d4905bb882ac12c60e6316408d6442f861f5b06de835cc1a061ff30fd5825ac50160a4c9055c200411921f9b072d835cc3de60973074588d2246573fb506d382e9c10760a3b073d8211c168e2e550bb087ee410f20c650692836dc1d6e0c9514158398c581208a31db6832da505708c90fcd8296c1cb60d73057987bcc1d160bab070582cd412620b550528838a24b970b531f6982ddc61162e8b0fbb8fed41b4e0ba70bd3820ec1476093b073d8221c164e0d87065387c1c17ce2e550bb087ee410f2364b072d87bcc1c160e31049883b442f220cf70682820141a460cf906998b92e2f460a449b25c2d4c12c60e6304e18228c1a0a0c05067c8f44c7f1608130bc9834cc3dba0c1c9fc5c7bb41a5a16ec9bc5cfed41b4e0ba7041d828ec1cf6084705a38b9543f7208790632834941b6e1765075b4ba2e179a3c8a9b45c20043f36343306b98378419c229e09e45cfed41b4e083b073d8fecc10f22e549845c38f454e62bf316fa8b8b41cf223d3051d8319c77a635f305be8394c150608e711b28287262170a3d1379824f440160801042d8316c1cb61773047987bcc10d60d6b0705825345017093106e0837d240170a3d07318340c1c9a27f386b58df8418792bf385ac8e7cc107608e707298d7ce1c7a2e2d1cb24e7ce1c7a08a706d382df41d260a1d06c6833da4de708011db987e6c18b60e5b06b9823cc3de6097306b58382c129a0e4d0718824c41b8209a105c04edce12c60e631934828f41aa60e1b0fad836f43dfa0dc304a68274c1ad60bb316d14d9ce1bc220f89339cb95451020b789539c86cc3eed327397f88296a44e70d5304b18398c6b8a1fc316d98328c13a620739b51889a27f670dbb073d8221c15a22e55068285d841386343304b14b6ce147a0d5306de8b18c1c360bb31062486ce147a0e3d103e8b9542ec2343304b18398c6b8a09c30fe18228c78e20cb7131985ee416b23533041d8261c1b4e0a4505be83b4410060e311dc9836f26a670ddd056382c9c134e08e706868254c15da0813046e498ce55a60a3b11e98369c10760dbb044388b4a68670801046487e6c1cb60d730f79825cc1d160e0b18a949f4e19f208049de9c248c1c1a0a130ffe48f4e1c7a0e070673839e44ba7095307298320c464931d3875b8244c3dd93ed39ea98b54c1cf6083b06d388b0255a70bbb064388b4e15a20d049e69c38f43e222e55073d835ec10760d3b04538369c1a0e0b7906bc82d6416fa0c830541828727aa7207d16a9c7c445ca9355385e187f0c7d21395384b18a4d41859315384988a94c1c613e538400823245f4a273504988a94e671a0e5115084894e2ef608fb067d820ec1276173b047385e9c2fce36929fc9c31fc5f273e790636823fa4f2709311dc9c386c1ae61ff299c9c300419921fd506a087cc411620815103e8352263270a3d041f8da0451d20dbc9b49c7f541c7a0815123e4aa4e3faa0815120148a4e152a0e289e49c38f465020ccd04a98394c1426088305be4824e3faa0a5505b888c4a6e270d5304e98288c3eb60d73074d48c4e2eba17689e89c5eec1b0e2fd49a89c277417512513841882fa272270e3d05a982b0c11fe0c6d1e344b84e16a609e7060b8cc52742726c112264a84e166a32138fd98eb8a44270d531ee88ff8c68270d5304e98354c176636249809c2bac3e3920138bea831ca7fc7175314d18df8e75c61fdc93f1c7fac4dda0c1a95f1c30f44b8a1feb04b185dcc13360a2292f1c2054509a268d18f1cca042f4e2d03049d823ec489926e392e28258a75c72f1104644ab8e2dba17dc9971c2864187922e38f74838a279c717eb107188aa269c71fd5067785d142f5d28e38fd38d684168120e386b9825cc4ad12f63863683b326ec7083b044349d8e10020b8104b982dcc1ae617730f8585c2c40c52563840083a2c13160d8b06b985dcc11e61f0b0b8582aac3ee636b505c082f0440c52c63851e8e1c41aa5246385248e1b41079286384f38339c42a920638fc4832943fe12fa3840082324166217310fc4828da6747174914308382416812da384798d68e10361fdc92d1c398c73470bb30fee4a68e1aa60dab062d82cd43e6609629b51c35cc3eb526a386a98386c1a360d73047983aac3f360cdb111a8fde412c528a3851e8354c157a0ebd06b182d8c2ec61f63056983b4c106e17df04df82ffc3ffe0d3d0f9e87d4c11a639c310118c6041d16098b06b985dcc169608eb0fcd8ff0c1b7209b907318de744d0520239c9e8ef0a7f870b9b1be14bf0e1a1220429be1c5d2c10b6203c9de1cb70c4d06384311e1c35cc7b8709eb1b884b70e67ba269d07288c022738708c90fb482b2443873ebd17614fb0e19f20e049761c23245586323d1d61c27a43fb92ac39341835cc12e6092b06cd8e60c18be0d0906c98810c77da1f1f162185dcc14561f2b04cd8890c5dda0a23059a8258c74ba0c5b06a4823cc1cf61f4b041d826e42f0e0d470f6c83b1412c922438bcc832542f892c43840085d2c10b635bc9c21c7fac18363ced13764810e3faa0c75065a891342ef61f7b047d820ec1476093b047382d1c3f0e29829cc1c920c1191298386c98399418a6091307624ba0e4d1a368396818fed24d07) (ReplayFast.packedGroup 6 0x308f8fea838f414a632e706098384c10ea2ba505be82ce41cf13d0f8ff58306c5152177305798266c14160a5b0511838c414c60bd104d14e83e187a17eb0ff58206c18360d730bb9823cc15e609730745837cc19160a0b0718824c4580e318114548d81a47ef1fd50ff28bbd25bef39851a364d7de100208c9071482ba4149208490572839c4140217c10b868313255ef1fd51c7b822bc2fbe1fff0bc785f945d6938f784008232410da2b77064082a0419220b571dbbc9e4c68d92b779cbb82c3c131e0a0f0f87828dc656e0c8e9cbbc7f542fca3677069b85edc1bee2eb49b3bcb1dc163208cf06978bad264ef08c90fd4831a418492c7790db89adc182a0ccf072f87b7c2ebe30d51a36838ec1c36093b1f73886841ae60be70ff783aac524222350bb288b54193d21b7859f87efc6e8222111a3649ade456e09cf05e78cade2f062336915bcc3543fb6083b047389cdc18fe3ae6945bc2744671a0b80905bc31a43fba2f37859a8dcde3f6616dc939bc5e0c466e0d5f065f8e112466f08c9177c8d1b41c36091b068d8f5241ae61773047987fcc2fd60e9b0fcd837ac1b160931132e823241aa60e29072887f74400e16dd053185d4c144537d78fc182e0c10860a7f05ab8373c1aee319296ebc38f416a6097d06be8358c11c60ce30feb87fdc181e1f2f05ef83afc1bfe27a9192b821b4168a0a191c6bc232470ae0e7f1a368386c1a36171b0529835cc11e61ef3047387fcc3e160d8b0b79820ec3fb630d50fc785c74768e2ef904988b01c45c52a5786368ee5a64af0a1904368be5c3f1e0b45142b8e15e6f2e24cc942bc39fc2e3a3f96902bcaca418793f9793bd8ea6a5f2f30d51bcbc7f6c107626a89dcbc7c34572f0bf50ba64ce5e2e3a0c3c91cbc33743fb93d97863687c34159935978fea8a85c1c793997860087f541c7a229719738a4841ce609e715d2820ec140e3f46914bc30041c7a08e71ce385b9a492f0c01066487f541d220d9106cb83a5c118a09590fca8d852562f1fd5071e831d43f6a244d0bbd823ec1076093b05038239c2f4e0b7906bc8394c62d60952950bcff9c18ea244d0bbd823ec19f6083b049d85cec11ce17a718934ff9e754e292111938a29c1c7a0e7b04738bc9c12a608fb067d8384c1826093b0b9d85e9c7b793ee7871d88d84464d36e794908f19a4dcf1f11043f4eb9e3ebe27849573c7c441cfd32e784a9883ac44cd3ce7871e82d4c11860cc30561824cc10fa3f9306bf4fd9e18020e3d1c138d59c10761fdb06d38899c2dce0d3b10e34d59e18020a07047382de412a622670bac824943f4e0b490b9d8242416760b409133c9f1c1c793c6785a98394c12a60c930609834ca50cf083b04f38a48240cf0e3d05a98849c7c4e0e1f040f8b40c4f0a26a7073d82dec516a083b0b9d8279c3dce292107298324c1d263a849353cdbf418013aa784f382f9c2fce083b049d85cec1cf60e3b067d8bc9a514f083b0bbd8369c6e8e2f278600833242e921f490bb8835c47cd12327871e87f6c1676083b0b9d8239c3f4e31279f7d8254a424f0b1f1f13c7f541c7a33c7043a8e09c7d8e1fdb059d820ec2e7608e70fd389f1a704f0e3d073d82dec1076173b06d387b9c4f8f0e5304a983a4c49f933c78600838f45d8e3ec7073d835ec738f083b069d8369c438f0d071fa34fb1e64da0c009763c38f43fb60b3b041d85cec1cf60a07047387e9c3e920b790fac8249416fa0e9305294fd1e16f225a106bc4dd1e16f6173b18fd4ed1e1c360d1b06b9823cc2fd60d8b1ee24d51e147a0c031afc4e51e147a1f7d057e85fe2428f0cdf16358237a5c8f1f7105b88b2e24c8f082304594e91e132a0a5105fc4c91e718a0e1a9123cffc412613c47841d834ec3fb60d0715144e11e10463d789423c28f41b7a0a2306018298a5f0f0a3d06a98d61c14c608230fbe8274c1b7a08d51afc4d61e147a0d5306318300c1d460dbd04e9823f41b2a08b29343c232411d20ce91d0e838c2450f080112b48f6041d72248784e0824c2710f0801139a895a455f63ce29f83ce47411b52f078fea85ebc19de0d9f070f8d38c1daa0a390fca82564148a0d051bb18261a620f179d06ce8323a7c0f099d054e8323a6c0f08010464824c41c623d5b160389fec1c512c078400823243f221fa905c082a841091200784648354c17661ee90b6e49fee11d20b5107608212267f73a2105f348fee3faa346b1dbd87e54116d25fb84a687bf412c529fb84898975263f70e3d145a8fbee18260e131ede4dbee3faa0db50fda8976a55f70eb90fb283a8418713cfb8fea82b941d6e1f950fa18f6ea51f70d0307264c3ee1aa61f5b19a28235413a5377b84ac834924ef72b6b1e244edee3faa0e3d06ee8d1ac116e3f3b19dd85e741c6e08e50572836dc1d6e08c504ac83494108e0c47041d828ec1b4e09e705fd8381c118e0ce71490834641cf20a75059c8219416fa0e1304294ceee3faa3ddb1eddc7f541bba0c89047282b941b6e0eb704ac823141a4a08470623820ec147609e705fd8381c118e0ce71490834641cf20e530432829d27e77329b1f4d8d16c63b623db0b8e82ddc6c761fdc9e9dc2c9c2e4e083b051d8279c19ce313b9490884ee1ca6095305098d7ca6c7708c906a9833745fb61f771a198258c1cc61fc305d98274c11b62f790bb987ba452392fdb85fa833dc18da1f0d0ba6888b4103923db8fea8f76e1c6e08c519c98976e3faa0c75065a8f9aa63b71fd50bf58306c1ae60af307458282c14b608c504988258c2f2209c3067b8f56c3eee2b5b071b8866c16ee3393063a832d461152b5b8b8e82ddc3e1a255a9eadc23241ca23add07144956e1c7a0bf5063685d34138e0dc7041d828ec114e0c870b93828741a0a1eed0bfe8d7ca68b708c90fea8ea6c16ee0c3d0bf58206c18360d73047982bcc1d160c8b0505823141c62093110cd8392414921fa91ee44866e79a60e369f4dc24747536089d05bb49a6e1d820b809d4dcc42c6d162272994dc9dac16ee3b1b048e830f42fd6081b06b9823cc12e6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe62bbd0c25cc16e60d730bb987fcc3e160eab0b85837aca74309312e6087ea418d231df1b885b68611920d530f858322c1ae608f304f58302c1b5620b704985c686152a51a1859a8354c6e6e1fdcbf50c200412625cc10fc882a84170156a18400823242fd6081b060d835cc11e60af304b98322c141609312e6087e443f520b81055087e22c9430a370b728be8af143296505295628611ca0ae50bf75228610020a49072482a844d3540a19ed08299afe431f7d053157c86b9820a491c548302aee430801046482cd41d560bab06b982bcc12e60a0b2e60824c411d209d1320082e02da432785126653486138e0bc7041d834ec13ce16e7189d5648611925cc10f748d892e2430c01066487f54143265810fc182e0c10860a7f05ab85d7c107e0c7f05e787efc3ebe0dcf06bb88c441c36091b068d82c6c2e360d730bb9823cc15e61ef304f987fcc12161f0b05a583aac3f5608eb0bf583a6c3f36170b0695837ac2eb60d8b0bb58336c105616f336608323c102a56c1067287d941c3e0d9f1f738cff410da3d491f29824c444a608f11226835243f420c0905a082ea42e8217a905a855b06b58237d70464821b46cb95ac1846482b24a5820c69316054b0685820b34b160c21b4126142c186a98dcdc90815cc18436838c2d98308010fea85b9496820be504f28387c1b3e77411beb836c4152a1f89059a85fc440c60b81042c832e2ee830bf105aa87e24166a09c50bd88838415494b4193c29110490820cdd06a98a84c180208c906a9821a4152a0c6904ca82e543f120e49070f85ebc13a609f1058e82f7417660a6304e68244c13860a23041682bd413ea174105a0831849b0235f3066c87ff410ce0c67041d828ec13ce0ce71b73511066fae25a91dc69c1049083086d0fee5c106180208c906a98337413d20ae9056e82cd43f1209d30b8983a541c3e0cc507388244c7e06174106cf82d041b261fa106309360614a60e1d2ac0c8d9411cd65818fea8abdc10da226f053f82d5c2ebe083f063f82f3c3f7e1f5f06e7835dc4dde23f70ff28b8b45bea20bf2500838c43fe6080b06058282c1c160d730bb9823cc15e61ef307458312c19960bcb06cd8276c19360bab060d8396c6d0251013d8087f729e030b550faa8367c19de0d931b5f5ec0611921fd5051e8354c66d209e9056e82cd43e660d95074a8298c2f5e1779070f8300c118a095904d1839e43db20e84a880c28f4186a0a350472826241b3e0de906c98cda46d7e2bc506778310c18063a28a500c2004119232bf0bc88befcd00236810f74823a413a234dd3200c20041d821f8916d18322ad0030801060087f54147a0e3d06a983a2c13160d8b0bc5835cc2ee608f30f7987c2c185617eb044d87e6c1a560deb0fb985b6c66fe0a89076082e0416420ea106e882d0419de08210fa2839e412720a3905be8367c2efa0c43050182e9464261fdc99bfc200418021fd5051e838f43f120aa105c085d0410a209c105a085ebc10c208c5073c8256416b20e1f05be8200c452a1f7d047e8298c144a0e951a094befe10021fd504728367c1b2636bf067782f441ba2368106c5823cc3ee60b81042885ebc118a369e9b5fc7f543e8a0a39076a8a6ba657f08c9049887fcc14160d73057983a2c1836265d1b40482fe11920d5305648e87c68be1ff304058302c14160d730bb9823cc15e6097305858332c17961fcb0495827ac3eb6084b064582eac5cbe26df0fee8cb7c49be08010fea8354c14d21f8904ca82e54152a0aa10bd78274c1c3e0cc50ff88231412b209b315e6839e263bf08010fc482cd4154217550ff849b7e3fba38df1e6f8cb7e146a0b8905344f37e11920d530fc48937e10d22a129c6fc7f541aa609890544829a4132a0b95054a85ebc2ef209d3070f83314118a09b31e128256419de0e79051c8af341b3d2e5f846487f541aa617910528831a43fba17af04628ba7a68bf0801046487f541aa60e31049885e443f520a51063487e443fba17af04628827c1ae61f0b07558a27c17020b730bb9837ac5d3f2a131b4fc7f5415ca08e5070f8367c3f2a095906c98c23c1cf20a391a574a27e10022def06004827e10020c0106a9825cc125609eb05c085b7416420aa10750837443f6609b305a0833bc10420e79051c8367c11ca0ba49d0fc2004180208c90fea85fac10360c1b06b9823cc15e6097306458282c1c6209310fd4829443f2217af05c0823145bdf0b2105508374416821f8906778208411ca0e79051c8367a4ddf24ef1d77c30f42fd60c1b06b982bcc12e60a0b18b7493be7fe20e3104988bdbc2fd628dd19b74bdbe1192083d0f748973c6d012b6f86c98a6ba66df0801046485fac10360d73047983a2c1916266e98b7c38c41262246d16034b9be140e286704a9499be6d023a6f8474827444d3608489137c20041192178306c185c745f5e0c810540832442fae3b7697d7c20041192228f11978e6bc1d020981059885cc4109232471a364e6be5e5e3d2e94d7c30044fca0e79041082d043f420d6506a382d1c655f083b051d8239c1bce2aa09a57c239c19ce083b051d85c1c190e27d29f97c3a8c2fa12f2f8400828f412ea0d7513f983132665f081b061e48cbe185e21b69e97ce33c4b9e0c3d0bf587fac10360c1b06b985dcc11e60af304b9831ac1c360d0b0645835ac14160e3104988f73c405e1f4f1a36480be100208c907148d7dc11d22463042482b941d820e709ee7c2004539e1f0116034973e64d20e8a9ce7c801c14c529cf846482b24187a3ecf846485fac10360c1b06b9823cc15e60b0b06458282c12621fa914364e33e100208c9051e8ba3c2e3208990fa7834043e023c490bf587fac10360c1b06b985dcc11e60af3058583a2c12560c6b05ad87d6c17b60df304e58322c1ad60a0b0718824c4409e0ac905d88a1b2409f08c906a9838a45b5a1ee90b74823a43e2624630b86828d4189a16f505a88e11c2ff209d30631821ca5d1f08c906a988cdc2f920cd31b908d1b2451f0a3d06a982af41d7a0ad3076985fdc741d) (ReplayFast.packedGroup 6 0xe78a364dc324f593171d040891322d5930cc90fea85dec1a8e0ba904ea83592f9930a070683820ec1a7609e70b738a48410a544c9861e820048ce21f011f67523268ce20c3cb864c300419920b533ca483454162a1715062b821dc16be1f5f040f82a7c3e866b49854e8364c12260a5332a48239c2eb2083b0fed8351c16820d39053259526164a235505295e52610020a3d06a9989c43e7a0cbd0401824f4ff1217eb0ff58306c8ce20d730bb982bcc123a178904b987d6c10960a0b052d8274c65be5cc13b3882ccc2f221f91052883b4413860b8106e899e2413060e63045187d0c5e0d7f89861e87f74123a1789066e8d474be116789871e82d4c8712097d0671830dc181e2dd717028af9287130e3d05a98b81499e24189066183b0c17ae0bf7063f85c7c10be09ef12fc8364c12263856a0c4d2a24163e1f9f063787bbc1226095906c9828e414a60e79184085b9a95135c8906cb83a5c172e099716fa8ad52b9131fd5344482ddc19de278506cf83b5414722b6f3cf05a22618020cc93a0487cc419625e08a044c208cfe1320ab053157c263fe61f9b0498973042f221f910528839441da2767104e18dc4c166665f107318260cefe2400905a98b81499e27ee13484838ccb2130bf71e735a42618020cc92704998243e620cb10554978263e523cfb045b5382610fe17af16fa8da7acc130cc905a99d02414ba095d06ae825fc18de1eef1f7282fd4499a08ad173487f6ae81344091f7389334f3c144098fea962841ade0ed5051c8364c4f0a29af3cf05002610020dd10b6e82e046d3a0deabbf8c7f541c7a0b5304be8238c19c60833061b8303c12de089f1c6b8294c118a1f9504ac8af94160a34aeb2f8c2004147a08a3060182a8c5e0e16dd06f585dcc16e60b81059087d0c18020cc91702933c4fdc260f10f98822c419620ab1055482fdc181e1f810f9488fec1d6d4cf1845f82afc1b7e0baf050f8267c11de095906c9828e44fca0e78b078c38f416a6697116eb893343fb60e3b059d820ec1276173b05938239c17ce1fa72eb883b0c14de3ff904f7575c619920e3d05a982df47bc20a5d04ae825fc2fea2314b4b8c8a14a2e2391306bf545c619920b533cf08297412ba0d5d32f0825faece30a3d05318300c12c546718bf58306c1ae60af304b98282c6cd2316eb138c300419921fd5071e996c41ac608370407826fc17fe1fff053f87c7c18be0a9d0fa18364c4f0a27e512668a8a410ea09b519738239c19ce083b051d85dec1a8e0da7062382ea4565a0d39059c82ee416820b7d07098ff32cb630d53245893ac42fd61feb060d835cc2ee60af30fad8276c14b62bc504e953ac6e5621fdd3d588398c6a3a1f9abd58c28f43efa08fd189a8298ae5630d533a588f70c1ae6089b0f6d87f744af268b0ba58c8f0c1aa61f9b04b18370c3fba68b19f838274a91630a3d3f98836f41c3637dd048d5fcc610021fd5051e85c643e320899064b82cdc1d9e0a2f069787cbc169e094f06e791b44153a1f4306c989e144fca24cd151482314109e0a5105fc8272c2ee61feb061e584c6100208c9051e93e44163217190f8c8226419320c97059b8233c1d9e0a2f069785cbc3e5e1f010b9e832f4bfa21fe1065c82d2c3e9608cb06b9823cc15e60b0b04f58302c1b56081b054594e82bfa353512368897149ca21fd506a98373c187a17eb0ff58206c7d9e0d730bb9823cc2ec21f5b04e5828ac193609d31d2382e54109e08c506218258c2e6617c504a7837943e860a9d177a8e65a9da30c3d040d823cc19360c42a368c7f54123a171d06e787f943e862e2d16fa8bbd49a4224cd16968293ce1a27b51040d8306c11e60af3064d8296cdf2170d18600838f411461fcf0f8683334181a080d05a082df46be6173917e65ed46fca20d7305e5827ac6fc60984a9a8c7f5415666e51048e85c741b9e1fe50fa18c7545c5a2df512668b4b4149e08d538a8c3a8c130a0bcb06b99f94611361f9b37c85b946aca24e5184088fb3c672d5651be28830f410360c1b050d823cc15e61ef3064d8296c2f564050be28c232418d20c3d12e285fac10360c1b06b9823cc15e60bf3064d8282c14623f2f37c8501461aa60b350bd99be4618860e62a7c8d3244ad2233972848828f41aa60b630fb1834f43e7a08d32d4887f8447865d918400823243fe61f0b052582d2c18560eab0498973043f220a510fd4831a43f8a1f89059a8396415422763065c55a462fd656a12348c35cc12e63668ad48cce5c188652911b3496982a523097305b9835cc2ee61f9b06f5971829923089b064d82a6c1ae608f30579825cc18160a8b1b3495182a1230a3d37f08d9a43fc21ee104b982dcc3ee60cf31774835cc2ee608f3057987fcc14960ecb061583aac3f5608eb0bf583a6c3f36095b0f6d837ac1b160acb0bb58336c10564fa128088298c3efa09f53b088c044b821761186a9836c4152a0b35390885ccc10460c5905125c8461aa609d305f185d54158a1fc4ae08c2964b0220a5104ca8e91c14620b350b8287de2b0230d53051187f742ea616dca808c28f4180622951a0982e5457896fe1846495a8478927a613bd09b3828fc30c01071e82a641d320999054b85cdc159e092f06278393c50522e050443820ec578165e186378fb943ddd79e1977a8ae945bea2d2d1ccb835baa3c3091305fa8f4ec3dd97ee1866487f541c7a0ea904d482f5c186e1f5706cb83a5c3fca2e050fca8ae9412b20d0505be9028477a56ce184648354cdb4254610ff98202c18160a0b0705835cc2ee608f3057987bcc16161fcb049582dac13d60e1b0fad821ac19d6099b064d82eac1cb623110fee9b5843f120869179b5b586100208c9051e8354ce34251a10662820d418d2099505ca8274c176609b30531827343efa0c4314238380c105a0ea518165e986b0c25a61b6d09518494c31ff30705835cc3de609eb072d971861cc61fdd2630c354c176616dcaa30c232412627ea10fd487e22b0c3097305b987dcc1ae61773047987e6c1bd60d8b066d93e864426)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8010fea82474e3f20b65165a82f9413ca08150f8f8317ca7f2425918c083a2c13160d8b06b985dcc11e60b4b069587dcc4f9a3e55042c82e02a7f30b5505f88b33412560d2b06b985dcc3e160b4b075582dcc166a38e91f2a837143f1171f9b3bc99be4d5f2268d0ff085e3abdf30e8b06b982d2c1b72256304dc59be62dca0ce50bc78d65c3e3d6af9be7c90be42e3a0a7f2690939e285f344f90bc75f3e63faa0b533a7c963e42f1d74f98b8e829fc9a426378a27ccba0cf1f322531226563e65d060c75122685dec19f6083b0b9d8239c2fce6f7984a98394c19262a8516ca59de62ec25a790bc785c742dca0a7f2690939e4c6f30cff0f869616416fe343316408edf41cc669792cbc884f46fc55979be2c89a72d2f30835134e835cc169608eb2ec8836e41372379d18c0539e611920ac9067f87c34b0b23ebd05bf569e644a6244d14519c9e619ca1f6513f687c7a84f31fd52d5c85e3c2fca4c79a83c9d1e661aa0b3b0b9d87e9c7f6a099d13c25a1e6e0f24879a2dc8da0ae0f32b171549541e6bd7265b92adc501e61cf628213bdc57ee65a06278513539dee61c7a0e7b06bd82dec516a083b069d85cec13ce0d070f738a48416f20d7918b58394a9b730c0112d0838f2ab73099d1549596e6133a2b16a2dcc9134f37308fb049d85e9c7f6949b98400832842e1951b985d485d243e920809123057ae67f6a17a7049d823ec489a66b984ce8ba0a8d7333a306005eae66ce60800ad5cc3224d0720b65061a8239415ca0c5f0f8f9c4e4741e1761285c8232484b20e2906c5823cc3ee63668a45cc2a747dce3996a85cc23243faa0d9304088d9a43ec20a7f04b982dcc3e860a9d06b985dcc7dce27e50ff985fac3f360d4b0be58e65c71aa083d04b1820e4118a0def0f7483a141cde1ef905185c4e63faa091d0b8e85e2414fe1f4316fa8b8b45dea091306c98933414a676991ccb8239c19ce085505788231410760a3b07378311c415608a5073182ee43eb208a31bea5a0e611921fd5292c87f94b6b2091d0b8e829fc3e862df526908b8b45dea24cd1696837bcf9b245d9071483a2c13160d730bb987fcc2fd67e5106f597304cbb320070fee517663faa0e3d0faa82f44b9821ff30705835cc3de6092b072d8b33412c60c5f067f87c3458d60ccd05bf8203418460b7d073782ce4118a0d78be6ccd9a43ec20e8904b982dcc3ee60d730bb9823cc3fe60eab06a585f2c1a560d8b05658c6047e061f5505e8820e4166a0a31074285be42ef15b59a5ac9ad6654d23668a5acc23248ab20e2907458362c1ae608f30ff987c2c3ee65559849892284b9814559846490564107a2463060d823a415e60a0b2e605056611920ae90f7497c82dcb3170d0726539661ae617730bf587e6c1bd64c59041e56966119209e906748918ae4b32d2104005496611920ac9212cc5ea4dc317c59998882cd2b8b30e390bc25b1663f460daca62cd31841cc5745985ac835645341645993c28b8b49a426858ac2cc31b4572d685986008332458d60ccd17d682034181a0ba91af982d0413ba0b0926c091e6610267918bdccd766416a55b99871e82d4c11c60ce3052954e6618020cc90f9882ac463a55d9984e382f1c10760d3b04f385b9c52420e5304a98324c4e494999848982c92e3330d79059c834e44a094199990a87f52fd3308e71e2385b9add330a13040687bb2ed331fd5071e8364c785a429905298394c1426087505be82ce41af142998600833243faa0e3d04738339c10760a3b0bbd85e1c1a8e0c4705d485c24565a0e65069c82ce41d8a0b4105be8244c452e16f1056c826d411495b198600838f43eea0cf5055f8267c1b261fed04538cabc194d4d1985298239c107609e714908b84af2330e3d05098d7cc16fa0a8d17c6833342e760b6d075387fb2dc330d53309882d94186a0a350b728239415ca5dc9046982accf59277e93a0c87d0c3ebe0e7f064e95062e8331f43043f550663faa1f4305e7830fc18fe0d9f070f8364c7f6a0da70489820ec5f6a0e7304738314aefd30c01066482d4cdbd20d15058a85c5418ae0877056782d7c3ebe081f35a482a7adbd30cc90fea838f416a646e904718338c2dc60c33061b8303c1cfe0a5f054e8294c11ce083b0bbd8351c175209d5126251ba619920b53211482474171217893534923a414ba095d043f82c7c3f3e097f05fa8244c1b260ced14ea8294ad1d31f590ffe523a684d20e3d37b4839f417ae0bf706978f39aded30cc90fea838f416a67e692fd482efc2eae0b7706cf8387c12260d9317168294c11ce0ce7041d828ec2ef60d4704f38205c1752292106998acb418aa0b39265482df2fcd30c010fea838f415320e9906cc8353c2e9e091306c99db22d4d30e512534c24c414d2080b0bb98212a84d30c010664838f43eea0cf506ab825dc143e099f04898364c14a608e7041d85dec114e0ba90b8482872bf530c01066489e14a9526ba90f9882ac41d6e51e10fbb5aea6e9520d9336548300419921fd5071e82d4c5c5a0bf5126683a4417220c9706cb8244c14a608e70673820ec14760e6704f38309c102e292106998315416ba4ca9065985cb416fa09c3069182d3416720e83074b8228cfe116ca98fab8933299530e231f125d2a6172e24ccaa54d5f241c7a0d933d9482ef4151a2d9526908333417ea091f0fab87ddc684a0913059c85c2414a6210535645eca618020cc90fea838f416a6086306ee8b8b47a764d2105be8284c101a0a53066683b3411ce0ce7057387c3410760a3b049d8279c10f60c67040b8349c52420d33053682d741c460cb304f687ff418aa1f31049087bc284530801051e913242ec248c90f8c82264145e0d2f0b9e832f4169e0dcf054e8364c4fca38d538a88293abf930e3d053e839f417ae5908abe4c5e7c133e6bc905cf5ef26123e0d1f35e4d348458d54bc98600838f415320e990ba78f35412f15dc9860087f541c7a46c9054c83a641b320acf049782cbc195e0d4f0ba78244c193a0d933d6482f3c3e8676c9b2a49f324136a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd7504265df5689aa0e350b729175418797bd58fa18373ab7ab08e73f4c820ec3fb624cca9ead952414a608e7041d87f6c1a8e0da726dc82992abab71551266597565e5e083ea2eac28f42fd6081b060d835cc11e60af304b983a2c19160d6b064d8282c14b60e63053187df495aa08bd26aa8310a95ab0a3d216a832f4daaa0c42a16ac20041192316f2e60824c474de0e28aa6ac7d74196564d5a12c838a289ab70d5046482d148ab24259312a5c35610020a3d04de82c0411020b4522ac830f42fd63ecf1d5659d5618020acd076683a3464596b5584068a68296ab0c2305315cd56168a7854a9aac7c34ab49635584a6839342f820ba105c05b556168a3d2ea6aac2004147a097506ba831328aab08c90fd4828b2b2ab08010fa082b041859715586ce8ee32a2ab0d7926dc82de282ab0e290faa82cd2bcab2b172fdc5b956f5725cc0a72ac20ec1b4e3fb4ab2ac3004749a42551dd05e9563e820b50ad2ac28f4167e37411108836f2a4ab0ac50412589564b9e0e28a12ac34241af60d3b0683835e416f20d39059c97a54168178559d7792d62b0ab22c112108933290ab0e3d2c72948542ebe1fad254a87b641a720b39051c82dbc128a499534ca82c3c18326ee505038341c10760d3b06d385b9c16fa177d26b2835cc1d56223505729ea543fdd6995922690652932b0c01071e8279c560a0be6a0caca4842f3a4694af4ac30041c7a08d9049082df473820948a34acb584f2c97a9594908384c1b260852a54ac7f541c7a0b5306bc8281c1c0e09070683820ec1476093b069d87f6c2f0e0d4706d38279c188e0cc706bd9245414320b45358a8a484dfca0a9304c9834cc16fa50a5300a5ac563fde6315058785e748d7163158b8e8204415ca22350755836ac17560d73047982bcc12e60c8b050595562922b1fd50bf4832d4489a0b0f05a285c7410224a150ff783b1415ca0c65111a827c449520daaa50ac364c12267cc8a90ade394161e0c1904369bb94140e0d07041d834ec13ce16e71490836746dc2095313f28204cd2496015862a87d64164a1fa5053a5bf963faa0b533e648304c1a660dd5053a8389414c96be58600838f43db20d39059c828e416820b7d05b785df411b20a0d26b2835cc1d561f9b111a82b943fde0e130ffe8270cfdcb09632f72dd9c445296ee585bc8e3541af2596505cc82dbc3db20d39059c87fbc128a2a210572888d41d5e0eab04d5835cc2ee64d6504e585f0c2ff178e5922693d92b1cb0c01071e85dec11f6083b049d8281c1c7617a738cc82de29ecb0e3d22b287f6c1c760b3b041d824ec2e760a07047382f9c3f4e0d79059c82df43f3a36e0a6b2c28f41c3638a118e0836f28acb1f9d3cb2ccff48d715965871e82de41af22a290fac82ce468414165840087f543e8a08c505b783abc12625cc104288374417015a65847285d94161e1fef0f8887e746b2d42658fea828f43e8a08c505b783abc154617c306de51196944a24cd15149fa64140e27e5041d82a4c132650a5211257e961aca1f0905a053e967b420a46bbd2c34241b260a1cb3d2c28f441d20d52bdd2c7c9c2e760946b5d2c7c74974b1eeb04798302c10364624a1d2c351c168e083b051d8239ce64975a586518398aab4b7b992c2c59696f7320ccca2d2c21f45f260d7eacd2c38f45a06328113c289a9c1cf60d7b05bd8a2d410760d3b0b9d8279c178e1ee71490833341ca60bfd1cb25ca9615e21724a952c30047a020cc8a152c30043fb608a705a082424143974a58fea836d4489a0d2510b585deab14b1fd5065a836d46f163b7aa852c38f416a60da704f382df41a260d32a792c5dec11f60cfb041d824ec2e7608e70bd385f9cc649732585d38379cc64b32811b7350c963faa0cb5122687dec11f60a3b049d82d1c3f0e277cbc92c348cfc49592584898365ad24b0e3d05a98369c13ce0b7d05c9834cafc4b0b5314908f8941a654e2584438321c10760a3b1431518961192265d2e605689611a22092b512c91348d714a25859d8ba347dcd5225851e9a094f049422586d38279c650234a0b612c7f5418ea244d1d628314ac84b0d93068483992f04b200b06de56096187a6825851e8206c183608f30579835ac14b625faafe2c28f45b660dbd073189e841c3567c5851e8354c157a0ebd06b182d8c2ec61f63056983b4c106e17f70407822bc2fbe09bf05ff87ffc1a7a1f3d0fa98234c84f27f8522229cb14123a56c5336282674b40a178eab62d1b14cd8b16e5256251b16d58a099d326285e3ad58b64852562c26742f1d72c5b1a29b31416ca1fd5040a9531459696cc5aea28a28c2f1e54c5a12c99316100208c9071483a2c1b165ef906b9823cc4d061f0b05a585cac1d561f9b0fb98b2041b7209b9059a8f0342f2a0b8106e2836843f116345846487da415927544aea2c5b943eca54450bc75d516b88a178f0b7282004119266850fee87ba415d209e912ae97304166a080b06058382c2ee608f30f798392c19161f4b072d87e241b72096305e0827e41b8a0e58ae22c7f54102a21c30fb295116e4f22fc3062f511162ec26045048e87f842f1e2cb518f190112c08b2a6912b45011618220a7ebfc2d3014d50a0b650b72833943eca178f0f8f8317ce70a176104ce99be2e70b568504ce8232467fa69850bf58306c76fa0d73057989f8c1d160a0b11d4838a2d30b083d30c28c604723a098ab0c2c33242f52225304788913417520c0906a455a16187a6685860d8a2a415e6528513f15aa16990a178f3e4298a12a50b0a0b1d6e58a16596a099d14515f2162ec2179d3c7c8aa4a990b08c92c8282b24b6b16485840082324b4b2650506b9825cc1b3663050479822ac1b56081b062d82cd4107a0e6305748268c14920a8b05798232c1b72253d04dc58c1610020c8b0fa58392414920db904dc82f0472d96505846487c2c2fd63928ac82c7f84b40a3181074597be41ae61f0b05a585cac1d561f9b1341839241b720b351640895b2b40b08011997823cc3ee60c8b0fa583924149209b904d88e5b2980b) (ReplayFast.packedGroup 6 0x4bcd04988398c3ed22007047482d441752640139f682b9412b20e1eb9f6c7f5414aa08d1327682014999a0c930f6e833e4196a17a30639517b61d16098b06b985dcc13e61ff30fcd837ac979a65d9073157bb616a20930b776da334b6d94eed8fea95694b0b217b50f9a83ad4138e0dc705e3820ec14760d3b06d38279c182e08170b73993b43dba50ecb276d23b416a544ed84f987fcc979958ed84749900416a148ed86998204cf24950ed871e8324c18e61f9306d188c92dedb09730fb9835cc11e60eab06c58336ce2995b6db2b68d9a496db09730fb985bcc1ae608f30f7987e6c19b6171b3ab6c258cc59a0e62b2b6c354c68661fdd04b18398c17661fc304e98236c5ef2177306f58801adcdb28393b36539b63e861756bb36cd9a468d5566d8bf58a9b4dd69466d861e85fac3fd6081b060d835cc2ee608f3057983a2c12560c6b0fad8272c14560d6b064d8296ce169586d988e981b2d0db0d530ba982ecc4fc6083cb036c26749699406d8464838a417a24bccb7d6c221c190e083b051d8369c1c0e3fb505bc56eb611e229fab5d6c7d0cab494bad84b697ab2e75b0e3d05a98330ccb5943ad85038341c10760d3b0fed85dec1af66a24b2d6c2b0c8b4945ad8600838f43fb60da7073382d0416fa22c104c685ce41d055ead861e897142fd61feb040d8306c143609630731835cc2ee608f3057987bcc12e60bf307458252c3f96092b06558386c1b361f5b06f98342c10960e4b051587cac3e960b2b050585eaccf4a41cd040082324147a0d5336168af8c13a6093d04fe85bf417660eb30bd98e21cac5a0ac92f16831a43f220b3505c0947343dca49cd066285e941d4208a10718578b610020a31049885c842fa1562d8464838a4979a268704e887f64845a0b3505d2949542f29422d851a9a734c39a0c24b616c200411920a3d06a985d4c1b8617330f998268c1606090311439cf341c524bcd04e885ba411d20b81059a9a7342eca0ac5061283304490d4bcda36682002e79b0801046482b2414d21f9105c083164939a79cd059a8289445720ad4bce6c30d4a39a69cd86628c8d2939b08010f909fa82a39b327730e6c5d94158941cd840082324ad9a0b81053887ea464f156cd840082804b59946cd85189e9541c615acd840082e04959b08c10760824c2a59b68cd061e58b36147a355306a95f3361cf64e55203c5b336ca9a0962a666c7f5416a608050682829d419f20d231a925a336147a0d530bf58306c1ae60af3070d87d6c14b609631aa98398aae9b1f9b066d87f7412c60e630fe18eea2969b3683203c85d243e920c01066482824121227851e015d5364b8a2272aaa6c9e144d4d654db3d28398a8a9b0bc713ac9a532b29b098338905a5365c8e1f48a4a6c2824a549714d84648354c1c520b55059a83a5413a658b51b125d9361b2a2646ab26c284c62c9664d8600838f41d9a0acd060682034111a0c8d161058936180209c705e3820ec1a761fdb06bd85d243e920e6112305e136147a0d530bf58306c1ae60af3070d87d6c61f60a5b04e98380c1d467f2106de59e362e3a2df6a3c6c332416a60d150b8a826bc6ef6081ea9c6c354c12e61f7306b9823cc3f360cdb39da5d636159e4bc8aac6c354c2ea61f53059995a32b31b518d24c65a6362eb25fa4a4c6c2324ed1a4154a8c6c26ac1756177305798276c14b62bc53f725da36856a3ed0ab46c2004147a660d04ba82dd42e7e0b01044082cf4117a1f6f06d7820fc1b2a082338aa9ee645c5a2df5126699d54ea1a0d733686836242f126b0d1a0085ea414a20a693b4c8212c1d3e177306aa826ac16696b0d8faa82cd41356093f0bb9831b419d61fcd051f5b4368a1a410d1a005d43611361f9b06218258a8a1b17a905289da6412620e9f0505823941aaa2520a086c2f443eaa255d2e6082cd410160ae517aa598361192525931ba838a499ea0bd10faa99bd418de4c0ca106ddc84b9820989180e87fca981b0d53337a85ebce2aa7b99126699d548bea36690fb083a242f125cf504b982dcc3ee60cf30f9983a541ae61773047982bcc3f360d4b0be5834ac2eb60acb04159d9c42ef20cc50b8983a147e060838a2fad73043fe6080b0437835cc2ee60c6d0f8682dac19d61faf0666827343f860af50fe659bd61b2a08232e7a882acb982346b3b388202c452a177304ed8af12b9eb36690bc4887b299eb0aaf067787bbce2aa7b99171689334c1ea1fdd0bf591a44515160f5871e82d4c19ba79190b778254c3e1a08e70666820ec101a09e71af982df41a660da3170958dd61d16098b06c5835cc2ee608f30ff987e6c17361f731b349730412627e7505578208c8112767104d15f9d610020dd105c08314410a20c6f043787ebca6aa17aead3ac28f4c8ea0abd069e87cf4cf8a747506b98226c188608111d075d1d612e636691d07591d6876a587506d79e6d2b0eb5fb51a358fb446cd259b504b98208c1ae62e20afdac7dbcef6a082313715ded6187a0d530bf58306c1ae60af30fad8296ce76b633504e954ed6107e081132ea50ed6147a79b5059e822f49da208111797556d618021fdb055d899b2f36b25cf2f5a566d611920d53375a820f4b16a09d317bc87ba4c9a95eb5861e9bad62fd6081b060d835cc11e60af304b98322c14163669216a5cad6f79209131af993462856b0e8b06b983b2c1d561f9b059a8298cece21f051ca388a52b16b08c9056e99352916b6b5939aa5c2d610020a3d06c085c6411320c99064b87cbc3e02173d065e908d4d66a7334ad9ac235413096b35862182044daa97335be1a9a0d4fa69633584a283a8c1cc57d3586a98373cc46a763504e982ccc906a084f13d482a744f0a24cd371a922e43dc6094f057283a542f896e3593d482a7462e9763587518293c4f520a9d13c289334168a525916d68d354169d623585a28398a846b0983381a5f0d63faa0d53072287d14118a0e6304b18293c109e082314a25a0d610226e58a41ac3514708d70358b869ef5410220e4ca01ad26e410997fd58400828f412ea))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x55238431837742f1a368b07368398c11461fdd066e83ab2c24709830666830fc656e346d15b09eae2ec470b533ae1834facc47346b141c9eae2f447086d20118260c14320d3f05a999694187e346d070d835cc2fd667030bbd87dec19f6083b051d85cec11ce0ca70bf39740c55a94023a3c1838fc1432474322e196f0c1a7d57c3866485dec114e7ebd05d456f0e16a667030bbd87dec19f6083b051d85cec164e0ca70bf39d70eba060d33040993bf28b8717eb0ff58206c18360a1b1594835cc2ee608f3057987bcc975a0973074587f2c12560cab06358386c1b361f5b06f98342c10960e4b051587d2c16560d6b0f758282c14b617ab0f8e9630e12c60e6333d282004147a6e5520e69eae4d85a27e3049e87bf4149a09a10b8651d0e19927943060d8aca415e64bad069f8296c1a3a0963061f8270c18da504334de835a43e863f58bca1c2d4cf4860b33061e87f741a3a0cdd061f834fc18da1f4d04e3820ec114e09e7150a87fb2f4870d532c218274c3eb60d730fcd8398c11460c3d0fee8347419ba0c3f069f831b41d5a3b290fa65610e1aa6404306b987e6c4b4550438fa68c5a416594043b7c1830fc9f060d3eb7c1c347418794f8386369a6f42f5233690fee51e0e179a68cd27fe834fc1aa667030bbd87dec10760a3b073d82c9c134e0ca70ba487d24ef4a09f1047882dc4133e0a1f0bb29c20cd50617550fee82ecc1cc61f9b052d835cc15e6336905d58a7b2d5070a3d06a98274c4d461f5b046d835cc2ee61f9b0695837ac12c60e6305e1836f4160609031bf182e92e1070d5306ee85d4c16661fc3074a8237412c631350f71833b2ce070b533881839ec12f6083b051d8229c13ce17272681834ccba071edd064987fb29a070cc90409833b43eba1fdd05d483374fd7969039ead824c2920739a306a95c40e64820cc8a881c7c2c19160d7304798386c3eb60c5b3ab65d80e11920bc9210187fcc1c160d730f79827ac1cb64c58a901c258c84ca0e62a101c200411920c910548828c2980708c906a982454176e4854a201c30043e923f59073d835ec3fea083b069d87f6c178e0b41064682b329ffb3dd107458362c2f160d73047987bcc3f360d1b0b6d947f2a7fb0c011b10838f287fb08c9059a82a541d2a0e2919b4837a2abfb0d5305aa927f4166a0add2f6e5a7f61cc20a1ca4fec2d5417e20de8a8fec5eb4edfa32c4a0fec271c54ad7efd847887d24766a1f24a77ec2d7419d976fdb1668258aadfb0ae504728387c1b3e091315149fa645cdd72fd870688c52a5fb6f7d04a958bf63faa0e3d043a82ed4d9fb0e5304a983a4c464954fd85d585eac15e61ef305058286c8c4948fd8ff996482e1fb0e710fc4543f6118a1f45323a503f618460951061657df6c4aa08c8b7bec204cac994f7d871e82d4caa9a59a5073d82dec516a0a8d041d85cec16fa09e70f7387f8c65495d7dab2a962f45e060e8d0546839ec1af630cd041d834ec100e0d070f9c835e2c2fb1fd50bc687f941432427d3d3e991f2ecfb627d064e8b8b44f0a419cbd3ec3914128a0d450fb7836bc796a627d864e8b7d284fb0b45243e5f1f6123a171d0f87951f447ee30d4aa3ec5e74e0f1647da43e832744d1a1f0f0b8e94ed290fb1761064e96532a0fb0c01071e9dee4969a1f490ba485dec3ef62d950484820ec14760bbd05a08281c180e53bd84908b442c77b0c0106d387e9c1076173b073d82cec3e9217490fb88b1b2f37b3ac30464566f6132a0a68b4dec7c34bd7a1f4cb8dec30043fb608a71ed482d02fd7b0a09040e57af6199209c705e3820ec1a76177b06bd8aae2f57b6f7905a956af618020e7b06bd820ec1a761fdb05e38ee92f97b0c01071e82e341b1a2c20ba5ec2424929954bd8fe882d82c97b09631ca98c5143f3558bdbd9e891345a062f03073d825ec1af6083b051d834ec3fb61ffb068382f1c833a6d3cbd9ec5dec11f63ca5041d824ec2ff60a0704e3838ec2f4e6d3d85bc835e4199a4db90406830342db1793d86449e6d4123a171d045c838f416a66e6d377694964e47a743d053e839f411860e33049982f5c17ee73ad063f5c8f63faa177f057f839fc3fca1f43152b8a594b731743d8fea9bf748bba09d704fb824bc117e0c6f04bf87dfc4f527419043f82314c7b96fdd8fea8315c10ee0acf05af8237c135e0cdf0faf823143fca1f4331eeca95c138e17c7041d85cec3fb60da7058389334833945dd86009bb741c8209410fab83a5c2eae08d727369fb763e1a4eecaf6ec3a5413a56edd8fea87f94a5ba17cf05e7820bc18da0bf50fa187c34f732174ca96ec7f54b1ba1faf071f87ddc177e08c5177a893343e862e2d16fa90672b1bb60dd27ae82ddc3e865355067b5837618020e3d0fba830fcd75a0d3ea7aec7f545dea449d21ae85efc10de24cd17168b7d4118a419ca9aec369c160e419ca1aec23243faa2e2d3dcc8b7d454ae17af0462906748cba4e9d0bf58306c1ae60af307458312c1296092b070d87d6c14b60e29278095e728cbb08c90fea823149d3a45ed071490674499a4f0130ce835cc1896094b04958386c3eb6579d042d8396c2ee61ef306f98382c979a09310f74823a42f220b511b4f99002af3b0d5304b18398c114667a506778aab41b3e08e52ece87cccfb3b255d059a576761aa6336904e983acc19463f94b2cec7f5416a60dd3064987b742faa0e5310828b84ac33b1ff323125067618020e3d06bc9d16416f14e9d8bb08d9a42f120d8916358e65c5a5a0b7904b9833cc1c3e0cef05cc835cc15e66f6d29c6830ac10560ac51aea512763faa1f431fda8390c2f5e17bf06d382e9c2f4e08c5041d828ec12760afb044387d1c3fce0ca7050b823ec3e0e0be714909f074da3a36690bc496182da3b08c9066487f5416a645ed071487da417520a550bae82344e7da64ed15108374c19261edd05c68bed43fda176d0bb4832d418e608a30bd18398c19de0e5b05e88b5e2f83b08c9066485fac3fd60c1b06b985dcc15e609730745827ac1be60a0b052d8d9a41c52) (ReplayFast.packedGroup 6 0x5c8b9226975f2d9170e030fec5322e3e1a58bcba45c2004959a0a70b245c7fac10360a1b0bb9823cc3de60df3051587cac165617ab2b1657c2e19aa3546b785c5d9417494f0b863882944b379570b84b69f42ace170de33b2651c2ea1fa1fd4bd85c23241aa652592b368d9a4107a77d51fb597302fa1755d5044e9242c3f360d7304b9939ccd2163669105592fcad217617305475242e91e608352e79949649be64bf3064a828f41c7a715527399ef241226627d17169a9cc5a5a62fd34b98339cb0160a3b05318319c13861f7d114a8200c16fa080d34745602e147a0d53060183a8c13a61f5b046d8bde41ae61773044282a14bd463624b3f9c271c2f8e083b0b9d87f6ca6b94bf38fea9c5549ce66a7333aa8231410de0c6d0fd7537ce3faa0d530ba982ccc3e660d95074a9d9c414c62295045185df4cde61fdd066e9cad4f7923ee7045a8e65acde717eb0ff58306c1ae61773057983a2c1b360df30505901b413455cf38547939ccc2e54cf3a3b98208cb31954f38fea821d4116a08c53cda956348ee548f38fea9b9cc10ea08b50fa282314e2e652592d3a956348ee6417334b951dce11924d73071483a2c1b160d73047987fcc3ee636692e609f9d412614d7386a982f443eaa2f792e7a8274c15ba420cb4b9c5bbc58d60aeeb8b9c2a3c82e66173963583a3a82e70bc7069d85b9ca5f96e73b8aa9a9ca9ce709c705e3820ec1a7609e70b738a484a5f96a738600838f4c4fa2e2d2e39835e4181a6b54ae39c30041c7a627d171682de41af265a50546835844a09687387458362c2f160d73047987bcc3f360d1b0b6d9d5b29f670ed111cb836b2af67080116408308c12a264bd0fcd82b041ae60e1b11ec58ece11920d53060a828541c2a0915042b82edc3e9e0ccf072f87b7c1bbe0bdf043689ea48d6609830fa185d7caba6091d0b8e82c3c441a2774a359da2cc2ebe42b3048e85c744f0a0b0f186a951f2856755d306c185e0c68da0e1b0b8d835cc3de61ff30b7995f4ab167099d175a5a2ce3faa178d309987ed410ea08b50fa28231416de0eaf050c9a0cc166a5a65064f83004153a278506c98cff4499a27e5072990664aa9a08e7067382c3c10760a3b05728351c18ce1fef35f29a63412f16133854e89e14499a4c03064f96994bcaa0b0f060c82cd41d5609ab06b985dcc1396627d17169d9f416f20d79169683abc17321ed905b785fe42f864d64ac19c2e8c3f0968338755826ac17560d730bb982bcc1c3609cb052d9480c728e38a0abe9c2864f5723d2f20b282c3c133a397713c29300c562e2d03283e5f74e14323984aee9c23241cae0a7707145d74ef5720930aae9c2324b5260b65071a824d4c3a60a292fd19d80c107961d384008232492a60d31059885cc410520c29068b834dc2f6e0a770b7b837dc3fee090106e49134c146e4cd3040898d4a99a70c5b04798322c10220848a269d034c2ec2327331a95a34e11a25a250682827ec1a760e86a069d51f42f3a3fb5177a8369c2f4e083b049d839ec11f6244d1ef691ae4156e176504db58d4e147a0d5304b18398c44e657e33ca9824f4d04a2dc538095e54e147a5fc532f18a3ea92a70a3d32c99c94c6e825a550bf58206c18360d73047982bcc12e60d6b052d8398c1a067ab907265c94e11926453262985f24f5720973272c82dca98a720572a295d14eeb460e0eaa29dd534abc56453a0299614ca59a55e2ac29c2324147a0d530be48334caf267392a029c23241aa620570be48334c972657938fcd8296c1ae60af304f58306c7a414b93851e9ce4e1cc66e63041e85fac10360d7304798386c1ad628fb06de5964e147a093d30c996092b3270c01071e85dd412ee095f25f15864e64e60a3d04b187bf4f572097305b9835cc2ee6096b0535900d2b52708c906a99fc4c18ba0cd7057b85f742fd6081b060d835cc11e60af304b98386c1ad60a5b05a2828f41cc67ab907269a09441817f1384648354cd8260c15050a838542f2e085705db87edc199e095f056f87b7c17be17c906699244c1a8a0a19059a83aac2f560d730f798286c4a3a083ca489c7f541d5e0b45330982c3c102a099d0fea82314623a244d24095984e18320b350755836ac1ae608f304b98322c1ad67259072499e8c14916c1385a296f8a982717a30f6e8feb2a8270a070683820ec1a76177b06bd9c40a9027220d2c365c04e147a0d532bf18274c58c61f5b0f7e835cc12d6094cabf1dd38c1b860c3d15b59438ab7c7096d2f715af8e565227e2a5f1c30041c7a1f75047a833d41aae08bf055f836fcd146088eaaf1de4f4975965e3851e8354c12d60d6b06b9823cc1c361f5b062d836f4eb4a09d2af71c200411920d533b3185d4c8ec6090106e49d38cd9c609630fcd8296c1ae60af304f58306c55c56ce386e187f0c91c574e384b5835ac1ae608f3040d8316cf6c617dca471c2864187a50e38bf587fac18360d730bb982bcc1c36086b052d91e8c1cc54763850c96d8af6c709eb262c56d8ea59a53633c9e8815c975953638400823241c020bc93731820f42fd61feb040d8306c1ae61773047982bcc1c36086b06b58296c12c60e6306e191e8adcc70c3d1a8e85faaecc77a63052d82bcc183632e2bd31c258c1cc60a1911399b18c1c360d1b06b9823cc19b63412b631c28f41aa6207304e98d64417660ca334368d68c107a1efd0479948941cd60d6b201a57e8e18360af305059080aef470d33072a993b2cf476355040051e8e147a0dbd06fa8340c10994ba39e5a894d4199953a385138389c10760a3b073d87dec489a1748bad1c30043faa0e3d054c83a641b32174f0727834243e8a0ed5063289e9414f15ea38be5837ac1736200707428268acd470c01071e839d42eea1f75047a833d41cae0a77076782afc1b7e0b4534515328e10760d3b0bbd835ec8947244d38815e28e199235132be15a28e3faa081504ce9e88c2fd2244d0bbd87dec19f6086d041d828ec2e7609c7049382c9c1c4e0ca70bf39848cec460e3f3466834fcaa460c3f3a91c7d0c1999)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x43ad051c834241daa0a790fc283564170e0b41049d87f4413760b60b0ddc28742e760ea6bf5dc23c412b274a53f7e53aeecfe608cd04468323454423f4505bc8248c1c0e526b051d87d4411760c27065687db41a414cbb84619ceb2e97766a30447552ee11920d53074587d6c17b63369071497c2c13a550bb84af98ecac17727f33fea502ee1ab21f5104868e782de770c0105a09d2f4171a673b871c952f28e771fdb071d820ec12760e7b047d891345e05633bb16d85d84cdb61fad39b590dac123a0d1d2ca69e4ea8a7709dd37b55e4ee14320cc90fea97f6c7f6a0c79043c87ee41b4e0ba70bd387e9c10760a3b049d85cec110e1f470ff38361c142e08fb0f8382f9c16762921186a828dc68d6776b048783a3c151e471b39f69db6cd3d60ba9068782f5410622e4aafedd62cc1c7a0a3717168d1aceed6090f074782a3c8e3669eb068794f6e93b609e706f3820ec1476086704b39a76c16fa35f306c682e8c12720e82b4edc2d6477a549db85a98a4849db60d333b6d8204c102e3e0504a953b6e2f46659cbb6dc7f54ef460b52b36dc35dc1432086d3a3c8323cf27a0983064e99602c5b70a1904369066c1aee6b9b04c19596ca8fa0c8f292c87f541aa60c9d313e8b8b44f0a2d2d06779c2acc2b60875045a826d4118a470b2a7995634c5fa17af064a9deac13a608e706738387c1566083b051d8244c13ce081724ad8298c3f36469110555256e13860c233f1282efac2b7767d28aa95bf42f5e0e1f245a8325499e5565bb52d8323c163a2a6910949ec2ad4b70c89292d94dac562d525b8fea8f81c8b162785167e8b40ca0fa0d9f0fa28231419de17af06aa8d0341d5609ab05d5835cc2ee60af3070d87d6c17b6084b04ed8296c9e16670b19b48be1ad737793d2ecd8323ae737244d3cdc8ac5ac7372d031fda89e14a0f95d9b860083324620e2ef52a3e8fed41b4e17a7041d824ec1cf608fb12268c374a371419bb9b590dac123a0d1d334d828dc90f27c4ab34dc7f54c9d6776b33119a1e4121e0a8f074782314ecfa3fb507218369c174e17a7041d828ec127608870fa387f9c142e08fb0f8382f9c5242471b34f59586c1a1e0cb506da9304cc9d9471b8bf587fac10360c1b050d835cc2ee608f3057987bcc12e60e8b0fe5824ac19560c6b070d8366c3eb60df306858212c1c960a2b0fa582cac1ad60a0b052d85eacb185561b866487f54d3d60d0f3df593fac3f360e5b06b987bcc17e609eb07059d74cdcaa1791240d87da417520a55053a85f54c9d9481b8fea82d4c2fa20b211b888a884156638fd266653fae3faa0d5305a98398c89d66deabdf5c7f541aa60b5304b987dcc1ae608f30fcd8336c1cc66deb84519240c13a60b3318ba834cc2f261edd10095a7aeadd672eb04b987dcc2de60d73047987bcc3f360cdb0b8d9b332add71ff30705835cc3de60e1b0fad8396cd99972eb840082324eba66e5506e882f4417021f913a75d17b41c5154ebb311993ae3f1a32b6a275c7d6c11b60cdb06b985dcc11e61ff30bf5837ac3ee665d9372a5bdae3faa0bd512895ddae6d164b6d34399eae4d206606b0ff98da8cead9736b8b8e90daaa6d7091d1f0390daeaba67dd31a36575ae2f1a086d2235535aea77a0b40bab5c30043faa0e3d05be8320c1af209790462824842db1516b8fe5824ac198a09a4bf35c7f542ff60a0706bc825e4118a16d8b335c271c2f8e083b0b9d87f6c1b4e0b0728aa549ae18020a070583820ec2e761fdb0be382d04191a08ccb235d9fcc58d5446b8fa182864b8960bcd3f6582474a0d76d2125d5581ae1c360d1b06b9823cc3fe60d8b34815deae1aa670ab14a259eae12621ff30405835cc2ee67a2aa5d5dc5549ce61fd5071e82d4c10c60ddd35398b8b4c5fa6755043a826d4118a08e7067382b9c10760a3b049d8279c2ece08170693829b43e1a64593a9182034181a35f305be87c8c8b5a0da306998204ca9a97cabb51588a54d1567670a655c354ce15609d3188883a8c3fba36c505315a2ae3f3646911a195c2ae119216db17bc87bcc17a23578af95c38f4140e0d07041d834ec1b4e16e705be8284c84496b2b86008f2d448ca0a07049c82e8c107637d50fed87f1c144e0b4106e687f441b5a0bed2ada5a4ae2ea60de335158c4d4bdc9612b86a98254462221fdd31e58274cd05665caab15c35cc2ee60af53d15c2dac19d624a0b515de0ac14794a2b85b5833acf795522b8600838f4e8560b7906bc82d6465422a20ba15c281c562a083b37c5510aeaf66346abc15c2bf411fa5bcab415c354c2ea60ea3053187e6c10b60d730bb982dac66d2084b0675827348aaa59bcbde5c2734ed955bcb84a8836543ff2764d16fc8372ac7971f5b046d835cc2ee61ff30fcd837ac739e0a30b2e5c354c17660add053187e6c1cb60d730f7982fcc1c165e2cbf65d4b34869679b533659532aed970a3d0fbe9d32acd970a3d0fe189714187a76710bf587fac1ae6177305b58386c19d609cd06de9d32e19fa1fccaa65c354c187a17eb060d835cc15e61f5b052d8274c620e4f4aa065c279c2dce0d330409908929e97628b0fea9b4844f0a6a730fa2823141a1e090f075192d52a6971fc304e6890d286970801046482cc42e6209012c259892c153a0c3d0fea828f43fd6081b0bb9823cc1c9609cb064583124146a08e50572826dc156e4465046287cdc184609510ffc82bf414b1624b851b82e74c8957c4baa3e828dab897684b0bbb9612c1b3a4e733c255912e562e758b0fea5e12e58d608f6ac25c2a74da41684ba9459e4f4cf15704b85038341c10760d3b06d385b9c79256f8b8fed8369c833a2881103459e2edd1655e3048e9e62c3e22428b0fea9762c118a1faf1ecb821babb174c8b04378f294b915758baf2a8b40c10ea4f7ca2c5cac5c40cd798b8fea82a3c1d1e090f046297a2c499a1fdb041d907f2bd1767f334855ba2e68d6176125455da2e138e17c7041d85cec3fb60da705838b4b2951731072a3e973caa517570b3145c7c44a8f9428b84e38e84c8a99) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5257041f87c44ca8d5257be3e8fed4e8f27c57b9cd8b40ab8af0c7f319d5b15e18020e3d073a85dd43eea0cf506ab829dc12ee0b5f045f82afc1b7e0a193fcbd2f9c123a1fd53f8b832242fca1fd5384b838fca12e0d1d327599a8ccc460baf238d834fc118a69eb047798a5c524249db043c9da5c10761fe73b6d8324cba0617d50f6e85e8c154e0c73049d8385aed2f1fd505a985dec114e78a312269740c14aa0d3306919a34ac52f0cc904f38379c2fce083b051d85cec15f60dfb067d89134b44a0ba90504914eae12f6097284bd025c187d6097b2759ddaa812f1f113a5d5fc5e10021fd504479e4f4cf1a0b1d04c1830fca4b21fe532d285d848fce79170fee85fac18360d730579825cc1d160a0b2ee98a2dc1c617917846483374b63208e5260b87fcc10160c0b0505835cc2ee608f3057983a2c18960b6b0fad8cda41a160ceb064582eacbba6534b0f7482ba4abfa70fca60bc20041aa6093107188ce3475ba3d5b04c58362c2ee608f30695837ac3ee616dd05c085d5413660aa1075082e928fcf60dd071f5ef9e16a60887181a9389297cf49e73ef38223c86d61f11061f5f79ef27a7bbb245a959b413060c3f05b282394107a0d9d066e96c6293cf79b52cc95c79e1c7a0b5304718338cc18d7ee78600833241282099105c8826a417ae0c370bab939b4f36a52e6a573c7d5ce5cf2c6b046b54b9e2e2e1f9d3a7394b343eae08d72673c31b4fd0d74e7a6b399b2cc60e4e731716838f411ae1f0d32d28203416fa08032bb382544187a17eb06b98b312aecf1fd5071e83a5c118a0d790f81824e4132e784d041e833748f320dad19548d1d29acf1f5726909559e54ae08d6b2b3c7f54118a2e24bcb3c332416a60d15058a85c543e2a0c57043b82d7c13be1fdf059485f4caccf1fd50ff290dac3ebe1f433833893343e2209110fed85c3c107648b5042382b9411ca0d9d040f82a7c1226499929fe8264ca7a97067bdd382a74bf4d60678fea8244c7d12666aafd3d22d4df4f0ae504728207c153e091306c994f52f74f170f0fce98e9ad74f0ba3049c820ec130e1f84b1d3c7f54fc4e0bcd39538337c3e1a41a7063a87ed4e78e462705bc83034101a664d0503820ecaa4d41a7b1de9ef1cea460e3d06068203416fa0a8d074982b34e14e083b2a938337ae54f0e3d3f9398ef4c44e0c0d040682df4151a0e93066f9c29c1076552721529993416da78a0b853c39ec11ce1f4904768294afe4f1fd50431831d43f6a3f6723138337c3e1a664d3a9183034101a5527041d836ec2ff6088705b382b442db20b2307025549e18020e3d0fed8369c16820b7d048485ce41d2655b505568df52fc4f1fd5046f82fd4cf8e6227063a8851c8c4f0e3d04e382f1c10760d3b06d385b9cd9f96227b1de9609cea460bc70be3989341a76173b0b7382c1cc5fa0d78ac13c30041c7a0e8d054682df411b20a1305a096af43fb61749041d85fb44d5167c7b9e38851cf78f17c7312685cec160e0978b9e3c7f5418ea1fb505bc82c1c56b2704ab6e3c223c898d4dc7860087f541c7a0a99074c82a5c2e6e0acf049782cbc195e5ac721b582f3ca58e0e0f0bf287d0c3f3a097905039328c1a0d5ac7a1b582f3c3e220e0f2963de4f4916a098305b282b9411ca0d9d3f345d31e16ee0c7f073f9231a898f1f8f071b82e3c1b1e4b46a463c21fc968d70c78f7f9d064ca0d60c78fea82054d68e436b073f87e743e860a53361287b9c2e760b7b17815ad1e86d62ae6a5a3c22e4168a1fd50ff29b51c3e86584b32a35b51ec676083f305d8260cc2f965478bc69ba1a8a8f0b19064b824dc166e4947846783b3c145e0d2f20a3c7cbcfc8f7c47048e87f54f48e1fe53bc385c74d0f20a0ebd23d891c141e171d13d48373c5dea24ccb123c7f542fca7478be23c22e4c88e1fd50ff29d1e48cda0a0eb223c7f543fca4f8705079c11c3f6a66b8b823c2674e736606d04ce8b40cc7363fb52c7253e1e1912466cbbc3dba1c1b9d5787aac396e1c3e164187288156e1e146e1fe132508222c191617730479837cc18165eecb6c3c354c2ea60cd51bba5561e3e160c8b06b9823cc1c361f5b062d88922e30f225312268900ac30f0d9305295061e60422310bf43c36749ce63628b743c7f5411721fe50fa19941ce60e1fd5298387ed410ea09b50fa282a74e2aa4e73318382fd46c520ccd0600838f45c5a0a8d07468f24c16fa0b4104738339c142608d9041d828ec12f208070b7d8319c3e721ffd3b4c824b41c5a2224b983c2a7497555307854e9b9cac60f0b5305038341c4fca5f2b041d834ec112640cab283c332416a6085d052e8397412ba0d5d056b85bdc145e0adf0b9f82ffc17a61fd3054e9bdec1b1e0c19043687dfca40e6cfb04bf5481e3faa0b45292c9e4f4b00e08c50fa2831bc3dde0c2304a89f2ac995558078600838f43e1a73fb06378308c12a27cab265587bbced162f6506668ac54181a080d06bc82df41c7228e2b9fdd9fcc199a0c0d04069ebecebf67e7b07498ed92ebf70c01071e8218c562a3f4505be835e4174e0a61051d8389c3ece6c58bf7dc7f54199a088d0646948ac54420c75382582de2f5f70c011e5a89194140e0ba3041d87f6c144e0b410fe8836b2d9f71fd5043182fd458d60c6d06e3828ec184e17270bb382cb4462a1723046291eeafef70ac92fbdc3944bc596f7b8fbf87c34b6f6083b38de83034acf60cccadbdc7f541c7a0e7b05038271c199a080d06069e5ec16fa7e7b3f35835e411e21fb50fa45e5ee18020ba70fd3828ec2e760ca7059d8b1b410397e7b8600838f42e720c831fc282d02acf709c706e3820ec147671bd0b9387dc415d9727b850c821b479c61fdca13dc23241da208e9052287b64de15747b85e88f092a8f71ff30705835cc3de60e1b0fad8396cead9707b841d82beaa0f7083b051d85dec2df65fbbad1282ea2df771fd504ac87e541a4a2cd505bc51eee9d76646abdddd9e34aba55bbba5d183034101a6b2ab9ddc2bfc18da177eb1ddc38f499760b52beddc30043faa) (ReplayFast.packedGroup 6 0x4b6f0ff29fdbafbdf17cf25b787f5416ca7f6f05e785c74656e662307078313c105e471b04629a7ac1c9e62973e778353c2eca174f06c983b5414ca0d470ba3820ec12761fe705c39db6c2f461f84be77c33243faa1f9504788ddece94a08470523820ec1276177b0f7d97eeae1df74530bb28353c12267ebabfb7c7d0c9cde0e0f057282394fcd1576f840f8819c18ea1fb51fb356dbe3fca6b6faeb598cea96df096d34b7824742f3a45590b878223c1b1e0a0f0bc787e3c2e2e0e37070782e3c968d696fb0b7834bc197e1fff2fd7585be8cde0b1904e7822bce4de4dc6a737c33243e861f111ca6825e28cdf7c6f04678357c2fbe79673937c9574caee0b3527d794abaf8df0c01071e941bc1cea17750fba833d41aae09770767822fc137e0dbf3fcb541bea85e0a2f0b9f82ffcbf5f7aaf22ac93ebe2e3a080104648354c4aba657737a782cd43fe6080b06058282c1c16480f074a835cc2ee608f3057987bcc2ea673f704a58332c17960d9b05ad87d6c1a160c8b060d8396c3fba0ae9387b87e2414020e70bd57c9574caee52af059a52abe10fe26e7386354abe1aa67b2f0ba987ccc1b2a60af06058282c1c1608f3057987bcc3dd60c1b072d830f4b69e0962b057c23241c623add0f7487f7418360af3052d9d9c4cde60a62bd97c200411920d532407838c412623add0f7482f4413a226251b128d68c3fba727b06b9823cc3fd628a904b983a2c12961fcb04958386c3eb60e2b059585dccb59a0b8104e9837cc3e5609c12917952ec809d522f851e8354cd7c60e6304b1824f41d6616fd2b16550be11921fd5071e82d4c8e9e0d6304718338c15c616e3061b8303c3e5e0ebf0bde89574caee0b35044a9133c3f1e081538f39b094b39e480f07188eb743dd235a30fee823cc51521eeb0f8e8cadc8e3559cf8600833241d2a0d95044f825bc11e2172504238311c148e0e4704a3820ec1476093b069d85cec3fb6177b04bd87bec1d8e1f2705d48bc9c3dda5a251814830841a1944cf8fea9e4f413066f4f240783a541b2a089f04b782f9412b26548b7a7c23241c623add0f749a5dce7ed474fb6079ad3af69f594d134656d3e656e1f1cb5a7c23241aa6255d32bb82cd48d1e09833ac7838c412621ee905e8827443fba17eb0ff58306c1ae617730579825cc1d16094b0fe5824ac1c360d9b0fad8342c3e560a5b3a4592e3c8a8e4c4f36278a2a42f2a6d870f9993fdad89f684f0fea5313e3faa0d53074a8325413a654bb20279a13e12ae0e770f87985f44bc6083ea027c2004147a0d531ead82e0411720dbd04e087df411fa0a6307599922a971f0a3d06a982af41d7a0d3d0f9e87d4c11a63d5b1e875d63e18160a0b047982bcc3dd60c1b061e87c742f1a4e8f041b8203c596a178f157b89a329d1f454732758255c1cee7156a347c354ccf8a4ba522a397c3cd91e0e0b240787bcc3e660e5b04b15b23e11920d530718824c43dd21fdd0ff58306c2ee60af30f958296c12c61f3306fc85e52be1f08c9051e8354c1d2a0c952407838c412621ee905e887f742fd61feb040d8306c1ae61773047982bcc12e60e8b04a587f2c12561f5b0685835ac14b609d33a458398c12c60eb306519683c4fc60b3d04fe85bf41172648aad07c2004147a3add0be6835d412ae0e77052687c74968d6c0fa2ac85c74ffee098333e29151cf27a0957073b9055a901f1ff30505835cc15e6336915125ffde8cee0bcd25bb9dfda9fef767116de5dfde4aba6577059a9cfdcb98271f7050582b74744973f78464823a43dd21fdd0ff58206c18361773047982bcc1a160c8b050587e241262640107385c7de100208c92e6087fcc10160c0b05058382c1ae61773047982bcc3de6094b066582f2c1b360b5b0fad8342c19160c1b072d87f7415d21f890738828041a020b01387b91ddc14fd70f786a98274c11721f33337a9d9c414c617790b898268ca2d62c02a3bbc7f543e3e0cff05f294d5296ef08c912ae995dc166a6977074a832543dd244ed06b9915dc66d16577a7eb823228aef0a7f07379fb7419fd69778464895743fba0b350ff58306c192a17730579837cc14164bcd2c76824c28cef0cc93bdb824a41a524157363b5c9de17460e8305228ecb41acd7c77871e900dc16f96c77ba3b85cbcfc8d74778fea828f41aa67fb70bb187d8c14fe0b7f2b5b8f33418be09e528355fede11724fb713d4941aa9f6f73b70fea5dede3faa53b722a39eadc107e0b770bab822e4e76f1fe52e2b54ede19921fd5051e8354c157a0ebd0bb187d8c106e080f05bf82ea42ef60cfb041d85cec11ce17e714909eaf413ca0c5f05f88fc0cad6f092b06b987fcc75b97ab7866487f548a8e6e37365b8255c1cee0c1f05d482f949e496cb7bc9e96cdc117244b7345b8e5f2896f1fd50fbb962de3fca446ab45bcd0cce26e5f370bca87cac2ee6080b1d6e57cde3f8676711d6e88a543fe6080b06b985dcc94555b378600833243faa0e9106c887d5c1b2e59251cbe8d0cc17ca0895389b83a5cb46e0959046282cccf7ce0804b89bc28f47a920c2304a89d9c44a4a67aab71bdff5c12ae1f573c9e8e5f41d2a0c952d1bc7f543fca08d7171699d5c147a0e3d06a98332c17960e1b0fad952ec2ef209d306de9d1ec2efa0997381bcd7cc16fa0939201bc2e8c5f997fd7b3eb82324fb3a4fd78b74827a47d6a5cc0b3ebc28f41aa60835074a83254a5ae793d247e835cc19960bcb070d87d6ca976177906de8274ce8f6177d13d49a75e18020cc9071e8b8b45b2a35f305be82ea4151a08b10558832dc143a09390453833dc10760ba304738a732a5af0cc90fea839dc1752177b0fbd823ec19f6083b051d824ec2e7608e706c385e9c2fce62fd14909eaf43e6a09e5074f82fc4a9fa475733abc35cc91f9475786a983a2c1896092b0fad82f6c66d243fd04e982f4415661f6f120a82c4c10e608a3213d5155e1c7a0e93064982df467f676dab8abd055c10da0a1925a35055e3faa091d3d2b87c3c2e3a083f0ff28bbd4499a6546bd2bc7f542fca)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17916ea08237c12a209af0702820141bfa0b22eea0ca95c19bd9d418464bb9042e1e5259071483a2c1b160d73047987fcc3ee60e310498bc50410026fdd10a382144ed160b8106e885dbbe28308010fea82f34671a0951066f82e04135e1f0d06e882314b776176ef720c23243faa0c8969208d0cc99fe0cdf389b826bc118a67f33f7d82bd5148209310728ba9061c520e8b06b98c04b148308c90ff98f0441015d241846fa49063faa0cdf10a3831b4138e0dc705e385f1c10760a3b069d85cec1b4e1ffb0b7382c1cc0cee84106bc87ed410ea440307298254c1426756af420c7f541c7a624d063a8974be0830cc905a9825b5dd020a5d072e825741aba09f70497822fc3dfe17290454822e5e7024cff195b821fc955e6e871266824443efe0c3b051d829ec194e1f0d040e87fb41b260888f9c0c25fdeb0232b7043f92abcdd0e0bf5126685c443fb6083b0fdd82c9c15da0ced048987bc3eb031fd53c9e8d1ac1b1e0c6f0fbf92abc118a471b34f59417c3ddea1811e5a8381c147608bb0b93902ece5fa7cbd3d7d6860616863fb506d3820ec3e7640bb3e5e9e5ebdd030c01071eaac0415320e9904cc85cdc165e08410fde9371c3faa0863724082f3468664cff389b8260c189e08c5073c8281c1c0e0d07041d828ec1a7609e705dd8321c2ece16e714908254c10260b2314148301414aa0ad0f240c5f3dd102793d0b8e8260c179e7b99152b820bbd1030e0f438082f3c656e346b04178313c8e3669eb6c008393c2f526297253082d4c1c620931076885e448fc21fdd04e18348c12c60d330fcd82acc6a3987018fea87d0c3e224e6f04bc83864a825ab01b62b822e418020cc94f0087cc411620cb1055882fdc3f020c41049487ca4d2bed501064483524169236fb195b8c3abaa0308c9071b9e4f484b20983195b838a49ce60b7707458362c1ae608f30ff987dcc1c62a101225b8a95c19eda10184008ce3417020dd11e9d9ba64d3ad9e0184008300411920e3d05a9ae0041912793d212c8cadc1c524fb707458362cbad60d7304798230c19860ec32fe487fcc3f361f7319c6838c412620b81389b823fc1da20dd10bc882c8414de09ef17028ffe43e1a0b411266830341ab2752314148e0141b8db801cc009adbbb00374eb04646600611921fd5071e82d4c11860cc3076182e3cc3fe4fb721b59825c656e0d7f1a35823fc14de471b04629a7ac13de74eb060087f542f524a610718824c41da217911ffc8c354d3fe0b413a5e8e8141c720b8d06da8c782d3ff40bb06ac832ec7b422828b0ffc5e34e75a4eff2fbe83944448d4effaa7f87c72edff0e51054a824c494d21ff30405821c41ae6177305b58212c10d60ceb04e69db2c50094cffaa3d9a1ccd20554ff846482bac3dd60d73047983a2c18160e29049883944e75940ff846487da415924b7f27bfc39d412ae0e7704e78357c2e7e0cbf35bfc3afce2ad4b7f860083324f97e0e4104a083a4413220d910754826a417ae0c372cbf9b37ce2fd597f848e90dac1b3a1756b8bfc25b48cde6dbf353f85d5c11721f430f88939cc2e2e793d2d3f8d0ccc57d5a7faab387d5ad4ff1fd5071e8cadceed6736b1a3587d5c8e3608d7074b9a7ac118a099733df8b8b493b609e7041d8219c11ce1fe734ed884ec8aae0b7d055a824e41b1a7276b3dfc7f547f6a08790fdc8369c174e083b051d8221c1b0e08050b9a85e12db7f1fd52b5f8cadceed6736b1a3585c5c8e360e9734f582314132e380d20dfc2e5c2eca0d970fca82564df5a0804ab5fc5d5c11721f433f73939cc95ce3433315f9e4f4d74962bfaf9b9c4dcb46d7cbf871e82d4cf07e097d06be8238c19c616e30419830cc14660c0f305f9b37cbe7d60bf848e90dac1b3a0e7eaf9fc33243faa096d2337918fcd27e0e7f0fa196e6411ce0ce70f73820ec1476173b0bbd8311c16f60ba92c9f87e3c15ca089f042a9ca92b27f6c251a145a4fe1992436b195b9825c2e3a346b0bbf87e3c12de6c251781839eca0f6097aa31fcb75c13061f431a359e4f41cfe545304b787e3cc12e0a1106888c354d84a177f29529537c3fb5783f866482d4ca03e6c57296f83454162a1715043b8277cf2ce091d366f87f54f5be0d1d195b9825c2e3a346b0b87919bc8e3609af34f5823142ede7edf186a87f6c1876083b051d8211c168e6425054f85d94103e08f123c65fb7e701a0a9f0bb28207c11e2377b37dd93954108d7adf8faf87d0c12da466f37d39ae92a5bf5cdf048e90b7e86d60a9d3a635737e99be6cdf85b292dba99bf096d326f92dbaa9bf707b2d125937e18020cc938af87cc411620cb1055882aa417ee1f810620824a4d2be555f071b9e4f415ca08e504c18cadc1d6e0db705bb838f4874a2e2d1e9d8364ca732096504068f1aaaabf0c8905a48352461d632b72c525a57e1cf64e55103e5c57e19921fd505a993a7c14ba0e5d04ae87bfc1172539f06c792abc86d632b7304b8d1ac8e36097f0fbf831bcd3d61eef282f8e0343f3e1765058f8244c11e21f9504ac85bb4f74a08a4a82fc38f461aa0d110fed830ec1676083b051d85cec164e0ca70fd39cbf4f97a0b7d074987fb2a73f0e3d3c9e82b9411ca0983195b82c7c3f3e087f38638244c499a1fdb059d820ec2e760b27047387e9c19da0a5304068bbf29d3f0e3d05a99a07c11860cc3076187f541172709f05c79e4f415ca08e504c18cadcbf92171f042f93edc68660913389b829bc118a5bd530c35c27e19124d1f0bc687d0c3e223ce71a1999c7c14de7137164059c7e3faa0af904629c87c2e3e1765042f8364c1a1243ad2192891241a720d78a68fc30043faa0c7f21b58cadccc4660970537835fc8e3608ff04629a7ac13de4c1f239d9c87cec3f171f0bb28217cfb760a3921d682e34778a0a78b90fc7f543f2a0913047882564114a4fa517005307e61aa0a11068887f6ca54a083b04688b122d03f701f045c98ceae03f08b92eb55407e18021fd5071e82a641d32099906cc85cdc159e092f05979371c123a096d3ef79825c179e) (ReplayFast.packedGroup 6 0x1ff3047587e6c2fe617cb0bed8362c1596176b066d82735ac2208c90fea828f41aa60c63061187f0c17860a6f0bbc8274c452a08c507018280cb66a09ef12fc8217c2eaa0873056e97dec1c51d691851ea8a442fd61feb060d835cc2ee60af305b5833ac14160a5b04e6b584418461fc305e1836f41c06ad10d148fdc4412e60b730fb9835cc2ee608f30755823ac3f3617cb0bed8362c1596176b066d82735ac2208c90fea828f41aa60c63061187f0c17860a6f0bbc8274c1b7a08c507019c87cb66a171f04f7897e410be17550bb28d51c166a0add11497dc4612da08010fea828f48516c911061187f0c17860a6f06de82314e43e171f5a8887fcc10160d730bb982daca976084b0435833ac139a0e51054a880447df20a68d688c232417e654bb187d9fdeb6a230801060087c348e767523060682d041642090905c094e8c18a24fb3051872447fc22f41173088298c11b60adb0bb982bcc1bd61f6b45087f8463fe6080b0705835cc2ee61ef305b5833ac1cb609cd6b08dd9c4ed962294f308c354de8220a635508835cc15d61f1d33658eea41079aa1185b5827ad142309cd0400830043e1a473b3a918303416820b2105c09655418a20ceb051885dcc400e16eb1fc67d04618b608f30f7587c744b89e411d4089ceb5f022096d64087e0461aa60e1b068d835cc11e6574cd408da334e759c811f008835cc3eb673ad296688f54ead9e011857598eec3e3a52ccc008d2db4c775ffe1860087f5418fe736b21b583474f57264eb05c782474c12e097305b987dcc5072473b06b985dcc11e60a6f238d823fc3f360deb06c58336c118a69eb07319c87c13de761f11097f7871bc208b970708204573c1ede1845cb83841022f1e0c6f0c30041c7a17750fba833d414ee097704af822fc137e7f96dcf0c2325e3c20d31041485bdc2feeb1a1051b7c78619921fd53d5c825cc16e61f730b79835cc2ee608f30f7985fac3f360deb06c58336c2e36aae1055487edc101e346d2ae987f94d99a3591048e8b815d5c37ccd172a6ab8619921fd505a9a238468da55d30731824741a3ae8e1052e8397412ba0adf13d48363cd99a35913bb587bbc18de221304bf87dfc701aa1810fcf85d94424e0b1f063a96eb3d1c31fd531d987f94cd3588e185ff99f142f1e2cb504c1951f3c1c3bf6177b08203c137e6547053f6fd861a620a7732a3835dbdec30c01071ea9d842eea1f75067a825dc12be08bf3fcb69d8618020cc90feab55843e6208b1055882aa416ee1f430ff287f541c7a0d9d17168f4ecdd320b7d1af9ab584151a0e73050e956044275ad61871e82df46be60a8d30dd8be33aac3e561056f942ebcac31fd50ff29ba1c10fe6b6efcb0c232415ee1ef70f9f85bfc1bfe09c90fe48dd042fd60d7304b983a2cf5726e871b406058611921fd541308217419ae0ed7057b87bdc185e0e2f0b6f82cfc3e7e16ff04ff837fc13921fc91ba085fac1ae60e8b070d87f9564c24c7904c76c987c4c2346d4930c5c74aba5e2619b409ba1cb0aa55d4c130c20041192cfa1064082a0411220917044b87e5c1cae0ad706eb85f5c3fae170105e49080c3fe60c0b05058382c1ae608f3057987bcc18d609eb070d835ac18360e5b57d082d5c3faa0a9d0ff29ba1cb0aa6d20d7d0cd1b46881cfa1e1d08358c106e080f045785f7c137e0bff0fff99f1413061fd50ff2ace842f1ef3a1053f95754dd0df3a18b8e88a3b6743e3a10bc682674f69de3a1853f87c44dd0dc3a1f6d0a0e8616320c97049b82cdc3e9e4946f6d0fd6843f6e0adf045c942ebeb4308010464a068413020d31068b834dc2f6e0a770b7b837dc3fee09010764a4684146e08b958d0c7f542fca6b6ec8d0c7f5419125b6f2bc399283034340ff27bf89ea418020cc94a108390412820e9104c8836441d5209a905eb830dc12da597f5d90b8a8413064e6d063c9e4f468d64cff074b91c6ccf7e69eb04cb78a861c7a4e73725085d5c86d66097195b9cdac3eae346b238d8235c1d2e2e2d34f594f6c132de4a18400823243faa0e3d0f8898c1c2e2e5259071483a2c1b160d73047987fcc2fd61f730718824c4aace1f5719c68254411ae0b81074b8b8b41ba208c504cba5c84e06dd721849c9f1db2e430b59073c828e4172e1fdd04729305b76430801046487f541c7ad92106449e4f4a4b20983195b838a49ce6175707458362cc60e0d73047987fcc3ee62e2d0718824c572421f5719c68254417020e9706e882314cacec220dc90cf65c11add9218feab188413064e6d05a18fed468d64cff06d382e9c2f4e0e97238d87d5c11ae083b051d824ecd3d61fe7050b82f9c132e76db22ab8a4843dba17a31009718863faa0e3d2739af0842eae436b304b8cadc68d60e97238d8b8b45bea08c532b39a7ad84430b7d06bc824e4132dbc21846485e34fdce72e70fab8d0cc99fe7137124b9dbfdd4819421fc10824749b8e6c573cb390b7bf0430e3d05a9afb0412fa0d7d04718338c15c60c3305198303c12daf7c1231f8b75c1306793d0fc782bfc61aa0a0904ee830ec6f0a0c1cfbe0ef70413061f433c9e8d1ac99fe0e7f0fc7825bc2efe0aff48e091cec8e360e7b04bd9a7adb002083b051d82fbc2f520abb045d902ecde75bdc1860087f5414a608e70b7387b9c10760d3b0b9d8229c1a0e0bc705bda47041cfed1c11a19933fc15fe713704b7823141af2228506469a7f3a38381c10bbf6470686d6171d0fc79b0945e0581c185fa9ceec1d99bec1866482d4de0820da9068a82c542e2a1f15043b82b3c16be09df059485f4c18021fd504b69599d7e82171d304b8cadc2e1e08df1a358337c135e471b04629a7ac2ede98c1186aa130416863fb506d382e9c10760a3b0f9d83aec81760b413e5e82424ce7584c19e5a8f594140e6ba71232663061c7a1fdb061d82cec10760a3b0b9d8219c1b0e1fa71fda9a76c16fa09392c196fd0611920e3d043187d7c3e869d410f88893342e1e1fdb059d949641076173b07148221c138e0b67047387e9c1d1662fd06b987fcc1262)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9bf05a2821b4d8ade409851e8354de8a2d009055e83af41ac60ad30beb82d141432086d40b085d85fbc1d009e1f882d1410da0a196278b3fc5e8a21f17049b82cdc3e9e0c2f50a873fc702c2176163f88295c18ee0e5f059fa98c43e1dc7f1d9f8b6fc557e2eab140b076fc7e8a21fd732a382d5b57e38bf105efadec317e3d8f10ffba73c367e30d31048b87edc3deea631071b70fc7dbe20917059b839dc3dee0c0f46787b7c63faa0e3d05a9820550de208e30671830cc3fae1ff70f9782f7c1d7e0dff063e82d141432086d40b09c79c2ec2091d3612822e4180291710fa196e6411ce16e70f73820ec1a76173b0fed85dec100e0d0705bd85d248d721f490484935ab0de30b457578830bc1432086d7bd87abc7d9e2b4f149788286410da81610bb0baac325e3086d4e788286502c2176168b882d5d49e2436ace78c2865f1e1ecf1842e82b5c2e7e8cf185a28286509e1b4f1fa288295c1cbe0b3f38ab693c6123ad7b0e278c7eb512a184f18436be3c7db4217615bd8763c7e8a2086d362bbb6854c6217610fc7bb78361e30c01071e82c6415320e9906cc8225c152e0d370b9b8333c139e092f045cb0dc44f521fd50436a05849b8e1761048eaadc43f6a9b717d188383b36e31f432a09825e356e30a7905038341c10760d3b0bbd835ed4c6244a3070770dc6179e1fad39b590dade2a2091d068e89ea4a9d60c4f40b09825cc9d67ab90bb0825cc16e61f73238d835cc2ee608f334f587e6c1bd60d8b066d9c3bc9f41d171fa289951b22e3efb15fd8bf9c42eae0e7f48187f9c618020cc90feabd1443f5a736b21b5b0544123a0d1d563883a441b220c3740b09825cc9d67ab93311825cc16e61f73074b91c6c1ae61773047982314d3d61f9b06f58362c19b6099707318e034837e2212d638e31c42ffe99b0c638c38f416a6b7b104718338cd84a609732758bc0c8e76177f3311839ec12f6096f057f91c6c10760a3b34f582aec117616fb05f7902ecb44a6f3adfd8c7d7d9f621fad39b57bec6187e1fad362b73ec63ebe1fad69587dec63e2e83a0dbd8fd1456761d7b18664bd1441172d5b10698832a4122e0b370fdb839dc3dee086d5318a2ac41c8ab3b1fef0bb683a7630e3d7a288271c178e17c7041d834ec2e760da704f385b9c160e292106bc9959c7b2a0e52ead8e66c4182a1f970bdb8233c1abe16df0436a98c5a56199b1fa289951d1d623fb50436bd1454362085d0fdf9f15d7ca1a1b1fa2882d1502c2da5175a8a1ac5e8a20ad705ab9f15d12a18eb1fa2882d1410da81617558b6945d6a2fab14358edd45fbc1fab1fa2882b5c16ae718744a87aac619ae0c2f059fbe58315630cc97a2882aa5d5c1d2b1866487f5416a60d15058a87c5418ae087705af87f7c165217d30b8782054f2ce091d53988260c168a8631060087f55e8a29731046f87d0c7f6a1f5f06d382e9c3f4e0d1d041d828ec2e761f3b06c382cecc77a1fb53311826bc19be471b205d9a7ac1682176f0fe8971632e631f43304b87d7b4e631fd57a28ac4c4179a0b453cb39825c3ebe86314698826bc118a67f3519874cc61c361f5b062d9b3334663f451066f99934fdf6080d060683535e8a272a718829549b1a630c23066fbd1441172442b04a8aa4c43e3a72a70f869069c15d616eb2b159cf1b52630d536b18984ac192a692ad898c237d6c621f5f05a29e59c1a3a64eb4318bd144cc4609af066f91c6cd3d62e05426085dbb6c631f117318758c63faaf4512bb7798c7e8a29240d318c32241172fa30c318c5d85db41fa31fa28abd45aea291d16da8aa8c6123a08c90fea87f94168a525976d09e4f42ec20e890bc48d9a43ec2098304b982dcc3ee60d730bb9823cc3fe608eb0bf58352c2f960d2b06c582b2c2ed60e2904e687da51ba26c57701885d5c1cfe0b774818c21fcb8ade031860087f541c7a0b5365e88338c15c60c0f2dcc82bfce47a08e70b7387c34f37a083b069dba34418f608a7068382fbc143a1f451c6a883641111cbd18664838f5e8a2ede104d48235c5c5a1f0d2ad2996943eae080d3cde8d7cc16fae8d16b908265b1ba30c01051e838f5e8a20a99074c824bc195e0bcf04179d63412f21f0d2ad282d544fca17cf746882c4cd9160ba4c8e8c33243faa0da9062b821dc159e0b5f0fef87d7c3fca1f43046487f55e8a20b45292cbb684f27a79670bb08d9a4123a097305b987dcc1ae6177304798337c3fe608eb0bf585f2c1b160acb0bb587c341c5209cd5a68821d43e8a46270bb78851c3eaae8d0da68fd145c1a20bcd3cdeba3442ede768b2ddd9d48c135e0af5207e7a346147a0bd10518825442ef276cb07428380c4529e0d1fa288851cdfba768b333585dbc103e1f55064a973d35ea389510b8ea45441abe7966dba8fd145aea30e7504ab839dc139e0d5f0b9f83afc82ae8350eda8ead44168a4dc6f5a8c7c5c8a8dab51e1a882244122e0e570feb82d5c168af45154a89951b86a308b97ea860d47e8a29d50fea8fd1451aa20e754ea8c255c1cee173f075f92d1b1aa30b45362bb25458aa20d1713d4aa544fdcdc5518feabd145d2a20d310b7b87fdcb16de951bcda9b71b52a3176140b0725462eae74c6c4a8c5e35e2a3be5160a8bf94522a30b1904e790dab42a30a2f20a3705462e3a0e0f7f28c22e55ca1be51861782cfc436e926104c76b947b4a2b6510b8e85c5d24a1b651851ebd14514a20e7504de8295c12ae0e770b9f9adfbb4a317970fdb8257c15be0b4531d9629461002d251064090daba4a3454721b5649463faaf4510b8e82c5c3f1e088f050787c3c161e0e3706c787f94168a633afa28c38f416a60a7d073e8230c19860ac30761838cc12660dd705eb837dc17ee0d2f0f6f832fc2dfe1fff043682d141432af910bc6a09842ec2081105c78aa05ffc1af91863f87f553722793d04c1a06845f4a36690bb097f2412e60b730fb987f95db219b918fea82e3c102a1f9d40d085d85c722256917d2a0043c7231f43720897f2411fed691070d8246c1a36ed9186b985dcc11e6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xf4514384830541a2a0b150b8a87c543f2e0c570bdb821dc119e0acf06af82d7c2dbe17df0fef82ca42fa6d7b1048e9599b0e13eb090717822bc168a0a1958787ac2618020cc97604829041282089104d48345c192e085704ab83b5c106e0c3705a28286410da81610bb0a54242eaef1511540a70232a13178d7e0485c5c3faa08150fce822e43faa0e3d7a289fb9c3e86c2090fab8235c3e1ac609221583a5c118ad3b10666825b4c60e2e2d040687c741af20b7d057587bac12720d730479b4cc4132dc609871ebd14412da2e2d32d287c74101a0aeb0b7582df41ae61773040182dac19d67bcb114a7082611aef45126737f02619121fe15518aad43381308b948b87b027c8120e5707678257c3e7e) (ReplayFast.packedGroup 0 0xb4513d48286410da81610bb08332416a6))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 32 ||| pos 39 ||| pos 43 ||| pos 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| neg 84 ||| neg 106 ||| neg 107 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 32 ||| pos 39 ||| pos 43 ||| pos 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| neg 84 ||| neg 106 ||| neg 107 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed34Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 32 ||| pos 39 ||| pos 43 ||| pos 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| neg 84 ||| neg 106 ||| neg 107 ||| neg 124)) (b8 : f 8 = true) (b32 : f 32 = true) (b39 : f 39 = false) (b43 : f 43 = false) (b46 : f 46 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b60 : f 60 = false) (b64 : f 64 = false) (b72 : f 72 = false) (b84 : f 84 = true) (b106 : f 106 = true) (b107 : f 107 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 65, 78, 86, 92, 97, 106, 113, 120, 128, 144, 169, 213, 215, 249] := by
    by_contra hno
    have : (neg 8 ||| neg 32 ||| pos 39 ||| pos 43 ||| pos 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| neg 84 ||| neg 106 ||| neg 107 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 65 ||| 2 ^ 78 ||| 2 ^ 86 ||| 2 ^ 92 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 120 ||| 2 ^ 128 ||| 2 ^ 144 ||| 2 ^ 169 ||| 2 ^ 213 ||| 2 ^ 215 ||| 2 ^ 249).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h78 : (2 ^ 78 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h92 : (2 ^ 92 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h144 : (2 ^ 144 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h65, h78, h86, h92, h97, h106, h113, h120, h128, h144, h169, h213, h215, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 92/2=46 by decide, show 92%2=0 by decide] at ek; simp [b46] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek

end Packed34Bank.L0Data

open Wedge in
theorem coord (q : Word 6) (x : Nat) (b : x < 64) :
    pack q = x ↔ q = (fun i : Fin 6 => x.testBit i.val) := by
  constructor
  · intro e; funext i; rw [← e,pack_bit]
  intro e
  obtain ⟨v,h⟩ := recover x b
  rw [← h] at e ⊢
  simp only [pack_bit] at e
  rw [e]

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed34Bank.L0Proof : Packed34Bank.R1.H1 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  let p : Path := fun i => (s i, q i)
  have g : Good p := by
    refine ⟨?_, adj⟩
    intro i j h
    exact inj i j (congrArg Prod.fst h) (congrArg Prod.snd h)
  obtain ⟨w, d, h⟩ := projection p g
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
  have ne : (p 0).1 ≠ (p 51).1 := by
    have i := congrArg List.head? sh
    have j := congrArg List.getLast? sh
    rw [List.ofFn_succ] at i
    rw [List.ofFn_succ_last, List.replicate_succ' (n:=f)] at j
    simp [List.replicate_succ] at i
    simp [List.getLast?_append] at j
    simp [p, i, j]
  have dbl : ∀ x ∈ CertH5.ports, Double p x := fun x hx => by
    have lt : x < 64 := by simp [CertH5.ports] at hx; omega
    have hx' : x ∈ ([0,12,48,60,31] : List Nat) := by
      simpa [CertH5.ports, or_assoc, or_left_comm, or_comm] using hx
    exact (h.ports x).mp (Carries.port (has x hx') lt h)
  have sub : CertH5.ports ⊆ d := fun x hx => (h.ports x).mpr (dbl x hx)
  have nd : CertH5.ports.Nodup := by decide
  have r : d ⊆ CertH5.ports := by
    intro x hx
    apply Classical.byContradiction
    intro out
    have a := (List.nodup_cons.mpr ⟨out, nd⟩).length_le_of_subset (List.cons_subset.mpr ⟨hx, sub⟩)
    rw [h.size] at a
    exact (show ¬ (x :: CertH5.ports).length ≤ 5 by simp [CertH5.ports]) a
  have sh5 : Sheet p 5 w CertH5.ports :=
    ⟨g, h.nd, nd, h.seen, fun x => ⟨dbl x, fun z => r ((h.ports x).mpr z)⟩, rfl, h.area, h.balance⟩
  have ph : Physical w p := ⟨g, sh5, ne, dbl⟩
  have m := ph.model (geometry sh5 (by simp [CertH5.ports, List.subset_def]))
  have sz : CertH5.Sinz.SinzModel p w := ⟨ph, CertH5.Sinz.badCols_bound sh5 (by simp [CertH5.ports])⟩
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u0.mpr trivial
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := Packed34Bank.L0Data.last (CertH5.Sinz.extAssign p w) (Packed34Bank.L0Data.link m sz extraU0 extraU1)
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, true, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b46 : CertH5.Sinz.extAssign p w 46 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (46 : Nat) = CertH5.slot 45 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (45, true, false) (by decide)).mp ⟨i, (coord (q i) 45 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b53 : CertH5.Sinz.extAssign p w 53 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (53 : Nat) = CertH5.slot 52 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, true, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed34Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b8 b32 b39 b43 b46 b48 b53 b56 b60 b64 b72 b84 b106 b107 b124


namespace Packed34Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed34Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x34d814da026d0e360636c08d810da006d0fd607d6e07ac087d0dd682eb00eb61dac007d06d602d6f04d600d687ab40d58355b0556015687ef072b706560256822b401583e5b0796039686cb02cb7c06583a5a0d2d02960496c02583c5a0e2c062dc1458045a1c2d07de0616c0858105a002c1fcde0fcc07cd0de682f300f3607bc1dcd06e602e6e09cc01cd0f6683b301b361acc0acd01660ddefc3998199a04cd04660066c3e981e9a074d0da605a6e034c1e4d07268093071360c4c044d0fc603c6f0dc605c682ef407783b7b06de02de826f006f70f5e075e81af43578157b015e0e5e832f012f7c1178017a1d8d06c602c6c1318031a1e8c0e8dc0d18351a0a8d01460646c0918111a008c1f0de0f0c070d0d8682c300c361d0c0d0d02860486e1e0c1f3d079e818302836020c1c0d06060206fe080c000d0ffa83fd01fd61bf4073d0d9e82fd00fd7059e0efa837d40be813eb00fa0f7a83bd01bd786bd02bd405ea1cf40cf5823d07dd41ee80eeb86dd02dd406ea1d740d75815d025d43ce81cebe06740a75019e874f071d60c740475043a003ae1fb40fb503da86ed02ed603b41db506da02daf04da00da87ad41a781d6b029e035a86ad02ad7015a0e5a832d40968116b005a0f9a83cd024f7e0734013d0d9a82cd078f60e3c03350e9a069ae05340935009a878d038d60a340235031e051ef0e1a061a810d40478106b001a0fea83f501f570dea05ea80f543878187b04ea00ea87b503b57c0da835aa0ad5021e016ac39a819aa04d408d5c3ea81eaa0755041e0daac16a806aa1d540d55e0554003d0fee8255005560fdc0655052a012ae1c540455042a801501f760f9407950dca05caff01ca0eca8365437b80b2b04ca00ca87a541d2817bb81a506a54152a029403dd832506c541628062bc1a283bba0515048a0f0ac1c280c2a0a140215c3828182a0415040a07f2c17c807ca0ddc05ddf04f200f287b941dc80dcb0d7204ee82b900b970e7206728139411c801cb0fb203b286d902d978759035940aca096401658799039940cc814cb80990719418ca04640865801907e941f480f4bf0dd205d280e943b481b4b02d204d2806943d481d4b81a906a94154a02a401dd8729032940948014bc3db81dba06dd0d6e0f92c1e480e4a1b240addc164805ba03250e6e0e92c1a480a4a09240125f0f120712818941448044b0e12061281090209700120fe283f1419b80f8b0de205e280f1077178371013740b8a09c401c583b101b1411b8358b82b100374058a1cc40cc5813107d741188018bf83d707d141e8a075c074586d102d14068a1d440d45c0a88128a01450f220722c0c88148a02441b5de1c440c4502228211001161f840f8505ae01aee07841b8505c280e1075761d840d8502c204c2f806107a141d0a06841a8582a100a143908190b812102214010a1f04070586c102c1406083a0bc1a080a0a090500820f02c1c080c0a0a040805c00083ff20ff903fc06aec37f00aba095c0bf9f80fe077e41bf205f809f9807e07be40df002bb80be073e419f204f808f9803e07de41ef00ef3c16f006f21d7906bc02bcc12f03cf21a780a79c04f038f20c79023c043cc00f03f720fb807b9f0ddc05dc80ee41b700b7304dc00dc87ae03ae7035c0d5c832e409701173005c0f9c83ce01ce786ce02ce406721d380d39814e024e402703cbb828e030e408720838003987f603f640fb037b3fe0bd803d906ec8397019760a5c09d9012e807607b67076c036c8717435b015b3016c0e6c81360317781170217400ba1f9c00d987d603d640eb036b382d600d643ab20d5805598256005643cb01f3be0e580659052c809601e760c580459042c002ce1f980f9903cc86e602e6603981d9906cc02ccf04cc00cc87a6437381d33034c0d4c82e702a67014c0e4c8326409301133004c0f8c83c601c67e1b180b19018c87460346605180919008c878603867030c050c80e7404303833060c020c82060006787fa03fa40fd21be80be980fa077a40bd013d3807a07ba40dd21d9c1ce98367016741338033be1e9c04e9074e803a07da60f6807690db4034ee1a9c1d69054e835a025a61e680e6903340e34f06340234821a400d03f5307d4014e81ea06ea705d401d4876a40b5013530e4e064e812703aa7f03540d5482aa4055039530654044e87ca41e500e5386ca02ca40652009c0d29824a004a43c501c53c0c50145202290e140614c3e381e3a0428071dc105000521fc907e403e4c3790179203c81dc9f06e402e48272403903d9307640d8e81b202c770d64056480b24399019930464006487d203d2781d206d24063a0b481d1d80d2075241a901a3b81520252402921e480e4981920292404903893f062402248212400903f1307c403c486e202e2701c40ec4836240b10131300c40f4483a201a2786a202a240512051c0c8981220222401100e13824702c2406121d080d0981420242402103c13e0e080609050480820702600081ff107f803f8e1bf00bf101f88047078761df00df102f804f8f03780d7882bc405e039e306780278823c03877030e050e803c43ee01ee305b801b88087075c7f835c025c402e20e701c1d829c009c438e20c700471c183800e21fb103d80dd8c176007621db00db1e05b009b100d887ac010760eb0081d05580158e0cb004b10298824c004c61e300e31000e0ff6f83fb01fb437da0bec03ed87f403f440fa03bdb86f402f441bda03d01dd18374017b413d813a3c03a003da1cd106680268c3dd81dda08d006edc01a03ea20f5103a80da8c16a006a21d500d51f81540254435da01500e5181940294404a038a383140114410a20aec005187e403e440f203723c172007221d9106c802c8c03203d220e900691c3520152202910e480248c112001221f100311f0e88068880bb40a2039db04880088833b0384703080508813b43820182302080408800407f8783f801f8417c203e01de183780178413c003c387b801b8435c20ae01ce183380138411d811c3f803807d841ec207601b6182d8003b406c21d600d61c0ac012c201610f300330c14c004c21c600c61e04600861003087db01e861ba00ba101d00ed0e0da005a104d0806807a860f6c0ea103500d50f82a800a84394204a000a187c803c840e40364382c800c843a420d2005218248004843c401c43c0c40144202210e100610c10403f82076c0fc1c0f8037821b6d0ee004e0c3d801d8206c00b6df86b002b0405821cc00cc180db013041180018387d003d040e8203400d4181500250402803adbc1ad81c82064105200120c3880188204400841c00803f020f8103c005c0c07003b02056c0d81f02c004c087a041d0035030540014087200320704b600b6812041100010307800f3681c006c07839b02c0406021d000d018240004043c001c03819b01804140202001c0183000100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2ea98f9082f426d530bb505768b2a43eb60b3b06438d2a41a192ca991148392269530c0107248212418920d610754823042ea20d5b05ad828ea76530edb0b9d4aca619d22e490fe882acc13a60aeb14948dd84155d2929941882aba62530cb913708200c6c512e2986368eb226c530e4905da88824190e1f5b1114c38ec1b0e175104d4831324853342104004e0a615d2364918a488b2240532c010f754ff2615820b8097e4c230c19860edd05c187c4a5793094506824cf2614920be30bb982e6c72a217c892e4c20043ec20de105c04c7261b0e1f5b06434fb26668208c09764c200413c2176105c04eb261da62ac984e98cb2616d61f9c9164c2ed41c9a098706c382d6c3eb60d5b045d82cec190e274917248383a4e930e49064a82bb41a1a35491ea4c3ba413d20d289aa4c300410920c4906b08f88262930c951724832941c1d2e49860882aba6c933e891488499263f221fd09d24c7d6c16752a498400831b417120d8904d8823c417012449876885f4270930b6b04e982bac6ec236d09fc4c7f4c1ae52f89840082dac11d609d3061983b4c1b663d509ec4cc9843f0d2d8985b5823ac13a60c33057582e6c113626e09f44c261c1b0e178705ad87d6c1bb60d5b045d833ec3f0e0b3b0643823ec76112889855982ecc13a60e33057582e6c19362d109d84cd0241cde3b911a8485f4411a22c089a84c2acc176609d3071982e6c193626e10401888226c130d89043485e7274130db30619823ac6a21220985da833b43e192c099c88823fa68130c01064a8f2c416323371070782abc63e21fc5071283094143e0d9f0bcc823943dda08c1073c85fc413aa084898f8c2924192a39711bb082ce459a20e0b068585f443fa209d30fe9823444ba2177306e585f2411520d91062a898441bca1f6f15b8c381417f1337196b882aba46e308d11288823fa5ae30d251cb88dd845061397184008292415d61eeb06f58274c3fa60e3305598382c11e60a330be887f44147225d104d085f241b220b809038c300416c20ae919a8839bc716209d3055985f443fa208d104c88a444130e178705ad8376c1ab61f87047d8f2c4144208c1073085d3411fd3cb190888325259630c01068882444118138b1860083924192a0aeb05578dd8450620e0f06888244411820d5b046d82d6c19b60d3b04c382aec5222099105a887f441a522cd1077487f141c4a0c25050f8367c1be21eed1c18c25c42f11283186928b3442fa21fd10468826445222098705ad87e1c6da20b9d068e87d3411fd25d187248325417520ed1069487dbc1c0a21609b68c21743ed608eb0fe9830cc1a16089b1fa84b34610ba09b305d987f4c1c660d0b064d8fd461a720b3906118208c19fa09bd076e4cd467722295105574f5462fa21fd1066882e4417013951858e87c4a52a3080105248dd8458a209d3076985dcc173626e1064d838cc78a30bb310c84b14610ba0ab3070582c6c3fa20c23041187e0c13720edd13c8c33f412713b9184008292415d61eeb06f58274c3fa60e330559823cc146621918be887f4417221f9115b049a461002085d076982bac173626e10f8d87f4c1a160b39069c87c6411320b81046c83b726e230b6b04758274c18660aeb05cd8226c5a23376113704d44618da1f9c9288c23d42e9939118bba85d3252230bb507264c4463f6a08c09088c25e42eaa0a789708c274c15661fd09308c20041c160d0b04e987f4c1da609b305c082b442fa1381186d98a0467cc21f9c9808c217417c608c306618df861dba1f130f7587f4c3f3533e18ba982e7247c30a490fb4823a42f9135e18bb9823cc15e609d30fe9838cc16361eeb042d89b8610ba0be306118208c3f060c431670c3b743e861f129270c39a42e3938e18b8e82e7251c31fa119804c3862eea08fe9070c274c1d953f61873687e725ec30bd307594dd8610ba0a0318904ed8617a609aa95b0c5f2419a20b8091b0ce08415d53d6184468b58610a20b8c9ab0c290c76020c510b8d8b3043f7121619d30832527cc30c3304754b9863fa61f6a9b30c38e419420b389d30c3b941cf12a618f868c98616b608869130c30041c920c5d0bf182c8c2e4608a3048f85e7c4f4208491290831224f430c01064a834ec16761f3b05ad87d6c1bb60d5b0bfd8329c11820ae3053882354188936a191608bc024d430e7105904ea861da60b809550c5f8c4d820de304f183a8c69430d6306c9492861a761f3b05ad8376c154e0ca719e04bc861002085d0fac85d641dba0b811190c37ac7a430e3305194b48619b609a71360494861be2087105388f40262430903076e4848618923e218738823025c430e490424831241be21fb106944c88617e20d289110c274c16353c21840487db410913421867085f841701382184e982daa50430bcb0611880861866089a9fe0c356c11b60b5b066d82c9c134e33c193608278a478326c106f14f706111a178c96e0c2bac2dd625c184e982f4c16d60e6b10e0c5c742f393ec1857087f84170136c18bea89b06192a17e305698334c1b2522c192808271a7983170505224b30617a60e8a9a60c336c138d24c18460834f413b60ddb05e3483061dba3f4184e982baa5e831ff104244dd06158e0b5b069d4ed0616b608ba95a0c2124668309f1069448d061002085d040687fd4428208fd05c082ad41db92141842e83b4c146609d30719824ac16360deb0ffa8208c184608fd075e83b72708308231420c2174101a1ff5065a8be0611fa0edc9bc0c292417c60ded05ce4ae0610920c4905f8831c41a512d81842e8301410460c231740829741d7a0b7519804ba0610ba0edd067e824e41a720e2505cc48a0614920be3058985c4c2f912481852482efc1cbe17c89840c317410fa0c589f80c329419292f01862e87c0c2e060d3c9d80c333414860c229980c2b341a0617f49e80c23045a030d29046d8940619b60aba9c80c31742fc60c8304c1831e41cdd2e01840082924145e092f045782e042f9217d31600c7f4c11e534018400829241da6177305c0824fc2f91) (ReplayFast.packedGroup 6 0x3b558fce8ad565cc20d7299aac3a2417120a250f784b55611763b0505ad821d4110e0e47066382c9c50092e558512820041492085d0ff4830641b1e0b4f0be485f9419e217449c2ac274c6801285595228dd8450412055866d85bea7f2b0c950fb1834541c1217c49dcac3254158e347905ad82b4c4bf12d9598f282e026b2b0c01062e8221c164e0ee31e728268c17463479069e833d417b20b0d114ac31d411813c958724822ec14f60a070ba3834a41c1217c50bd6833d415ea1fd8938ac3924192a0d55058a834547a2b21f906944b456136a0a010f784945618020e49064a831742fc62165059385c9c16b61f5b045d87bec140e0ac705538299c2ff60d2913608234c1c120d930be28371413460dd904ec82c141a7a08c105728216416e20e449cf2cf3946db2344498f2c5d6415e20cc49f72c317419f60afb05ad87d6c110e0ec716fc48b9619820b809e72c31741dc609e304d182e8c4d8234790753834f43eb60cf5123249d962fca3b6586788231256cb0c0105038e1942f8a1f050fb882424151208c1066085ec242cb0c5d07718278c13460ba313608d1e41d4e0d3d0fad833d41bb22465851387ff270cb1efb050382c141389206587248f52419292fa596588276c454a23a49dd2c5f8c194e0ba716bc48e96192a35a5062e4b6962f221fd09ad2c356c13b63b851fe082d6c1bb60cd3073182c9c178e2bb89d52cb2c413b630391152c376c178e2f009652c325418ba3525077482fc44f8a084905d18268c1a761f3b1a3c82d6c1bb60d3d05538329c59f1352587248325418ba3c2505d18268c760a34790694834f413d20c7105b18928418913c258724832544f8a0bd504f488b12504b1f19064c87d92404b08250532831525f8b29850bc44df163eca0c5493e2cb3145e8236c495e2c5f8c158e09c705ad8336c164e09a713608bb141b2531c5975c836ca438b175906ac838525d8b096305714db1618023039166288482558b0c9506528243a458b0de3131c834a2598b0d3b0f9d82d6c1bb60aa7065388f02418b25c90be84fd16110e0b2705d382c344d820aad04f14cd16179a0a2c91a2ced842e353d4585f182c6c2e3609d305e982e6c14b608530f894f9161d8a0b249722c200410ba0835051a83632548b0a4905f183a94134a0c549622c2a9c1b253445862e82b1c184e0d3d067a87ff2408b1fa305714fe1612ca0e8497c2c5c1418893785848485eb24f0b26d904a34ee162fc60d5b046d82d6c19b60b2704d3896161b2626c114fc4a6161a761f3b05ad8376c154e0ca71342c9b0415c53a8584ec85fc473713285840082ce41c720ca11a42c204417012485921482ce2710b0c010724824c41a621f89046b4bc16100217e505128e812760b0c5d045d82aec1d760b5b066d8376c164e09c705d38f3e2620b0801064a87f142e4a0c2f0bf28e81619e20ac504b48268419b13c05842e83b7416060aeb04e985faa500b0b0d064a82a7417460de3077182b4c195a091d1efc4cfe611a60d9291fcc32b416593df985d182cb25bf30d3d043a82c324bf309a305938378a53f309a306f14c7e612c60d9290fcc5f8c11760ebb05ad8376c164e0ba7197cceee419c522f98bf88212279f30d3d167cc9b04477134f985ad85d1a49f30b63069e4e3e619ea0d3c947ccbb64150d30f992dc85c9a41f30c5d0bf18221c150e0b5b076d82b1c154e08a7069e8b5e61b2626c107318278a72f30e03060183b7262f337611190897227cf30c010bf18356c2e8e0aa704608364c15ea0a0904b185eb268f317e305638271c16b60cdb05938269c4d820d9304b18278a777309a306c94aee61bc633b985d1834f247730b6304f14f6e63e2a0d9296dcc22f41db935b9860e8314a4b731f5b0fe34e6e6109217c518dcc92e41a7521b985b582e727d73089b175cc30cc6d7308eb05ce49ae63eb60b7b06bc4aae6140e32b9870382d6c3eb60d0707538db0249730b5b05034e2e619860c150f7c4c2e61c920e7f05af834a25e73085d05c1890e418453b3991f085e7256730d530bce4cce62f063a38919cc2b0c3e26091b05e985e6a4a730b1b044d8274c1866177304758b8e647c21f9c9b1cc274c679126399b6c822ea74730e0306114a8e610aa23e1161c8208a78730e0906e24b0e6444217729a1cce0842f3924398f9e8214a70730bd504f14a0e676c2176a981cc356c11b609db05ad8336c1bb60b2704d382f1c7bb123d9956482baa7bb30c5d0bf18ff044d820b6304b18378c43b30d3d1f6cc3a8c1b252ed9876d8229a6db30b5b059349b663eb617269d6cc2f8c16d608eb04e9830cc1736089b14ac493661b2a0a9505624a3661afa1f52986cc200410ba0c03070183b7415d60deb04e9838cc15660a3305e885f4415823959847082e0252b31fc318acc210c3e25215985cd87e6c13a61fd3055985f4c5d9217d0992cc292417c617c90728833cc15e60c3307198322c10b61f390f898de6616ca17b893ccc28b41cd93b99842e85f0c10a61f3d05814f666192a20711c148264460320cd505aa8fc041c1e0ce9198c82ed479320d5107378b92466a13c99860083924192a08c106ad82d6c1476087b06bd8261c189a09a90ba88a06418f13319860085e0412da2ae9064a8221c190e0b5b0fad87e1c18f60b7b11b882f4415660bb304e9838cc15d60b9b064d8c4a47202281984528296260332b2917f48383a7fd32ea90fe84bfa618020e49064a87db47ed20e6f06a882d444dd20ee90694822ec15760b5b066d8221c11b62ae9046049ba64ed232e91574c2bd46ed132e986008392411820d5b046d82d6c19b60d3b055d883a6644208489fb4c32e452d12f698482833126ed30bb5068649da618020e49044382a1c16b60edb06ad822ec2e762b4104604a5a61c920c9519348daa415520ee90ba8834a476820a3a9934c30041c920c950fda8248412a237a90774834a411760b5b04438cea26f530c490b9d83b6c150e33a9987083432475325c91ed4c3b4c2fa60a3304e987f4c1c660b1b0fcd837ac4dc1)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3e43142187e7c127e29430f8982e6c2f3609d305e982acc1c160b1b048d834e4104625438561833e42fa1294384218308c468a2e449f21c200410ba0be30bf48363c169e0b3907058342c13a61fd305cd87c6c59052843842e8e1246f023e83076e85e0c18460b1b0b8d87c6c13a60bd30fe987cac13560d0b044682ce4177a0d8c9f41c2f8c15d61eeb04e987f4c1d960b1b0fcd8a9145907315906114d20e10ba0be3046e8337414460e2304918348c1626171305ab8377c1d7e0bff0fff8397416ba081307098b7f4700622810bb987dcc13a60bd3070583aac16362803059c834e4104638f5135e4e00e545a2ffc9401c246c4005300384048e1f24007090b0b8d8b7325ffb33fd135e8b1f477fb09d315fec29ac71c133fd9b668a5d410a22e1096fec2924175209491cfecf2b463f929fd845c839e263fb0a491b7e8ff345dfb0e6905ce4dbf64d7a09d307698392c1c362dbd05cf820243ec6387d171a8387c64fa0bd3062587d2c14363a7d141a8390c18aa0c23132687c6c2f121fd3069d8342c16b60d390f7d8281c1cb20b0505e24e9f62e320a6504c24c9f61002090b0b8d8e6b258fb176b04758cf544069387d864a82f5412aa2065045d832ec15760b5b0fad8336c164e0e0704fd8d6f25b7b37dd05244d6f63ec60dc5057187e8c160931bd86fe834f2437b2c1d16528200c497a0eae935ec382c1d960c1b058d82ce418aa0c23075c8390a497b0e49146e834ec16760b5b0fad822ec2f761efb055385fec43ba09d3063985dcc1c960e1b067f8d0f445020b29069482fc464ba089d158e82da4173e0dd1131a82f9411dd343d85248392417520d29063888f74173e17e51beecc77470ba086905618fae4104523dd864a85f8c563a3235058a8eee273bb0c95048a8ac7263bb17e50462487761c16084b060d82c6c16720c23058c8390c2e320eb9070f8c8745c6a1fa31e604a37618020e490624821241ce20c7105f887fc47a012b5d860083924158e09c705e382d6c19b60ddb069d82aec13b60c49042482fc43fe23c9d06944a97615b20af8992ec32541bca1715068a823bc173e385d84ac87d1250bb0c01072483174474a29ed0624821241ce20c710460827c440393d9d862e834ec3e760b5b06ed82b1c154e0ca713608278c55421763069e4ea76189208490ff888274793b1fb104604b2762ee625c10fb94927612b20d03069c4a276150e170c984ec5e8c1a79209d86008392417e21ff106948f87411812b1d840487d8c5c6a0849069d82d6c3df60a07148ec2c141b89311d85b58ab5411d53e1d845d83aec760a0b5b06ed829d47e89321d8f98825c41b0a0e1e960ecbd5479d9341d85248fd346a9a0db3186683152403b0d29045d82aec1d760b5b066d8376c164e09c705d38b7b64d820de305d18268c65d929ed862e834ec3e762cc505ad8376c174609a305638cbb6774a0d3c9176c2b0c3f853ced875782924745a094916b68ddb419d63fcd071985f2c18a9376d852482e741cd20c5507658274c1c9636ac96b6c200418ca0a951d46825bc50da09d3070585d2c16d60b39069c87d946d5a28250f828252c17a63f3506e982e0250db080107698392c1c3636ad0bb587dac11d60bd30fe9830cc3e960d0b044d87d94735b0b39069c8208c19320ac306ac82e026d5b0a4905ce821a4118a0b9f171a8be32795b080105248fd346a9a0ab30759826cc1b660bb304e982f4c3fa60c33071983b4c1c361f4b0685823ac19360b39069c82e7410460e690561831544c5b0d59161a4e8b6611a2a2d9fe682e74585a171c9e16c268417012c2d8535835ac13a60c33070582c6c1a362dcc9fe6c2dac3ed608eb04e987f4c18660e1b06858226c5b9b0d390411823e4158539cd8bb987dcc639b09d305e982dac5d9b0e6b1c704db3614863b01058d85c6c13a60bd30bb987cac135622810446829443f1930cd8619839a46d713f4d8400829245b4a17d1053483344173a0b811ea6c2dac13a60ed29aa6c2924179617cb0619838cc1b660ceb1726c5f446c9b0a6905ce4993610020c01072487cc41ce20c7105c2834a4504a0abb05c08336c2e423f8d846d823025f1b0a49064a85f8c10d208c505cf820243ec60849069d8a61416b609a30f7d8281c154e0d93058282c541b893a8d85218ec041636171b04e982f4c3e5609ab04468a23618a21f8c9846cb43412de3b01058d8226c13a60c330bb982f2c45020d65062a4b4361972250c9a86c3b846909250d85248efd4173a0b6b0bb587dac19d609d305e987f4c1c6617730f9585fcc13560d0b0be588a04111a0c55045483994171a33f5059c83aba77eb0eaf1dda8f7d267eb0801041082e627beb0801052482fcc1c160ecb075582c6c16720d39062a8208c71ea22810454839941732082105c682234676a08aa9c7ac20043ee608f3067982f4c3fa60c33048d85f4c15560ac30446835641702082105e082e3272eb0bd306e94a5d610020ed30bb987cac4502088d042887f441d6609b306d982f4c3fa60c330bf9826ac1a160bcb05c682ce418aa082107328a4d2776b09d315dac29ac2e3933b585e9839ac2e393db5840082dac11d609d30619827cc1b66096905e8822847f9136b59ba08bc024d6b0b191d5ac25c43f460e4505fd85fec16b61f5b06ad82cec59620c48985ac25a413a609f29f9ac32541cb20d590bac823bc173e0e05040487d8c122a3535864a85f1465723864949ac200417020b99146a4f8d6173e2e3584b887e8c646926358fa2823142eb216f0991ac20243ec62fc49e1ac399418a92c35941282e02686b0c55107083b4a706b3f9506944a0d613960bcb101ac2f4c18660a1b044d8390c18453bd58fb1824544a2933d58fb5823ac19d61fd30619838cc1a16089b0be582ce418460eb9062a4db56150a1f64936ac2e8417013ad58f7882a2255ab09d3061985dcc1b662281042887f4249ab17fb1d2485e2251ab366104004c35613a61772906acaf145e013f558ff8823025eab080316524dd562f56082c93aace5e410b9) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc4f1b1d8393a52770801042e824dc3e6e0ab71b1dce1244fb60a5d11cd8de6c13a60ed30535880ec3e361fd3068582cac42d5203b842e8308c1046245b1c7549f6e10ba2c9b11358a76c18463adb04de88f841672368b0bb94a76e16361f1b04e987f4c1da60d0b05958e9aa75b70be306118208c52c6298a9e6dc2004192a085d11ad820d4186a1f9f0bae85f7c6602092b06528274c2ee623e111f948d6e10ba38491da58e66c14ba314b11cd8de6c13a60ed305358f16c3e361fd3152dc342c64b70b391105834e278b7085d041189bac48b71f43067e82e741a720d0b0fe98ccac4245379b842e8382c16362b9b869c833f41045239b842e88f8454721773067e8d92a73372c9b113582ba44dd60b1b0f8d8274c3fa60ed3068582cac167239eb069c4b26e17c61fe305098e86c18460b1b0b8d87c6c13a60bd30fe983b4c2ee60ccb06d582bac3f661ef30bd58342c16560c6b11f082ce41a7224a3054a8c42a7437085d05f182e0c3f260edd057585bac3dd60deb04e982f4c3fa60e330b798382c1d960acb0479828cc16720d3911f08c42c18a925eb999582e7273d70c95042e829741532286b05f787c9447e526eb842e82f8c184608231c758297453160d1305a98b24a71d70be3141a889ac1c862a450fa18306c59861f129db5c200410ba0b1b0f8d8274c3fa60ed30bb98342c1656248110b5cca141a720afd046c8a72c66013a6b99428a1ac1a71326b849f8deaa44d7085d076e8894c15d60c2304e98cd2a50d70801042e83a64177a28e105c04deae15d2374b1bc04eeae14920be31ad5837b4127e374b04ce4d6ae47962f2b0f9b8313c3e7e3cab0bef4faae2ed6203504754daae3f3a25390bb58308c17a60a1b07214f2ae192a2cab86528d2ae5f4a2ca51c55cbc04138e2b5d066d82aec40c92f2b85f18f8ac3fc60a1311958a0aa665724e1052448cae3ed223e10bb987dcc13a60bd305b5839ac4257171d04ce4f8ae17c6302b14158a8e447c2177305798274c1c660b6b042d87c4c1aa6099c9415cdd2c3f39302b852482f8c1d4a09a50574831542f960e33067587e72479721cb12658b72e15d21f9c9ae5c20343fea1fa114e5c2084170131cb9a868200243970801042e820d4186a1f9f06fa824ac165609d30fe985dcc3ed62e389265ce124102228cb840082dac709209d307708ea826e970b6b12258e12276970ab31fa08b34266970c1b072148d2e4f1609cd05da8be9440ca36a10f864a52e69822f0098a5c2f8c1426283505748a9126c9709d30705834e274970c5d0bf182f0c1646172306ee8d12e11060ee29225c274c70970ed312e44a12e18020849061085e227f170bf10bc44be2e139a1f0c9bc5c2d6c1af5278b86008be9450ba2f01056382f1c16b60ddb069d8276c4241298b842e826f417060b3915e18da2e13a60e0a9345c200417020ed306e98274c17a60e7305398a02a491708010bb987dcc11e609d305e987f4c1ce60a73056585f4c438a0b810be08a02a5a17085d1bf082f8a4a171fd30f754e42e1b122b550bce4c42e10020a4905ce839a42f9221c505c085f0417820ca89105c20043fa217d105e08f0b248170aa70b9389a1250170a8905a287bc2401708010524830c414620a890fab4efce10922e210bf88230247e70a49042e82f8c48e609a5054a8ddcc49e61f1b044d8894c3fa60c330685823ac1672378104de836f467c23d449279c292417c6082305a98ff34585a37811cb94ddce10020a4905f1824fc19022973041182d4c7f9a2c2d1cb9c938417392973852482c6c3e360c9b04e987f4c1c661733068582ecc1a7217d1063487de413a1247384008217417c6316304898344c14a61fe3164983a3469663b01052182c6c2e361f1b044d8274c17a61fd30619826ac1a160bcb059c831542fd20ab91348820d4146a178c9a59c200410ba2d530fea820d4186a0add0f8b8317c1a7e1f3f055f82c041902095d04378ed4c16720d39058c8e8cc3e361fd305958cc045f4a17de9d19c3924192a0be30bf18308c10460d8307298354c1986176f07028d94c3fa61ff305058352c16560b99076c8cc042fbe0d1116588356c11b60b5b066d828ec1a760d7b055d8269c40ca0d9304f2835e413221f510fe883aa41b661789061987dc4179608c504428315276a70be3068587f4c3ed61f1b1cb14b54e17c62f9311298208c1aa62653059c8342c5ca71fd31b29c7dac173926538400821742fd2384905ce4894e1002085d058d87c6c13a61fd305758342c1dba17e9059c4be4e1492085d0bc18308c1636171b0f8d8226c13a60bd30fe9830cc3e561f4b04d58342c1796088d059c83154177a0a990bc6822a43ec92c9384008292410ba26e31bf18357470922563058d85c6c3e36089b04e982f4c3fa60c330769836ac4d221f4b0bd58342c16560c6b05e582ce41a720c55074c82ef415320dbd05c087d943f421f2919808c48c3f392013843d835ec14b20d789bf1c200410ba3ec30bf482ce412160d0b05e987f4c143609b306e587c6c18aa0c230721836e43fa126e384008292410ba0b0104ae8b1f44ac6171b0f8d8226c19360bd30fe9830cc1c660b33068582f2c17660b39062a87f4411520ab907284958e17c6396384118a58e1aa60b9c98b1c200417c634c31d118304c142621230fe985f4c10e60d0b059582eac3f560c6b0f7582ce41a720be9125182c0463460c23041187e4c18aa0ecb05e58274c18660e1b06d98950a6347171b044d8326c17a60c33071982ccc17960bb3062a87f4416ca176507284928e1002085d076e82e0c1d320bbd054c836f418460b81044d87e841866330105e5831542eca253906d88c48e668a0e6c9091c2f8c1b961f1b062a87e4c18453a23842e82f8c6d86242306c782d3c1aba22c29211c2174709237811f618af0c13a60e0b058d82ce4137a0c2295e1c217417c60aeb05cd87c4c548a285506e5826f43fa60d0b059c4fb0e10ba20c1135e4db0e10ba0be30fcf824fc12ba22c38f8989af4598709d305cd4d30e17c6) (ReplayFast.packedGroup 6 0x2aaf8f7687d5a655f0a490bd487ea47b6a17d09a57c20044b922e81049c8c2be17821fd09057c2004418a25c91b278dd2a4e5f33b50bcd4ecbe11da176d0bfb4ccbe1002085d05f18a104505e0edd0fa187c4c108617930fe6820b43f820eb49317c200414920d910b9482e041d420e889617c292417c60d53053485c72505f085d075e82af43f993fcf8bf18281c154e34a106e24ef3e698209a695e7ce73c3f3933cf840683af418453dcf862e8b3146b9f0da30bd18cbb2739f0801042e82dac2ed61f6b04758b62413a60bd30fe9830cc10160aeb05cd85fcc1a160db3044d8308c10463d4f05c183b7419fa1fd105eb824e417822e809ea7c217417c61f13066187d0c63ee09bd040085f4417ae364f849c8309413420ed89527c23f43fe9324f9c2487e72449f2ab9064a4f13e1c8e094705ad87d6c154e17271827c9b0413c60de305d18bfda6f1f0a4904288fd342f912b8f853485f42671f0dc105c048e3e136e09cd0b9d85dd41db6289c9cc7c29a41aa62c9d0be44863e10da1f9d1747c2dac3ed608eb04e987f4c18660aeb05958226c7081348f85b083844710a36b5055b4c23e176a2f8a9047c200414923b91148789b8417361f9b042d8274c3fa60e33055985f4c15e621909487c200414920b1b064d8274c1c660ed30bb98f142541f0801058d8ebdc13a60be104708ea82481f085d0411823f43fea200f85958ffde5cc21f9c97fbc3174772a24f893fbc2f8472b13bf794088226a57ef0be306118208c6672084318fb87d0c3e2629f796618cb2263ef085d05f183b745a160aeb06a98d0e275ef0801052482c6c193609d3071983b4c2ee60bb31a6b4a3de1a860e7505d1829f27eef0c01062e828641c32091904eb85e3c189e094f0fa782b3c18823bb7133b8dd843dd61fd31c6b823cc47c12677842e82f8c7e6e23e1151c85dcc11e60af304e987f4c1c660b1b0f758216c184637b78bc18210c59c13bb7864a87d5413aa09e91032822ec16b60a3b06bd87d4410f131b784008217416361f1b04e987f4c1da60aeb068582cac63960d3914ed83b7411b20afd05c0822d466013f37842e82f8c746e09911d6b8274c15660b1b0fe88308c104625c90bc18210c2fa60a330fe9838cc3f360deb16704e8de446e0b1b04e98eb5a446f0e49064a85f8c1846082306c185e0c1086174318088f2c4111e0d7b0fbd8381416b60edb045d833ec154e0bbb06fc829542e2a1f1506948364c18e20e1d06d44eb5e10020a49076985dcc4b923b4b1a6bc7f444aae17d09c6bcdd8415d61eeb06f58fd5e13a61fd3071982acc11e60a3319abc200414923179106287f444aaf2da504288ad8252af0c01064a8217418ba0e8d05b68e39c10060d0304818280c4e2e3e97050c8246413ae0c4f076e82bac1bd6361704e9838cc2ed21f5504ea8819415660a33045d8972416b61fd106bd8264410f13e97842e8f25c3e6e2a17076e85da46fcd32979b2682922452f2cb11da34f25e692e20651b0b4d25e11760abb075d82d6c19b60ddb05938271c174e2ae6938bc31742fc60a3d064182a0c1d060983063b8337c3e7e16ff04ee8845e3f7e3e179ecc8273411fd3617950b8a05a4c2f0aeb04e982aca542f0c010724832541682093106988329453da1788940bc217415d22de719f385f7c4bcd37e79ba582bac13a6086b1fb04cf9e192a0ca51d528b2925bcf085d06278979e1dba0aeb04e9821ac16d63f609f73c939c59cd2ee7842e85f7c49022029076e4ab9e192a0c5d06528b7b279cf0cdb06a34b39e192a0ca5142e4939e60ce0c949c73c392410ba3bab19358c11c3dea0bb51d238b89c3e6e0c4f0f9f85d7415d233a705b08b2c41ab6175b046d82d6c3eb60cdb04dd87eec1576206515d387f442fa2099104688f49c40ce0d289833c32945f492067864a82fc4147e23f3044e8395416d12ba79723826ca674f3f0112538819411760abb05ad8336c17b60887046d8271c664d2ea78f7e837f42ff126a7862e8bc04161a0de304f182e8c17fa0d3c9a53c31c4668124a795ae8a3741a760b3b0b9d82d6c3eb60edb06ad85f6c150e33279da3828fa464f089506c94f49e192a0ee506388f89a4a4f0be30f898390c173609d3060d4f89e143a0da89713c2ba44c4d362786e882da24c4f39c704e98382c16d60b1b06118208c478e25c906e985f4c17a61fd30735823cc3f363e0693e3c5f8c154e0a6719fc4cf1e7682206491e3c21746f360b39164d826f444d539c7876985dcc14d625c91c248ed2c10020a4905f1883143fa20b9d053485f241b2208a905c0826841a720d0b0fe98372c6e8f0c5513a3c5d4c66553b47860083174139a0d0d0f8687dd411ea0d3d0460821f41aa226a090a3c5dd4139a0d0c9723c7f4c18d60e6c9323c2d6c58893a4785f187e7c14260d1305748a9141d96283504e98e12c5785304785248325410ba0c5d05f18acec67f62bfb1dfd8308c104637fb04088a32c63960ed306e985f4c13a60bd30fe985ecc10960ecb060d839ac11e61f9b1f0383a941b4a09370bc78337c16920a13152282ec41c86176906528ad74167a0abd146e834f41b0a0b630b7787e8c53093e0785f188f8461f6260785f18ffec3e252a078fe9823cc2f912207842e83b4c146609d307198382c1bd60e39067e83b727ff70be306a9886e26ff7244b0435839b277f7244b058d4afee1c2217de99fdc200410ba0be31fbd820d4186a1f9f04ae85f7c6602092b069582cac13a60bd30fe985dcc14d60a1b0fb587c6c47c20c2307218c3ee3fc625eb10914fdee10ba0be31c248ed2c65760c2304118a9ec14ba379b067e8274c1a72177305358242c17a60a1b07218284c47c2203a953dc2924192a085d05f18b26c44d609bd055e82ce41c16090b04e982f4c18e6177307258266c18963adb0bb487da4132a0b9511f08369419be0d1304c28318c2dde263506528b8d41a3d32bb858d87c6c13a61fd3076985dcc1a160b39069c8882c3ed208e912408edac53b62252959dc200410ba0b61149d8f36c2f1e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17cf0b9c87c4c1aa61fc306c185cf41dba0e43073e85df45b4a0d3d0b7c8b80417461fcf0b9083b8c1c0a08c10b93828844d7148e18600839243f460ee3059385c9c16b61f5b045d85fec1a520a1d20b051d8618020e49064a82894124a0c2f041787d8c3f460ee3059385c9c16b61f5b045d85eec140e17470bfd9b184ccc20d29050e8339482c30d710b97839145b4a0a21170085c84118166618600832541c120d151fca836b416d20a61071687d5411820a2107225b1861802506107048fe5496020a61060682304184208aca430cc0e459621f76a830c30041c92085d062e8c0e4185e082f0fb187e8c789e3b95077182c9c16b608bb0694835c4115a0bb50710821d42e5e08c1069e8ebdc14c20e7d1a228f0142e8649a18b9e87f0ae343664106c48fe24136541a18524932041cd20869053482c749a42303904008217417c62cb10fbb83b34cc82354d10ac82acc1d6609b305d98e82418aa1f1304e982f4c3fa60e330fc982d9412ca080b0f858262c17160e4b070d8266c3f660d73064d87f0c2e7209050544825f4158617b1063182be414023b65056c534861b2a0a49068e821a414d20b1d181c820041802085d05f18b2c43e5e1f770bba82894124a0ecd3320830bc105e2159055983acc17661f630f898274c17a60e330769824cc15d60a5b064d87e8c5e724b01076e831842efa0b7d04608218445c9402185248dd8415d61eeb04e987f4c156608f338a085f22f7830887054382d6c1db60aa704538c13ac7830a493320829a443715dc1860083924192a0ae91d1f8240c14060d03043f8325c1cbe17df0fdf8393c177e095f0527832dc6ec20aeb0b7587bac13d60deb04e982f4c3fa60c330719834cc156617b307398382c1d961fcb075582dac18360b1b05398252c1cd60d9b0479832ac3f361f8b0519969042fee0ca534a083894184a0bef044f8b07c7b3a0ecd1dc88cd5c3fa2349704b8881942f120c6106f8823041a520cc1059483942d283614111af9c50614920ecd172658506149209493720822a49c816e41bb20831529c830ecd0fe85d90617c62ddf2640599061d9a17d0a320c28e457920e84ad20c2004192a0d2537c0822942e4a0bef044f9210446be0cb1073282a2418aa0af1140582e0419320a38a420c33c42fca0a89062a832141d622f210ba25be066072428126408347417c65b811ba35ee0617320a38adc0c300414920be30f948399411520d650bb282a2417120bef063787c4c3ee20c6d074e8354c3f86088d0fd18360c1c860b8d0b9a826d4198208c1073092c045fee1f99053e85f1c3f8e0b5b0fad82a9c2e4e241ea140c8d7c549223a53a40932061d9a0b9cba40c300414920be3068e839a410d20b1d062a82a243e260c6304b282fbc120a17b10fd18c7741982089f046087d8c18c20e612580c3b8c2f5a34f9059358c0610020dc105448b94c1ae56d0193a382e729a0308010544831541d421fe50f785e4061b2a088906545a4063f3a0b6b04758274c18660ed306d9978062fa21fd11daa898baec0317a906688ce3c1d11460185ad87d6c164e0ea719e052806198609d0b900c7dac3f3952019fbf8fbfc3f3a0b6b0bb587dac11d609d305e987f4c18660ed3061582bac3f660d730595836cc2fa21fd114ff8effc1b1e27549dffc2004149217c9169f85ea472160e890492837042f6129ff84008bbfc1102262e9f7fcab242ee52eff8524825243f3a3aff852482dac3ed608eb04e987f4c18660c7306b9836cc3fa2172919aa4fdfe10020a49042e8aafc2fd2081906c7834041102351105b585dac3ed608eb04e982f4c3fa60c33063985dcc1c960c2b04cd82e6c1cb60b330745835cc16560db30be887f444f7e094905588cd524f7f0a4905f185f245caa0a69063485ea414c6390b05ba8365417ea1f3507288c6bc2f721f130be187d4a557f0a4905f18d77c11920d1316e089d52497f2b8f0bce4e2fe2ed608eb17c482f4c18660a1b06d98226c1c8617d10fe183b4415853d3f91ec89d525a7f0801052485f2410d20d890744824942f620a010fe082dd417e93a3f859783abc145e08af07738375c161e092f05668ef7a507f0a490b94822a42f093fdf849f82efc6f02236113aa4ef7e1c0635de95efcb694170133df845482e747bbf0c5516efc5d4c2e3935df85248c3644eaa0aeb0b7587bac772209d305e987f4c15660b6b060d82c6c1cd608f30fe88d93414920be30be482144173a2c2f0b8e89d7e3f861fe307214ad7e165e092f13aa48d7e12060a030681821fc192e0a4f065b8bb9a62bf2e5f063f8340c135d2e5f84d78dd8415d61eeb06f583b8c13a61fd307198229c156608f3051983b6c150e335705bf82bfc4f3f09cd11cf4ee7e1a4a324e95cfcb6243f39339f86028c93a473f17751ecfc2ed412192d9f853687e726b3f0b4d12cfc34741739399f8bd187e641a860a7c90cfc81946add3e9f8bf18264c14ae0e571a4f4ea7e139a17750b864ca7e2fc60e9304c98295c693f0877138b825fa713f0c95062e8b47c17aa2065045d82aec1d760b5b066d8376c164e09c711374b47e51de26c11f378cdbc18ba0d3b05938d5bc1bc60abb075d85e8c1b460cdb06ed8271c65d92c1f846d8b4847cdd241f93608b7ba703f201f0597838bc7549201f862e85f8c19060a8307418260c132609dd108b825fa7bdf3c6f062e4b7be2fc609e306f18258c1b460d9298f7cad74607238ef069d87cec598a0b5b06ed82a9c194e26c104f18258c16c621d89c77cea74180128ef85538269c174e0b5b066d8376c1a7608db075d8d5ba66df0b5b045d82b1c48de356f86008392410920c490538821c47d913e6f862e8356c13b60b5b06ed82c9c178e226f9ae78378a78df09e306f182d8c6139246f8f9d8376c7b9d286f857587bac13a61fd305b5823cc767127af842e825f451b12baf842e85cf4197a17b89ed7c39c418e227689ad7c35943f220bb89cd7c7e4470221fd098d7c310c6f3121af8f7687dda7d5f1eed05b34babe10ba0edd0721825f43f85) (ReplayFast.packedGroup 6 0xc7f06b690ca2c653096d2194c2cbc192a0aaf069785c3c105e0c2f178087d8c158e77f105ad87e8c15a60b270571584a6f6920e44a094c38bc1c920c95062e85f8ca8520b230b918228c1926175706bb831fc2f3e176d077182c9c16b608bb0503834a41a2a3c38aa14c39242fc644490fd68222419125dc93de482fb43fda17bf060f8267c1cfe0bb50fd187d8c165a278507715ef26cb920c5d21e4828f41cae0c7706678807a8793170f3d6482cbabb93085136e4c7f4419520eb305e987bcacb930c01072483174126a0b35044b822dc1bde1f1f0fd187d8c1dc60b2705ad822ec2e8e0d29070482eb2f5930c0107248c0e4b6925cc9049885cc4106e7431075b57326185e1f630b978f13c176a09e70600839242fc6082f0fd183b8c164e0b5b045d8281c154e0d2906c98fe54183a0a6104569ed2616e208c0ada4de1243ec67d49067a9ef04161a0bb50b975f52618020e49064a831742fc60bc3054e8ee54789e7bc1069e82e8c10ea0ee3058687c34164e17270f9385dd416b61f5b066d82a9c12761fc70fd38291c4d820d9306e68307412860c530456829f415ca0931069085dc288930b0f31c45e126153e1f1f064f9ef04611d70498b8790e24c0930a6d05089ae22ff130e49045d85eec16d20d28bbc4c3924192a08bb0503834a41a2a17c4b5c4c7e74100245f104408ebfac71345f10fce50e261c5e0e49042e82f8c2fc661f105ae87d741cfa0a5d2e4482dac2ed645f104e982f4c3f5a0b9b0f7987c4cf2020b9304289f224891217ed04d782cbc155e0d2f0b9787cbcf782279ebe44d3fc4165d5c898fce82e743f5a0c89068e8eed48211448984d79a222f1130c43148787f0ad1130e49064a83174165e0aaf05eb832bc13ce0d2f0417830bc474a34790fb187e8c1a7a2715077182c9c2e4e0b5b0fad822ec2f760a071e4a85fec1a52251507048fe547cf209f905b88216416d21f5507225042618ba0ab3058d87f443f2208513af88949c1726400904118200c90120b2f0557832bc1a5e172f0417830bc2f9e0bb51a3c87d8c3f460d3d07718c3e4733d4809862e85f8c1646172318af500262e8608c3059796fc49fe309af3bf8c2abc195e0d2f041787e8c41a95bf1864a826bc155e0bd706578279c1a5e082f061787f3c583e3bd4baf8c21743f86097d0611517c616d608eb04e9830cc1da60db3176497802c3e30eaf05f19ddc4e5e20b6b0bb5823ac13a60bd3061982e6c14b6089b179c87c4ae5e354f105ce973c410463bb5058d573c610ba173d0f9e8f5143f8554f185f1943c457fa09d30bf58316c173a3b9927b8543c677fa0be3058d8308c17060b9d27b8c9cbc3e257771842e82c3c1dba0aeb18e685baab6e3080105248217494e217e90ff482c3c18220a3907058342c161609d30fe9830cc18e60a6b04d98372c3ed60b7336a8585c63f3a1f6b0fe987fac16056e718fce87dac11d61fd30619919c61ae60db305c485ca43fa14a71a0d8976c45b3e4c712d58509c6182252d11bb088c8488614c71842e82f8c1c460d23072e82d741c2655b106088eff4a0e30801052482acc1ce60bf307058212c1d961fd13320836443f22172904548361415120c5505cc83a844d160a38aed8c2dacd4a209d307698bb22ab632d9f0581966c45d9262d0acd8c3b4c1ba609d305e982c6c1cd664d0a0d8c5fac3fd6081b04e987f4c18660ed304d982dcc5d9268d0ad58c2174c4622ec90608827841da60dd30be9820cc5c5209d305e987f4c18660ab305f982a2c10960ecb0fe583aac16d60c1b058d82a6c18b60e6b04798222c19561f9b0fc59ed44b4621fc30b9e826d4fa623d6128985f4c617c60cb1073283154f26217930621826643f09793185f187c4c15461fe5068283612a2630d992b1887e441aca35af05e88315416f21f38ab18c2f8c1c860b9d0ff185c72b463085d04be8f0144c0e1765179c588c614926a511a8894b44b6a24430a618cde2c1af174318fd182ed4789e1f2ca218c292417c64551346882acc1d6609b306d982ecc13a60bd30fe9830cc1c660c7305c58392c3e560a6b057582e6c105609ab050d87fac17960c9b1bb082e748ba20a890f948f77a8ba3080105248217417c65e51372882414152a08a906b285d943e260d5304a987f0c111a173d05818babc2efa0b8d0fa28b452a5a360d13168d1544d1a27cd1855982ecc13a60e3305358326cc9a3082305ce9e34617c60d530b8e5a34614921fd12b2885ca4151160d187698374c2fa609d305e987f4c16360e6b047991d463f367b519f038208ab6a30ed306e98274c17a60ab3073983b2c14e60e6b36a8c7f44cc82172904549340471c14551852482f8c1ce60d7304e987f4c14d609b306e58cf7c3fa15e5187329b94618aa0be33b28cb77c17395651840087f44cc820d91075082e02d4a30801052482dac3ed608eb04e987f4c18660ed306b9836cc3fa2664106c885ca417020ea10544521463eae0d2510055414610020a492b4882dac3ed608eb04e987f4c18660ed30bb982bac1ae60db30be48dd841d9a66410fe885ea419a20b810bc8837043e5e172f04e68e07c3eee0a89051282494185e082f05da85dd43ec61fa304868a3e41dc5569185249008490c241a10be485dcc3ee608f3067982bcc13a60bd30fe9830cc1c660ab3073983b2c18360b1b06c58252c1cd617d30f758322c10b60ecd332087f4411a20991181c9ac42ce23080106c482e241d42338eb588c2f8c99020d1d1e278ee548ec27a112bf08dd1c1002085d062e82f8c585e171d0fe187f8c2e7a0db9076e8babc1cfa2da5069e8b804174608750750822b43e620a88bd08c200410ba0c5d05f19df8418aa1f2f161785c742eea1fc30ff18254c2e7a0db9076e8babc1cfa177d16d2834f45c020ba3075082b14185e1f63070492c02efc3274705f155f8617c6274704008217417c60c5506329278410c61f6317fb830bc167a0edd04be85df43f8624d90fc9836e41d422bdf07215278618020c95042e8317417c648e104178299412ca)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4f05856382a9c5e0223c0b382c30041c920c952f0282c9c2e4e0b5b0fad8356c117617470563983a42ff60d291780839641a2a0e09049c82c64fc0a17ad2b3482bd43eaa6128bf02c2274101d5e05864a82b8c1dc60ad3106a5581612e21789069d89e8416b60af50ba382eb2e40b0c9505ea881944c720ae2be02cea947156389eb602c7bbc3f460971062282fec16b60a072c02c7d8c10120dc4a402c903c1db9700587248325417861f6304048e1f42f120d3b0b9d87cec16b60edb06ed822ec3df60a073bc48349c194e0d29072c83b8cd9d209390441823544d6965f99047830041c920c950bf19e3e4a9f20a9107488305c3fce0de70fb187e8c5c6a08e505ea8275415c60b270b9382d6c3eb60aa705bd8364c1cf20d8305a18308c75ee0996aa7ccd2ac17de48f9044f5e3e6112e1f1f06f7923e61012387d171a543e618020e49062e828641a320ae70fc78263c151e1fa304b88291417f617fb25bcc2d6c3eb608bb059d93f6286f31f9d3ebcc21743ed608eb0fe9830cc1656089b19e7515e610ba31f7076e8208c44420aeab8bcc217417c608dd066e8288c1c460923069182c4c2e260b57053b825dc1b9e0ddf075f82ffc3ffe0e5d05ae8204c1c260eaf2f1c994e4df721fad243c9c1e411da43590487521e6a0f27079869297ee2a0f37fb904769cee4121d7fb9b8ec97ee611da090eb7dcdaae4f7721fc5064a8329497722ac4bddcd4ae46906090f25dcd3fa4e7730801052485f242ee608f323cc8274c3fa626bd07398382c2e960ecb058d85f4c76020b39069c83154504a1f6505c082a1417420a88bb5cc5dcc11e609d30fe985f4cea715ab98fb1917a2d5730a4905d482524b97152b9869283094da72090ebe5cc287411595cb9b19c8243c1a4a0801052491f64173a0a690434839a46a9a6641062a83acc13660bb305e987f4c1c6617f306b98342c19360a89059c8308c2f820eb9054282e62c6730c9506528e7f4184a6d39a68c8c00c173d753985598382c64b5653985b0904e43f5a0c1104878ab1471567e38a89cc819456b961399a5389e2a82733ac912e45f8e61c22087eaf1cd656497b21fc5069283894184a090f070f82e7ca4720b6104769ce62a47367d90476829247b3a483905b5823ac623a09d306198faac2ee60db3132485f229073179d201c88a04676a1f72a01cc39241652349704b893f6640ca0d2906f885e22cfb31f9d23ecc23ac5f120c3336ec8faaa97b359d90487997649bb163d9868582cacfbb30b392aec834e2dbb30db31fa653766558a08ed1a41557666b960800b2ecc2d842dda4199167356766149240d904a498462e3b30801052494064e1b209d307698386ce9b21fd304658372c3ed61f1b062a85e741046086905618362416e60c33058582ce44c5a0d38ba6cc20041ae60d0b05c48362416720d390be089b52e1b30a49073982dac6c1140d9860890d644502177323cc8274c1ce60e0b0ba583b2c163626bd05c482ce418aa3b011b6a50d66100272010fe985f4c1ae60d0b05c4836241a7208b1136a5656610020c950fd69be643f8a2ac5045285c94194a0e1f05cf931649fd222810bb987dcc11e609d305e987f4c1c16094b0be98c794490a6c59864c82e0298b317e506788ed941c96094b04e982f4c1ce60e0b07658374c18aa2429124282a1415116f99a94c9ce64fb322ca506088243a8f33177304e98382c1672248b069c5ce661a4a0e2504878e27c1c3d7d99b2cc9566414da087f3de09ac62ab335199048759666192a17e334cc9fa64121d69998536821fcf7825498a8ccc3424437a41999a4b88192fd3321bd05ea8819411760ebb05ad8376c164e0ba72d4cc378c13c609631f6c8ec12a5330b613e8c8243c14da0d25043f9ef04d6325499867f85dd4ded20d7f1d7b8ec04623a08232f8c9fc64585a25eabf8cddfa452e95f19854a8a5d413a60e0b0755941c416720d391c7a88a02d6330a4904a4833fc2eea6f691e56835fafa33349710328d20c9a330e2506128f8d41c3d65199847833fa8a330801055082dd2b2333bf306005a4664fee0800a48cc2c541b257119864e8234aa2332c2f05ce58466fc3241199d648bb22fc330a49390c85f242ee608f304e987f4c15660e730be987f44ce226640b90cc2924e832179d1c85823ac2f520c33260cc36cccc8174198524821a414d271a0a20cc274c17a60b6b058d839ac91d2179ca80cc29241cd21fa91c855ffa67d820800aff4c292412924fe985949a2a2efd320e1062a55fa62e8608ccb3f4c31742fc60bc30fde8268c11060dfd04fe8fe541c0e09070fad8376c1d4e08c706c9832742f5945e9864a831742fc60bc3045d832ec15760ebb05ad87d6c19b60ddb049382c9c1c0e09fb05d389b0415c61fa30fde8268c160a088306c9837f4162a09c4b674c32542e4a70e8ba74c382c1a1664e984e987f4c14d61f6b3474c7c6cc9a148e9bc688208ae1d30d1507048d6f2c1d34e690724503a660723b953de093da2ded309cd1ecf53da618020e49184782c345aaa0875063a834a45fee08c1044e8282486d34b013eb4c268cf3515d698bf18221c150e0b5b076d82a9c114e26c104f18378c12c63bb8b8b4c2dac179a09d306d5505a61c727e699ffb8342abcd309d305359e3429cd308bb05038e0d2acd36ea91e4a827e4ff117a6987248325418ba0ee304f182e8c11aa0dd505ea89b041a7a3b05112783a9c1a521f5b07048fe543e8e17fd0bd65c1a618020c5d049a82cd4117e1f1f0fb183ab42e8e46010fa359ea61c920c9506ad85d6c11b60adb05ad87d6c19b60edb05938381c15760dfb04f1834a4160a0d551e1c5e6a618ba0ba317fb834f419ea3ba505868376c125a08c707565baa61c920c5d0fb189454792a0b5b059383b8c13c60ba313608ec141a7a0ea70694833d43eb60e090fa385eb2a9530cb1073283614f1530a8906a283152d1530be32db887f141b2a0d25051282494e0920e130529981248e5157298721928043f854729a09492ca4135e0e2f319452ca612be) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdd5056989b048bd2224f15e28269c1a523f95066d837f411b60d3d0fcc85ef41c8a0c7905b8822e413b208c0b83ac30041c920c9506ad822ec158e0aa73074834a44d820d15070492ad415c617270fad85fec1c8a0b71046082584fc0a7f88b6dac30041c926e45290a82c9c2e4e08a705ad87d6c1db608bb056385fec150e0d2917808203c956a0e450f9882dc4bb9208c10ffb823d4ded14ab58600831743f321799069e82304181217d93bc4532d6192a0c5d0bf19ecd416461723045185d5c1bba1fdd048f835bce40a08e504b883114bdaa17fb05ad87d6c167642d4bd9ad8cd4a66a1fa304d18287cc0a953358fd187f9ac66b0c01072483254d86a0a9107488395c3f020a410ff38379c12e208e50fb18a614882a4235045383b6c187652350f7a8b8d4192a09d5073c8360c18461f1b0fe98342c87895235840482c443f114235864a82b8c17aa2e34b61ac7d8c192a403506d78287c530a7205216a93e5416b6771505938375415c54035860083924192a0c5d336a827742fba0e6f3902825c411ca5ed505ad8356c117642d5069482cec1a2a0df10fad9de242ff60e59072282c642f32093904608342c12c21fd33fc487dac4b3d5ed585e1834ec124e0b27272a8d12acdab0c9539028a61485aa0b5b059382b8c11aa08093d2a50b5618020e49064a8356c11760a072c8c834a41a2a0df10be28a12ca0a948d5860083924192a0c5d0bf182fb43fda0c570fdb8233c2e7e1eff0bff8283c183e099f053787e8c11ca09710b968391c128e0b4705ad87d6c1bb60d5b050382b1c2e4e0c07072287e642f320d3d046085d8c2fe217d933a2539561c9217890624837c45a022cb0bd2ac3004192a29853902821245096685505ad82c9c15c60d5506ea89b04449e09a70be28336c14c23f8cb42ac30041ab660e9282ac298411816055abca93e5440ca0abb14a58d25a9f2b3ee71b5a94252af2b0e49064a87d8c1012387d34ca834a41a2a2b1d36ca82d6c3df60b051fe75b656192a0d3b049382c9c509667e924ca8235413c56995a2f48d25a932b0c01064a99fa41a2a67a904f1823041baa0a611a9a5da561c920c9505d782bbc11ca09712a4a82d6c1a760bfb062285c1413f60cdb055d834a440ca3f8aaa4ac392411761efb0694881942e0a0bf1126a83112a12b24e7117c89e2a812b0c01062e82cd41bde09710f965dc561c920c9514c29c814b22a0b270f9382d6c19b608bb0f7d8281c154e1707069489b041a2a0df10bea8371411ca0b04ac8ac3924192a0ee30571917a41aaa08d51360834a4449e09a706f88336c2f120dc504fd825c416096a158bf189b046b720d92a90ac2b8c1dc626c11de78bc02b82b0e7b04bd82d6c1db60b2706d389a12882b0d7b05bd82d6c3eb6240aa40ace12476967fe50fe985f4c54b57fe584b59a3a2bfcb0801042e85fa43fd20b4f049c8382c1a1609d30fe985dcc13661f6b2ef258f96149233c907348848abbcb0a493af282524e9d175e58524957962f9265e585248d934cc8179e584008217483ca17e90ff49f9a4127161e585a88f49a83cb5ee50fe28c93abdcb562506b69eb929dcb0be305098344c3dee0d253b225eb96a74a0e49064a831742fc6324f071283094a6ca17ed0ff68233c2e7e1eff0bff8307c133e1f630404836b42e8e1f47046382d6c3eb60ddb069d82c9c1d8e09071c1882f5412aa0ae31ef785f142f4631bca9b2c300418ba0bc3233287d041c320d190fc782b3c179e0bdd041e82a3c131e55a50fb182024178a0a07070382d6c3eb60927059383a9c1106241ea332c3924192a17e32c329e8942f4a1fa50f7782c7cb00a1f6304048281c16b60d3b05938e0c417aa2044ac32c31742fc60e3d059185c8c152617570fee8247c2f3e55a53902820247062173b0f9d83b6c1bb60d2706538e92aa74b75a526d29b694f44a3b9f06875b696773e1776a6d2cee7c13ed75a59dcf8283aab4b0e49064a85f8c8d4a17ed0ff68315c119e1eff0bff8c93c184a099f0fb1820241b5a1747389287d1a8d4b0c5d0bf19e294127a0b230b9187c8c11460a930bab9c814649e0e2506128247c2f3e08092b025e29618020c5d3992838641a320ae70fc782b3c649e0e25061282a3c131e1f63040482f141c0e1f5b065d881945c6973258724832542fc642250bd287e941a2e0adf192783094163e1f63040496014140e0e073892c2d6c3eb60d3b059385d6c1d8e2cb117808e0e410915625849b85edc579e324ebd12d0894117e324f069283894184a78f905fb50896808a7bc5042b85bfc6f020b6b0fb5823ac709209d30fe9830cc1c4a0c2505758342c1656089b040f83a7c1046454505df82034b68a1ff4bde2d5514649e0e2506129ed143dea7e6921e2c30041c920c9529628d2ac15220e91060b87f9c3ec6080932fc8b8d43f46208f058a87d5413aa5e0506f382c9c2e4e0b5b0fad8281c16f617c5043c8396416320938a962c325418ba0e5704ee85f741b3e0a1f0fd1825c43ec6080938029c81419ca17891d5a834ec3e760b1905ad8376c12720a07065383964ce8b0ae306aa85f12f68b25393ea256d161002085d11a0823f43f420edd05de824e2fa8b23d926a287efcea894d45a24287e72ea8b0a972a7c55516122e0cdf2e2251516dc8a2cb11c4f8bc04158e09c705ad8336c1a760abb103296462dc8b09db11528b07aec8b085d152283b2c1b960bcb04e987f4c18660aeb15e18342c11362b9b076e5711669560e5f34228a9141d960dcb04e987f4c1da663d8b422c3894184a16ef247c8347ac08b17ab061650116fe0a5b850f7b83494548a0ecb06e58274c3fa60ed33a6c56e16649e0d2507128383c2ece0af70fd1832543f3a0b6b0fb5823ac7092371104e987f4c18660e250612823dc15d60d0b044d82bdc2dee08e5041187d8c2e8644850bfb97814ce0a0b270b93835c416b61f5b056385fec5e020e45058c87e6412720e591a225121610ba7d7924025621618020c5d043a831d41a7a08c10b7a8de12fe0b0c0f1bc0834947091) (ReplayFast.packedGroup 6 0x36ab0f8982974137a0abd06a98394c16a620af38ce82524f33a08a906c8831541702751d05929b474120a0ec504d0832842fa1799d840082f443fa21f2104e85c676149217c9378e8cabc19a20cd9334e83154158a7a2d0fb259a761b2a5d1d2a8e85e12b53b080105248217417c61fe305c185e4c3f260ac3067e87df4695e4f1d0be49bc7419a20c690bd482e0418aa5d1d0412834142f0a09c118575bc76a43a0800a78ec20041492094906548364417020999368e90c7418aa1f8517b483852863b0e953a8e97476120a3e44b68ec200411425650ba8eca0fcaa3b082506825947610020a49388e82e04176217291ff45c47610020a01210e58476fc3a721d3df65f876e43a1f9d129c82dac2ed60c2304e982f4c173617ab260e8a0bc6d55721db8b487e72a43b0bd1249685f42843b080105c0970761d820dc10fe85307610020be30fce894e416d6176b0fb58308c104609d305e987f4c170617930575820ac2f560b2b199787f341d820eb4bdf6c2f8cfbda1f9d129c85dac18460bd30bc98dd52fbdb2539042e8308c3f3a176b1f5582f4c1d7a0abd3022567b6f5da1f9cb4f6c21b4431e1f9d1ea69a462c3db085d1bdb82f8afddb74ed061157bb6192a17e3043c835e42faa08b905a18f6e2f5db085d05f182dac11d609d3061982bac1736089b06118dedc10454ced929c8afdae9db5b4d0411553b6150e3b293c76513b610065dc0bc76cf6bc189158ed92858dd82d1db17d30f75903b2e1db0ba3107c543b61da60aeb2076cdd84bed97f6d85368f4fabedb242938165bdb62e4a0c2ea7b6c2924f25a4a6d1af059db6616a0ab2a3b6c2d9418866d6d148799904411e75f107598f01417a60a5b179c5b5b65d920c891a1a5d5b6ebe20ac2aab6c2f8c2ee60af304e9838cc1636085b243687c4aa2db1fa706298364a82db3eff0fce979b616d61f6b04758274c3fa60c330769835cc1b662ec920d6529b62ee609d3054583b2c16360c550fe19d7c42ef22baf1e02551b614920b1d2b56511b6823240acbc36c2924f65a17c8b436c30542df1486d8ffc8330c1045506d84028c6bac0db451906fa501b61002085d041a830d41be94fadb35685e541a4a1f9d042e82dac3ed608eb04e987f4c18660ed30bb9835cc16561feb06d98226c10461fc30b9e926b42eba6b2d0581526b610ba41ad0fae96cb4160541ad840082924bc0266410fe89d8042f9156ada7f485f22cd5b4aad2356c2924140a721927f4968b2955b0801042e82b7416020c8105029c864d95b1f9d05b58ebfc70a954ad860085c343e1a0af5114a562b61002085d0bf487fa4161e0c05051c502b6140a522cbf96c30146ec2702cb796c5dd4d3194f2d840687fd43f8217a105c051cb6180a7d2cbd96c28149fd15b2d850294802d65b0801042e820d4186a0bf4b196c33b44749432d85669f4b61a06702cae96c5dcc11e609d30fe9839cc2fa6242905c45e4b62f920815062a5a4b6d2326640a496c2b041ca1712d84008292410ba0e810f88822441dba261705e85d8b610ba093f1bc088d841db97a2d868282e12b45b3eff0be45a8b614920ab305b5892faa45b69013f0c588b61d9a642ca116c382c12567dd8ae16c274c3fa60ed33a16c90a4e9b1542d85198c72ac85b0ae915229c0b448960ecab416c7bb4713d482d85a987c4ae05b0a4905f19e7943f5a43cd05e482a94122e093706c785e3c3ebe0cdf04ef8284c1a264ee53b2287f14d08943cd864a97f94bd9a09ed042b85edc3e9e08df0b7f837fc6f027f051c24832941c4a0c25040f923e41d3d5ecdb68696c341b2a0d25071298332cd9b0d3b059d82d6c3eb61efb0bfd8be12e59b0c950bf18c8d42f1209a3069d87cec7b3a0b5b06ed8238c3df60a0705538329c923235bcb866c20243ec60bacb066c823cbe9940cdac028c6e478415f4d852498d342f92177304e982dac16364b4d041156d3610ba2fc905f152d3617c60b9d06a98e732c69b4c4d18e28200410ba66410fe8833441da20b9d05b587dac11d609d30fe9830cc1da6080b06858226c1702082305e09b132ec9b0c6b0fe9826cc3ed665e4bd26df0143fde0aef0fb185dd4931a08092b0697a32f89b090904ec85f12d89b279110575313614920a6933208200410ba0be3055983acc13660bb304e982f4c3fa60e3306d582bac679217f30bd58296c1a160b2b06358326c179a082306118bce45d021793076e833f411fa093919fa85f042fea2798bcc6c2c741739598d8fa18208ad31b5d6937b452636192a0ca51d5254636151a0b51052650636bad20b0cbf46cf85c12fd5e8d862e8ad745e0230391c77834ec2e761f3b166282d6c1db60ddb055382a1c194e26c105868278c18fa24f8ba46c30047a020e48b246c2f8c841a2691059c8274c11320b1b1bcd8208c18463b01062191c32de1b0e0b06858274c3fa663e51b2951c365a160b531f6156c3670923b4b3e8652c363e1e17cd14ab8fddac61b1719210682ce2fa1b0a493b5c95792da1b0a4904a482ca4902a1fc506ca834941c4a0c2531065243611760abb075d82d6c19b60ddb05938271c174e2f01120f55836192a09551032832ec15761f5b066d8381c13f6291cb106c823cc819420d87058342c13a61fd3057582e6c3e3626e0b206d2354ffea42f534fa85bdc163e179f060b82bbc3f467694bffac30041c920c9505a085d0412620b310614831dc1aee08410720820dc2fae08e50fd18311417f617fb05ad87d6c10760b3b0b938e2149e0a0b10b4fac39242fc642f5377a82e942f4a1fa53602827daddeb0c01072483174f9ea0e35044b837bc17ee1fa304b8902541c8e4b7904a350bd6a1f21776be7ac3254996a0d0f070785d9c11ee0af70fd1823943ec648f4b47ac2d0cd42948f5860083924192a0c5d2e0a91054e2ea0bd504ea82b8c164e172705ad87d6c1ab608bb056385fec1a520d69255a9de241c8a1f3105b89772411821ff704ec85f6411720d3d06a1831e2e2eb0c0107248325418ba6db5383a82d6c17f60b27057183b8c1aaa))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4a6392e49c0b2e4c70be32351822ec19760b5b0fad834ec1c8e0cc70fa382124189270cd0fb8825c418e21f1f06f782094a3464ba30ff282e741aa60823058d8226c13a60c3319e482f2c78694ba3842e82f8c3e263e8305cd85e6c13a60bd3058d8252c1cd60c23041185e0c1dba0cfd0fbe897ac158951a385f182a743fc60b93042182594123a0c231ea28328c165946a38bf19c28c1a760b3b05ad87d6c2e8e0aa704a39d28c1b266ca38f8e8258c1d5974a387248268c165a0e1d05ce834a41a3a677ca451cde3c3fa170a395c083922a1471fd705329e3f281470c250712830dc5c6a1fd6a791c39cc1ae609d30fe982bac17361f1b356e5ac8e179e4b0ca591c29243e925923055982ecc13a60e3305358326c91d17523b8168dd2cc1a225c8a291c2924ceba17c8ac91c200414921f11044882f42a24723e10bb9823cc15e609d30fe9838cc16361eeb042d99b0a8c4716ed247c5e88e1c920c9506949e30c2e2a0b4314fe5888e14920c550732825942f9233c904b45d08e17c617e52be183154163a557cac11c2ce412160d0b058582f4c3fa60c3306258372c16e678a907425df0e2fca2024abe1c5f9419e20968a3e1c300418ba1f41050c824641a320ad70bc78313c3e9e0dcf05e783254f38617690faa82754f58579c3a0e187f143f2a0d25061285ddcc186098ea0e1c2ba41d9a437d381685ddc4b923da9258659b0e199a7543151c5eb0e1d9a437d381685ddc4b92206507698f6a4117609d30f8782d6c16360d7b06118360c18f178c38724832542fc608bb055388c9c1a5160c3864a83b34e05a0b610708897241c9e0ed30be9828cc13a61fd3071982c6c3f360deb04118308cb69a40cd048a8223a9a870c1d05965d50ec3da0c22aaa1cdd841a4a339f06f58f484485169438bca83494125e0a2f075782c3c115e0b2f056690df4ec870acd068183abc161e7f6cbd21dd7f41bc55a43864a831741baa0cd504f18378c16c633b8be21d310cb85a1f6b06ce5310e16d60d9cba21c20043e2e0c5f069f832fc1602096d076698ff4bf05504397fb821d47bf20cad20c657e0e192a67830bf285c7c2e4a4782b3c1d6e0c8f0741030608824bab7070a49064a833541daa0e55045285c94125e09ef0b8f8304419e2718305348d534cc820c550559825946c717183862e82f8cc20608d1076885dbc147e17752f818315412ca650304e98392c17360e5b0f898294cda061f53043191c0c173a1f6b0fe9835cc15120c850ba283964c60609c3069e821d417460b0d147c8338abe070bcb0be5830cc1c660db30675997928e0717e305638271c16b60cdb05938269c65f163038bfc85bec7dca0cdb28815b40e17c6174307299140c15896503855998f028a070e590bfc85bec7dca0cdb05b19440e1c4e1ffcb081d9db4cc814103852498cb4772a5d692c019990415660eb304d9836cc13a60bd30fe9830cc3f660d7305e5823ac5dfa6c03852483154173a33c90434825942f620a88ac01c300418ba0ed10bb7828fc2eea0b0d043a831d41a7a2ff7046095ff617b209c31aca82d6c68895bfda0fe833a4abfa0a0521fe98ff61a4a092ea1fed85c414920c113738937f6b45a0a48bafec268ce1d955fd8502917f2cbfb0c11390c517f63f3a1f6b0fe987facc3fa7219060882c0ac3fb0d250581507f61bee3f01064a87bb49dfb72fd05ea8819411760ebb05ad8376c164e0ba731be5cbf618ba31ef0bf158bf61a06092ea17ec2f8c2ee60af304e9838cc1d96085b101287f943e2578fd8b8c83a12b1fb2efd05245a3f618020ac705e382d6c1bb6088704ed8c4441a196f7d8bba91df41a19777d87128309491a9677d85f8826b28efb0e49044382a1c16b60edb045d85cec41d1637dad4c85f8a86fb0d0920b687eb414da687ca6becd8e41739757d8bba90cf2aafb09650f89595f66a9a0c54a2bec2f8c67921f13072987d0c5e09717d864a85f8c112609630f8e87c5413c636d913e35d9f6156665e4ab3ec32541dca0b51371e821e4bdda09630f8e822e412aa0dc304695f1f62ee61f7304e982f4c1a660ab3058d839acde3a511904115a1f6b1ba0e2f04d7832bc13ce0d2f05eb85c3c165e0aaf3c6e85f3c8e7a2f01056383b1c138e0bc705ad87d6c19b60ddb04438261c2f4e08470fa382aec134e09db339e85cbc176a5fe90f9785dd4139a0d0d05b097af614920e493e5e834a41752089d0be485dcc13a60d33055982c6cde3a0823046895fa2f97b0c01064a83b94143a0b51371e8253412c61f1d06c185eb418460c610b8d8326c11820bd307198330416660bb32b9ec39443fa1673dbd76907728e7b5fe90f97958f42eea0b61219e85cbcf5da72dca19ec3254d31a6f69076a8395416aa0887064382a1c16b61f5b076d82b1c154e0a670fd38229cdc7a1f1d34ee5b8f6f3ba17e2a71ec34cc15666f1cab1ec29243e5e17752fee82dac2ed608eb3d768274c17a60c330b9783b4c2ee60a6b0599836cc1136698d176485f24de3a1fd1041187f14585e403d8bd498c041ca15fdd864a85f8c83ba172f18479a634110e0c87054383b541caa0b5505ad87d6c1db60ac705538299c3f4e08a705ce83474d3ba79dd86c98268cd1e969dd862e8258c11a60ce307618cee283bb72dd176497b761da617d305198274c3fa60e33058d87e6c1bd66add8611987b4104572dd85f18ebdc173a0c2304118354c10861f130bcd8856417a60e6b16175e3767b526f5cac6ed43b41a4a68ed04e987f4c16d60b1b0479825ac8ea16f5d97648823a9ebb0b6b186a979b2aebb416d21ae59d7614d26f1ca3aec2f8c3fc60d531f5585e7296bb0a490be483b44de39635d8f769151286bb795d34f698472babb17cd3cae5b57618ba17e3054199572aabb0bd31766595761d0609833f465e5763f3a253905b585dac3ed608eb06758308c104609d305e987f4c18660e33076985ccc2ee6080b05c58392c19960aeb070d82e6c16661fb30f7985fcc18961f4b068582d2c1b6617cb2da69947410020a49042e82f8cb53a) (ReplayFast.packedGroup 6 0x1f3f055f8200cb7f9714b852487f94ac9617c92a36997944f5e2ec91cba8256aac9708010fb9823cc17a61fd304a585f4cabe62ec905788af7a84970a4905f185dcc17360e5b19e485f24ebe61f12a225c803c80d9784b919c82f8ab097089d31855a12e2fc626c137c58364c9f1609a30fd389b641bc56f8b86e19c5f29f170c9532c985f8aaf170c6d1d648e824cbe57b8b85b585dac3ed608eb06758274c17a61fd30619838cc1da6177305c58392c19960c2b05758386c17360b330fd987bcc2fe60c4b068582d2c16560db3044d85f2cadc5668b840082174cbca09d10500836842fea0ebd06da58a2eb1167f0b076985f4c146609d30fe9838cc16361f9b06f59fbb2b1170ab305d98274c1c660aeb05cd8326cfdd97f0b84008292481e6692d056883b4417020d913d85df1f42f915b0b84fa8ef7ad6177eed0b7582f4cd5260b9cb185c32542e2a3626be85ca83cbdba6cf3348c9228cb4160ab316619ab72f2177f73247989d52d2170bb504b68851ae2170c5d0fba823d41a7a560b153082b1adc170b8b0725824141189560b8600831743f6a17b512605682e15d61eeb04e987f4c156608f324515082e3fa20ab307598274c17a6540aba05c38741b25540b8f95826ac7b81440b8f95826acb017088d3405c21742e7a08bd06c65402e110e33c72a765002e18d20c54bff9c2e74bfe70be30b8e9e3444ebd77f3994b938f2afe708012e0e82ec28fe717852a8e87e12b7e7176b0fb5833ac17a61fd3071982ccc18961f4b05a585f2ce33975f3850a89ebaabe708250562597ce14920be32ff493d745d92179d27d68e63ccc8161f3b57987fda83e70b6b0bb5823ac13a60bd3061985dcc1c360b3306d992d7415856af398478203a95e70887054382d6c1db60aa7045389b04f4856cf38bb9823cc15e609d30fe9838cc16361eeb042d9ab7291e70ae911ec5c3ce149217170b9b85f2281e769190fe85fdce149248b30fe285e543f2a5b7306e49364c9646179cadb9c200414924c730418830c414620ac907648359c15ae0e3705db821dc1cee09010ba4979cc3eae51730508999caa2e71f1b0fe9835cc14220e88af39c375c184a0e25061b9188c3fad6673842e82f8c1846082315fb97b4cf8e60a5d3ebc8ace4f3a57c73842e915e4f5a62a4ea639c2174a56677b31bc09d8b416d61f6b04758274c3fa60c33076982cac11360823047e9a4643fe977b3852494ecc976608c9348c83b4c88320dd2a5d9cae7c99da46d2a9d9d96ccfb6659ed23695f6ce1492085d05f1823241a2671b32759596ce14920be315cf823241a266eb338d9c2c6c113609d30619829ac11d621c0b759c21749d6708233a2985e7416d61f6b04e987f4c15d60b2b152783b72a567085d052e90de477ee085d061183af4d2320ed306e98274c17a6092b0515981b291670a4905f19b4cc1bda179706db8267416d61f6b04758274c3fa60c33076982bac1656089b050282174104669190ffa9f5e45f016d33852482f8c8ba60aa5075282694142e0917051b8217c3ebe09df04648344cd46608050574831541d9617cb04e9838cc19d62bb50bce5a8ce10ba17af05029ff4c3dee0a2f126594f4cc06673d318db83b74104608fd067e9f74c3fea31cb04ce96a4c1ba5603386af85f3452ad7fd38674831541d960dcb04e987f4c1da60d7305959ffa41712799306c45cf4e636e3338a9e9c37acdd260e332a165f74e1256172b04e9838cc1da6170b18e5834e28ba70a052b695e74e10ba0be32f6987c4c5a160b9b075e8274c1256080caf69d9d4c17061f9d174790d4aada717cd266959b4e5b123eaaa369d0df4bab97ad3842e82f8c12560b2b04e987f4c15d60b9b0f8d83b74b31a1f12a669c200414920be3322987f8cb2a609010ba499d4ceea60c23058d8226c13a60c330535823ac4255775385c18210ca6a56753849582cac13a61fd30fb587c6cd2a6099ca9a9c2ba43f3a435385b585dac11d609d305e9830cc15d6082b044d9664c1045595385749254ad2a70a6b24745254eb3da415321be8ae7cbab941538400829241c021f493a2985e7416d6176b0fb5823ac13a60bd30fe9830cc15d6082b05958226c1846082305c19664ae8a71f9d1dda82daac8a76853044d830cc11d62dcab429c308c10460ae915fb9de4c15d61eeb04e987f4c3f362606bbc9c217417c629f70f8989b841aa61f4323ae8d94c2f3a0ebd0fe9912141c560b2b30365364e11d60c3306d99648acb270d9304f29b8f2f3274f2d04005664e10ba0edd06da823f41be9519384008292418620a3104c487d5add270aeb06f58274c1c660a33211651a4e2fc60ea728b656a4e17a66a9387359e342952709dd36ae5ca4e18020c5d0fea838d4126a0d35059a85c5c2e6e084f045f826fc140a0c950652823b4f22617691032822ec19760ebb076682d6c3eb60ddb04438391c3e8e0ba731899d44c187e5edd353158c4e10060b0d0fef8ef7c4eaa2321348c5d44e2fc67fe3071f5944e411e3da9348c5e44e1d9a4213040182ba41c7e17e320c687f7c4eaa0aeb04e982dac8d4608bb065d83aec16b61f5b06ed82c9c3e8e0ba736518961284276663061f82ba499c64fe3071f85f8c8d4608bb065d83aec16b61f5b06ed8391c3e8e0ba73ff1db28c1b2609a326a153f8e16d6176b0fb5823ac19d62d8904e982f4c3fa60c330719975741da6177305c58392c19960c2b05758386c17360b330fd987bcc2fe60c4b068582d2c16560c6b06d98226c2f960e6d2b71c308c10465b4d040082174d25a651d348c96a747d560a5d075e85fd41b420b74a671d138c16d609d307699a98a89c717e323b182e4c3f3a0b9d0436834743fbe0e3f04e683434110e0b5b0ba382a9c63f20eaca3b1c2f8cf2c61f1305cd8274c163608230ba187e74173a086d068e87f7c1c7e09cd06a68f6241a19796385f19858c13a60b1b1cb15c58e1a1a31c906265858ebcc61fdf3731838fabcc7086d0fce5b98e139a6f7d05948cf241739666387469ebb4a2467263071f5a98e1a5e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4af3184787cbab6f7172f39bd92dee80d61f76b9bdd0df41006080106008217418ba0bc3054e8ee54789e4af33196952b4a9760dcd0bba906342e6a0875063a834f411820e7d0b908f0142e7a627b05c083b4c2fa609d30fe983aac1956580ab13dc27842f22420abe3dc217417c60c05379d8237419ba0923069185c4c12ae0a77070983b34a0f7176d3bdd835fc15d27179040192bccca3177bb86008317417860a9d07469fcece2f2080339cc901ac121e4af3319683044bfd23b952a568f13ca9760dcd0bba9063410ea0c7517fb834f4118257fd047799aec11d6311d061983b44983166bba65d82e7414920d1d04349f5a496023f4d048482acc173e09d307258c772997722812aae87dcaa9770c47052382d6c19b60aa70f9389b049e0a26a704f1834b4a0857f3b8674901ac121d6f3b87669e46cd6360ae9040082924ff36505b331d826041992090106a485db49276406b369dc7d5c1822485104b9835cc17a61fd30599826ccae79493ba09d93c8cac7675db0724504ee1006376105758274c1ce65fab2b1dd006c3ead663b8400940ec1d02176d211d83a5cb2460ab3231596d2a84770bb52c9182acc13a60aeb1bb08ed2c1b2e0c1104e682d9ca016234b047a83432a0770801042e9e96c106a0a350580832042eba176d2eed820fc176a0a3f04e69e8ac5e020ac705ad8221c428d7ddb86848a55abbb70e490be69976cebb75fab218d8bc02cbb70df706089ad6c18020a49051f85dd4eeb63b95257998cb4831a665b2074821d418ea0b2917fb82304680217c904e987dcc19e60ab3075582f4c186617d10f998362c1cd60c8b04e885ce49eb62e4505ce85f0c1a3a171d3436825642e3e090921b453d6e52866acabbadc200c52860a49356582524b6b74d7d3b3e5ad6e14920b6b0bb587dac11d60ceb04e982f4c3fa60c33071987ecc13560d730685836cc2f962d610be88d00418d217a9332d83154151208030bd882a141671665b852482524e8857a5b85249d16c1a1250ed34768274c3fa60b6b047997fa42f924c5ba42d9dfcae8b73b2f242d901ac101e1ff704e69c16cf455485b9c6b9db2ae0b708033a915416e142e0a370fcf902aaff370d250612838949256432b269596e6c3dee4b1b0b7756e6e192a5a9b04018bc04e05a0ec70fad8381cd53676cb12e487eb41da617d305198274c3fa60e333d2682c6c3f360deb0b7b87fdc101e7eed04e6833dc122a1f630bba9f134d1f95a9bbf8d9aa6ee53676cb2bae5ca6e12063761061c82bac2dd61eeb06f58a1bc13a60bd30fe9838cc15660c1b058d9a8b41cd608f305198cd5cbfe57f1b8fd69feac95e64f1bab8d9db2cc3e5571b9bb082bac3dd60deb1fab987cad637491b040052c6e3dda5aaab98dc2f8c3fc60a151be250c6e158e09c705ad8336c1a760abb103283124c2720848bc8dc20041972421b248dc36043ece0cd706c782ba4dc36606b05bb5b86e1a120d250608962b41c160d0b04e987f4c2ee609b30fb599794f0d9621b860891ab28437772b24358342419d2581b050b828dc3f3e2a451070943b2b037176d240d5a06eaa86437ca40dc20048fd609813ff59006e1822200abff5c39cc1ae609d30fe982bac17361f1b168851fae10020a4931f583a043e220891144482f42c7d70a4930f58dc44b15650ed21be8274c14060903076597fa42f9271eb2c7e83152e3d70b653cc68b42ac3d70801042e82c041902095d0bae9edac13de6e4538758bc04158e0dc705ad83b6c10f60bfb0593837ec3f4652152675c3004192a2bc50fb182b942e0a0845062283484610170ebbfb583044cbfa39af26fe5fdae18da3b952579830449ad60ab30fe883144d8d57b6b853285c6484d608033ca5831b460723b95257983044b2d64d6b84e9915ac147e177527b4515ae16525f831a00565ae14920ab3070582a2c1d961fd10be8828e418aa1f912c0187de42f921f73067982f4c18660c0b064583b643e72506d217e509aee8d64af31ab09b1ae107e3a9f051f5d1ae5e020ac705ad8221c6ac2083f3485828fa90d748ab27d5837dcc0d71eed2035ce2acff574efd064a57eae692e2065142e53eaeb1566cab2f559aeac3eae2aaf2d5595aaad7574dab1d9790eac16ce5aab0bf350eae47c279ab2ed5cf6a44b92648ca6d5c29942e3251ab11f093aacf357376106f5838cc146625c91dc8546ae10020a490f888324417715eab85459d2ac1d154eab9ed489724c61956ab84008292418620e31285156aae713e6e45178082b1c138e0b5b066d834ec1576219eb655c212c189674ab84e982f4c15d60b9b0b8d8b442b15708f32c768d78291570a17051b87e7c15d240ab952283b2c13a60aeb1bb0988b2ee571f950692830941c4a492b269590cac8a56732b868f87bdcc6ba16eea195cfabc16ce081722a285f9a9a571f570feb830dc555e4544a295da4ac6ec20c391dc85a4ae7b524a62a495c37dc13de635d0b8f584ae1d960dcb04e987f4c15d637613ea55d8ae3e1a170d0bda9c42a8c573f411bb05e8ae19da4af311045a8ae14920be306f685e5c1b6e0b4f049f827fc115e0c0533e58bc04158e09c705ad8336c110e0abb20158303c3dda5138a015c33a49f9650ed1c108de029f970ccd0bbf9a42c14fd67cbb5e597b2a8f977ecb06ce88d846ec16bcb869283894181e682d040f58f2e140a578aa1e5c2f8c1736179b04e982f4c1d960b6b07359b40418a979cb860083b1c178e1f5b06ed87d1c13b63f5504d65fb2e19d27c42af65c2ba41d9a374b05ce5db2ebdba4a62ab65dc0b44b920ed31ed48274c9c796acbaa658208cf9962d612665979a41d557ccb9a008274c16d6774aa665cb58450720b9caa65c2c6c2e3609d305e98d00413562d60a465c292411a217a90bfc83964abe57f4b8629822b479ce0866a7a5c3b447171774b852485f2417c6556d14b19e12ab6970ab305d98274c1c660aeb05cd8326cd5b97d4b8be99d0b2ba972ea7062e5b52e2ee60e4b172a5d52efeda7f72aaa5c31742fc60c8325495e52e3faa) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd29050e98f5c13de6f0d059c85c6410de5ebd28c658f5e3f4672d6a1ebc32542fc6775704f7822943f4652d7041f9ab5c5e020ac704e38371c578a0b5b066d83b6c11260ae5043d82fec164e17a704d3837eca42a68f526755ab5e95e6279f051f5cb5e1ae27cb8a96bdb35c5ac2085104d58bd843fa16cd7852485f2468021f7304e982f4c156617b3073982fcc1c160ecb053987f442f620c5506288a02cf7017757aaab831541d9609cb05e585f2c13a60bd30619838cc14d63401050d836cc11360ceb35939a19aaaaf0a4905f183794dcae083f359385f2468021f7304e982f4c16d60e6b3b285b95e14920e8d322b832c480ce17c91a0087dcc13a60bd3069982acc1c160c0b0fe885f441ca21719051c87de41db1645785f198a5c3fc60b932b4b82ca4a62e086f30cb8274c14d64f970b8e8fae29f2f0e490bf19645c10062f010f818208c158e0ec704e385d0c16b61f5b066d85e9c1cce0abb04d39665c1a5226c1388c8364ab32f0c5d05b18258c1a7a3bcf27c55865e16d60b1b05ce93a5c10065916a74bc208c585a78d0ab4bc292480ce17c91a0087dcc13a60bd30739829cc75a96297852495c5ce12e17c91a00823cc15e609d30fe9838cc10960a9b0bc58216cf261709785f194c5c10de69172c8b8274c10060b9b24168208aae2f0b1b0b8d8274c17a60b8b05cd8312c1d367930a98bc7e442e321fd1055983acc136609d305e987f4c17160c4b068591902b22f757d051f5a45e18360e430fe190f2c4c0d611785248325417c67c7b066a82b541daa0e5505aa822942e4a09ef0b8f83044934e083f05da9c19c12920b290732832c4a4ce0c5505f287f94ffce1f1305cd8274c1ce6084b054d82a8ca9517fe785c99b72413221f9104379db9c1636171b0f8d8326c7d7209d305e987f4c1c660d1d063982e2c18960d73068582ecc501646412a5482a242fa20d39058c8328c3ee208d104019f99cff120b5b31b35db9e17c678e72a738274c1ce60e0b042582a24a9520b45065185e4c14721fc3058c85d0cfece7e66aa73c31cc17160e1b20735e39e10062f0106119608c158e0d83058c930c281cf556711765fd9e1c920c5d0bf18350cc6ce0b5b045d82b1c154e0d29069e8364c193a0b6313e358d9e110e0e47059387c34161a0ce3042688fe2aacf0be306c185e4cfcce0b1923f98312c17a6097304858a02c14717e67862e835e41af60b7b0bbd82d6c3eb60cdb05638321c104e0b0d147b8e3e2a4cf0ecb04e582f2c2f9609d305e9830cc1c660a6b050d836cc11360ceb3433c7f443f227ff2b833d0e9c80ce17e532be5019e149217c91a008274c1a660ab3054583b2c3fa20c55072882f943fca1719217e8310c64b143a7854a8259414ca45a71a008274c1a660ab32b9e5169eccb60803163e9e634744549a785249ad6cdd4e0949332d8200c52865b5ab753c292417c650a7054a8399412ca0a650be48d0043ee60cf305798274c17a60c33071982acc3e660d8b06458216c2fa217390f899280413a209590b7c5429e14926b270be48d0043ee609d305e982acc1d961f330be88315417ca09d0b593c32c4bb914b278600831743faa0e35049a834d4112e1737045b8297c2e7e09bf05749e49eeb8e1fad069797f1c3fbe6227068490df4d1da50ed1bb097fa43fa609d306f5823cc3ed60e333879828cc48523b91262d5889e90b60c3f071f82734ff8e08031bb08c5e4121a0aeb04438274c16b60ab305b587e1c2fa208d11acf5ff1e9f8e702cafe3c29b48e5a4fc785fb82d84e52557c7872482a9c1d4e0ba705ad87d6c1bb609bb0fdd83aec40ca61e5069482fc4b0954dc7ad859f42aeb8f65c73ba39bb1acb8f437d3aa5911b49eba08030fef87f14144a179d067683474e0d15ec784e69e8aadd8f790b04f3826bc1a5e0aaf05eb832bc828d5ac787179a06cee8d4ac784e69d8aae58f0c010fa082b9c3f1e08cf0b879a06c2eee485b22639a4acbab944c79bb08c5e47722729b35915231e156e1fbf063f9bd1ac18f09af055782f5c195e5146b7a3c5efcf68d4f4784d79dd1ece8e4746aba3c340cfee5674798bc9691a8e8f23d93f965ed1ea28e092f060295e1c2fbe724705b09a51c1bee0d2532fe87e7414921f6b047587f4c1866467126fe5a51e192a0ca50f768ea92a28f790b05029051e192a6c47392382cbcd03617f706529691c10063b2f2fd55691ef3ca485b11d490d72e48f0c95327d87f14114a0ca50b929841ad88f0b613bc382cbcb08e437d06b6926343eed5847840197e1c1a125fe927ae902b43f8a0ced2b4857e1e192a1f7710d78c19aef0f6a07381655e1ec5fa444ab3c3c200410ba0d8106f485fa43fd20c1906738335c1dae0b8f042785d3c199e09cf06ae828148b0f67070fd682c3ce50e0b613816913b4931a0a4905bb83494bfd258ad07058342c13a61fd30bb9826cc3ed62e4d0be45ca1e192a6f0705bb831b414da0d250527993ec114a17252ff48323c1d1e6d4b04e98382c10960a9b2c5687c24170a3f8505515bc1e192a0ca52a839bcec149d6707ad8382c3a8e0f0be32b9487c4ab60f0c0507669c41c16ee65070fe2830941c4a0e8f064798d74149e5507870890cb2ca0f41691f808340c149e1eed2483d2634c9f57107868483494c4356107b9038303c3eee2ac50f7b87d5c1bee0b67060283b3490b64a073503c8f646ec14a07aed590d72e40f0a4905f19101cc00e0ded0bcb836dc127e09ff0457830148f954407850b828dc3f3e0edf051783014c2562a44b003c292410ba0be33cfd8237412460d2304ab829dc1d5e0b9f070f830141d9a5fe921fd997f42f9143fb840087dcc11e65d2d05e987f4c1d62094b0be98b652f3f75efb0773830141d9a4d930bce92c8c14060903389657bee140a0801076692bec166e0b010640824bccbfa0c11365652bee10020a492236824041a920dd728c99b3eeffd66d3b0739918ac9e4564fbb5159f1ec125e0b0f07738375c145e0eaf0bb697dec19d24b7aafbdc3b34140a5b7b25bd90df41006) (ReplayFast.packedGroup 6 0x807060382d6c3eb60cdb076d8376c1ab608bb059d836ec3e0e0b4706948d5bc3e5a61e516588388412e97a9fa94f82acc13a60aeb3f96826baa53f0a490be88fd3414d2662f22d75b27ed2de649ea64fc200c89da2ca4aa4fcef7c1cd9649f852482f8c6a9a6e2f062a98fbc803e17d10fe8829a41da20cd105ce82dac2ed608eb04e982f4c18660ed30bb98202c17160e4b05758386c17361fb30fa58226cafe6641f33c39847ca23e2f890fb29cc6c3f2663aea88fd587c1929611f864a82f8c12ca0a650f899092cd43e561f8f8b87cdc1bee62fd165585f7ad43f0801042e82f8c6f1e0b813f9683b741782173d0f9e87f0c1ca65bf2b20fc217417c608dd066e8397416ba081307098de3c717d401f8559826cc1b6609d30fe9830cc15d60c6b047587e741cda1ef5068183abccf0e2b5eb1f7c2f8ce2f2764d33c39ebbcb3de0bb33037838cc3f260c9b0611567be14920be30be887f4414d20b9d0bb5823ac17a60c330fa58226c18461f9306dc87d92f5df0a49042e82f8c12ca0a65303785f443fa20a69076882e7416d6176b0fb5823ac13a60bd30fe9830cc1da61773040582e2c1c960aeb05cd87ecc1656089b0f8995fcc10460c23072987d0cbade3eab04ae826f4157a7f2d2df9575be1002085d1fa682634186a1f170f9b85fd41cda7b46b4b7c200410ba7219053692ebc1006717933c390df4106a0a350f8b87cdc16020c8104ae85d742fbe092f308b828345e020a3f2f1b838341d8e09c7041f87d6c19b62943042383a1c191a4faf3320981be15660db304e9830cc679236b8a7d7c292411a20a690ba682e742e8608eb10108208a975f4c2f0746914bc875d63afbaf888bb2875f354d3717831548b5e66412357836cc163a2eb8a2d7c29242f520a6905ce85dac3ed608eb05e987f4c18661fb306b9836cc15121fd1318085ec28d5f080105249990415660eb304d9836cc176609d305e987f4c18660e33040587c2c13160aeb070d8266c17361fb306b9823ac19360b9d043482a242f620a01068082c04f65e4d2f043f5ecbe17c61f133f9687e4c8eda75f10fe185ce418c60ac337058a9729a5f0c95070f833fc114a6f2ca297c29246a9a6e2f062a998bc12ca0a650534938f413a64e2f19e45b8be80ee0a48a717c21fc12de757d067f598be1492354d05ce831542ed608eb053282f4c18660b3306d99bc74807a1fd0a617c20041c920c95042e831742fc672f70fe4820a4cb1e0835051a82b74197e0b010640825742eba17df3a21820fc125e4337051f83194152a17753fa7833541daa0e55045285c9413de171f04b2833c49b1e0a53058e9840c11a20ed10bb782e7416d6176b0fb58274c17a61fd30725826ac1ae62e4505448360c190a17451db28396410c647033867834f417460ce3059385c9c16b61f5b05539d02c8d2570cf84e187ff42ff2205507135fd3e772a3c4f2ca79a53cfa9e4d8f0421836343f860eab04d58274c17a60e1b07598912415857d4f858e8d534173a176b05e987d2c1356731b05218b912b29f096530a75a53e1636171b0f8d9993c1135614fa6c78294c163a624f055983acc13660db33327c274c17a61fd3061987ecc1ae60bcb04759b00ac49f0a490be885ea41da2176f31e08274c1cb617e305ce85dac3ed60bd30fe9826ac1ae60d0b06c682a243e620a85059c828e42f860e590fa98218c871e0ba32ec7948541c3a2647059350e3e18ba4877069e5763e10ea0ba304565363e17c61f13305b82e6acb1f0801042e9863c2fd21fe9060c83b3ca31f0d5d22c35863e192a085d05f19efdc1c46092306918397416ba08130709821fc1afe717935bb89d94173e172507579deec474a7f0f1a0e9cddc13a61f2b1fa6822341d660bd30fa5826ac3eca0a4314465fc3e10020a493a87914dccafa09d3063487ea41da609330615999041d660bd30625826141aea0c99041c821841701750f863282a5414ca096f040083004192a737704e983b4c1c961f2b1db282234173e1f631fa683acc13660bd30fe987ecc1896082b04d5835cc1a1677f7054483ac4150a09b505c0828e41b1a0b8d0b90839641ab20d8304c88230411de0a210702824541af2378b15b25dfde10020b0904789b16417097bf7a1be9f7dc2e5e38493f96943b4772209d33bf95f7de90b63af71a0e969dcdcee0a950597927dcd3ee5051327d5a7dededa0c94a4fbc217419e25f0332818274c2ee609f304058392c15d60b9b21259888c1dba0ed10b9e915f43f8572f7b67b99e1ca6ee17df06df9216c165d6cf787248325410ba0be3046e8337412460d2305ab825dc1afe0d29045d83aec16b60ddb059382e9c4d82637d0b9282e7c19e231dd35bbc392c13a6737785598fd32a6ef0e49064a99e1c88ee45770f8b87cdc13de0d290452924328aef0c9521be961dcfcee485b0bf783adc114a490d185c5f9de2e5e341d373bcebdcb8ee5a770fb287d2c17a60eb31fa6569de108675f11fa68f01415660eb304e982f4c88155c77842e8ee4414860c513af88b6e484154477b83b87c5cb0ef0997242d8279a90ef09c31cf25c1dedf6e0a4932be901de18d20e6918e299902df6f0e49064a8217417c60a9504b282994ad6e437d32818274c13e6080b0f858262c1c960aeb05cd8cf24849617393f9683b743e264f4b059e8294cdd6e0ed5188282f5c10c63d14b75bc3924760a0bd7069455ade1c920c950f9b834a411760cbb055d83aec16b61f5b066d8376c164e0afb04e382e9cb48626c131be839542e4a171f067897c0c816e60b784e99940a816f0be30bb9827cc1c960b9b072d8cf24c4461f1307688294c2ede21f9043187d4c2e8648caa19bc292487ae0ba904a4978dc107e453704e9924da8a6f0a49055983b2c801617d0a49bc386ccafa0a152c7e8205415863ad8af1bc3a34176a4237064a9645c10de0a3f0bba9a634114a172504f785c7c6a9a77c2a11bc392410060a0d178083834158e0ec704e382f1c16b61f5b066d8376c130e0e470bd38211c3e8e0abb07438269c13b6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa49756087ddc195e0c2f0417838bc86fa5fe93b2182cbc100617c90bb987dcc11e60cf305798274c17a61fd30619838cc15660ecb075582dac1636091b0be982aac10b617d17b6085cbc17c61f2f3abe85f3c14ca42fd06219e2249eda1fe33ab67db061002085d05f18b6941702088d04d09a02c780a75f106be9c52c62b1eac1852490cb4fe5a702d057587bacd40e09d30fe9821ac11e617c927f4839b37983b78104f37730618020e497600b53043f5a72c7259396b1cf3fdd4c1862e85f8d09820b230b919dffb0983b8c15bc0838bb71830a49072485f8c2f9ac34105f6820743f6e08cf0b9f87bfc195e432d3f969216c2f7e0aeb0f758ee441cfe1f7f04e987f4c14de0bb504e69ebfc156608f30fe885f2413224a7105268283c130e0d8705c382d6c3eb60cdb06ad82b1c190e1fdb114b70d061802a9410fa08275c159e170f052490cb4fe5a485b057587bac7722094f04e987f4c3e1e0b6b04799e2fc2f9242713eed85ddb52834b275bc082f5d02820d0921be93fa477be0b2f05579aafb02830aaf3da387ddd5c824dc7472085cbb5c834ebf127397deb1c830c951def8823c3e5e7b8b0be798a2c3f9e0e052be39a12def020b293e6885f443fa208d104c883644173acc4104e987f2c12560b1b04118308cf1a2668b06b5830cc1965cc4184008325410ba0c5d05f185f8c1da60a6b057582fac170238e13c688368413420a5304a98364c9f1616fd04f285e9c18ce0edd05ad83b6c167a08bb073d833ec158e1f7b3d119752c1a79f781bd85829236f037f2d242d9c0b415d616eb1dc88240c13a60bd305b58306c16360e6b3ff972e061002085d0fea820d4186a0a350f8b87cdc189e0c5f069f87cfc157e0b010640825742eba7b47049787eb52402ad017cc085f7d9302e98106fb7e6061a0633010495993a41655e9818f7a8be94de75c98185248349414da17df308b90cdc18ca0a957d40822a41aca1fd1055983acc1b660bb304e982f4c18660e330535826ac143608eb064d8b584ffe5fa81852485f2468021f730479833cc15e609d305e987f4c18660e33069982acc1096174b075582dac16360a9b0f998362c1cd6178b06458216c2fa21fd104c8b62041ca20b6506dc8981c3f85d88185f185f8c18a2086f0b9c82e741b1a0d1d06c187e4c9eb609d13c6885c74eeb61f65055185be414a630391dca87c14dd4e0e59041c85c7c1a0a1f6305c287cc5ba02d30105ad85d1c154e588513608364c1c3a09a33fa574c0618020d7b059394854b4860ba306bc828844025dd01b07489c546db27a68d680c2924192a1fc50652822942e4a0df704f785c7c14da17df308b90cdc14ca0965073285f2468021f7305798274c17a60e3305598306c16361f33042d85f44dd4e4706cf00c2924175209495e0087f543e2e1f3706278317c1a7e1f3f055f9ed1c125e1fad4900927fcb27e0d250612838941bee171f247c827bb24030c950436831b42fbe0df706529241b78030c010724b4005d803094106a0838a412520e570babb10043f5a790b067682a5b8803b001054b8279cfe5a485b381682e5c7722099704019d5f41bcdb001a1968279ba0030c5d0bf191ffc164617232fff927fceffd5fff8fd69e42c19da0c7ebbffc26bce05a080318af51ffe857e4b2732ff838bcfe5a485b057587bac772209d30fe9834cc156608f32291886e2cbff69ff0fd69e7fef216176d24635a7fee3fe49ff8fe297cfae3ff17cd2f9f83924cdfe0a2905eb9fcb41a4a0e251dc89ffd2cdff4aff06579ebfefe5a0d251dc89ddf295ff42ff055790cb490b63e9ea17fded1ccd7e0c9534a193afc865a3bdf32899371c3eee17cf0b979ee2c3e5e628b0fe783814af8e26c1342595efcbcfe457f0472923e43f460971072282fec2ff61ffb05ad87d6c19b60e7b053395254160e177b0433959f28aff0e49041782094185e1f63040496ae4ac1a0d2906389cb32bcff0c01064a8317410fa0a213a3f820bc14b20825043d831ec185e0b5b0fad82024122a1efb050385c9c6b79747f86008325411ca48f90fd1825c4cd9a6fbf05ad8356c117608c1103287fc42f116fbf859385e9cb32e0ae2abdfc3254db7e08e5247c87e8c12e266cd3cdf87e2451ba17990ff8827a4e9196dbf841782094185e39dd0fb182024ac1979bf864a8239491f21fa304b899b341c8a28dd05fd827a416b65494a75fc2cbc2fee4c9f381659afe3dea6abf381698afcf8f56abfb27d8939c3eee437d315fc200ca0a142bf84eb87e3c119e0acf396387eb4be7e1fc50b879e2fe192a0d250612838942eee42f504c782a3c13d22e34af9fc5f34fa7e1fad0b769c86413ee0bf7050782ddc121e0d0f0bb38235c2eee0e0f3da35f4feea7e0ccf0f9f87ffc987d753fac9f837a4189e0dcf309f9cb1ab27f6e3f05c78317c1bbe5ac7309fcd534dc5e0c552a1f9877adc7f0c01062e908fc3faa0e35049a834d4112e08b7042785cfc1d7e09bf3c93508feccbe174f069f82ffc987f49df390c950fe14da0801052482f8c6a9a6e2f294f8315415660eb304d9836cc1766606f04b28274c17a61fd30619838cc3fc645af040587c2c13160aeb070d8266c17361fb306b9823ac19360b9d04349ecbc15120a010bd85277e6a9a6e2f062a9877e17c658df0ff187e4c16ca42df04d9836cc17661fd30619838cc18d608eb064d87e74a93e0c22a16fc29242fa23f4d053482e7411d60c33044d9d7c483e61fc2ac6fc200414920be3303785f443fa23f4d053483b4419a23eb910dc8d94c173a5ecb04e987f4c2ed62f89076985dcc10160b8b072582bac17360a4b05a582f4c843a0b810f8982ccc3e960bc130af9092cd43d615f842e82f8ccda608230611829741ca60abd38ce5997e14920c95062e85f8cd93e0a23059185c8c3e4608a30bab835dc139e0abf06ee8d534dc5e0c5506329ea7c1a1e0ca527a39c814d73e606f0be88fd3414d2365305ce87f4c5f120c6b07368ef7cf7156b9f86008392412ca0b65048f835bc12e20c4505fd85fec3ff6) (ReplayFast.packedGroup 6 0xbe517b2882ba41d9afe51dec8b2e837ca3092f057483b3597420e1105b0bbe442fbdf65187668292574a209c90574b2e8416c2ef914bc883b9b74a30ae979287694613da1f97069faa946140a0ae90766bc9473e420b6141c8749461d9a9f2118bc9d48b44a3bfe1076692c9d3e42fd1105b08343d6bc1ec5186f48239c15ce0ad704eb85e3c189e08cf05e785c3d00a2a0515ff091f0c1006376106f5838cc1466e05106668353c129e0ced3796781464b92cba0d028c393c1a0647c2c028c7f141d9a0c950652b34442eedef91dff087bd4c9f5cf91c5c882cbc159a09e704d7a0e432f230c057dc88325c159a0e1165d07ee4797220d67071b839dc196e0acd41c872e4767228b9184af82b35db21b39187669541c152e0c7f41c868e463ece0d8f33c360e477fc2e3e14f906f6462f2e0b4f049fbee83db230e490bf182e942f4a0865068b834dc14be0bdf430887eb5152208030502838bce05a0e11064aaff8412be2f0112e482b1c1d8e0ed30be9828cc7b520b5b0fad8274c3fa60e330fd7835ec15f60ab3058d87e6c1bd60c2304119fbb41b06174305b7838141cf20bf904c88234417a18a91e9488281490b60e2ee948c2d7df922095f0502a7c841c220e2efe48c38bc14920c955ff083015bc22cf1104a4a7c842ebe25c918bc92b1c1da60dd30be9828cc7b520c8704e982f4c3fa60e330fd787d6c15660b1b0f9987e6c1bd60b7b06119fbb41b060b6f3cce8381413220e78e788c32557fc29f210baf8972462f24ac7076985f4c7b5256cb04438274c3fa61faf046882d6c1a660ab3058d823cc19f6082325ae85d0c56e20b6efe88c34253c220c050692b344418bef510e688ec8458a22f511a1be8dd841bd60e330519890a53e41c5118400821757fc21fd5041a828d43e2e1f370627834fc157e0b010640825742eba17df4d0887eb418da61176f08c2d853e419e11f308824bc1c5e170f04d78279df4220b610502a7c83cc23b21105368317d0c230a052d637e8477fc20a056d30b2e833423bfe10f8b82cdc3e6e0d3f055f9ed1b64231ef55008a2045f8221f77049782c3cea95fc118602bd0441bd208e7056b85e3c189e681b0bbb7d046af0e0801042eaff84ae8e17e90ff4830643ece0ce7066b83b5c1b1e084f6408c5d3dbe418811853682d9c3eae0df70fbb83014aa0da01185a7824fc7fbebda106076ff8618ba17e3061e828f41d260993052b8395c10ee0c7706678337c3e7e16ff0fff83b34140a0ae965f0b76841c220aaee5f0c7efd70420aaf12e48c5e4bdba554af1f0e8d856bc2083105dba7785f4c20a1146b067786192a0c11070887d5c196e0ca5327d6d786192a93610608838444b920ed306e985f4c146609d305e987f4c1c660ab3076582c6c3e661f9b06f5a3b84126e0977055b8235c765e485b06528d23c710a238f075b63b8610ba0be35d708248c1a46171305ff8384c10fe2ac5283d6eb861c9217e31bb08208c1846174306c1b138417da17ed0ff6820743ebe17bf05078ecbc90b60e7f0fbf827342eea0d4d38b187e1c3f6a0b5b3ce58221c5e024ac6e270f63841cbe2a450fe2993ebb1c30c951d979216cfdda26e17db0993ec3f8a0cd505aa85c94194a08f70b7b8981c42460b830bf28881cf33a0b1904c8835e41af60b7b05ad87d6c158e0c87178093c6bf6c30c950bfb836fc18de0ca50be68e39c1c4a0c2505f79188c113d9361fd3082845eac1a3618600831741c6a0935069a85cdc116e085f0b9f83afcf24d8d6186ebbd586d2320ed306e985f4c146609d305e987f4c1c660b6b058d839ac11e61f9b06f582f5c1d5e27553fb98208c3f5a0caf064a828bc3eee7eed13709f42c194a1fcf0be78f81c2e5e1f2f36df95f1cf37e1f99136085e64e8fdfa6186eb83abdb4c30c01062ea49841c6a0935069a822dc10be173f3c936498617ae0a2f05248325410ba0be306579831c165e1fad327d87f1419aa0e5504529a7dc194a082f0fbb97fa45d9217090bb08278486fa0ed306e985f4c5c02080304e982f4c3fa617e5076582c6c1be6094b04ad87e6c18aa742304b287cbc11a20a69076887c4c2eea27af0fe78f014da0649a0fdd0c36dc6f020b6b04e983b4c4b9208aee5d0f76842f2e0db705a7824fc13fe378105b58274c15d67f2d04576f68614da7f72eed0c20041492e6a1054083a042e2209c904b38239c1c2e17170fcb8295c12ae0d57070085c04b2460ab30759826cc176609d305e987f4c1c660c2b057585fcc1a160b2b064d83b9c5112376116c08ed2c192e1fc5069283894184a432af350c325410ba0be36c508237419ba0a230b8982d5c14ee097706e78377c1d7e0bff0fff8384ce2f20eaf0681821fd59420ca50f7692634f8f5aca185248243cbfd20d253f0c87eb418dab8a10be485dcc13a60b6b265d6e28617527d3eec50c200410ba9f2106c0837a42fd21fe9060c8339c19ae0ed706c782e3c109e174f0667b7c86139e518ecf90f4c84154a0917051b824dc2f1e1f9f042f87d7c19be09df051790cb4fe5a0e5f05758274c1d962a450fe283494184a0e25399574c8610020a495c108260410620d67056b838dc2e6e0bb7043b839dc12021f0106a485d2588421f5706eb83254194a99210fd687bb4ae8e0cb6cc90fa604196e235f7d108e124769617d1042ead0843fa61ff306858292c1c560b2b0f7582ce41a7296212b558226491f20edd0fac830db2c43aa2116c082744163609d30b997e88681460c251032830dcb5723496d510ec884493a1fd7247c830db6443b4210fe987fcc1a160e2b059587bac16720d3916c082a641636225304e982d642e6609d0da10c22cc3e361f9b04e89ac2c1045c42186848375cd9f64850dc10c2924192a9e0165c0b73043f8abcc17fe085c3cfe5a1eeb0fe98329411e656ad0bbb7ff06192a4b277be087eb4815a0ca504fbade04c18df7c1864a83294114a17257de0a1f056f021f76c3e0d8f2d5781fbc185248343c135e5fe915039a3b3578393c1070782abc86fa7643242d8ca7b2783)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xa05076692c9bd5a3085d05f1aff85b9a208dd066e8288c16260957050282ba41d9acba105b0b8f83b9a3ef51050283b3415d298d10400821757fc20d810bf487fa418321f67066b83b5c1b1e0b4f64086634797420b61486882c5c166e1f9f049fbf4441bed90d1d068bf945fea1a0d185b3b2e8418220ee6ffa8f7d4413be8390efa8e89441ceeba50f7a8c34252ea20967076b87cdc2f6e0d77552865d46192a0c5d0bf18329592a20b230b918324c1aae0e7704e78277c157e0dff05028325415d20ecd65d093d1c16c21fad3902826bc4b923179692883b4c2fa60a3306128389413a61fd3071985e7c44c20b1b0fcd837acfdda0cef048a8ea1392a30a0548a882d3c15d20ecd51c864547b4a2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9170f8b8215c16ae1757050282ba41d9acba105b0a5b45ada21767064aaff84194a09e718bc89724ed96d251076985f4c14663da904cb82e5c1c4a09d30fe9838cc1bceb6d10ff382c6c3f360deb17808239418467eed05638360c17ce0b5b0702835ec1cf1b6d1dff097b1bada30c1104f365b472f22cf90f368fab442e2e084f042f82cfc1d7e) (ReplayFast.packedGroup 1 0x2ba41d9a97d105528385c1c6e0b8f0fc78317c11be0ddf76c865f47f7a21f4f06e78281415d2ec50fde8c30041c92e6d106a085c4415220e9104948359c19ce))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 32 ||| pos 39 ||| pos 43 ||| pos 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| pos 84 ||| neg 106 ||| neg 107 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 32 ||| pos 39 ||| pos 43 ||| pos 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| pos 84 ||| neg 106 ||| neg 107 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed34Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 32 ||| pos 39 ||| pos 43 ||| pos 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| pos 84 ||| neg 106 ||| neg 107 ||| neg 124)) (b8 : f 8 = true) (b32 : f 32 = true) (b39 : f 39 = false) (b43 : f 43 = false) (b46 : f 46 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b60 : f 60 = false) (b64 : f 64 = false) (b72 : f 72 = false) (b84 : f 84 = false) (b106 : f 106 = true) (b107 : f 107 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 65, 78, 86, 92, 97, 106, 113, 120, 128, 144, 168, 213, 215, 249] := by
    by_contra hno
    have : (neg 8 ||| neg 32 ||| pos 39 ||| pos 43 ||| pos 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| pos 84 ||| neg 106 ||| neg 107 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 65 ||| 2 ^ 78 ||| 2 ^ 86 ||| 2 ^ 92 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 120 ||| 2 ^ 128 ||| 2 ^ 144 ||| 2 ^ 168 ||| 2 ^ 213 ||| 2 ^ 215 ||| 2 ^ 249).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h78 : (2 ^ 78 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h92 : (2 ^ 92 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h144 : (2 ^ 144 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h65, h78, h86, h92, h97, h106, h113, h120, h128, h144, h168, h213, h215, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 92/2=46 by decide, show 92%2=0 by decide] at ek; simp [b46] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek

end Packed34Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed34Bank.L1Proof : Packed34Bank.R1.H2 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  let p : Path := fun i => (s i, q i)
  have g : Good p := by
    refine ⟨?_, adj⟩
    intro i j h
    exact inj i j (congrArg Prod.fst h) (congrArg Prod.snd h)
  obtain ⟨w, d, h⟩ := projection p g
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
  have ne : (p 0).1 ≠ (p 51).1 := by
    have i := congrArg List.head? sh
    have j := congrArg List.getLast? sh
    rw [List.ofFn_succ] at i
    rw [List.ofFn_succ_last, List.replicate_succ' (n:=f)] at j
    simp [List.replicate_succ] at i
    simp [List.getLast?_append] at j
    simp [p, i, j]
  have dbl : ∀ x ∈ CertH5.ports, Double p x := fun x hx => by
    have lt : x < 64 := by simp [CertH5.ports] at hx; omega
    have hx' : x ∈ ([0,12,48,60,31] : List Nat) := by
      simpa [CertH5.ports, or_assoc, or_left_comm, or_comm] using hx
    exact (h.ports x).mp (Carries.port (has x hx') lt h)
  have sub : CertH5.ports ⊆ d := fun x hx => (h.ports x).mpr (dbl x hx)
  have nd : CertH5.ports.Nodup := by decide
  have r : d ⊆ CertH5.ports := by
    intro x hx
    apply Classical.byContradiction
    intro out
    have a := (List.nodup_cons.mpr ⟨out, nd⟩).length_le_of_subset (List.cons_subset.mpr ⟨hx, sub⟩)
    rw [h.size] at a
    exact (show ¬ (x :: CertH5.ports).length ≤ 5 by simp [CertH5.ports]) a
  have sh5 : Sheet p 5 w CertH5.ports :=
    ⟨g, h.nd, nd, h.seen, fun x => ⟨dbl x, fun z => r ((h.ports x).mpr z)⟩, rfl, h.area, h.balance⟩
  have ph : Physical w p := ⟨g, sh5, ne, dbl⟩
  have m := ph.model (geometry sh5 (by simp [CertH5.ports, List.subset_def]))
  have sz : CertH5.Sinz.SinzModel p w := ⟨ph, CertH5.Sinz.badCols_bound sh5 (by simp [CertH5.ports])⟩
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u0.mpr trivial
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := Packed34Bank.L1Data.last (CertH5.Sinz.extAssign p w) (Packed34Bank.L1Data.link m sz extraU0 extraU1)
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, true, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b46 : CertH5.Sinz.extAssign p w 46 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (46 : Nat) = CertH5.slot 45 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (45, true, false) (by decide)).mp ⟨i, (coord (q i) 45 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b53 : CertH5.Sinz.extAssign p w 53 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (53 : Nat) = CertH5.slot 52 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, true, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed34Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b8 b32 b39 b43 b46 b48 b53 b56 b60 b64 b72 b84 b106 b107 b124


namespace Packed34Bank.L2Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed34Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x1ffc0ffd03fe86ff02ff407fb0efe06fe87ab40bf813fb87cb007f43dfa0efc05cd81bf013340e9a1afc094de0afc084d002687e300e3602fc06bd0e7e833f02a37027e020682034001817eb01fa047e803f439e83efbe0f7c01b50d5a828f010d608341fd500ea87b501df7076a036a86b5415a805ab0e6a066a87d541ea816abc1aa80aaa0fdd0f2a072ac0ca814aa025507ca03cae0b941d9506ca87a503a56029403dd0e4a832501257e08941f15078a81c506c54162b018a068a8777402283c2b838506df40c2a0a140215830501054102a1be40de5e05e401e5077281b906b960ae402e50e728339013970472007287d941ec80ecb0db205b2875941ac80acbe01640e6503328299009961c640c650432801907e9707d203d286e9417483b4b02d204d2806943d481d4bc0d48354a0aa500ee0e52c1948094a08a50052076ee1adc1f25079286c902c9603241d250692824900497f0f120712818941448044a1c258109000941f8a07c41bc5c1788078a1dc506e202e2c1388038a1ec507620362f046e0d6282b143988098b00620fa283d140e88368b80d1075141a8a054409458051079140c8a0a440245f0e2202228211400883f0b07c20dc282e1407083b0b836101614130a01841e8583a101a14350a0a840485e088400850f8281c106c160b0403050e82834101417048200828001437f017f301fc0efc837e416f806fbf057c0ebe83de41af80afb04be0f3c811e400f01f7381ee06ee4177205b809b9806e07ae41d7206b81ab9e0cb808b9005c87ce03ce607381b39059c80ce074e7071c011c810e4107000730fec07ec81f6437b017b3e03d801d90f6c83b601b661ad80ad9016c873603177006c0fac83d640eb036b305ac01ac875641ab018b3c3f300f3203990ecc06ccc0b30133201990f4c074ce0b9c0a99014c87260326604981f19078c874600467f818600e7438320c180419040cc00303fd20fe906f402f4e09e801e90374816702676019c1e9d027483a707da783da01da436d20368017d831a011a410d200680fa9c0f5037520ba901d40ed4c0b5013520ea903540d54f80aa072a4195204a800a987ca03ca40e521b280b29c06503c520e2901140e14c18503e3a0429001400e4f0f640d64833243e90169301a40ea4835240a9012938052079241c9206480a49809207124189204480849f83e201e24171203881d8906c4c0b10131201890f440744e0f081b090f3e80c2074260d080509048480420782783820182404120e7c000987fc03fc40fe21bf003f1c3be00be2067d0d3e0378c35e015e202f10fb807b8f81dc06dc416e20370021d835c025c43ce202701c71c18e010e200710fd803d8c17601b6205b104d800d8f05580158872c4196009630458005883cc40e6014fb814c024c402620e300631828c01fb417da03ec0231fc3860186204310418001887f460fd007d106e881740074700f60f6883b440da035a3056801688734419a009a3c1ea00aa2095107280328c14a004a21c5106280428e027c00510fc883e401e461b900b9101c8876403647c1d200d221a9105480148c39201a22061105080608e04100811000887f803f8607e01be10e3e82f800f8783780178413c201e00ee182b80338411c200e01f61c1ec00ec21b6105b001b0c3ac002c2066105300e30fc08c010c200610dd001d0c154005421ca1063e0250e08a000a10f9083c801c861b201d210690824807887838801884144202201c21830801f04178203c01dc1c1b800b8209c100e00f60c1d800d820ac101600e60f83300230401821f400f4181d006d04168209400a41c048038820c4102200420c00803f020f8103c0023ef06c002c0826043d001d030d40054080a043900190382c000c04120201000e01870003004080208000001ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x18f9021347d961686192905e3811cc1e56046702e9465963482054e88b2c5e8417511e6583418110a2ccb0f5905a1469960d260b7e8932c18d40d7d1c6588d2812da28cb05c70ed2848c220cb054d021f817940dbd1ba587b58490430a11da58295818ac3e6119a5821e81672234b0457078747a9608020b81031582cac0a560f2b028d8186c3c491f2587a185b840a151b258214879e40a851d25820083dc416e206c10c2247896179204550344468960d56122587e38190a384b050b077d8139c0d9a064b023945f160a5604168de2c14ac278b0f470dd0477160c020fa902d481aa40c12040907c48192438011cc5830083ea4165e04af03578115c1eae05d7029b816dc0dae05a9035483e240c92144507b4471161ef204648a22c3fc40881184587d082e02208b049b034d85e160a560f2b02e387616098e1ba08ac2c1004175213d905b881a640962064305c0852160b8e052b031544216175205fb05fd82eac08d605eb031382dc4220b069903214781608020fc1029c468161e560b2a8902c14ac1e8e06828a02c3cac098e06828802c2eac0bd51ff982008171c084e052b05d58196c0bd60b9902b88128433611af985cc814ac0cb51cf98366876840c5518f9879582eac08ce06e702e9811ca26f30b610220475e60c9204408abcc111c1e7919798f7483d0a22f30b430f3cc60841635167987e4818a40a6a06888e3cc3da43fd20b8a8c3cc18040a9a04c305f283d14168a05f9077c8752233730f2d028081a223d730601032882e44088112b98300814dc1e6e1799022b8135c0b5a0f9707fb83d3c093a0f4507b682ee40881163989f48127234730f9705ab8115c1eae053702db857042fb30fa90b188153227b305d107b847766086a06750366467662b5205ea88ecc3d9c234204dc8b6cc520421911ad9830681b3225b31f3105b847366099e05d70207463660a160b6707b3814ac1e560417024b8152c0b151959826a81ad222b304c30597819bc0c460b6d0209471660a9a0be50d4c461660c020f910348811022f3304c3029b83cdc08ae04d7059783fdc0c4605f905a246a6615f20b44894cc10040c1a0535078483d5417320fa105bc46c661e86042302c98149c0a5606a6888cc130c0bee040f022b8175c165e04cf0311816b409391fe982778175c1f6d1be98ad083d7a27d30b6d0311477a6098606230be4845a4165d1ee987898144c08451ae98ad085f043e611ce98261812dc0b6e11a9022b83d5c0bee04af07a282d140972138088b4c115c1df21c408b34c153416160b4502fb8115c091e0b6f05b28193417151ba9828182d2a275305c70321476a60dce15a985d5866a6084e064288d4c1804096e05b7022b83d5c0bee0b5709a4462a61e8606530ce4811ca2e530553081446ca61e66058b02b383cac0c2d192985b381b9c0a560bab024d8109c29c20b428a14c2d9c3053052b0958440a61e2604728fe4c5b040a8517c9826186d040c460f450a2082cba33930f2302a5447260a1605db059d8105c098a058b05998199231930b3302c5443261e8a0b4502fc86d0236931131029344d2637c204408ea4c1104177206228ca4c153417ca0fe5026f459260a1605c70213814ac17560417037385c223f130bab034b45e261ec6042a8dc4c10041e86051307898108c0a4e04a70295811ac1ed60fab02b882dc40a821f0982f082e022e130bb307a98162a26130417028b814ac0d560f6b025584cc416e11a0985d48142c16d2063105cd83e6c1756046b07ed82c5c0d8a058b027a8189223e306bd077e47bc61f360b688b78c3d0c0b66054b07918164a29e31bb107b8463c6082a0b548878c18041f52054f07a78115c09ae0f97025b83cdc2f0204408b38c18ac09560fab029581aac08d60b67028b8129c2cc11bb18790815c2276304d7079b476c609fa19308ad8c4704080119b182a082e022363053305998108c0ca6058a8958c2ea40a16049b020b8424416d11f31820081b8408220b808998c10041fc204e105c0464c60c5611318295878c60b8e0b428b18c13640db20f688918c171c0a5605270ad084542206306ab058d47f46080205c70213814ac1756062b02f584a4223a305c70213814ac17560527020b81b9c2cc118d1830083d14168a06b905fc8110226a304d105c0475460c02045102c88110222a30f4307e38109c0d560bab036d81b9c2b21185187a181bac17d606ab023581b6c0bce159185c283e1408e60fb305f183e8c0845129185b883dc4096206d105c0442460906058a8f88c2fac2821171185f1816123623040105d48149c1e4e04a7029581aac08d60f6b02cd83eac28230b7107b881b4417a210a08bf0c13f416851be1879c83d1227c305eb0a1082d0a2bc30f430285814cc166616e182118162c1e4e06ab028b453861752065902ac82da23ec3049b02cd83e6c0a5606ab023582d9c1e4e0b170b30c3d0c0a16047307d982d4c09a610618211818cc0b1517a182cc81a0a37430683032144e861e560afa8ed0c14ac09f515a187a182c4c278111a1879582e1a3d4305c705e3814ac1e56048705c382e741eb910a185b4812c4170117218b608149a36430ba902e382f1c0a560f2b024d8121c170e0b690910c2e741fa2055c8a10c2eac084d1821835583f1a20430609029047f060c560b808be0c129c08d60faa89e0c124c08451dc182938108a2b83054907fe81aa223830be1028882e022d83052b02e346b060b7206b90e60c188c080a04408c60c2e7416b910c18800812ba3e8306b902dc8650236830601026183ce40972194182208188c3c8306d702eb81aba348304570597449060a5605268e20c17dc16891441822b817da30830b2f022b814da3f030457025b45e060d52058907b444e06080a06228ec0c130c1f260b930311446061f661e8187a1814740c3a052d0e40c178c08451481877c82d123103045707cb442061752050b03018190a360306a902d483e2408120f688c80c3d0c08460be302c282e14166a05388e00c11041ed20b570800c3d5c0b6d) (ReplayFast.packedGroup 6 0x4d105e883f441e621e4b0229869541f16172b07d98184c1ffe1cab07af819fc083e05ff058f82dfc26c606bf031f87164255717ad088c472ae080206b1034182e04340a04c68b95c1004086605330fe681a0c098e0f2b059582e0416421ccb0e15c3ffc0a9a04c307af865241f26067f02ff82c7c083e0fdf079f8188c0bea1b410db182cba39970f5f0ca4819fc083e0b1f09b183ffc0bfe0eff035f818fc15f216688f25c3d0c17660b6302394492e0b8e0427029582eac0c5605eb09988737237170bff028587bcc3e1605c705e38109c0a560f2b05d58105c092e06e70c548162a3e17160b03218542c1f66120505b34542e1e860b230791863641765160b828585fcc278a052b035383c5c0c8616f108f945fce378a050b05b3811cc0ca6064308f9c60b40b151ef387a18197c084605270bc282c9a29e7065f0c1987ccc30da1ed307a18142c0ce6057302e182f0c0d161d33058886f1408020ba907b58146c0ab604db02dd813ec1ee2163d026882f440dd20be9028a82f240d9a053905d087a940d091f3382e387df43667052b031584cc23a67186d02c9878cc26621d428f19c18ac1656052b079582d9c098e1c428c19c1a9c0b4e0ba7029581aac1756062b037583c6c26621f828f69c3d0c29c61331058883f840c560b2b0255816ac3b62052b079581aac17560f6b02ad810ec0b7604fb07fd8161c0b8e0fa705b382f9c1e2e04c702cd82f6c0d0e0517035d8620c3dc60bb3059183cb4212612210e094424e0a1604f102ba81b342226044b0269810e40929111382858162c16e6050d030a81452382706390ef182f441eea12ad02b881b340d4a06c48ef1c142c0ba60643078581a0a3dc70f4305b186c643bca0af50c544538e17521f7d0bf084d0c210614628db1c46940949136382a683d7c1e7e0fdf0f5c865240bea0b390252846941f2d146385d48142c28061f8307b5813ac0dd605eb05f5814ac1e5606ab05d5811ac083604bb023d8121c1e8e0527020b8101c170e046702d3817ec0bce15a103218508c179205e90b0e4508e08020ba907a18142c23fa1efd020a82d3417d20f75057a8162c0b9606cb05d982e74164605930a568138c0aba06550cdc44d0e3b061d438a0187e0c1ed60beb0295811ac1e8e05e70e21c3ecc0c86184382858172c0d051f8385d483dc425fa06e905e44760e0c560b2b0255814ac1e5606ab05b38131c0b361483828b8620e2fca0fb28841c18ac1656052b079583dac0a3604fb030d8131c1ee2163d037482fa4307a1ba08a01c2ea40a16051b058d814ac0d560f47037583bec223a0f7088fec15d43dfb06cd0285868740c8512fd820083dc42c7a04d105d082e023efb040105d48171c1f8e0427029581aac1756062b058d817ac1ee2163d026881ba417020ba105e445ef60a6a0f35029f44ef608020429031482e84221911bd8b1e810a4206206ea8d5ec1004175206cd027d817ec0a560bab0315817ac2c7a0f71028c812c4347a0b808f1ec3d6420b9163d87ee82dc2347b0401026082f24344a0b1a8c1ec1004179206cd05d0814340d1113dd826681b241fd115dd85a18171c084e052b05d5818ac0bd61cdd85b883dc422f2124c886ec14640962110d07e446d762262049a89aec2ea40b8e0fc70213814ac0d560bab020d82c6c0bd60f710374859e220bb0bff020082ea41fba169d03408160416a205ef0eaa865e22d3b051f032f86272253b0ba9037482fa41e29189d8f8e816fc2a391f1d87df815fc210217210cbc474761e26101c8a8ec507416fd191d89ec82e02223b0be90321858760d9a1a1d87e581a0a243b04270e0ec40142b09141d8789811fc203b0ba90dc4865e40a4e0b27079386c440a560f2b035583dac0b8e0fa705b38131c0b360f71088282ea40a160b6907e88190c2f1a06830f36c2ecc1e1605d28d36c10f438d9126d88e882d0a38db046d035682c7230db0afd05a1441b6087a046d034e45eb608da04fe8dd6c10f409fd13ad87a182d8c2f1115ad87a182c8c0d4606248f56c1824081210f08d56c134c0a9512ad87ba82f44084914ad87a18108c0ba60b6305d945cb617520519058c87fe416e1152d820087cc4320205850b16c1b041ee11a2d820084b643e621a8d0a32460b6280a06168816c2ff40d3d1fcd82a681b7c087e04bf059f82d7c20ca058d057c817d416720b65025284694091d18cd820083d0c0a161e810ac68108c0c66058b07a98112c167a0f3d05e082cb2249b040105d4813440dd20b8105d083f222f1b0ba902858172c0d3206828ac6c3d0c174605a3059e47a360a3a0ba3023946a360b0a063507d0813e2291b123105a1462360a16041708e483c340b151b0d82958126c16d11d0d85d483f442b0a0b688886c130417011e0d87be82d0c0b8e0fc70213814ac0d560bab029383c1c0dce118089fac1ab433491df5820082ea436221b750b308105c0a2e0b17029581aac08d60f6b025583e6c28211b75820082ea416ce05e70295811ac0c56049b0f88469d608020b670c9a814ac0c2205e10fe047ed61e860fb302f1818741e0e15b58c1082d0a336b06110f84446d60a16047307d985ca41ea61f3503198162c216b17c50f1847cd61e86050b021187c940a4e05cb0fe4464d608020ba905b38179c0a56046b03158126c17d617d4881ac154c1ea610608beac3dc436aa0b7089eac56843bab052707938129c0a5606ab023583dac0b360fab020082ea435d212d907b886d5627b20fd10850475561ee20527029583daa22ab054d07fa8102420a91a5582858162c0ba60417029583e9a20ab0b03020c47e5608e204588bcac65941e391b9582a682f341f9a17d90e3281292232b060102a682f341f9a17d9025b816dc08ae0f57078782d5c20291b158fc085f62262b040b05ea474560c0204c3021e83c740b3a066d02b68188c08820463029884082202b04410298812922fcb050b0a7087b943bcb050b02c58142c0b9613a88f72c3c2c29ca1c248d72c1b6c25cb0f850e9282e1229cb1165032146396178e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17371a10484861eca0b3307d94b8863d6e0fec9b10c100417521cdd0b1e83dc421ba0b689e10c4b5c16d12c21836982eca684306e51f604908609ca15a111a04a08617ba069311a04808616d20b0d03664bf06356e163c9be0c1804347223c10ae04af060a82063099e0c1854162923c182a483cdc09ae0ff705a283d1417f20ff91360811027d8315dd0d9b4bb063b021e410f5c49b060c0204c305dc818840c46184105944b30608e61e4b0d8c493060c0204c3025b816dc08ae0f5702fb82d5c095e1c5707a24ad0608060b7e99a0c3ff4205923418e6782df40b7e1e2f057f84bfc23fe04cd025a82cd43bea0ba9102082da40936052b02e382d9c70820fb29a20c3d0c2362050a9c20c142c0c8605cb0822481067e0219d9020083d0c2c7a0f710258816c40c8605c707e38109c0a5606ab05d5818ac1eb606db037382e041f6606c110404aa060a9a17d9036c81adc2c1e15ff02ab814a40c0a043705b0482062e221a2c9f80c2ea40d32163d020083d0c0a160f6b027581bac17d6052b079581aac08d60f87029384ac416b60447024b81b6c1e0e0b4702f3818f41f6604730c54864040896042305f18178c0b0a1e0502e08107423e115ff8300870041f5111ff891886e94175218770b6744bfe17520469027486cbc1faa04b5059a877d41dfe0b1f09328157c177e067f07cf83ffc0a9a195f020f83cfc1fbe05ff0279817d42ebe06f3028483ea409860b0b02a484cfc1e520537022b812dc0c5e0b2f05b784ebc2d5d133f83008153409860fcd0bec812dc0d6e05b705db8115c0aae0f57026b814dc1e1e064f05ab812bc161e04a903118182c0baa0bd502ca819840a0a044105e2810841649175f87d48153416160b8d07c6871e232bf041f07d48153409861f9f079f83f7c0bfe05f502848667a3f3f0f3f02ff815341fbe05f502848487a333f171f07b485f64171218af07948115c166e0b2f02ab82e3c3c3d171f8261812dc0b6e045707ab8163c095e1e1f87ca811e40c160622890fc18040a9a04c30db7817342fb204b7035b816dc08ae055707ab8163c0c9e0b57025783e5408f20fb903118110408920b0505ea46dbe0a920601026183ca40a6e0b37022b8155c1f2e0b2f0d1d82e3c1f2a047907dc8188c160a044089d7c130c16160b2f05b78188c1fe60b8a8b57c68ec1ed2062305c583f8c39ad18af829b8163c1e5206d505ca46cbe24621ba5089781aac09561ae48897c1b1c26ad1e2f820083d0c0bb20bd9022f8161409b606db029581aac093606eb07e382ea43d9e04690a6b47b3e175216cf85b486b3e175211050b1e4733e08020f430da78176417b21a5702c246d3e3eee0aff02df8523417fa0fd5059a82c7c24ca0f3f02af819fc083e0eff05df8142439ee0b7f02a48583c2fb20f29059b8155c0cee1e0f05d483ea43bea1b5d07ef82da40c320f69088783dfc243a0b428887c2cc422a91e0f827487fda2c1f04b702db8115c1eae053705ab8754409511ff787d4815341e520537022b812dc1ed20b8d097b864ec170604fe897bc3cc4216d1cf78f18814ac0a4e19290dbb47dde291a04b507cf46dde3aee0b4289bbc111c09791d7787a1845dc3f6a042288bbc3d0c1f8e0427035582eac1e0e06e70f46461de0936059b029581aac09560f6b026d84b922b6f1cc50ec0466de0c021ac1026147ade080205a107d646ade336a0400895bc2da40b3606ab025584cc2216f13e10b1e47cde2f1a06428b9bc64c426611b3785d4860dc16d2049b02cd814ac0d560f6b028d812ac1ee213bd0b1e460de175219d702a186c94084e051905d5817ac2c7919d785d483c640d3211bc8b6bc2ea408d212d782748415a39af0f8302be4535e09b606db029581aac1e8e0fc709abc139c38851d578c2183eca2aaf04b9079c8730222af05c7031e814ac1f0d1a578ada81b6a24af04b507af4715e168a0ff905fc8752220af14f307ea81334096a0535079a86cec1e961d3b0cd383bfc16fe0fff05df817f416fe0f5f07d48153409860b0b05c983e4c0cbe055f033f817fc163e041f035f83cfc0c460b2f0797812bc0d5e045702ab83d5c0bae058f02a7810bc0c9e05b707b781b5c1ed20b8b0f5c82e34169204f305fa86e9c17aa186707bf81ab40a0605bd023e86eb41e3918678fd3817243bb51fa78fed81b2435751ba783008111417f210bb07ca4669e177e0fff0b9d82df40d9205c90d5d83bfc09860b0b02af819fc0bfe0b1f020f82dfc1ebe06bf079f83dfc0d5a11c7027981bcc17160b6f07b78115c1eae054f05ab812bc3d72163888e3c67ec3d721e870c638115c0a9e14c789fa813fa318f060107d48153409860b0b025b8113c165e0b6f07b482e2c171a0b4905fa82f541ff20bf903118110417a605b905848198c1f2a046f026b83e3a3d0f054d026182c2c0c161807022b82cbc16de062305c582f4c0b720bf5033182ebc1f5e055707ab82fdc0dde18d1021687cea300f060102a7810bc093a0f6d023e8110416120bbc8cfdc3ea40a9a04c3058583e5c0cae0b57036b8115c0aae0f5702eb810bc0b5e064f02db83dbc0d5e0f6905c582e341692050307de84eec0c16062305e986eee0b72066289ddc130c0baa0bd5034a83fe40c460bd3033146aee1fa20f7107f4813ac1e56045a885dc2c2408811f3b85e986ea22e77065f0eed46cee0abe15db0e9dc2bf41e221fda8c9dc3ea4096e0577022c83da234770fa902a6812dc089e0f6905c682f523fb70b4302008492c0902135c8eedc492c168515db85df810041e86050b0dc582f0c1f86056303618626c0b8e0bc702138492c0a560f2b05d5817240c560417022d817ac0dce058b09ee858f43c960f8b07a88134417a20f31022982e04164206b1098d8184c1f6604330e1587f3231370b43032182df40b921205087544c6e1ffe0f5f0ca4817fc1f52054d058582c7c083e0eff07ef81afc0c7e0f3f059c8163415f2054502fb8115c096e044f05b783da417160b49098a453ae09a61b7505d9443ae1ed60b6707b8858f41ea2) (ReplayFast.packedGroup 6 0x49b02cd814ac0d560f6b025584cc42c7a23a107b84f0e60a1605b1058684c244cc2058b024189d82407313f505cf4ff660c262ec110ec8e7624fb3049b02cd83e6c0a5606ab023582d9c1e4e0b1710844e7661f3e051f05ac8ff2243b30f4919a08cba25db30f590da44db66356e0f70936cc2ea40a163559030182fbc0c3e044302e383f1c084e052b035582eac0c560527078381b9c0dca0f4307d986adc0c3a11770e404d5660b7e06e518ac4e5660a560f4694acc62045d513159829e8b96242b311d10c724f9667f922cf0972cc10041752050b1d0c83c2c45320f0103348ee646f32047305b381b9c0a560bab07a38109c3cc93799832983d4c4b313b99858383c1c0a5606ab07e38139c7932044292ccc3d64168605c705e38109c0a560f2b05d58149c080e06e7177483eca45330f59164c4f2661e8e1d56964cccc4451323fc909368b3c25133040105d482c040ad2361902a18171c178e0fc70213814ac1e5606ab05d58149c080e0f070373811cc1f66065317744d8661686120502e34e866783206e705d58109c2cc93c19823983ecc1eb211b51bf48149c1e4e052b03558145c3bc937e987a18142c216a058b0b308172c0c663ef109128150c174606ab0ebb8141c1e0e2e209774c9ba41e8536e9877c82d824dd3042302568178c1fd932e9985487604218217d89674c131c308534e9879d8131c0ace178d023283cca41d31df50b3886ada5ed3047307d98d10408020f4317e089d44356e32310c7281b0c1746041d023083eb242d31f3111a04f9a63a1a0f709734c6c041f51366982a68465409b20fb90aff4c9a6175221f105b44f1a60c021f4102614d1a60a9e1a6c9234cdf045e521dc507b682db40a6e0f37095c8115c09ae0af707fb83c1416893da982858126c1f36052b0235813ec162e1dd902868162a5d53060116c483fdc09ae0f3702d481aa40c121d789654c3cfc0d7e06750d6c4e2a608920b890aff4c2a60a9a0fb50adb4fca60c9228109794cf8a42fb21cc50ee2814dc166e0f37022b8155c09ae0f97027b83fdc1e9e2d891a144f8a6096e05b70e748115c1eae0f7702fb8153c16ae04af1a14c3d14168a049d0cdb816b4175a06789fe4cca8416fa0afd11448a024791216d707ff817fc083e054d058f83f7c0abe067f07bf813fc16fe0fe5021e81ab408da2cc90ec08bb042f292cc985d48153434da054f02678115c0bae0f9705978103c3d722d8907ea82ed40b6a0f3f035f8a2242662244902e382f1c084e052b079582eac0936056b02f582da443a20f71078481a647111244985d48142c5312064305b48e4840b320699084281b3426120b7502c548e26165e040f16c4c180409860b450aab83d125313049b034d814ac1e56066b07b582d9c098e21d10f9b83eca4513300907af4f22662223b089644c19ac1ed621d09244c146471131a3d03184a2260c5604ab029581aac09f6059b028b8c04276132e0909988cc260c5604ab07d5814ac0d56046b05b38145c094e21098239894441f652e098285864d40c86047307d98172c1ea6058b030b84c241e5604c70bc64a0262ce223f09804cb784096a33e1029581aac0b8e0b6702cd81b1c290523f18998877d27be30f4302e3896840a5606530ee04a7c625320b6898f8cca8445e121f1834c887427de3050b07858172c31ca05429d78c2ea416d205b110e848bc656e2231112a84b3c60a7a2b709a78c3cac3b0924f183008130c1f2e0b2f0337811040c461d8102768101408252b7185a1864a40b8e0bc707e38109c0c4e047307d9814ac1e5606ab05d5811ac0c560b6b024d83d6c0976047b07bd8149c0cce041702b583fac08b60b5b05dd82dec0db6057b02f582fec68822751020082ea41e86050b191887d940b1606c307d18168c0b9604cb05e5868b45a620469159882fa409a206cd05c08bd440d6a20d1020a813541f4206a105b84acc60802057107b883c8417612d3185d482da443a2172d025882de44c6206cd07aa8cf041de9263182668c3446ea20f149918c100417520f43028583c2c0ca6044b032583ccc17c606e30a968fb4416d221d10258812640a320b8103668c344086a0615078a83d042c5921d19a28810027da3040105d4811a41fd204d105c0810e441a238d103668125431e2068c9c68c3d345ea230d1820a8656241a30401025084bf25ea3129d1ba8c10d40c292751820082ea45aa20b8102f881ba429e12d5182008140470a1255194a88b14455212951962882d0c325205c705e3811cc0a560f2b020b8111c7f22158d0fb24b14622ae0b429a28c15c457820b709c28c100417020b41026083dc27f230401028582d0c325205c705e383f1c08e60fb3029583cac0d56065302258149c080e0447078386334167a0b4105964aa460a16289105a1864a4178e047307958112c2af128918c9483d0c08e60b4305e3863941e560ba302d184dda6623311105a148c461efa1e0d05a185214356d251187a1840d40a1529119608811ca62230f4302858171c084e052b05d58149c082e06e70239840d41f652c119a2083eca68230f4f09d887ab40b51281187c4857fa60230ba9028582da40c1a06cd05ba8162c724213a899f0c12ac1e4e25e09ef0c13d435592de183158149c4bc315a10ad888d0253c3050b07858122c49c13ee1937082ea469c220209370c2bec0bf60f2b05d58125c0dce18a916604d3866e421f609270c11fc175216d7153082da40c7e05b1058688d824ec31abd0b1e8132435f20f6a91b0c3f7c7ac304f502698998436ea163d0efa8792c09d61b1907958125c3151266189988172439f12a61824d81a6c0b36052b079581aac1ed60b6702b3812ac2662163d07b888e8409be04d30a758792c1e6523a1820081ac4170206d107ef496860a1605c70213814ac175604170373884840b1526a1830083e5c1fae13789950c6d74168605c707e38109c0a5606ab05d5818ac163605eb09988d8826e43049b0295810ec09f60b67036682ecc3c9605a50ad686c6272430ba902418f0826243))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4270313814ac1e5606ab05d5811ac0c56049b025d811ec1ef6060702938199c082e056b07f58116c16b60bbb036d815ec1e0e05eb037382fec5ed1326d97d68f6b40c5604ab07d5814ac0d56046b05b38145c094e291097d6c3dac17d6052b02358149c082e05e714884f6b608020ba91b6c8bf040d6205b105c08134453120b689756c147c1f3e32ad107482fb43a3932ad82a683f7c1fca260d0309813fc4a1a0f7f1026817342fb206d9025b81adc0b6e0fb7022b8155c1eae05d702fb810dc0d1e0b5702778f33416ce0f6703738179c0a560f2b05d5811ac0c560b6b07a3815ac084e0beb17e08db641e620f511de6816c449193bcd830082ea40c7e31cd0234818c40c8204411f9481bb46dd131cd830082c2c17621ba1059083d2c08820b8b079c83f4c37293ccd85d4811cc1f66045302198e934529a063f02998a4447be20527079388a340a5606ab0321811a40cd60f6b02cd8c9a2529b06011b268191416ca0f391c6a4d936088a0ef908ca4e936082e0617028b814ac1e5606ab07b58171c098e04ab0f9b8bf02409b0fa90ee2814dc166e045702ab812dc0aee0677088783da40c320f8905c18b4340c7e248d02958171c16ce0fb3109088a3469e206169146ca444164e0f2b16748190a491b040105d4818ac09360527020b82da4522205e7023582fac5f8236d9035884d425a1b054d022687e524a1b1a75198489f64356e3e69107a83dac2f8a21089306c73a42fb22e690e628a5640a6d3c0d857e8b0364db22ed90cbc490360bda0fdd17fa4a036080623849806c12ec08f6041502aa4bfd67fb20f5914e281174564a0b7d16d28e4d41ec21eb905c883e5c0cae0b57036b8115c0aae0f5702eb816bc0c6e0fcf0297815bc0b9e0f6f035783e740a3e2b7507cf483d60a4e0f27029581aac1ed6059b1f344add6175204c3028582c2c7f9216d70c9a8eed408a606d302a983d4c0b660fdf0d8c8158c0c461b4102d68198c1ee60b8b07a58162c2c920417058b814ac08d60f6b07cd85b3a776b0f43026182c2c09fe0bb30f25811b408661b1902918128c0c463b3505c583e2c716a2cb49d5ac2ea40936065b07ad811ec53e12cb583218109c383a1b209c5ac142c1e0605cb036e8162c1e6213089b9ac142c762a18c89d9ac3ea417e60583020981b740afa05f907cc819c2726b3e1502a68142c62aa0fc507cf8147c73b216d7027f811b4086224351bea82f9477a92435827a8a29475721b19024e8792c0c5a11d89beac142c4baa3bd5831f8ec540b161ea105998190c28520bb292eac180451aa05f702078446408ae05d702fc81acc1f2e060f02478133c0b8a049d02b282eb471ab0fb102204a35617520f4505a2871641fb205f9077c81afc78d20535079f819d47b52052505b4818ec27422ca898aac15341fbe0fe5028f8a9e4532a16d907a282d14167204b902bc8ce541f3e16d70bde818fc1e7e06bf02068ec547b2a0b7515cac9b840d99339585fc83fe42f913d958285862340b16052b059988692532b050b0585817dc08ae0b6f07cf85b5c09fe046d168a81274171605ad05d683e2c58ca063f1d8a8162c16662f1585d982d9c366619349d8ac2ea4162e13090235816c43de12d15823681274223205ad05d682fcc096624f09f0ac114c0da6055307a98bd941f3e054d07a186c640ac604e3028f83f7c2dae0fe5095582ea4098616d907a282d140c7e0b39025c86d04311a0f3f031182fe40a560f350597812bc0d7e0f6b027d8115c1eae040d036683c3c0a1e047505e283c941ea2057107b8816c4256d2f6593b28147c7f91276582a683d0c1e3e0b9f023683f9454f2049d02d682eb458ca049f0af083ecc16ce052b0293862340846057902b18446416892c65830085b643bd205f702fc81acc08ae115907cb81b3c179e044107ce83ec40dba067d13504b6961e920551029e8c6940da6308498d2cfa94610921a585b382eca7d4b0431027f83bf47b0a046d03238151c093a052b0795818b4090e0b870c604a2961e8606a30791810c409ea05251ef087e240a752b2599888147c65423c2507a183d4c32520b430f258171c178e052b07958121c0a4e0b8705ce8108c0946065c9e12c142c168605c70213814ac1756041703738162c7f0a054d07cf815447d8a1dc512348da141fca063f07ef82ccc584129c5828f8de147f922b449f62c18040a9a04c307e685f64096e06b702db893047c52045702ab83d5c0bee0ef705ab812bc30f20b4502b083f8c1e092b4594228f96416fa264502a88f6140a9a3e4507f28177c20da0bde9f22cdc1417be1ce91642499160a9a059f05cf83c7c1fca38450f5c83e5c08ae34689c22ca9e47ff128458efa83d845f0a3f8595a083e7a5f0b2b8507cf4de167c0a055115a08ae161efe04ff11c2c4fd47b0b054f0d8a8d0426b0b05a90354814240c120409079f8e2a4086a06be9b42c14dc1e6e0457026b83e5c165e0ff70c3c4b2162fb224689a42c190c490b050b03418610c3cd9308582a6813fc1fbe0fe51b82c11b45e51270585e383f1c0c4e0f2b0355811ac0ad60bbb05bd815ec17f62d309882c123427592105821a83d527c0b3c050f5c83e5c08ae054f02fe83dfc34da04fe9e02c17f45ff20b670295818ac1f3e13310dba885e27ff3203902cf4bfe67d720b4d07cf8d1e442f2067507a18130c09fe0f7f079f869b40d5a054f05a78133c08ae055702eb83e5c165e0baf0207861e40c7e377905d98114c16461b1902b18188c0de61bba9bbcc3d0c0a160b6305998162c082e06170984814ac1e560ba507d28d3a42751217982a683f7c09fe0f7f07f2869b454f3054f02678115c0bae0f9711c44d1e609ea0b7502a683f7c09fe0f7f079f83f941672106d0e6c83d12577305c705e38109c0a560f2b05d58126c0cce056b02f58ebc41e653eb987cf83dfc2dae14c71d5cc153c099e045702eb83e5c165e040f0c3c818fc7a720f4505a28b624336e0fdf079f83cd46242393902698fb827a73054d07f28ca8453c2393985d48f0e416d2) (ReplayFast.packedGroup 5 0xb1f02ff83bfc0cfe35c295e1c1b9445860f5f07b08eb0c468135c3824281b944586047f16068c2745fea055107ea893f41f3d3ac38da485682558713d51cfe4cb0e1dfe22c3967e82bfc69852cc387ac89c0a698705bf032f811fc17fe051f07f7819fc0bfe0fff058f83d7c09ca0f591f8183f5424ae0b35093283e7c1e7e26430309869945e06280d027f4990e0c02054d1781811741fba2341027f87cc40922062b025583eac2ce20b7f029581aac08d631f107ef82d9c0a2e04a705be811cc52220453031f8ca0c0db204d91b3483e040ada0fb102248aa0265073d8503568d6140a6e0b37022b8155c1f2e0b2f05eb874527e072b0313814bc0e1efe05dd1c0149c0e1fba146503214ac0e60060fdd1c018e80c37d20493029382c9c0a560f2b07d382d9c098e1ae90d8889212740723410f98818ac1656052b079582d9c098e1d569c01ce7f43baa1be89801c2ea408d2069907ee8a7f41efe39fd0df48149c094e052b023583dac1f5612d89cfeccc2442d129fd822e8c7f64dfa1be90d748149c362222fc937ec8d043e62062b0b3888bf60a562c889e7ec115c08ed2cfd824282c7c71f924fd87ee8c48271fb06e5187e4a3f6523a0b7e987ecf2740bda0bff02a68197c08fe05bf028f82bfc1fde067f02ff83ffc481a0fd507da82ed40b6a0f9f079f81afc16b23a7d993e83f747f91327d87a18142c77ba0f0b05ba89cf436320b6307b18138c6b7a05dd07a985924176626e1032182d9c0d9a395908b24d6f617520fdd0b6b8a224266214eb115e814ac0936047b05b4818341e122104915ec10040a16066b07b5816ec16ce0f710f25818c4089604c10360812524e7b0ba907a183c8c164606a31c1e83f742dae28890998890f416d2049b0295819ac1ed6043b02dd813ec1ee20495036681bc4081a1a08921ec18345729383d85d4817742dae26e102a581b341e2e060d0d864ef765cba05dd0b6b8e77436320553178a8da740a1539dd85d483d0c0a160f63027189e740a560f6b02e38c3740b160517058b81aac08d604ab07cd84cc42d9d30dd85d48143446ba0b691c9086b3c275a13310d0282e5a46bb0401034d8166c1e5606ab033d812ac420a13310244864725cbb0ba907a183f742dae288909988c6744b3a06c30f2589e740a560f6b02e383e9c359e05d31ed482da24f3b0ba902858126c082e0597095882da4620a058a92cec3d0c36320b231f4e4c67616ce18290ed44fa760a160bb31b4ecdcd4723a05cb026584ea40a563ab49e4ec2ffc1fde0aff02df8fc740cbe309d85bf82f746a393f1d823f815340cbe0b7f033f817fc1ffe36ed057e83ed41f3d351d823f8b03416fd391d8d948142a523b0afd07cf4c4761f5236ed07b082dfc17ba3c0d160683df43c7a051f07cf861641f220f97032b82d5c08ae055707ab83d643bea250d023b82ddc0b6e0fdf027f8f3b41efe17d919368443c0c7e0f691f9482e0c5a1936ed87ac83f7416fe3c0d160682df45d593ced82e382f1c1f8e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x123108824d54e0a7a295319c98e08a52a732c3058f83bfc0bfe054d1dc98495c1ebe0f9f14108908455860b7f0d8883dfc08a205910ea883f7c2bfe0f97036c8f3f4221d3b9382428ae4e481a311c99c9c42146a4606cd1f0982bf408020ba90285842146a463c63036683dac09d606eb02f582fac6b460b75029583cac0d560bab023583c2c43460f5b02ed82cec0a4e066707f38105c1fd60b1b02138179c0c860f19105182f240a020bf09f09c142c4bc60f0b0325813d45fc606eb02f582fac0d560bab023582d1c084e05e705a18a18c08e52fe385d482dc42b0a069903218109c175606e70f258aee4176525e3820082ea40a1635a305b883dc42b0a069902d8812c43b5213a909128190c5986052b035582f1c3fa2062b024d83d6c0976047b02938105c1f76057b07958e1441702058b02b582dec0d823e6313ce8c18a7cc70f430285885641f66047303618132c0b462d309e31c2ea416e21585034c8948c434528638e8e83bf260c7040107a18142c3a1a0b8112108108c0d820b23079182ecc099627049ad1c3dac0bd6052b05d584ac4335121a385d4814640d32064305e383f1c084e0f2b035582eac1fd60b1b02f582f241ee21a3d05f84828e0a16058b12108192c7ac21e4b05d9813140be60f331806871126a473c2305d44948e17521085032181b34178e0427033a83cac1756056b02f58874449120f709e11c12640b3219d90b1e4908e177e382390118107c1dfe2bc29011c107c1ffe) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xf9f079f8e9f40d7d323397e983d7a4467041f07ff82efc1dfe055f033f8bf4c163e05ff15c983d7a5fa72421156188d040a4e0b270d888124c0a560f2b02e383e9c16ce04c71a424c74e175206190234811fc083e0fff02af819fc177e355307ea8e08c0a9a2b53024283ed4176a05b507cf8e7641e7e06bf057e8c9f256a70ba907af8ab0c63fa) (ReplayFast.packedGroup 1 0x157c0dca0f5907ee882cc1ec20bbf020f8cb0a41670aff07f782ffc0cbe05bf028f8c74c08fe223307ea8157c0a9a3233024283ed4176a05b512118a3f40bda)))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 32 ||| pos 39 ||| pos 43 ||| pos 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107 ||| pos 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 32 ||| pos 39 ||| pos 43 ||| pos 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107 ||| pos 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed34Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 32 ||| pos 39 ||| pos 43 ||| pos 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107 ||| pos 124)) (b8 : f 8 = true) (b32 : f 32 = true) (b39 : f 39 = false) (b43 : f 43 = false) (b46 : f 46 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b60 : f 60 = false) (b64 : f 64 = false) (b72 : f 72 = false) (b106 : f 106 = true) (b107 : f 107 = true) (b124 : f 124 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 65, 78, 86, 92, 97, 106, 113, 120, 128, 144, 213, 215, 248] := by
    by_contra hno
    have : (neg 8 ||| neg 32 ||| pos 39 ||| pos 43 ||| pos 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107 ||| pos 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 65 ||| 2 ^ 78 ||| 2 ^ 86 ||| 2 ^ 92 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 120 ||| 2 ^ 128 ||| 2 ^ 144 ||| 2 ^ 213 ||| 2 ^ 215 ||| 2 ^ 248).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h78 : (2 ^ 78 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h92 : (2 ^ 92 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h144 : (2 ^ 144 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h248 : (2 ^ 248 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h65, h78, h86, h92, h97, h106, h113, h120, h128, h144, h213, h215, h248]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 92/2=46 by decide, show 92%2=0 by decide] at ek; simp [b46] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 248/2=124 by decide, show 248%2=0 by decide] at ek; simp [b124] at ek

end Packed34Bank.L2Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed34Bank.L2Proof : Packed34Bank.R0.H2 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  let p : Path := fun i => (s i, q i)
  have g : Good p := by
    refine ⟨?_, adj⟩
    intro i j h
    exact inj i j (congrArg Prod.fst h) (congrArg Prod.snd h)
  obtain ⟨w, d, h⟩ := projection p g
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
  have ne : (p 0).1 ≠ (p 51).1 := by
    have i := congrArg List.head? sh
    have j := congrArg List.getLast? sh
    rw [List.ofFn_succ] at i
    rw [List.ofFn_succ_last, List.replicate_succ' (n:=f)] at j
    simp [List.replicate_succ] at i
    simp [List.getLast?_append] at j
    simp [p, i, j]
  have dbl : ∀ x ∈ CertH5.ports, Double p x := fun x hx => by
    have lt : x < 64 := by simp [CertH5.ports] at hx; omega
    have hx' : x ∈ ([0,12,48,60,31] : List Nat) := by
      simpa [CertH5.ports, or_assoc, or_left_comm, or_comm] using hx
    exact (h.ports x).mp (Carries.port (has x hx') lt h)
  have sub : CertH5.ports ⊆ d := fun x hx => (h.ports x).mpr (dbl x hx)
  have nd : CertH5.ports.Nodup := by decide
  have r : d ⊆ CertH5.ports := by
    intro x hx
    apply Classical.byContradiction
    intro out
    have a := (List.nodup_cons.mpr ⟨out, nd⟩).length_le_of_subset (List.cons_subset.mpr ⟨hx, sub⟩)
    rw [h.size] at a
    exact (show ¬ (x :: CertH5.ports).length ≤ 5 by simp [CertH5.ports]) a
  have sh5 : Sheet p 5 w CertH5.ports :=
    ⟨g, h.nd, nd, h.seen, fun x => ⟨dbl x, fun z => r ((h.ports x).mpr z)⟩, rfl, h.area, h.balance⟩
  have ph : Physical w p := ⟨g, sh5, ne, dbl⟩
  have m := ph.model (geometry sh5 (by simp [CertH5.ports, List.subset_def]))
  have sz : CertH5.Sinz.SinzModel p w := ⟨ph, CertH5.Sinz.badCols_bound sh5 (by simp [CertH5.ports])⟩
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u0.mpr trivial
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := Packed34Bank.L2Data.last (CertH5.Sinz.extAssign p w) (Packed34Bank.L2Data.link m sz extraU0 extraU1)
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, true, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b46 : CertH5.Sinz.extAssign p w 46 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (46 : Nat) = CertH5.slot 45 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (45, true, false) (by decide)).mp ⟨i, (coord (q i) 45 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b53 : CertH5.Sinz.extAssign p w 53 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (53 : Nat) = CertH5.slot 52 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, true, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, false, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed34Bank.L2Data.block (CertH5.Sinz.extAssign p w) result b8 b32 b39 b43 b46 b48 b53 b56 b60 b64 b72 b106 b107 b124


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 :=
  (Packed34Bank.R0.main (Packed34Bank.R1.main Packed34Bank.L0Proof Packed34Bank.L1Proof) Packed34Bank.L2Proof)
