import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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


namespace Packed33Bank.R0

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(31,false,true),(15,true,false),(31,true,true),(55,true,true),(59,true,true),(7,true,true),(7,false,false),(41,true,false),(25,false,false),(38,true,true),(44,true,false),(21,true,false),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(31,false,false),(15,true,false),(31,true,true),(55,true,true),(59,true,true),(7,true,true),(7,false,false),(41,true,false),(25,false,false),(38,true,true),(44,true,false),(21,true,false),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (31 : Nat).testBit h.val) ∧ (s i == s 0) = false
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed33Bank.R0


namespace Packed33Bank.R1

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(60,true,true),(31,false,true),(15,true,false),(31,true,true),(55,true,true),(59,true,true),(7,true,true),(7,false,false),(41,true,false),(25,false,false),(38,true,true),(44,true,false),(21,true,false),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(60,true,false),(31,false,true),(15,true,false),(31,true,true),(55,true,true),(59,true,true),(7,true,true),(7,false,false),(41,true,false),(25,false,false),(38,true,true),(44,true,false),(21,true,false),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed33Bank.R0.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (60 : Nat).testBit h.val) ∧ (s i == s 0) = true
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed33Bank.R1


namespace Packed33Bank.R2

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(37,false,true),(60,true,true),(31,false,true),(15,true,false),(31,true,true),(55,true,true),(59,true,true),(7,true,true),(7,false,false),(41,true,false),(25,false,false),(38,true,true),(44,true,false),(21,true,false),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(37,false,false),(60,true,true),(31,false,true),(15,true,false),(31,true,true),(55,true,true),(59,true,true),(7,true,true),(7,false,false),(41,true,false),(25,false,false),(38,true,true),(44,true,false),(21,true,false),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed33Bank.R1.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ (s i == s 0) = false
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed33Bank.R2

namespace Packed33Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4292891)) (.fork (leaf 4301323) (.fork (leaf 4276483) (leaf 1252872095844639916863203786938)))) (.fork (.fork (leaf 141304224555201) (.fork (leaf 141304358772929) (leaf 638797008801739530532833755139))) (.fork (leaf 250) (.fork (leaf 93089501971846011145191444) (leaf 92487031319406406267060242))))) (.fork (.fork (.fork (leaf 4362592313) (leaf 35738356211759)) (.fork (leaf 91277957943850287122137102) (.fork (leaf 69826572574767) (leaf 69823350956079)))) (.fork (.fork (leaf 91276186993368266130636814) (.fork (leaf 62126769446959) (leaf 123318403422882320981606536))) (.fork (leaf 100615985504407) (.fork (leaf 1015176725534081272640691126410) (leaf 4522393)))))) (.fork (.fork (.fork (.fork (leaf 4407707) (leaf 4530727)) (.fork (leaf 4432411) (.fork (leaf 4506025) (leaf 4424105)))) (.fork (.fork (leaf 154) (.fork (leaf 792320313167227029817276104736) (leaf 35737953558581))) (.fork (leaf 68723839311925) (.fork (leaf 89464347826477860678565896) (leaf 66528037642281))))) (.fork (.fork (.fork (leaf 66524816023593) (.fork (leaf 111225344864161882050265136) (leaf 4227441))) (.fork (leaf 4407683) (.fork (leaf 4424089) (leaf 100615582834823)))) (.fork (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4473241) (leaf 4473219))) (.fork (leaf 130) (.fork (leaf 128152926073696271925018760) (leaf 90719709601923))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123318403422882320981590152) (leaf 4473257)) (.fork (leaf 118207768879239) (.fork (leaf 4497955) (leaf 128154696997159993552978056)))) (.fork (.fork (leaf 128108608430249) (.fork (leaf 145080544100152117189804192) (leaf 121506572230805))) (.fork (leaf 128154696997159993552961672) (.fork (leaf 128108608643239) (leaf 127004935774343))))) (.fork (.fork (.fork (leaf 226) (leaf 113643749955258445145505848)) (.fork (leaf 4227449) (.fork (leaf 4235779) (leaf 4342019)))) (.fork (.fork (leaf 4366867) (.fork (leaf 4358499) (leaf 876496006111077417330701516834))) (.fork (leaf 91277957943850287122169894) (.fork (leaf 90068884532266470469812234) (leaf 40133315338245)))))) (.fork (.fork (.fork (.fork (leaf 99135754527527676485861384) (leaf 55530236715013)) (.fork (leaf 136904835915945) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)))) (.fork (.fork (leaf 4489697) (.fork (leaf 4424161) (leaf 4211023))) (.fork (leaf 117108257235077) (.fork (leaf 4260175) (leaf 4268551))))) (.fork (.fork (.fork (leaf 100949364644900102929465358) (.fork (leaf 43433863553039) (leaf 62129856700463))) (.fork (leaf 111225898279995991730552880) (.fork (leaf 70927023743041) (leaf 111225898279994892218925104)))) (.fork (.fork (leaf 68727060930661) (.fork (leaf 70926889525313) (leaf 935920755438411884356153589818))) (.fork (leaf 3959644179) (.fork (leaf 26) (leaf 136904835899561)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 145080544100153216701431968) (leaf 4407803)) (.fork (leaf 82209907429036952849055752) (.fork (leaf 15944059559941) (leaf 82209907429036952849072136)))) (.fork (.fork (leaf 25840603766799) (.fork (leaf 123708011454621) (leaf 123708011454623))) (.fork (leaf 15033172027) (.fork (leaf 97) (leaf 1925179))))) (.fork (.fork (.fork (leaf 62129856897071) (leaf 4358523)) (.fork (leaf 4276579) (.fork (leaf 4342043) (leaf 4210971)))) (.fork (.fork (leaf 98) (.fork (leaf 4292987) (leaf 4210947))) (.fork (leaf 40133315338247) (.fork (leaf 25839664226311) (leaf 2)))))) (.fork (.fork (.fork (.fork (leaf 4358513) (leaf 4211067)) (.fork (leaf 4211043) (.fork (leaf 4342033) (leaf 4227345)))) (.fork (.fork (leaf 1990763) (.fork (leaf 1990715) (leaf 1990691))) (.fork (leaf 1990675) (.fork (leaf 1990667) (leaf 1990771))))) (.fork (.fork (.fork (leaf 67627415068771) (.fork (leaf 67627280851043) (leaf 4456929))) (.fork (leaf 4465183) (.fork (leaf 89464347826477860678582280) (leaf 25841275035655)))) (.fork (.fork (leaf 91277957943850287122169870) (.fork (leaf 942091) (leaf 2348900355))) (.fork (leaf 110016824868412175078228012) (.fork (leaf 99740291233316286277107722) (leaf 59928551710789))))))) (.fork (.fork (.fork (.fork (.fork (leaf 125132013540254747425161358) (leaf 140200686117023)) (.fork (leaf 118208171548823) (.fork (leaf 4309291) (leaf 4260143)))) (.fork (.fork (leaf 4334095) (.fork (leaf 4325755) (leaf 4243835))) (.fork (leaf 8657575999) (.fork (leaf 152334099125939478508273848) (leaf 134706081079523))))) (.fork (.fork (.fork (leaf 130307766132963) (.fork (leaf 2072701) (leaf 92919001325701))) (.fork (leaf 92919001325703) (.fork (leaf 4440533) (leaf 145079400388508748315492512)))) (.fork (.fork (leaf 17248559265) (.fork (leaf 42333143965709) (leaf 4227437))) (.fork (leaf 4440525) (.fork (leaf 82209907429028706310520840) (leaf 14844413698051)))))) (.fork (.fork (.fork (.fork (leaf 14844279480323) (leaf 93696104730989123407855638)) (.fork (leaf 35737953558553) (.fork (leaf 39033669476355) (leaf 135805324288227)))) (.fork (.fork (leaf 152334099125940578825207992) (.fork (leaf 4473337) (leaf 4473315))) (.fork (leaf 4489723) (.fork (leaf 140202833862815) (leaf 139103322218701))))) (.fork (.fork (.fork (leaf 4424129) (.fork (leaf 1109271653573455062324326301856) (leaf 122608365592731))) (.fork (leaf 140204578693311) (.fork (leaf 139034586759936223286427788) (leaf 140200686117039)))) (.fork (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067049149) (leaf 4489665))) (.fork (leaf 4489627) (.fork (leaf 4292977) (leaf 62129722662989))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276553) (leaf 99135754527527676485877768)) (.fork (leaf 4538849) (.fork (leaf 4563499) (leaf 4555201)))) (.fork (.fork (leaf 4555259) (.fork (leaf 4538779) (leaf 153543024963568506460930236))) (.fork (leaf 139104127393965) (.fork (leaf 4210999) (leaf 4292881))))) (.fork (.fork (.fork (leaf 4309289) (leaf 4276505)) (.fork (leaf 62127843385361) (.fork (leaf 40133852274697) (leaf 84628054252200188107210772)))) (.fork (.fork (leaf 138430640403999518663131274) (.fork (leaf 123709890928845) (leaf 4276601))) (.fork (leaf 111225898279995991999184944) (.fork (leaf 128759233702948603344208010) (leaf 103915460059301)))))) (.fork (.fork (.fork (.fork (leaf 129966536164050399005032590) (leaf 134705544192197)) (.fork (leaf 4309321) (.fork (leaf 4325657) (leaf 13745036271621)))) (.fork (.fork (leaf 13745036271623) (.fork (leaf 130307497681093) (leaf 68727597867109))) (.fork (leaf 113643749955257345633878072) (.fork (leaf 4358521) (leaf 4342041))))) (.fork (.fork (.fork (leaf 4227353) (.fork (leaf 64328745918563) (leaf 40133852209157))) (.fork (leaf 40133852209159) (.fork (leaf 51129237069845) (leaf 33537051025429)))) (.fork (.fork (leaf 68727732084845) (.fork (leaf 69827109511271) (leaf 62127843434569))) (.fork (leaf 17044242358287) (.fork (leaf 95509714816837451367415836) (leaf 68727732084797))))))) (.fork (.fork (.fork (.fork (.fork (leaf 64325524299797) (leaf 35738356146207)) (.fork (leaf 4210991) (.fork (leaf 4243811) (leaf 83418980840616371454885892)))) (.fork (.fork (leaf 66528306044981) (.fork (leaf 88859811120682653817520134) (leaf 69827109511223))) (.fork (leaf 4243773) (.fork (leaf 84628054252200188107210760) (leaf 69827243729007))))) (.fork (.fork (.fork (leaf 15944596496389) (leaf 47830836387863)) (.fork (leaf 69826572574823) (.fork (leaf 65428391780451) (leaf 17044108140551)))) (.fork (.fork (leaf 34636696870935) (.fork (leaf 84628054252196339615170568) (leaf 942099))) (.fork (leaf 67627817787491) (.fork (leaf 12080021515) (leaf 93091568025198314593337380)))))) (.fork (.fork (.fork (.fork (leaf 88255274378863047984037892) (leaf 4362592317)) (.fork (leaf 4243765) (.fork (leaf 4243749) (leaf 4210995)))) (.fork (.fork (leaf 4260217) (.fork (leaf 91277957880799342247591950) (leaf 65427854876711))) (.fork (leaf 56628003282983) (.fork (leaf 99135754527527676485877828) (leaf 97926681115943859833552900))))) (.fork (.fork (.fork (leaf 12080144436) (.fork (leaf 29139004497941) (leaf 4243739))) (.fork (leaf 4260209) (.fork (leaf 88255274414891845003001860) (leaf 93091568025198314593337364)))) (.fork (.fork (leaf 68727597867061) (.fork (leaf 30238650343447) (leaf 88255274414894044026257412))) (.fork (leaf 4424189) (.fork (leaf 139035177109791426989342916) (leaf 4210987)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325697) (leaf 4309361)) (.fork (leaf 21441483431939) (.fork (leaf 112434676543674628493180980) (leaf 29138736029701)))) (.fork (.fork (leaf 113039213249465437307715638) (.fork (leaf 47830433718279) (leaf 30238247673863))) (.fork (leaf 4473301) (.fork (leaf 141453323896930263274913940) (leaf 4407755))))) (.fork (.fork (.fork (leaf 4456855) (leaf 4440451)) (.fork (leaf 4211047) (.fork (leaf 108203214782563847118569510) (leaf 81000834017453136196747268)))) (.fork (.fork (leaf 11545744547843) (.fork (leaf 15944730714125) (leaf 84628054252200188107194376))) (.fork (leaf 4243725) (.fork (leaf 4260169) (leaf 4227397)))))) (.fork (.fork (.fork (.fork (leaf 876555) (leaf 3959644171)) (.fork (leaf 23641312026627) (.fork (leaf 59930162520133) (leaf 64328209031237)))) (.fork (.fork (leaf 37934023614467) (.fork (leaf 37934560485379) (leaf 876563))) (.fork (leaf 14844950634499) (.fork (leaf 14844816416771) (leaf 2348965891))))) (.fork (.fork (.fork (leaf 105180088500219139439820828) (.fork (leaf 4227349) (leaf 4243813))) (.fork (leaf 107598678076773038304034852) (.fork (leaf 4424149) (leaf 62127843434513)))) (.fork (.fork (leaf 141452438435198677238186132) (.fork (leaf 140848787191138354948751506) (leaf 4473299))) (.fork (leaf 20342374440963) (.fork (leaf 4292929) (leaf 4260215))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276521) (leaf 4210983)) (.fork (leaf 64328209031205) (.fork (leaf 738254851) (leaf 132386453901671256282251414)))) (.fork (.fork (leaf 131177380490087439629828242) (.fork (leaf 1946378251) (leaf 4243837))) (.fork (leaf 6778806307) (.fork (leaf 6778806339) (leaf 7718346851))))) (.fork (.fork (.fork (leaf 7181475939) (.fork (leaf 6913040483) (leaf 4496384003))) (.fork (leaf 4325753) (.fork (leaf 4227401) (leaf 100949364581849158054887438)))) (.fork (.fork (leaf 54430859288579) (.fork (leaf 54430590853123) (leaf 1712209))) (.fork (leaf 117111747322053) (.fork (leaf 1220629) (leaf 123709622493385)))))) (.fork (.fork (.fork (.fork (leaf 14227767363) (leaf 4227445)) (.fork (leaf 1761367) (.fork (leaf 84023517546408279781031942) (leaf 2080612379)))) (.fork (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4260121))) (.fork (leaf 4227393) (.fork (leaf 4227389) (leaf 64325524299813))))) (.fork (.fork (.fork (leaf 4260161) (.fork (leaf 4243829) (leaf 35738221977629))) (.fork (leaf 2007157) (.fork (leaf 13422362691) (leaf 1990723)))) (.fork (.fork (leaf 1925187) (.fork (leaf 876611) (leaf 15033172035))) (.fork (leaf 1794115) (.fork (leaf 1531971) (leaf 1204291)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1138755) (leaf 1597507)) (.fork (leaf 99135754527523827993837576) (.fork (leaf 68723839311901) (leaf 12080021539)))) (.fork (.fork (leaf 13422362659) (.fork (leaf 123709085556937) (leaf 14227767331))) (.fork (leaf 1925155) (.fork (leaf 876579) (leaf 15033172003))))) (.fork (.fork (.fork (leaf 1794083) (leaf 1597475)) (.fork (leaf 1531939) (.fork (leaf 1204259) (leaf 1138723)))) (.fork (.fork (leaf 286731) (.fork (leaf 54428711542787) (leaf 54428443107331))) (.fork (leaf 97926681115941660810297348) (.fork (leaf 4243781) (leaf 68727060930637)))))) (.fork (.fork (.fork (.fork (leaf 54430456635395) (leaf 12645390409731)) (.fork (leaf 21442020302851) (.fork (leaf 4211063) (leaf 8523833451)))) (.fork (.fork (leaf 4496351235) (.fork (leaf 2348867587) (leaf 68727732019261))) (.fork (leaf 6913024067) (.fork (leaf 4496334851) (leaf 738238467))))) (.fork (.fork (.fork (leaf 7181492323) (.fork (leaf 67627146567723) (leaf 6913024035))) (.fork (leaf 2348851203) (.fork (leaf 123710025162911) (leaf 62127843434573)))) (.fork (.fork (leaf 128108474212521) (.fork (leaf 55528088969221) (leaf 4407735))) (.fork (leaf 116561655005256) (.fork (leaf 123709622493337) (leaf 123709622395033))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139103322218653) (leaf 139104127590605)) (.fork (leaf 4211019) (.fork (leaf 140204578889951) (leaf 139105067245789)))) (.fork (.fork (leaf 152334099125940578019901624) (.fork (leaf 47834058006599) (leaf 140202833862871))) (.fork (leaf 22541666164743) (.fork (leaf 22541666164741) (leaf 4473289))))) (.fork (.fork (.fork (leaf 147498100659037338362216648) (leaf 4424169)) (.fork (leaf 43435608825863) (.fork (leaf 100617059377319) (leaf 4211071)))) (.fork (.fork (leaf 109961363914776) (.fork (leaf 136904298930377) (leaf 136904298930329))) (.fork (leaf 43432789811215) (.fork (leaf 62129454227497) (leaf 124527476834463938610626700)))))) (.fork (.fork (.fork (.fork (leaf 112710479093893) (leaf 142057860602721072089546950)) (.fork (leaf 140848787191137255437123730) (.fork (leaf 145080544100153216969932960) (leaf 144476007394360208863641758)))) (.fork (.fork (leaf 13087637548) (.fork (leaf 106114751766697) (leaf 124805778268291))) (.fork (leaf 124805644050563) (.fork (leaf 139035177109789777520525452) (leaf 11677425710))))) (.fork (.fork (.fork (leaf 116559910174766) (.fork (leaf 14227767307) (leaf 14227767315))) (.fork (leaf 14362001443) (.fork (leaf 17043571204103) (leaf 11677319203)))) (.fork (.fork (leaf 62129454243913) (.fork (leaf 62129454227529) (leaf 56630687899719))) (.fork (leaf 10200743955) (.fork (leaf 10200743947) (leaf 84628054144109948558278664)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 61029808365639) (leaf 109962706092076)) (.fork (leaf 109962840309806) (.fork (leaf 106114751783081) (leaf 11543085091)))) (.fork (.fork (leaf 62129454243881) (.fork (leaf 4227369) (leaf 136904835899593))) (.fork (leaf 136904835915977) (.fork (leaf 93694038668630720082395158) (leaf 92487031319405306755432466))))) (.fork (.fork (.fork (leaf 4325683) (leaf 4260151)) (.fork (leaf 4309347) (.fork (leaf 4424185) (leaf 93696104730989123407855654)))) (.fork (.fork (leaf 4227337) (.fork (leaf 4555235) (leaf 4538755))) (.fork (leaf 20341837570051) (.fork (leaf 42332338626565) (leaf 59930162520101)))))) (.fork (.fork (.fork (.fork (leaf 33537051025421) (leaf 4260135)) (.fork (leaf 4243715) (.fork (leaf 4309265) (leaf 88859811084653856798556166)))) (.fork (.fork (leaf 57731273482279) (.fork (leaf 4522489) (leaf 128154696997156145060937864))) (.fork (leaf 13423108168) (.fork (leaf 136904835670185) (leaf 84626873552489231146975240))))) (.fork (.fork (.fork (leaf 62129856897103) (.fork (leaf 35738356211743) (leaf 4506057))) (.fork (leaf 4424137) (.fork (leaf 69823350956087) (leaf 61029808365607)))) (.fork (.fork (leaf 4555257) (.fork (leaf 4538777) (leaf 22541129293829))) (.fork (leaf 22541129293831) (.fork (leaf 66528440148023) (leaf 47832447000599))))))) (.fork (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 67624059232283)) (.fork (leaf 66528037642313) (.fork (leaf 137825513366366805143617672) (leaf 122609976533143)))) (.fork (.fork (leaf 122713866717090412655427718) (.fork (leaf 108311895646339) (leaf 141302345474265))) (.fork (leaf 86321931657349) (.fork (leaf 95118293049477) (leaf 4424093))))) (.fork (.fork (.fork (leaf 137826103698209809360257160) (.fork (leaf 128108608643271) (leaf 103367511405016791359471638))) (.fork (leaf 151125025714356761367576756) (.fork (leaf 123317222723171364021371016) (leaf 122109330011298504329281668)))) (.fork (.fork (leaf 66524816023607) (.fork (leaf 2023543) (leaf 116560447045686))) (.fork (leaf 117661971955796) (.fork (leaf 14227767355) (leaf 66524816023605)))))) (.fork (.fork (.fork (.fork (leaf 151729562424653919393988822) (leaf 135805190037671)) (.fork (leaf 132384387839312852956790934) (.fork (leaf 116560312827956) (leaf 12214689846)))) (.fork (.fork (leaf 14362173526) (.fork (leaf 4473267) (leaf 4456951))) (.fork (leaf 4456887) (.fork (leaf 4440571) (leaf 16309190740))))) (.fork (.fork (.fork (leaf 47833655336967) (.fork (leaf 113643749955258445950943320) (leaf 14362239062))) (.fork (leaf 13422714952) (.fork (leaf 67627952005219) (leaf 62126769446929)))) (.fork (.fork (leaf 129968307114532419996565670) (.fork (leaf 15772319828) (leaf 1089541))) (.fork (leaf 10939834499) (.fork (leaf 96217938911367) (leaf 87421443301511))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456863) (leaf 117659421818926)) (.fork (leaf 14362632278) (.fork (leaf 14362001467) (leaf 14362894422)))) (.fork (.fork (leaf 15772336214) (.fork (leaf 16309207126) (leaf 91818818592899))) (.fork (leaf 132386453901671256282153110) (.fork (leaf 14228414548) (leaf 14228676692))))) (.fork (.fork (.fork (leaf 95669054717996) (leaf 129363770408741611182047372)) (.fork (leaf 1941613) (.fork (leaf 1155085) (leaf 82209907429036952849072140)))) (.fork (.fork (leaf 128759233702949702855835786) (.fork (leaf 1171471) (leaf 1105927))) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4522491)))))) (.fork (.fork (.fork (.fork (leaf 16308879406) (leaf 16308944950)) (.fork (leaf 16309346531) (.fork (leaf 16309330147) (leaf 138005018599603)))) (.fork (.fork (leaf 138005287166179) (.fork (leaf 1974385) (leaf 13087719478))) (.fork (leaf 15504007363) (.fork (leaf 15369789635) (leaf 4407727))))) (.fork (.fork (.fork (leaf 15772074038) (.fork (leaf 15772475619) (leaf 15772459235))) (.fork (leaf 138004481728683) (.fork (leaf 138004750229731) (leaf 13087653934)))) (.fork (.fork (leaf 1597499) (.fork (leaf 15772008494) (leaf 11678277678))) (.fork (leaf 1335355) (.fork (leaf 1597547) (leaf 1335403))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925227) (leaf 1925235)) (.fork (leaf 1597555) (.fork (leaf 1335411) (leaf 11677319179)))) (.fork (.fork (leaf 14362001419) (.fork (leaf 1925131) (leaf 1597451))) (.fork (leaf 1335307) (.fork (leaf 41233498071043) (leaf 4424085))))) (.fork (.fork (.fork (leaf 1275109379) (leaf 1335331)) (.fork (leaf 11677491246) (.fork (leaf 1335363) (leaf 1908841)))) (.fork (.fork (leaf 16309092424) (.fork (leaf 13422362683) (leaf 13422362643))) (.fork (leaf 13422362635) (.fork (leaf 13423370312) (leaf 15772221512)))))) (.fork (.fork (.fork (.fork (leaf 141302345490649) (leaf 17248559281)) (.fork (leaf 17248559289) (.fork (leaf 17248559293) (leaf 17248559295)))) (.fork (.fork (leaf 2105473) (.fork (leaf 96218610196615) (leaf 93091568025198314593222676))) (.fork (leaf 128108474425509) (.fork (leaf 139103322218709) (leaf 105014032031895))))) (.fork (.fork (.fork (leaf 93696104703966975552176150) (.fork (leaf 12214255651) (leaf 1237015))) (.fork (leaf 69827243728959) (.fork (leaf 123709622509721) (leaf 43433863667727)))) (.fork (.fork (leaf 4227341) (.fork (leaf 129968307114532419996532878) (leaf 83022725570691))) (.fork (leaf 91819355463811) (.fork (leaf 93091568007182266614972436) (leaf 69826572574799)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1777753) (leaf 1302559)) (.fork (leaf 123709890863261) (.fork (leaf 10671595675) (leaf 106115691372719)))) (.fork (.fork (leaf 1564735) (.fork (leaf 2089087) (leaf 106115691307167))) (.fork (leaf 4407799) (.fork (leaf 4407731) (leaf 4407711))))) (.fork (.fork (.fork (leaf 139101174472861) (leaf 121508719730843)) (.fork (leaf 12953575613) (.fork (leaf 4440573) (leaf 4456857)))) (.fork (.fork (leaf 140204578824415) (.fork (leaf 4407723) (leaf 4407703))) (.fork (leaf 106115557073053) (.fork (leaf 103914386186389) (leaf 4489643)))))) (.fork (.fork (.fork (.fork (leaf 4456879) (leaf 110511187370117)) (.fork (leaf 119307280507017) (.fork (leaf 110511187370119) (leaf 4522419)))) (.fork (.fork (leaf 4505987) (.fork (leaf 95119098552453) (leaf 123318403422882320981606548))) (.fork (leaf 1122313) (.fork (leaf 139101174472877) (leaf 96114251522628260181950494))))) (.fork (.fork (.fork (leaf 123709622509781) (.fork (leaf 135805726941411) (leaf 132386453901671256282251430))) (.fork (leaf 125905692598437) (.fork (leaf 4440475) (leaf 4260159)))) (.fork (.fork (leaf 69827109511255) (.fork (leaf 1433647) (leaf 4227381))) (.fork (leaf 122108149311589196837830788) (.fork (leaf 141453323896930263275028676) (leaf 141453323896930263275028628))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440469) (leaf 4407763)) (.fork (leaf 4456897) (.fork (leaf 69827243663423) (leaf 149311710749391465442230478)))) (.fork (.fork (leaf 131407143526567) (.fork (leaf 129968307114532419996565646) (leaf 4473271))) (.fork (leaf 1548349) (.fork (leaf 106115691372703) (leaf 44531361898505))))) (.fork (.fork (.fork (leaf 106115288719529) (.fork (leaf 62127843418129) (leaf 123709890928797))) (.fork (leaf 1286173) (.fork (leaf 286739) (leaf 54429248413699)))) (.fork (.fork (leaf 100067638165556) (.fork (leaf 12214362166) (leaf 65425170161687))) (.fork (leaf 66528440279095) (.fork (leaf 4276531) (leaf 109963242962996)))))) (.fork (.fork (.fork (.fork (leaf 117659824472116) (leaf 97926090784102505085681668)) (.fork (leaf 37933755179011) (.fork (leaf 51132727140421) (leaf 68727732019293)))) (.fork (.fork (leaf 85837127663781805736230924) (.fork (leaf 7147429601283) (leaf 4243741))) (.fork (leaf 12080472116) (.fork (leaf 86441664369572614550765582) (leaf 8246941245443))))) (.fork (.fork (.fork (leaf 69827243728991) (.fork (leaf 115457138711701987074490430) (leaf 52228882915351))) (.fork (leaf 69823350956063) (.fork (leaf 4210975) (leaf 8523849851)))) (.fork (.fork (leaf 64324987412501) (.fork (leaf 64325524299827) (leaf 4362575921))) (.fork (leaf 65424633258007) (.fork (leaf 65425170161715) (leaf 123709622509769))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 33538661834773) (leaf 12214255627)) (.fork (leaf 100344237589254090412032012) (.fork (leaf 105181121531399715726983196) (leaf 111225898279995991999184976)))) (.fork (.fork (leaf 52232238784583) (.fork (leaf 56630151028807) (leaf 98531217821732469624815622))) (.fork (leaf 62129722499121) (.fork (leaf 13745439023113) (leaf 93696104730989123407757334))))) (.fork (.fork (.fork (leaf 4243821) (leaf 4243805)) (.fork (leaf 4243789) (.fork (leaf 4211015) (leaf 62129856946257)))) (.fork (.fork (leaf 100948774286038799349235726) (.fork (leaf 55530505183301) (leaf 100344827885064449117683724))) (.fork (leaf 62129856946225) (.fork (leaf 105785658228184424664186910) (leaf 4362592305)))))) (.fork (.fork (.fork (.fork (leaf 4211039) (leaf 2080595979)) (.fork (leaf 12080021523) (.fork (leaf 12214255635) (leaf 28039358603267)))) (.fork (.fork (leaf 4496449539) (.fork (leaf 21441080778755) (leaf 88858040197222780681601030))) (.fork (leaf 65424633159703) (.fork (leaf 65425170161703) (leaf 88859811120685952419553314))))) (.fork (.fork (.fork (leaf 11545476112387) (.fork (leaf 30239724199943) (leaf 56628540153895))) (.fork (leaf 30239321546759) (.fork (leaf 22541666230281) (leaf 56627600613383)))) (.fork (.fork (leaf 88859811120685952352403462) (.fork (leaf 52232238784527) (leaf 1384489))) (.fork (leaf 62126769446953) (.fork (leaf 34638307680295) (leaf 34638307581975))))))) (.fork (.fork (.fork (.fork (.fork (leaf 56628540137479) (leaf 548883)) (.fork (leaf 548875) (.fork (leaf 66528037642343) (leaf 66528037642341)))) (.fork (.fork (leaf 113643749955258445950812216) (.fork (leaf 117661166649416) (leaf 116558433779736))) (.fork (leaf 14228021332) (.fork (leaf 113643491687329514818043960) (leaf 121506572230797))))) (.fork (.fork (.fork (leaf 86322065875085) (leaf 4440493)) (.fork (leaf 100949364644900102929432590) (.fork (leaf 122606218076303) (leaf 1826911)))) (.fork (.fork (leaf 122606218076311) (.fork (leaf 138005152948451) (leaf 117111747289221))) (.fork (leaf 151125025727869210456785076) (.fork (leaf 139105067245757) (leaf 114912724033677)))))) (.fork (.fork (.fork (.fork (leaf 126945623585576176900653188) (leaf 139104664461525)) (.fork (leaf 112711552966797) (.fork (leaf 138005018599635) (leaf 120295719821861886777966726)))) (.fork (.fork (leaf 15772442787) (.fork (leaf 4506089) (leaf 4440565))) (.fork (leaf 4440485) (.fork (leaf 4440477) (leaf 4407695))))) (.fork (.fork (.fork (leaf 117108525703317) (.fork (leaf 12215148598) (leaf 124806046703747))) (.fork (leaf 4489711) (.fork (leaf 4489647) (leaf 100067235512366)))) (.fork (.fork (leaf 10939850883) (.fork (leaf 4456847) (leaf 4522395))) (.fork (leaf 4456927) (.fork (leaf 16309313699) (leaf 100065759117336)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66524816023577) (leaf 98966247473176)) (.fork (leaf 65427854876743) (.fork (leaf 13087703092) (leaf 100344827939109294114947084)))) (.fork (.fork (leaf 68727732084829) (.fork (leaf 12550832180) (leaf 1532011))) (.fork (leaf 1531915) (.fork (leaf 1515577) (leaf 61028197523471))))) (.fork (.fork (.fork (leaf 35737953542169) (leaf 134705544192165)) (.fork (leaf 4407767) (.fork (leaf 93696104730988573316399126) (leaf 11677319187)))) (.fork (.fork (leaf 136905775440055) (.fork (leaf 109411541508227) (leaf 134705812644067))) (.fork (leaf 4489631) (.fork (leaf 118209782161559) (leaf 14362001427)))))) (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 79791760605869319544422404)) (.fork (leaf 1253401) (.fork (leaf 4276489) (leaf 2080595987)))) (.fork (.fork (leaf 1946378259) (.fork (leaf 1275125763) (leaf 1925139))) (.fork (leaf 15033171987) (.fork (leaf 1794067) (leaf 1335315))))) (.fork (.fork (.fork (leaf 1812094987) (.fork (leaf 43431850270727) (leaf 30238650327047))) (.fork (leaf 154147487882384119948886206) (.fork (leaf 1957999) (leaf 123158724870216)))) (.fork (.fork (leaf 15033171979) (.fork (leaf 1646665) (leaf 137221566956385805480247430))) (.fork (leaf 109412615250051) (.fork (leaf 142057860602721072089448598) (leaf 140200686117047))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407751) (leaf 109963377180726)) (.fork (leaf 100616656707719) (.fork (leaf 125905424130181) (leaf 1351717)))) (.fork (.fork (leaf 117659958689846) (.fork (leaf 1892455) (leaf 127005875314855))) (.fork (leaf 17114833147) (.fork (leaf 4407807) (leaf 4407775))))) (.fork (.fork (.fork (leaf 123157382692916) (.fork (leaf 123159664394326) (leaf 123157516910646))) (.fork (leaf 2039929) (.fork (leaf 132386453874649108426571926) (leaf 12080930868)))) (.fork (.fork (leaf 124806583574659) (.fork (leaf 14698315828) (leaf 14698594390))) (.fork (leaf 14698332214) (.fork (leaf 15034179680) (leaf 138003676356763)))))) (.fork (.fork (.fork (.fork (leaf 138003542139035) (leaf 123159530176596)) (.fork (leaf 119311441764505) (.fork (leaf 16308928564) (leaf 16309289056)))) (.fork (.fork (leaf 16846315739) (.fork (leaf 98967589650476) (leaf 141303956119745))) (.fork (leaf 15033720928) (.fork (leaf 142057860602721072089546902) (leaf 138003407855771))))) (.fork (.fork (.fork (leaf 15772057652) (.fork (leaf 15772418144) (leaf 16846250203))) (.fork (leaf 16309379299) (.fork (leaf 106115288604825) (leaf 4473333)))) (.fork (.fork (leaf 12080078900) (.fork (leaf 4362543153) (leaf 14227955796))) (.fork (leaf 121510330736797) (.fork (leaf 123156845821996) (leaf 112713432342661))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123156980039726) (leaf 139103053652125)) (.fork (leaf 15033327712) (.fork (leaf 15033262176) (leaf 20341569134595)))) (.fork (.fork (leaf 130306155323533) (.fork (leaf 13422649416) (leaf 11543207980))) (.fork (leaf 11543666732) (.fork (leaf 8389615731) (leaf 8255332411))))) (.fork (.fork (.fork (leaf 67627683438643) (leaf 942147)) (.fork (leaf 548923) (.fork (leaf 942115) (leaf 483363)))) (.fork (.fork (leaf 54428308889603) (.fork (leaf 142057860575698924233867414) (leaf 127008023060679))) (.fork (leaf 90719172731011) (.fork (leaf 12080537652) (leaf 151729562420147570182111414)))))) (.fork (.fork (.fork (.fork (leaf 4424181) (leaf 15504023779)) (.fork (leaf 140204578889919) (.fork (leaf 4489725) (leaf 139104933028069)))) (.fork (.fork (leaf 4440547) (.fork (leaf 127008023044231) (leaf 136905775440087))) (.fork (leaf 139104933028053) (.fork (leaf 4522463) (leaf 140204444672231))))) (.fork (.fork (.fork (leaf 29139809902597) (.fork (leaf 4522451) (leaf 4456919))) (.fork (leaf 118210990497927) (.fork (leaf 151124878140404171691163828) (leaf 100949364644900102929465414)))) (.fork (.fork (leaf 113643749955258445950943288) (.fork (leaf 127005338443943) (leaf 4489675))) (.fork (leaf 4424141) (.fork (leaf 4424101) (leaf 134804600693310393056346270))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129968307051481475121987726) (leaf 109411004637315)) (.fork (leaf 144476007398866557538517150) (.fork (leaf 139103053717661) (leaf 4407791)))) (.fork (.fork (leaf 4407743) (.fork (leaf 135804653068439) (leaf 151729562424653919393988790))) (.fork (leaf 4456895) (.fork (leaf 137826103698205960868233352) (leaf 142056975131983386175389846))))) (.fork (.fork (.fork (leaf 135802505322663) (leaf 56628540203047)) (.fork (leaf 4342105) (.fork (leaf 4227417) (leaf 103971162662587912732344344)))) (.fork (.fork (leaf 1876069) (.fork (leaf 135804653068499) (leaf 4276569))) (.fork (leaf 117273036364967636236304517) (.fork (leaf 4440453) (leaf 66526426882121)))))) (.fork (.fork (.fork (.fork (leaf 4489695) (leaf 128108474425541)) (.fork (leaf 137826103698209809360273544) (.fork (leaf 876603) (leaf 116559775957036)))) (.fork (.fork (leaf 55528894308389) (.fork (leaf 130307497681061) (leaf 103914386186381))) (.fork (leaf 12214296630) (.fork (leaf 67623924949019) (leaf 67624193450011))))) (.fork (.fork (.fork (leaf 137221566992417901034094726) (.fork (leaf 9060786307) (leaf 121510330671253))) (.fork (leaf 4473287) (.fork (leaf 4473239) (leaf 4473237)))) (.fork (.fork (leaf 135805190037703) (.fork (leaf 127550160291368085226799238) (leaf 79187223900077411688054791))) (.fork (leaf 4260103) (.fork (leaf 123710025212113) (leaf 1368103)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 81923079708803) (leaf 4506059)) (.fork (leaf 4456903) (.fork (leaf 4456871) (leaf 129363770408741611181998220)))) (.fork (.fork (leaf 139105067180253) (.fork (leaf 7718330435) (leaf 1679437))) (.fork (leaf 483339) (.fork (leaf 125908377247941) (leaf 14362001475))))) (.fork (.fork (.fork (leaf 66526426882073) (leaf 65427854778423)) (.fork (leaf 125907571875973) (.fork (leaf 127007083520135) (leaf 8657575993)))) (.fork (.fork (leaf 110512261111943) (.fork (leaf 110512261111941) (leaf 108312969388163))) (.fork (leaf 127008828350631) (.fork (leaf 11543085075) (leaf 122609976631447)))))) (.fork (.fork (.fork (.fork (leaf 4227365) (leaf 8657575997)) (.fork (leaf 125907840344261) (.fork (leaf 69825364353055) (leaf 136905641205973)))) (.fork (.fork (leaf 140204444672215) (.fork (leaf 125909316706469) (leaf 136904298930389))) (.fork (leaf 42336097181701) (.fork (leaf 138001528610971) (leaf 138001394393243))))) (.fork (.fork (.fork (leaf 10200834072) (.fork (leaf 123708011454617) (leaf 12953575585))) (.fork (leaf 11543273516) (.fork (leaf 99135754491495030974873608) (leaf 10201096216)))) (.fork (.fork (leaf 66526426767385) (.fork (leaf 34638307680279) (leaf 69827243532351))) (.fork (leaf 12550766636) (.fork (leaf 11544059948) (leaf 110512261243017))))))) (.fork (.fork (.fork (.fork (.fork (leaf 135801968320663) (leaf 4473255)) (.fork (leaf 10939990040) (.fork (leaf 15771828248) (leaf 12550602776)))) (.fork (.fork (leaf 136902151184537) (.fork (leaf 1532067) (leaf 15771992108))) (.fork (leaf 137826103698209809360273604) (.fork (leaf 4456953) (leaf 10201751576))))) (.fork (.fork (.fork (leaf 1990803) (.fork (leaf 1925267) (leaf 12550627475))) (.fork (leaf 85222285795459) (.fork (leaf 85222151577731) (leaf 13087432835)))) (.fork (.fork (leaf 10939949187) (.fork (leaf 145080544100153216969933008) (leaf 14698086424))) (.fork (leaf 1990875) (.fork (leaf 1925339) (leaf 1794243)))))) (.fork (.fork (.fork (.fork (leaf 1794211) (leaf 1794195)) (.fork (leaf 1794187) (.fork (leaf 10201686040) (leaf 10537361547)))) (.fork (.fork (leaf 9329221763) (.fork (leaf 129968307114531869905174670) (leaf 12953575601))) (.fork (leaf 13087473688) (.fork (leaf 1597587) (leaf 1597579))))) (.fork (.fork (.fork (leaf 124807926014083) (.fork (leaf 124807791796355) (leaf 16980599019))) (.fork (leaf 1925259) (.fork (leaf 138004616012003) (leaf 4342095)))) (.fork (.fork (leaf 4243787) (.fork (leaf 4358447) (leaf 16308699160))) (.fork (leaf 1990795) (.fork (leaf 16309313731) (leaf 1990843)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1925307) (leaf 1597627)) (.fork (leaf 1532051) (.fork (leaf 1532043) (leaf 1990819)))) (.fork (.fork (leaf 4555177) (.fork (leaf 4538825) (leaf 4292907))) (.fork (leaf 39033266823171) (.fork (leaf 1794155) (leaf 1204331))))) (.fork (.fork (.fork (leaf 1138795) (leaf 14698266670)) (.fork (leaf 87421577519247) (.fork (leaf 112711552835717) (leaf 139035177055746581992079500)))) (.fork (.fork (leaf 138004481728715) (.fork (leaf 4456905) (leaf 14228611156))) (.fork (leaf 12550783022) (.fork (leaf 1925283) (leaf 12953526433)))))) (.fork (.fork (.fork (.fork (leaf 12953526449) (leaf 12953460897)) (.fork (leaf 14698578004) (.fork (leaf 138003407790235) (leaf 10201489432)))) (.fork (.fork (leaf 7718330403) (.fork (leaf 14228283476) (leaf 116008879808643))) (.fork (leaf 11678146606) (.fork (leaf 139103053717709) (leaf 128154696961127348041973896))))) (.fork (.fork (.fork (leaf 82208726765350394861289480) (.fork (leaf 4211007) (leaf 4260113))) (.fork (leaf 94568200896536) (.fork (leaf 11677818926) (leaf 10201423896)))) (.fork (.fork (leaf 8255332459) (.fork (leaf 95667712540696) (leaf 10201030680))) (.fork (leaf 483347) (.fork (leaf 68725718491165) (leaf 1597459))))))) (.fork (.fork (.fork (.fork (.fork (leaf 37935634227203) (leaf 4276533)) (.fork (leaf 4473253) (.fork (leaf 98967723868206) (leaf 11543601196)))) (.fork (.fork (leaf 67623924883483) (.fork (leaf 117111478853765) (leaf 125908377215173))) (.fork (leaf 123155503644696) (.fork (leaf 4496580611) (leaf 13423304776))))) (.fork (.fork (.fork (leaf 1532019) (leaf 1531923)) (.fork (leaf 1531963) (.fork (leaf 13422911560) (leaf 1138803)))) (.fork (.fork (leaf 1138747) (.fork (leaf 1138707) (leaf 111610833232003))) (.fork (leaf 85221614641283) (.fork (leaf 14698479688) (leaf 1794163)))))) (.fork (.fork (.fork (.fork (leaf 1794107) (leaf 4456943)) (.fork (leaf 4489615) (.fork (leaf 4292939) (leaf 1138699)))) (.fork (.fork (leaf 4489677) (.fork (leaf 16846250171) (leaf 12550848566))) (.fork (leaf 14362828886) (.fork (leaf 138001260044443) (leaf 4489629))))) (.fork (.fork (.fork (leaf 117877573070759544562450567) (.fork (leaf 122609976631495) (leaf 120295719893927177464438922))) (.fork (leaf 4407687) (.fork (leaf 12953559217) (leaf 67627146567755)))) (.fork (.fork (leaf 7718396003) (.fork (leaf 106113677893785) (leaf 106113677910169))) (.fork (leaf 111225898279995991998988336) (.fork (leaf 61027123585039) (leaf 59928551710733)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1925315) (leaf 4522485)) (.fork (leaf 4489645) (.fork (leaf 16308863020) (leaf 16846315755)))) (.fork (.fork (leaf 12080799796) (.fork (leaf 12080734260) (leaf 14362501206))) (.fork (leaf 141453323878914215296663700) (.fork (leaf 13422977096) (leaf 1335443))))) (.fork (.fork (.fork (leaf 6644326435) (leaf 1204235)) (.fork (leaf 11543928876) (.fork (leaf 12215017526) (leaf 10403078283)))) (.fork (.fork (leaf 98416693764227) (.fork (leaf 141302345474257) (leaf 14228217940))) (.fork (leaf 11678081070) (.fork (leaf 94018647187587) (leaf 85221748859011)))))) (.fork (.fork (.fork (.fork (leaf 13087367299) (leaf 10939883651)) (.fork (leaf 1204243) (.fork (leaf 1204339) (leaf 1204283)))) (.fork (.fork (leaf 136902151184553) (.fork (leaf 62129856913489) (leaf 14698373275))) (.fork (leaf 12550643867) (.fork (leaf 66528306077785) (leaf 140204310192311))))) (.fork (.fork (.fork (leaf 135805189939383) (.fork (leaf 7181459491) (leaf 7181459523))) (.fork (leaf 1794059) (.fork (leaf 8389615723) (leaf 62129856946281)))) (.fork (.fork (leaf 66528306077753) (.fork (leaf 4362575929) (leaf 4227453))) (.fork (leaf 128154696997159993552978084) (.fork (leaf 13087563907) (leaf 1335435))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129722695761) (leaf 66528440393833)) (.fork (leaf 4260191) (.fork (leaf 4227357) (leaf 52228882915343)))) (.fork (.fork (leaf 97926681115943860034904130) (.fork (leaf 78582687194285503361908741) (leaf 88255274414894044227608610))) (.fork (leaf 48929945346069) (.fork (leaf 48929945346057) (leaf 4260223))))) (.fork (.fork (.fork (leaf 4227333) (.fork (leaf 66528440295513) (leaf 17114816699))) (.fork (leaf 12550660251) (.fork (leaf 11677884462) (leaf 15033983072)))) (.fork (.fork (leaf 124808731320451) (.fork (leaf 12953559201) (leaf 15033524320))) (.fork (leaf 15033917536) (.fork (leaf 15033589856) (leaf 11543863340)))))) (.fork (.fork (.fork (.fork (leaf 11543085067) (leaf 1450033)) (.fork (leaf 123318403314792081432674440) (.fork (leaf 942139) (leaf 16846315707)))) (.fork (.fork (leaf 119311307448473) (.fork (leaf 70926084153425) (leaf 4358455))) (.fork (leaf 4243763) (.fork (leaf 4342103) (leaf 4260183))))) (.fork (.fork (.fork (leaf 4211031) (.fork (leaf 1990851) (leaf 14698111115))) (.fork (leaf 54431396159491) (.fork (leaf 135804116164759) (leaf 118209782210711)))) (.fork (.fork (leaf 14698111123) (.fork (leaf 15772442819) (leaf 1275158531))) (.fork (leaf 8657575985) (.fork (leaf 131407277777123) (leaf 134200063987519584241811612))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 125905692565637) (leaf 3959676955)) (.fork (leaf 13690830915) (.fork (leaf 100344827939109294114947140) (leaf 13690830883)))) (.fork (.fork (leaf 100344827939109294114897932) (.fork (leaf 4260127) (leaf 140244250453817950360633488))) (.fork (leaf 140204444672183) (.fork (leaf 4489681) (leaf 129361999467265690067828876))))) (.fork (.fork (.fork (leaf 148707174052606756505026764) (leaf 4424145)) (.fork (leaf 34636696870927) (.fork (leaf 140203773452463) (leaf 112162266251316)))) (.fork (.fork (leaf 119691183116071077963448452) (.fork (leaf 136617030250594996665729156) (leaf 108311358775427))) (.fork (leaf 4440509) (.fork (leaf 51131384569883) (leaf 13690830867)))))) (.fork (.fork (.fork (.fork (leaf 143871470688569400049107100) (leaf 149311194236051052899713198)) (.fork (leaf 134705007206611) (.fork (leaf 4440541) (leaf 105015105904807)))) (.fork (.fork (leaf 105015105904783) (.fork (leaf 123158993305676) (leaf 13690830859))) (.fork (leaf 13691084876) (.fork (leaf 13690830907) (leaf 4440557))))) (.fork (.fork (.fork (leaf 4276535) (.fork (leaf 4276519) (leaf 69825364418639))) (.fork (leaf 4522465) (.fork (leaf 4506065) (leaf 136617030286625992707948676)))) (.fork (.fork (leaf 4424133) (.fork (leaf 127005875298439) (leaf 4440517))) (.fork (leaf 140244250521373594172883088) (.fork (leaf 116561923440716) (leaf 135804653068487))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128107132035271) (leaf 4407719)) (.fork (leaf 148706731317236538923385004) (.fork (leaf 69825364418591) (leaf 129363770408741611182047396)))) (.fork (.fork (leaf 128107132035269) (.fork (leaf 151729341059218685667492022) (leaf 112161863598126))) (.fork (leaf 112162400469046) (.fork (leaf 117661435084876) (leaf 120295719893919480815894662))))) (.fork (.fork (.fork (leaf 1810525) (leaf 100067101294636)) (.fork (leaf 129363770354696766184784012) (.fork (leaf 121510330785989) (leaf 140204310323415)))) (.fork (.fork (leaf 146289027247455171178430628) (.fork (leaf 130304812884109) (leaf 119691183188135269272494218))) (.fork (leaf 4440549) (.fork (leaf 4440461) (leaf 66528440393817)))))) (.fork (.fork (.fork (.fork (leaf 66528305946681) (leaf 112161729380396)) (.fork (leaf 4424173) (.fork (leaf 4424077) (leaf 4555197)))) (.fork (.fork (leaf 4538845) (.fork (leaf 4489661) (leaf 4424157))) (.fork (leaf 4424125) (.fork (leaf 4506093) (leaf 4506029))))) (.fork (.fork (.fork (leaf 4505997) (.fork (leaf 4522461) (leaf 4489693))) (.fork (leaf 131407143526599) (.fork (leaf 4489727) (leaf 4456959)))) (.fork (.fork (leaf 12214755382) (.fork (leaf 4489613) (leaf 12644987756547))) (.fork (leaf 117659287601196) (.fork (leaf 112163608428616) (leaf 84023517438318590189256710)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52232775720983) (leaf 52231030431771)) (.fork (leaf 83418980732527781374738436) (.fork (leaf 8389615675) (leaf 3959660571)))) (.fork (.fork (leaf 68727731888189) (.fork (leaf 4227405) (leaf 4325759))) (.fork (leaf 4309327) (.fork (leaf 4292943) (leaf 4325663))))) (.fork (.fork (.fork (leaf 48929945329673) (leaf 4276517)) (.fork (leaf 4260105) (.fork (leaf 4292941) (leaf 4292991)))) (.fork (.fork (leaf 106115288719513) (.fork (leaf 141304358969537) (leaf 141304224751809))) (.fork (leaf 13691740236) (.fork (leaf 112160387203096) (leaf 13691543628)))))) (.fork (.fork (.fork (.fork (leaf 15772254284) (leaf 13691805772)) (.fork (leaf 13691347020) (.fork (leaf 13691412556) (leaf 16309125196)))) (.fork (.fork (leaf 14698512460) (.fork (leaf 62127843418185) (leaf 117657945423896))) (.fork (leaf 8255266875) (.fork (leaf 13691150412) (leaf 141302345490641))))) (.fork (.fork (.fork (leaf 56631493189671) (.fork (leaf 4473317) (leaf 134704470319301))) (.fork (leaf 146893563953245979992965286) (.fork (leaf 119311441764553) (leaf 127005875364007)))) (.fork (.fork (leaf 55530505150469) (.fork (leaf 43432789794823) (leaf 65426915254295))) (.fork (leaf 52232641437727) (.fork (leaf 17114816755) (leaf 16980599027))))))) (.fork (.fork (.fork (.fork (.fork (leaf 103915460059277) (leaf 4489709)) (.fork (leaf 14698250284) (.fork (leaf 17114816731) (leaf 14698143899)))) (.fork (.fork (leaf 65427989127267) (.fork (leaf 10671579275) (leaf 9346855575561))) (.fork (leaf 4227421) (.fork (leaf 12953559225) (leaf 12953575609))))) (.fork (.fork (.fork (leaf 15235309731) (.fork (leaf 12214951990) (leaf 136903762026697))) (.fork (leaf 59930430972003) (.fork (leaf 134705007206549) (leaf 135804116066455)))) (.fork (.fork (leaf 4456873) (.fork (leaf 15504007331) (leaf 15369789603))) (.fork (leaf 7718363235) (.fork (leaf 121510330785941) (leaf 140204578889967)))))) (.fork (.fork (.fork (.fork (leaf 130304812884139) (leaf 4260167)) (.fork (leaf 4325659) (.fork (leaf 4243755) (leaf 61028197556239)))) (.fork (.fork (leaf 4292989) (.fork (leaf 39035280089091) (leaf 8523833459))) (.fork (leaf 114912455614661) (.fork (leaf 16846119099) (leaf 12550627467))))) (.fork (.fork (.fork (leaf 130303739125925) (.fork (leaf 101716168335525) (leaf 4325757))) (.fork (leaf 4309325) (.fork (leaf 131403384971431) (leaf 139104127590573)))) (.fork (.fork (leaf 4473319) (.fork (leaf 4473285) (leaf 4473223))) (.fork (leaf 9866141827) (.fork (leaf 122) (leaf 192)))))))))))) (leaf 698225385127853240133640929290))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 0 1 (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), ⟨extraU1, (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.pinC 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.pairC 26 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [39, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [39, 46, 6] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.pairC 41 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 3 (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.bitC 38 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 4 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [45, 39, 63] (by decide))), (sz.lift (by decide) (m.pairC 4 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.bitC 26 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 4 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.bitC 39 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 3 (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [57, 43, 27] (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 29 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 3 (by decide))), (sz.lift (by decide) (m.bitC 45 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 2 (by decide))), (sz.lift (by decide) (m.bitC 14 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide))), (sz.lift (by decide) (m.bitC 17 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), (sz.lift (by decide) (m.bitC 62 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.pairC 11 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 39, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 2 (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 1 (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide))), (sz.lift (by decide) (m.bitC 61 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 2 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩

set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog :=
  (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f910de040b6e0e22016b034840b5e17a200008169c6f0407a21dd08167c3104370102c787e08674419a2000104e883742059702cb0f6080b1a059705d1011140b1e1f8219d100008274403a102c38f6883b42057f005107c840aee1f8208510468800041b2203e08159c0adc0a820d41022882b440da202b2815bc0c84128206910d6882e4415a204510e30835043d82029b0d308085a05670541016886c441a821ec102008114439a208a10668813441fc203a103888740411a209010de087804072200d10fa883d4204371b2106008350408020541014d82c84043502af819081d4436a2069101098150405570d410d9040a9e044e0b508151c0d441501029f8d00875440001029b8190866040a820711014bc354412810293819080a1c0e220d5102a880a3e12821bc102a080a2e1a8208a08143c66041fc20d4102008228436221bc105c8825020507079101d0409fe3402095100a88000204f71b210600835040802198102a082c840e22027784a0809ce3ca21bc08137c09ac1a8208a10de08394412221e91020080d041fc20e910388879441281026b80c88394204cf1bc101a08248204c71ec10d304097e3d82065107c84095e3a020d01012b4003e001e1a5105284081e040e0320812dc094438a10257819080e8408a21c6106a087b0433020541062881c4404a706910127c26443681024b81908264435221bc10123c74041a0207110121c0e84047f1981011dc350408a10237820083f84044719c10111408ce10a20a81002887e441f21022f8d3086f02041703210e90820041a420d41020080d04330205410290824840415022b83c88036a044f01fb00908087a04471b9102e04087e032209110f488350408020341045083f841d220711010dc25040d220b91010bc0e44378101fb819080644038e03210f48807ec06820991074881a4202bf0fc10ec88364415021d010de086a4402bd02138f908164433221a008107c0c8436420c010ea083504080203410cc08150416420b410105c1a443682020784c886a440407071100ffc3404378101fb81908064412221e9106a081004068204a1045083f841d221b41038881a441a0201f78d4886f0203e7040102904079e02820a9100f3407be3e4202910e488680203d70c9101308124203cf08910d084078e1f02009100efc7c441e2101db81a08328203af01410320839041f01019f828883444034e019f00604074e08021b1080e7c1444016d01cb825086d02017f004707c0402de016e00bf005d803de39420ca106a080d04094208a10050803da038f1b4100e1c3504094101bf8e8086f020377071100b5c05ac362101b78588806ce06220de080d7c74440357040104884069e1a2205110e104066e0336091080d1c09840221019f80088066e08021e1080cbc35040a81019382a08063e1a820e1080c5c184434210187862081f841e010183862082e02028f060102c086e0409020c41056081b84028e013e80bfc180401020a1102408304403c20ac1010882784148200210f708055a02f702810cf08054c13c21ee10e08829041822041080bbc204402e70fe102008004202df1b410ff08770202d7040107f04059e00a60f0080b1c0a040c0207e10df080b040dc2013f07808008433c20ee104f082f843801015f81e080f8202b71de10e004049e1482012706f04055e0bc21c0080a9c0a040c020ee10cf08700413c2082100a7c120403c1014b862080b02028f00210f708050e1dc21c00809fc0b040dc200070520404ee02821ae105708330405c21ce10730404de3e421a010099c33843841012f84808138411c1012b8f9083f0401c21f6107b04049e01a607608091c3f04378208a104908350406821b61069081e84023f0b6100004046e0a42040105904045e06c200070eb08044e1042010f824082b02021705a106b04018e0f020ac10031812040ac2196100674041e12c21c008013c0c8436420027005f4040e06421d21005b8009e1a8209a100d08009a01ff014100b0879841cc100fb8e8081d02018f007f02e08031c0cc21a61053087b0404c21c6106308015a01ef007f0065403ce08c2086100304000e3e42000307e0403be08020c00802dc7c840e42005a8075c7e841f4100e783d08770201c70f41000b4037e3e421ba105d08032a01b70f4101d04035e3b420da08069c1684334100cf82c080e0201970321006380684015e00830de04031e0642098102e08268401870bc10de0402be064201a10057402ce06421ea1075081a8435420aa10150802dc017e00bb0e50832841a820341025082284014200b2805dc7c8401761a01079081c84384100bf819086c8418021d4106a08100406821981059082d04016500bb87e087d040136009f0000402de06421d210400834841a82040101a0866040a4209210059c01fc37820bc1004181704015f01210da0402ae1f821e2100004029e1f820e21031080002014702810d10828841e01009f81108708201370c2102104025e338205c08049c3604170204810620820840582008f800380082011701410fe0813041981008787e081f043781008385e080f043b81007f86e0834040b81007b8ce082704038100778f6083b0200e71b0100208110400df06c101c0401ae3302006786a086b0200c70141056080b0409020c4102c08730417020841066080104098200470e204017e3e8208c100604016e3e821a00802bc3d040e810053824080202009f1b410d0082d0406821d408025c35040a8209408023c1e0402821e41072080e0400871f810320400fe34820a40801dc0904388100378240831040b020b8101c0811043601003383c082e041082002f002087e041f01002f83c086e04170203810ec086c0200570d81024081602004f198104c04008e03021e8107404007e0d021a8105404006e05021c81064081204110200810f8083c040e021b00800bc2c04060100138e808003e1a0205008005c240402021e0107004001e000e06008001c000c34010007850080804380100038600810041002) (ReplayFast.packedGroup 6 0x5410e3087ec40026032281afc7c840642035f0165c02240596020f0d8482c241c1203a300ff807ea05971f2107e080c84374202ca80fdc7c840642020f0d8482c241c1203a3016f8740403f603a7034880e443782028b01c940e9e0a8202d101c1c35043d8208a1078486f043e121ed080fdc07ec3b82198107f083504080208a10d8886f040496069080fdc07ec36621af10f6083c240a22070881c7c1a440a8202d106a087b0411421a7101f086f0206bf1f2107e080c841c4200df0d8482c2406121d09068481424121201090f04838240c121aa101d1873c403fe02df0e808240406be037386a080644366201fb84e88702206bf0af1045086f0404960691074880d2c06820f710f48868241ca20cf1027882c4406be01fb01048282406e5035f8db880dcc06be020881b9c7dc40ee203728125c0f44381102df854081bc41a82045101ad407fe1f8208d10ec883024366201ff00c840e8e1f8203a30348815041d220d4101a08748408a21e9100008394410a20791018040e8e1f8203a30d988064412220d4102008748408a208a107d88000410a20741016f82a02074703a301cf8234400a2024b00ffc350408a208a100ff81d0204970ef107c84097e34221c0081cfc08ac37821d01068082a040e82023b0378408ae1f8208a1049083504068206f10690808aa07471f9101e880e8c38a100df8f9083f04064200df01cf808ce32e202cb8fb0812c401620a710da08089c04ae04a1029086cc41a82040104d881504164206910de080f4438a1039f8f9083f040642020f05b880e7c08120d7107988004409220d410f608100404c21d21032883ec4192205710d9881a4405960233000040b2e1f821cf101654083e3e4203210d0086c84041e0d4104d0806843302071081cfc3f041c420809000487fc41fe207f10df882fc407e21df106f880e7c0be2025f012580e4c1a8208710fe88114411421bc10e8083404071e0a810ec8867c406961b3107a08250435e20c9103a0869443d82026105288334402221bd1074040e3e03e20fb10f608100413e2091101c74092e072200f10fb88092c3662038304884097e1f82025f0fc880f4407461c510d988064412220d410200874841f62022a81d1c3f04136202f106a087b043a4201f10115c000410a20a80812fc3f0404be1bc10450824841a82034100c8815041a420e5101cd8250204bf1d0106808097c06961b3104a08064435e209110648869441a821ec102008098410e21fd10228819441f620111054083d040e820a51074087bc41f21025f812f835041de206f1015f4097e1f821d210fe88114400020fc1012f82a041f6204010488808ac1ca1025f87e0801441e8203a103c88394404be1af081cfc3f040d220541016886c441d22034b06a087b040802034107b882bc43a421fd102288228405e20fb10f4883944073e0001042881e44150203a30de08340401b503a3834087142073f0fc10e788764401e20a810fb88240419e204f103b882c4406e5039b800082f44072f095101bd40afe057e0a8081c9c064411e2038f8d98827441861038b81c8803c43b821f7107f08100412221b310125c3dc406570771058880caa02bf0fc107f0802840802034104888328436620b3102104037e36e200df010580dbe3e4200270d004082e3e42032105b880dc4338209c102e080dfe00d61d7080fdc0c840182017306b880044092209a106a08100404c208a107f0815c400fe021703484037e3e421971006f40a9e0642097100b8879c41ce206710153807ec041e0e510d9880dfc1f820a310d188082c3b22036f03488150405a21b1106a087b04080208a10d3883ec402bd036f819086a441322036f018580dec1281037f8f9083f0434021f610258829c404ae037f01288092c38a208a106a0826c206ff069102a086c441a820401045083f84378203c101bf40e1e04e21c7081c1c10041fc2037f8ce081c4204171f210638875440415008f82c086e0409020c41056081b84011d0347814586f0206ef0fc1019080ddc068e1a910238807ec04de036f0d988250402a2020b042881e4417a2095101bd834040e22198107f083504080208710228801c41d02000e81bdc6f0404621a610f6087ec206ef032104c880f040d2202d10d8883a443d82040101a0819441f621e910d988054438620f910029c2a0410a2020a81a3c7c840d22036b074881ec4068d037381b98028c027e0c410dd8818c400a50373804081f8409020c4106d886ec400a70bb101d84019e338209c10ed887084038200670e5040cae1c62032b06d88014c0145036f82a086c441a820401045083f84040d036b8348816c405a21ec10cd840d9e068200a081b1c076c0141020b87e08082c000101738060805cc3b81035f8dc88088c02e600c081adc67040e81025b84d88150404b6069081abc388438a201b1034080f8206a70d0100578046c3781034f86a08660206970e9101a3c0d043d221b308153c7c841f821eb1075881ac40f821ab10da880a9a03371f21055880ac43662019b021040d0e06421cb1065880cfe0d22033b80b58770201bf1f2107e086e843ec204b10458802c4025602570e50832841a820341025082284014200de819bc7cc43da1019f8f9083f04033e00c10fb083cc4002204910f608100404c207310f088324408421b31059880cc43a61033384a0834c40a820d41029840cbe126205a10098406ce090205a10f1881d840365032b809f838c4064f0c41031840c7e3462031e8191c08c41281031f8518808c2063704a1018bc3504032103138e18830c2061f043103a040c2e3a020d01038880c1e106202610181c00c4150102038fe8831841a8202610cc082984040502ff8fc881a441e82054106a087f4205f70d41017bc7f441e8102f381e886f0205df031107e840bae0c020081050881204182207d101088001c38021ee10d0840b9e19a21a610de081a0437a101af87e083404048e071103c8806bc1fc102e38e90834841a8203410cc08150412420711034880b7e1a02)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2378768808dc0021053780a0831a412d201688299c3e2401e1052f800380a04104202110240830441b021e69050883c041cd206690fa4869a40081052b87e08150436220d410200874843fa20451045083ec400020f41000f8088437820d0101d04149e050205810dc08120418820d81056081f84008204af05204060e00820183009f4148e0f021f89002086c0400420a690134871a418d1046b8288811aa0a3f0281030086e04011e0c410d2481f840dc2013f01df83c0207af03d70f904146e08d200b68071c7f4408a200e2828bc340418121bc08289c3f0410d2006905404143e3f520fa90171c394405c609408285c7c840f521ba90d004120e0906040e8249c360417020ba902408310418221cc1041080b04075204928229c114c34010507822d802da0a070321020783a04080e05c106d087ca43b521b40827fc36a4378104fb82d4879243352048106208220439820821016082aa4092504f785e8826a41c5104f38288837c209df01a90da0413ae06621ea88273c2c84018504a7835483aa40f020141036486b240d521aa905a48720410820c81024083104110208210160804fc155204a68271c0c8405521ca8826fc728419520d41013082284006200c305404136e09521ec104544135e01520a808269c0c8436420c010ea0835040802034105148660416420b4107408030c36821f290ee04133e3e4204a105a08350406821ca10ea0810841e521a008265c6c8418021d4106a08100406821981059082d040186016e8263c0c843942040706a087f84039504c38d0083a040e52042080d1c068c1d0104bf80a086ca409460c110d14818a416520cc0825dc6c841a820328825bc7484000104b3814081604370204810620836040fc2013f0020812be34820f008255c063c3a5104a781e780082094705810dc08023c09020c41069481b84079e013e824fc73441c221e2907144126e1e021a4901df4125e3e420c51029482d043d82026101a0824a402521d41024b40ece07661f20824bc68043c521a3107144124e02820b49052080084079e048f8314868a4198103b38d9080ecc340100d78e90820041a8204010514830041b421f21019081b4401ae1b4101d586802081f032101148103a08ff0fc10250814841a82040100c88200408fd048b81a08121e16821b408241c0d041681045f81908116c018600c10408877041962045e823fc000412a20e50823dc2b24385103ef808880fbc1ca104778614810a208e70ac90414407ae3e4201eb06a0872841ae201a702108030410220ce1015881d24000501eb87e080c8436421d21025082284000200c300f58784419420407020080d04002200a10060820440b82046f8658800a4368101eb8f9083f04034e042106e481e44340202b101988030403d61fc8805dc040c004e098101b1802ea08d70fc903e48119e016e0463821b8116a08bf1bc90da04116e06420bc901e486d0208af1f21019086c2416121dc90ce08270415a21c2102138114208a70dc900004113e3e4203210d8482c240b920a490ce08270410220ad1011d835c2089719c904e4802dc039104478ce087b22080f1ca1065083504068208a100508101a088703110764410fe0f020141036486b241f01043b83a487082086f04a1029082d041a82040101a08728410021d41005d410ce0092041e8217c2b24059100ef807782c8208570d410e5081082084f0d410e504108e18821ae0820fc73241991025f83008160437020481062081f440dc2025e820dc132411910417806487d22082703db009f4103e1e921b408205c1d240001040780618770208070c41037040ffe10421c0081fdc6d24169203488061c3704018503f786a08752207e71d510d0040fbe04c20c9081f5c3524012103e782a48680207c71c8104a480f7e02921c4081edc31043c9103d7872481924041e021b0d0040f4e34921c0081e3c6e44149203c702e040f3e0c020e6101248712407970c490e0040f1e33020d41022486b041f421d7081e1c2124342103bf80248700207771f8907c481e22076f0d81024086e22061f030f0f9040ece3e420321022881284368200af04c480c3e061e03a081d7c0c84134201a1038840eae17120e808145c3a04080200708189c075c1981031f8f90839443662031f018940b8e1d2203410f48407ee35c20cc080bbc05dc3b81005386a080644366102ff83208075c07120cc0817bc76240f41031381898680205070241066040ade004202fb86c483c0206bf1f2101908037c0b120a8903388662406bd00df81908037c05f602b7015dc0c2c0342098900b8806240e2202bb0cc083f841a82040104888394436620151014140ade3e420fc10fb0812c401621e89063880a9c06be01bb8090806ec056d02fb8f9083f04064209a1018587d8409621e89063880a9c06be02b3809080aca01bf1f210190802241d120289073881a2401bd030b8f908089c1ca21b31018580544054e02bb00908086c34020489044480bec05ee0541034880e44072502fb814d80bde1a820451017b82b420617030b017d80bfc00a602f6817fc0bfc04060f40817dc0bec35120f410fe8835041de2054107c880e9e00a20690817dc08ac05f603a68185c0c2c03f6022b01d383504050603c1017140e9e0de20541054081a443a02021680fdc0c84351202e306a0823c40a8206910028826441861037784448680205770323010740b8e1f8203210e9082284050600010de0825c40f2202568185c7c841f820321018580b8c00021d5103c882f4412a20247015d83504364202830d00825c415620376815dc150405360941034887e4406f5030b811580c2c378202bb0d4880a0c00a70d41037880a6c00a5028387e08748408a204a10000802bc10a20282815dc1a440a8202d10d88835043d8204010e90869c41f6202bb054040c8e3e420321054480a24064609a100d0872240e22198107f08350408020c89048886c441ca2031f04a040c8e3e4203210da08089c09420c510728835043d8204890518868c41112) (ReplayFast.packedGroup 6 0x58105c08173a04e702390e1c827640b1e0e2906a0824a4330205410f608170412821a6101394175e36020d810e9c82e04090205a10620838e437120821069c86f84058205d38140818043812027102dd8174c0a720939009c8164c19921c0102e48312409fe1c7104ec4174e0c0209e1011c8778438721c0104ec801240b1e0d410cc0815043b820691028c817c43421058f8708822843a5201938d2886f020b2702810300824e4027203d381e9833220b07028103008167c381205bb02c186c041b020b8102408310401021e39071c86e240c720821016083c0404e208390d1c86824051e05c906c48332400c20ed9058c8700414721bc1045083504394219810ee08048c3a31028f8278813fc13b21c7102af82da41472028e827fc3ea40a9e054106a083844114204ff0e944160e0f0202810cec8172c0b060f01004081f8409020c4106c086e040b2504ab811c870e4095609d88259c12cc0ab601928259c0a04187204b302c78173e0f021b0100208172c0cd2038080c9c70243ed2019282e5c76040b95058f85c0831040872013e81ffc1e040c020dd9028f80e040cd2004100c1836040126004902408692407fd019383c08058c18821b8105c086c0400821a0903608064c0701055b83c080a04000e082103708084409020c4106088360437020a110780820e40ab6003902c74064e0882019282e5c27640882036900c9c172433b21d8100c94164e0702059300204171e1f121a0882ddc0f440b5e05bb03484170e14920ed106b8800441a820401045083f8437821fd902e0416fe0d220fd902ddc0b440b6f1ec10268416ce0f0207d90dec82f62047f1dc90ed8808fa0b5f1f6901e881a043ea105ab8fc48169e3722020882d1c67441a421ec101a087184124200fb807d86f02047f0fc1011f8025c330205d106a087b043a420451045081344000200fb0de0830240b3e1c0901e887d420b3f1f690e04403ee1a0200fa82cdc0884060204510e30835043d8203d90e508660434c21d190ee0801fc37821f090e984165e1a821981004b408fe10a21dd90ce080c04047e05c082c9c1b043411051785408145c0e81055b83c08001c104206e10240831041b021b8102ad8163e360200410ff48163a0ab70dd90fc483e240ab5058f8037868220b171f690cf881a4412820a8101e881764378105878cec8160e08c2070102e48064e13b2054f07d48064c03b1057f8140818043db208610d808360417020481062082084058205738e00815de1db20cc88255c153c1f5204ab02a040dfe002200c082b7c3544368105578f90815043622057106a08100404c205568099c7c8433020fe1005083504080203410d908004419420132808dc6f0402361b4082b5c1b641981054b8218870820af700d10d6c402ce06421b210ea08350406820d710cc082d041da21dc1065886d0204771bc10041813ba07bf0ad90e204156e0f020601016c8080439b20cd9026c82364140200d902ad877a407be1f5907ac817a40eb21b5905ac8082406b20df103548700410420ee90370812040b420c410e4080064370203810d8c87fa400c20b1907f48686408521db10ce08088c3ab21c408111c3f0406de010302e08000401420c2102b3c0d04046f0ca10e8c40f7e3e420781019081804372203df04048022416e20d5901f8877c438020469077481b84046e05a106208159c0ab103df823487c840f020321030080f7c12b21b090584824240c121aa10e0083ba40dc205a1062080064370203810ff48018416320fe90ee48088c33821981011d82b4207bf1f21030080f7c3d1201590059815ec18b20459042c8152c3801057b82bd815ac3f320f9902a5415ae0ad6056f01f1c7da419d1057b83008700400b2021902bd815bc06d203e28059c7a8405420a1902b780da40165054b83c0820840dc204810620879641b021b8101c087fa40a9503df8f9081e041f820601028880f7c3ec20e59032c8696414b20ea1012c870041dd206e102d08310400321b8101c087fa400c20fe90e2c82924044619c101bf40f7e3e420781019081804339203df0f5081d441bd20c59022c8216413d21c0102bb8150207bf1f2103c08180407be00590fcc83e64054203af0e00866040aef06e106a08310436421b810d0086c64070103df82b5815bc06d200b301ef815dc0af6057303cc8146c3731057b8f108146c173105738300815cc3801057781cc8146c3b3103df830080f8c38020821024087204087e03de81f1c05040c020a9906cc816643332099900cc8352407d203e30f4c40f7e02820601054c8700410420573024083a640d321a990e40825241a9203de8059c05040c020a99014c8726419320499044c802cc0e0200990e3883524371203e3824080f8a0ae71f2103c0820841dd206e10f8c812040b420c41044083c6400321b81038c80e0436321fe90d008018436420b1907f48350406321ca10cc0874640b821dc1068c8111c0a320919028d804620adf0781030087ba43c320be9070c83da43802045f077481b840a9e094102d08310436d20b69000c81ba437020701030c80e043432006082b5c1e040c020a19010c87064183204190e008146c1dd206e1040c8168418820567800c86e04070205638ff483fa400c1055b83c081fa437d20be902ad4074e1a9203e882adc154c0a661a090ef487c840642055b03a8837a417421b5102f4867a413d2051102a0815c41a8202610d90812443402005b00f4820420ab706010f74870041dd206e102d0831040dd21ae90574809c40abe055b01d780ba439d20fe100e98153a0ab719c904e481e240a22055b06744157e028207010e38813a411d200e882adc7da41ed20769022f8153c12821b6905b481c0438e1045f82a086c440ae20d41020080984364204a1045083f840922005b022f4155e36421e110248804ce3402005b0099820420aa7046903c44153e06d20fa904a04152e3ad20d68809dc15a4027505478010827840a8704110608870420a7f0fa90cb4414ee02820169029b805841981))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x63702d14179e00921a1082d1c7024341219790ef48168c0bce065e82d1c3f043b9205a3007d80e7c00020d4103218064436c2198102a081a44128200510e888254406f6007f00d7818ce12f207a0832fc05040c02065f04f08078408f21be102408168418820e390dc48730410420d390420809c40c661bc1051c87004056e0d410329827641a92064f027482da433b20941074880d043d220e51035c83e040c4e1c408319c3f0411421a610490835043d82034102a0824a41a420941000082da40c65065f87e0870e40cbe064b04ec4198e1a82054104a0869440c971bc10d30824843d8203410494834840c95065f80bd870e41a8209d902a08196e34a2094080bdc05ec01f61dc8815bc66040a82069104a0817c43ca21a11028c81c420ca70fc10e90838440c9704f70000405fe3bd2017e832bc180437c206e102c3827820c9f0ae90d3c8193a02ff017f0317c18dc0c5e08d1032b835040c961bc10490805e4068209d90e04834840c85065784508195c3781062f831786f040c960d410329836a4056d064387e08234433e2058f00008350417a2019102a080e9c3a2106578325835040ca7058f015b4192e0a8209410d2880ade02f209d88317c3f0411421a610490835043d8203410ddc824a41a42017904ec8702409ee061f8700827440001017f80bf8772406be061f031b803ec1a82198102a081a44128205f102cb86dc40c5e0679046880adc37821a610f60871843cf20016815bc0a0414720d010d2880ee40e2209d902e481464056e09e1073c80bac1e0102b781408078438220481060880204082202b680bfc187c02fd03978de08228434c2092106a087b040682019102a0824a41a42069101cb8250204ef1d210690835040682198102a08248404ee05c080bfc18dc02fd033f8d4487e44067d017f87e080a040c8e067900bf812ae36e204ab06a08748402f6064a8255c3f040502198102a08170412821e510de08698412421ec101a0824a43f620d2102558192e13c201e10240802041e0208390325412ae1f8204ab0118813dc0c9700010cf887022072f0fc101c983944000204f701cb4191e0c8e053903258058c18820ae90d3c8194c0cae0d4104508190c3811058b853c8024404f21c788321c3f04050206430d0483b6414820ac10240802040b15065787e086ee40de205410540825040bb20b690de0869843d8209290e04809c41c0209d10000818ce09ee063304ec4194e3a420d2106a080d040a82092104a086f0416d21a5104ec835240c9f02710cdc4192e36e21c0907e080a0438520eb903218350403221bb90378866041c020a8102e08274418f21bc10d30824843d82034104948348400020839027b80d441e0209d90728835240d7202728321c3f04050206010e908228437820a390e008084418220a1102c5c3c041072000104e88380409a21ec100f880b440b1506478e04868240c8e0d4103214191e3a4208a10de0828e40a8e078107e080a040c0201e1023c87044090205a106088020410f20821003c8358408220f010e00820e41db200010664827441b1205bf05d8817c43f720fb9053481ee20c870fc10140818fe377206f102a0838041502094104e8808e40bb209e10de0807841242048101a0802041a420f01031dc20e40001063782dd870220a8f09e100bdc08e43872058f04ec405fe0502017f0780868e402f605468319c35243371059782cb877220c5f1c0902dd803ec073e0d4104e886ee41c0105978e04816ec0b2e00fa830fc169c0c3d00fb82288228401f5062b81a7817020c4f06d90311c73841981061f82d5808241a22059b030b8186e06be1dc8830bc2ee438121a0902dd806e40b92050f025b81a44128203b90de08184c114200510029412de1f82054101a58350413a204b68309c6f0411421a6106a087b040de21db90f5c82a0204e701410040836e40fc2048102d083104390200b9037482ba435c20f810138816e43e2219b90660826e407d1059b87e080a040c0208390e7883c040b36008105088772409020c1100f08084404e609e10e1483ae438121c0102dd828e434121bc100dc822840b920d4104a8809aa04e706010ef0870e4380209d904b082f4404e501478e5087082051f0141042086b8405fd05ab8fb8868220b4f1a090fb88169a0bef0a8104a0817643d7105e382f1817dc0ab7055b0ef4876c40b050587875c870020b07023f02e38160a0bef0281035c877a40bee196103078160412621b81015c812040b420c410440879641b020ac1037486ba40fc206e10e5c83c04000e058702e381804357204570d1c816ac19920d8907708172438020961013880a3a0b570b110eb4417ce330205410ee080e440d2105f783c080a0436e205f702f980e0437020c4103f081b841e02000702d58051a0bc70281061c8178c0b9f0007041081b8409020c4106c086e040b9e060f83c0865840ac2038082e7c171c0b9d05e3823d8178a0c1719810ee04166e10a2059a82f1c178c0c0f1dc90580808fa0c0706e10259c0efc027d05e382f1817bc0b8e04b302ebc77a40bad05d3855c80e020bdf1de902e381e040bde196102b080e040b0209310dc080ae4090205a106208220403c20ac103e881ba40dc21cb902e9417be0f021b7102fb817cc0702051f02ff812ac0b9105f3865c817ca0bff05ff01404178e0f0202810cec8172c0bc601d3825c877a403a61b7102f7817dc070205ff82c086e0409020c4100f0804fc0bf7093904f0417de117205f38288808220bdf07810255817240a3e196101c04074e0f0206010cb080e040b0209310dc0812040b420c4100f082b04026200b90f9c81b8403a61de10083809ca03a7028103008278412720139039c8074a0bd71dc10348825043ca2021682f1c171c0bc505e7839c870a20bc705db02ef812ce36e204b282efc77a4050206010e04816ec04e609e1079c824e40272073900208360417020481062086ce416721e99041080b0403a70f110e008164c1992033900e9809a20bb701e10df0812041882) (ReplayFast.packedGroup 6 0x8710d0080e141c9200de80d1c7c8406421ad1010d8761412821a0102b8839240345038f81e880e3c1b0a00228077c1614330a0293007780f4404a2065e824dc3624093500ef8f9083f04064200ef0f44829c4064609410342869441d0a01f706a0806440de21d1105408096c3f22011a8191c150405a21b1106a087b04080201f7032883ec43bf20da907c882a0201df1f210077825040a82057106a080984364201110191403be3e4206850d2883a1403ee0d4100c881bc41ca20a81072487e44340200ef0de0407de064204a10450807da05271f21005880ebc33020fe106a081004364200710191c68041c9200228103c1a3c1ea20687024281be4040d06438d288190a040f1f210190819fc35a206850d2881a0c044e0985006f809be041e01850e8841a0e3e420321034186a4413221bc1013786984150a1ec10454872a20cff032104a08150405a21b1106a087b04080208a104f883ec41fc2067f06d4824043782067701c8876a40e21067f854087e443782067f0103830c20d1f032101e8809440d1e065f0191876a435a20287014981704128202d10f60804140c6503238f9080c8436820c510f60822a43d0a0a51054280c8a0d271f21034983f020cbf0321032f86f0434a2094102a080b4436220d410f60810040942010507f086d043b520663014941a4e1d621c85070041a3e075e017907f0820c439d204010130824443622003104a083a140d0a068b8540801443a2106778f90815041d220d4101a0821c43d2206770e5441a0e3e4203210d6881a14368204a10628835043d820191045481a0a0d0f017901bc41a0e39520a850728419fe06421a5104a08150405a20d410f60821c439a20e1104f8878a411c21a310e54825c41861067b8f90815041d220d4101a0821c43d221a85033bc2a1409120e508195c7c841f82032b01b5c0a14390a1ab101b58121402f20c8500258197c010d038f8514804441a8202610250822840ae2067281b5c16ec0909035782df812120667025102df40cae3e420fc101958192e32e200e10fb08396401621e890638829c4110a066707a880c841c42065f0325877e407a2068103488150405a21b1102b8835043d8204010130838441a0a1ac100428128405e204d1078481414120a1a710f0883f8409221ad9019987c1406ae0fa903bc83c1406d61b4081abc0c841c421e050fd4838141e0a036b0da080d5c0e0a060500e040d5e06ae1d89019087014360a0029040881c2206d7032104b880f0406d6038f01ab82c1419f21a05018240cce06661dc104bc80d5a066703330e828746206671db102e04192e37821a510025836a412820541016886c440ae20d410f608100404c20e11068286b0409421d49026883c240a0a09050082878441f620fe10248878143f520321032580ccc12e206770ed8874620cef1bf90d6c838143fb206770e0280dac37221d89047c419de064206050658875c401821a048199c0c841c421b4102a880ccc13f20a050102870140f420c050384810120c970bf903254197e064208a105908350408020541029081a440cbe09408333c05e41009067381ad86f020cd7010f0040406be035e1f208127c79441722024f03884189e064203910d48815bc0e21032b8190805e4065602db816d8189c06f201d10f14873441ef2012906a08100404c205410590814a40d22094103bc8694403ed062787e08189c0cd60bf90002867c40d22000102a083a441a8203410e6887a443c020bd10e88419ae0cd606730d28836a40cce09408339c2de43c021cd100948350404c20541029480d6a0cd7066b0f00873441ef20d41020081504164202f30348419ae1f82066b06a082284378203d1034880b4436221ec10200813441f621ad904e88000413521de9000f419be03721ff903c4419ae0322054103488250407f207f90e884189e3a4208010690835040802034102a083de41242069104a08780407a20192816dc0c84134201a10e7481be405b6062707fc81fe40cd502db8dfc82fe405b5066b833580fe40d220667833386c420cd71d1104888199e08020fb10325c77a41501051f828f83624011d062784a086c4408020fe10ef480eba06571de90195406be02a202f9057c86cc20c8703210400834840802034102908248403ef01f70da040cae1f82061301958002e3bf2004b05bc80de400160d410d90874841bf204a10ea480d6c05a21b11074887b0408020341026883ec43d22064300d783804150209d102fc80002035f0fc101908234433e2000100d7816fc3a2202510cfc86d040aa209f880d7c7c8438621a010ea880e7e03de0e508321c7c841f82032102ec807e417220a810da0867c404a2000102df870c434021d51072887be41df1035b819081a441282025105c886d0200171b610cc0815040d2209410128879440cc607108025c36a434a2004b02c74184e075e1ce9037c866040ba20d410f608194c09a219f104e88380206571f21019080cac01f70d410d9083844094208a10de0816ec06f201d103298302401f61b4103bc8250403b202d10d8883a4434621ec1020080d0434021af907f087a4402a21b31057c80be439f201a90388403ee3e420fc10d4880f040d22036b01c780b4406860cf906c887b0406960f090109813e411f1032b80c886ee40de21b610cc0815040d22094102f880a6c0b761f9102f980de419d21b7102a7803e403720a810dbc8744437220f71019587de205370fc10de08698416420a61049087b040802026101a08718412520c0107bc8148418c20d21014d8000401f603790309867c413a2000b0540403ee01f60f4101ad8190a01f7090103214197e04a207790da04190e1f82029b00008184c0c860a810dbc874441ca209d100e8807ba0c870fc103218764403a201ef0d984184e0c2619f101bc40a6e064204f705bc80de404a21b41014d835440cc702f702e0405fe3e420fc101908256436120b090ebc80c241af209090704816240ce2198900bf8168e0af205a300bc827643812065302dd8198a0b47)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1b210d60868043df21d708381c073c0e06073b803481cfc004a042b8fb48209208df03210060811bc1021005f8f908030400be02b102158128206cf1b4102a886f0200bf1f210190803041022005f015886d0408420029065080d9c0b81073f839b87d040e7e0d41039d41cfe1ae2198102f98017c0d95073b8190812840e7600c10008812440802026107f0815c40b8209410348879441aa201f6839dc7c8406420343015886d0408421e1106508100406820011005082044005205c0819bc3504066d073781908155c026606910ee0817040722099100cb41cce004a03690fe241cbe0a821b110395c3504080204a1045083f840dbd03df80d4817020e07028100a0818041f12070301ef83f1405321c99004c801a40d9e0f010037868e4188202c1038f8117e0502034506c486c0414320d81022f812040a9e1b890e38822620d9f0781004081f8409020c4106c086e04360200410360800bc07020899022081c5e0e1e0a1881efc1e04050203df036081c5c0e160f010040836e40fc2048102d0831041b021c81056081f1437021b01039187784087e03810220873240e3d071783c080a04028207170780802041b7207e10de282844090205a106208220418220d8100f082b04178a00b90dc081c6404221b0104f081c8c0e4e1ac90ce280f14398a00908393c1e040282060101c0816cc0fb21bd906cc802441e220eb90e0080ce40e3d072383c086e6400d2002f01c08771408820722838bc1c5c37320069003783104058207270d808360409020e390dc4818e404e2071f0770836240abe06ce8393c1c0408c206cf8ee281c8e0e1e0818838bc05040c0207170037831043e720dc50160817140e460d9902cc81b3c0e3d0723838d81c7e16220cc8838dc0a0402820a990770835140cae0f1102c541c5e0f02028100a086b24338a0069038986c041b020b8105888120418821e990160802441a8a0cc88389c1c0408c209c5020c81c3e08be054e81efc0a0400820d810e9c82e04090205a10620802043d32087904108358437c202c1078080f7c0e1702810cf0815fc34720b9881efc2784162201410300833241dc20d8905d887ee41e8a1c01037fc36640b3206ce8381c1e0405020141030082a641872197900e2801041b021d3905c087c04090205a10620822040b021ec50f4c821e439820821076281b141ac21ac5016083204158a0cc9052081c0c0dfe02c506cc816643332099905cc8052407be0707853c80fa434321cc481efc1e040a72041701ef80e020e070141030082d14198a1fb8837fc18040dde0bb10d248164c082e1c010fa4813143e8a0e310462810fc0df70141037bc33040de700c500eb41bbe02821fb901d8822440dd61f450fa441bae0c020f4503a241b9e3682055102e04010e0f021e590e408010c3ad106e3806181b7e0b82023b819087f6404750167858886d14076106db80a081b6c0c0106d78140834a40dae01668037c1e0437020b810d80801043fd2006e836dc2d14053202e0836bc0a0415c203a906208304405820ba9001080d14360106d38045819020d9f02810ea2836241a8a0219053c82924173205070ce08270418a2007702a24038e05020739007182464128a05a10e9c86684007f003f00204038e050201450f22801041482014b05c04031e018e034f00714174e370208410e208190415b205d28365c065c0b8106c7819081d441bd20e45003480cea0d8705a1049841afe0ad202e0835dc31041082043e835bc19143ee205e88359c0d240d5f1f710d2241aae3ba207b1006841a9e01e21f7106f841a6e0d3603208351c198c1489069f8d2882f44048a1d1101fc823820d371c45062286d020d2f032303e44198e0cde1f7103b4418ce3902043e81f9c7dc4139104b78f9080d2c1ca204b70e1880fca04b70771058883f4201bf0ac1052041a2e1f8208d106d4817e40d1505e7809c8179a05ef1fd90de04065e064201970de08228416420d410200815040a42056f04a04065e064205510f2886d04032e09408345c7804000209d10ee8414ae0b720cc08339c1284114206728117c7da41281019780cb81282040f03d10d6c40a8e05460fc0810fc0c843d22021f01a0835441d2209408127c0c84032209110f488350408020341025083f841d22024f04a040cae3e42032101958081c05e70445042282fc405120e71034480bcc02f20b788179c0bcc045e069102a086c441a820401043883ec4370a1ca9048080744150219f10295408be370a01d101e8808bc1202068b04a08150405a21b1106a087b04080208a1008283f8437820d01003f80bdc0e21068b8d2881a14378208a106a0806440de2068a8117c72a40cee08a904a087b0434a2022e8179c2c040f0a1ca9033b822a40d2209410f608074434a21a6101794081e0642020703488150405a21b110748835043d82040101a086c843a4208710fe887344094208a10ea4866c4020a0fb107f087a4401be025780c48095c075d00df81ab80c8c3c02067b03338037a0cf70b0103c2819ea01bf1f21006f8046e0d0e067b02df870c406160a850d0040c8e3e420fc1075881ac43a210357819080d5c064609710ed4801143bd2071102e087c8402361a01012d806143a221f85054086a2405ed011b87a880bdc003e0f8502dd4096e1f82034b07288054405ad0323819086d0406460257858081e140ced03238f9086e140646067704c28083c1202030b027c806140b621d1101e083d040d0a1bc1012b8340400fe0b8504fc40c8e3e420fc10fb0812c418e20f510e548095c120203d7800f86f0206af1f2107e083ac4390a03568103c7c841f821de9010380f5c05170eb1035886ac405160484832dc06443d220d4101a0807dc1d22065a8145c0f443a2201910f4883504068204a1045083a440ce503d78f90803bc07ae029381d780a4c1fc20a8501454197e00e20e8081ebc0e3c1ea200df80d187c8401be03ef85428122407de0e80806fc7c8401be002386a0828a400460e4901eb8680409b60384806fc7c843642) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xda50f2881694020e1bc082b7c0c8411420b2106a0810043302052102b7817020faf0281024981f5a1007014102c086ca409020c11069482ca4091e024883ffc2b840f960629012441fee0f020281041081b84042204810620830441b021b81050880104360207f781c0811840fe70669078041fbe0a160da0824fc66941352049e83f5c26943ae107e783bc818aa0677028102c086e0409020c4106c081f8400821b0100e2811841e01074f8f9087d04102200c10f1280ac41ec107c38f9083f041c420eb10e42806943d4a0ea5035286a940d420159055280a94394a075b0dac81f7c0f8600b3871280c840166062b06a8817041fc204010d8881d3a016700b3019d825020fbf1f710ce441f0e0f8607cf80038208409020d8103e786c04032e062b03ef81f8e0e5e094083efc1de4014a0c85079287c920f9f07c90012818ac043e07ce83d9c02940772025283e1c0c840f8607d382e0866041fc200a106a08100406821ac100428128411420ca5048886c4419421b4103e981cdc094a094100c080da4114a0c8503d9870820fb7044101c041f5e0082013f0d208058a0fa70321021281cdc17221bc104b0802941c421f25078281514163209c10e9281f4c18820b810d8083c940ef20c8483e9c0a040c0207e1039286f84058206e10e0087784349200f304f08164c1e01073783e481cdc0d2d07cf801281a5a0f9701410d7082b840f8f0cc1012486c9405c107678240873020f87032103df83544368204a106a0866043b8205190ce48282405df0b1103b882904158219a10240816843c620761017741efe0f7e1dc103e180c840ece04ee83e1c0c84072201a90da0812841a82054104f441efe0642198106a08128409dd07bb83c081dc40d820c69059280e020f6f0141042086b8415c2079f004583304064a024883d9c2c64138207a30e9241ebe1a4a010100ec41eae0a4a07a78240836020f471c3906a4800cc18821f3906e286f84012209e1078881ce4003601e283cfc05040da6008b0492839820e6f0125024240e0e02960cc88117c04040d2d075b819081d6c045e0383039b80a1a07071f69039780e0c0722079f0de0815440b8205d10f60827c41861079f845081e6e1a82198101ef40e0e064209e906a8810941722075f02e083b443302038302e8408be06421b410250814841a82040101ec872843e620d710cc081504164205c10117827a43ca21bc10f84874c43da21d190f1283b42045f0391017b402ce1c4a00b30315c094c3bf2062a8059c0a1c067e0391034880b443d8204d10ee8812120eb703210ee0866041a8204a103ad86d020e9f069103a780a1a0eb7075b00cbc7da4090903e383ad8094c3bf2062b039781a4404a204848161c3b643421075b8190825c4050e075b039bc7c2407220691016886c440ae21ec10200809841e120fe10248817043da20029076841d6e3b820fe1020086c440d22074f81e8812120f0f0321010b81e4e0c4a1a25003481e4c0f0e097103a741e1e04a61df9031581e1c0eb603208315c18ac0641074f83c98086c050e074f01c881a440ae2026102488016c00be073683a7c0c843b820fe1020086c4412820425002d805da0f271f6905124085e3e420fc101908085c0b8700e10fb08396401621e8900348170c12e207930ee0817441fc21ec1020083c240a0a00110d8881d3c0642028704a081a44044a04250e1280b0a0f27074f014380e440ead074f8fb483d420b8705c30203874620b87032102e186d0409420d410e50874620b870321065880f041322072f02e1827a40d2203690e8c81d3c39421fd900fc83504358201c0810bc1c0c0ea70f99003481e2e0e5e078b00d4828140ebe076b03b7c016c1021078b83c581dbc0ed6005a83b7c7f6404a6016b8fb48309204a7025300b541dde16421bc083c5c1e2c3fb207770190805dc1022076f03a941dde14920777010b81e4c06d2016a83c5c7c840642075f03b581704018208110cc0815241a821a0102508230436810703819081c0c0e8f09a100d0803ae1302198107f0802841a82040101a086c8400220ca1002d803040e871f21009980ac408410703819081c0c0f2f006903c381e5c0e8608a1059083504080219810478815040a4205c1007586d0404a60cb101e08264406d209e90f288170c0e9d00eb8190825c401d60d5103a3827a20e87074303c5403ae3ed2021b002d41d0e3e420a0500d481d7c0b820ed10cc0813e41a8207430224803aa0f17032103c58170433020fe106a08100409421b110da08264407c6069083c5c1e2c032e00b3002d41e2e078202f680cbc0c84368204a106a0823c40a82019683cbc0c840ede079303cb86d0409420d4106b88660411e20541040881704032f0197052481e2a0f2f032103cb81d7c0b82081102e883f84084a022e83cbc0c8400520d5102a8820443782049101c8809840ae209e883c9c228416420d410200835c43302052103c7c11bc0b81078b8efc817cc06d2021683c3c1e1c0eed04e78d90830041a8204010cc08139a0f0f005b0fa083004026604010273c139c3b810783859082d040475077f86b8800440ebe0d4102008128411420fe1011d41dae3642076b060041dee140a1b4083bbc7c84064200690ee0805dc02e6198106a086c8409420a050da081dce118203e683b7c0c8407820cb104c8803040e96075e80cbc6f04032e1e510fb4830c413d1076b86a08100433020b21036541d9e0a420763820082c8405ed022f8f608100413e21b1104f4808bc0e8d075f86b8800441a820401045083f840d9700c302e040a1e050e06ca8315c6d04032e062b025041d6e13220757839781a4202d703210de0817cc1a8204a100fb86d040d22016b00414094e064208a10590835040802198102a08148404a61dc083a9c6d0403860d70810bc0c840e9e1b410628814843d8204010fd882c840462021683a7c0c840782099101bd827a20e970d7102488350404c208a102b886f043ca209e8810bc085c13d1074781c8830c20e871f2102e0866041a82) (ReplayFast.packedGroup 6 0x6210df8877a4064206010710812bc0a821b1106a08100409420fe102e0802bc12e2025307f2828e4098a1c0100adc20543e9100af830083884050e00af04b08056c0029089b81e880944050d04af83488250404a204ae844bc6c4408020fb105404223e36e2009304474224e3fca03808447c388411ca0fe5026281f943e91088b8140838840cd21a4100e28239434121be50322803c43b62087f07b48222c11071de904414222e3bd2088783e1812bc0fc508838674809440ead087f85f280da43ed203e5024280de4103e002f0fbc831041412013e83c3c1e1c0f11087b82e080fdc068f03470cc04150e05020f39039c801041e220d81024082ce2096703890141418ae0c0202c103708050c199102878143818aa0127060106c082e0401260481062081784104204b2801fc0a0437c21c1106208304417020411001f41afe05020f39049c8060a10e7028104398310402ae1a410cbc801043a720ba902d083044358a03a9035f421ce17021de505708010410e602e0843bc0a0410ee0c4105c086c043db2034504f08150c19910877814086f84058209e10cf0833220f8f028103e581f1c188200410d208055a0a5f0821029783ba201570281069482b84075204810620830440b0200810f3280b04175200410d80869040fcf07f7020f40fde0b8209f901fb86602095f014103008388416d20de502b7812bc109f05e501628679414b209e5042781f9c03310863814086c041b0204810040821e40a4a0f010264836241dc9052f824081684158207c5020f421ce038a05688427c213c10e6052f029c8218a0a5f02810190814bc1aa21ad10052817040432198107928350436021d210228836041702048106208020437c209e1011c839e438720f0105cc815e40a0202210055421ce39b2086382978029410c602188297c18ac10bf1f6900f24213e1bb20219042780792095f04af0437c736419b2086f042f41fce008207f30d804217e05020601042f87d943dca085303f381d940a5e00a50db283c940f571b0103d583b920a5f062b0405c7da416c9085f83c0805041c42085f0d6480d940dca0007077481f9c0b4209c50374866e210bf085f040586b9414020007041083ba40dc2021102408168418820c1106c081ba435d21b8105748284400821b0103fb81fcc0fce052f0052809920fe707f30140414be0c561f6902974202e1c4207e70cb28202c10370e2100528259410c70f2501c3c6c041b020481071c86e24070d07f383f9800ba10bf032102b281f9c10be0d5100528170410c61f8906ec8291404b2081b00994218e1c420862842fc0c841c421b4103158128418a21f6906a087b0433021fb102e087944046204f100b282804000e0ee9037081684188206e90d7486e0415d2052f81bc81e0404e20ae503278157c08ca052f01c0421be0282060107108726439ca07e7044c821bc1bb20a1904278339210df086f0052828641e4a1b0101db871c2095f0141030083884095e1c99017283a8439ca085f0433c219c10df062b0435c7da419c9086787e080a0406420d510d688170433020d410e90811440fce00a5044c828641e4a1b0106c08120401021b890e38808e41cf21c390780802640af205010eec8000210bf1f890da48207c06b104af82578214c10be083f8710820fc014a086384b28139411c9085f8fc4837643692081f042dc2914109e1f788429c38841eca0dd90429412be050206010710812bc10af00e50fb283d94199202c1062082e04360207e703b283c9410a71b6505b28213e3ed207b28257c1e04028204af0413c6b2406ca082703f382712104f084b07928209c083106338e0082084090206328413c1ecc0edf1f690eb24212e360203b706b2412be06420141071081594095e0487824381f9c32ca084b0d80836043e02048104408160439820c8103b7820fc14ca0d5105c8833040b821bc10cc0817441a821ec10e68813443c0208268425c38841e4a09650052820fa0edf076f041fc38841017062b0417c7da402c9076f83b780c82095f0321025786d0409420c510294835043d8202610ddc866043f62012902e087944108e081f0083c18ac10671f690fbc4211e0c0208470d8083604170204810620802041c721b890f32820841cca02c103f3808c409e21bc10315825843ed21c0101bc80a0410661fa5078083b84020d083381408180418720433041987002086706010332810ca108f084703f3878043782062b04b087da4105e080b004081f8409020c410e4086b84107d080b83c080a0406f207010ec08202a105f1b810620820bc06f108478020836043e02048104408160439820c8103f387804107f01410de0818ac104e1f6906608090438821a6501bc41f9e06d207e68257c0c8414ca0d5102e0866040ba20d410f608734409a207790257420ae18ca03808257c7804103e08228417c18040fc21be10370820dc3801084383c08210c0501082380a08029417221bc104b08208c105e04af041586c02095f07810140812bc107e02650ec081c04070208438fc0819a4030e028e841fc1e040fee044103f080e041882083b8fc080a3a095f028103008160437020481062080784158207e1037087004106e02650d2481184095e0cc8841bc0a040e021fa5078083ce413c108338fd280e1a105f01410020820ae1b021f010240822040b021cc1064083304104f078101c48190438821c650632816bc0702046501bc4208e0f0206010432829141e4a1b0106c0812043712006502928208438021a490fd283e940c3207a50dd24207e174a078680abc180437c202c103708278402ae0cc8840dc7c8406420d51021281d7c1da204f904084205e0082081383fb86c020edf0d51021281d7c0edd080f83c080a041e0202690334804c40d860380802fc016c00bd076f871080e940ede1da483e3c05041b020ba9024083044398203a903e34121e06421d4103b580d041aa2048683f9c1c040fe507f783c080a04088207f68405c1fcc070107d7850481f5a100f05e10e644041e0c02))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1de10e0080ecc11ff08ff0fa48315411c900378df0800dc1882066905c08010212170a0901ff4082e041605588055c1804076606650ef08231c0cd2004105c083104015608ce81d9c18041c421c010379819a400821d390f808168411020ec506b0834e4190207db01d98239211e706010d80836043a720b810f80812040b420c410440821e40a4a1e65031c83b141ac21ac5069c86f8405820c8104f0808e411e600930db88242c12261c01037980124121d09138300819940bc201570772865e40991090b830082da4092a1c0104b08012419921d4505aa8242a121f0669020b4242e0282049f037dc3da437ca0645037d80504112a1a550e1c80724160209078ce0821ea093f01c50377423ce02820601071083054082a03a50352878240c421bf104798769411ca01c5024f8240e092a1c01062a8239a093f0e2101d98232e3bc208cb000a40ece0f0201410300870040de60313862a87d2411be07150189423ce174a08f300ad8231c0de5015b830086fa40cd2015b07d28178408a9015b8f90805041c421b15066080d5402b60a390ef087e94002a1965058080da43aaa0d5502aa8350406821b210e908228407660e910d008029c3782077904aa80e5407a2049e80adc18043802045507728132418aa08de8479c1804092a1c010479819a402b608ff83c081c5403ae0f8100aa8695211f7082103fd81204088208f786c086c0211e7078100a0823bc36020d810e9c87c04090205a104408160410f205250f32835843352038102ca811543caa04c900e28315411be0cc10e7081dc41ca908ef83c0811041e4a038102c0824c4090205a10e408195435d21f95046d86952021f0781022082954021d08eb85048024a11cf08df037dc330439c208e90e2041bce0f020601037986c041b021d390f80812040b42088102c082ce43d320e39012a878c40a4a1e650e2a820841d8a06c503b0835841a720c8101c08700402820e21037d8234e11ca01c5062a8237c19820a95022a83e920df70141002481bec3e9201c5046182a5411a60cc0837dc1e0405020a9900a2813141e2206fb046182a5410aa07a50e3c8238e00aa1f9501388212a0df706fb046fc079c118a0e308379c1e0405020601022080e040ff605810dc080cec380204810620836041f2a1c8103ca802540fa21b95002086904028a06f2846dc2e54007508d7819081d441bd20394817bc7c8406420b7101b88145417e20915017b876520de701410469833041b2a018b03794234e03ce084902214231e0c0204950463400de0f0201e1001b86f82118f078103008231c36020d8105c08120418820581043c8149437c202c101c0827843bc205e1077283e94099205950467865e4199108cf871083054082a03a50352878240c421bf1000a8769411970b0100e74231e0f02028107108110407020581019d81204118e0d810560871a400821a41066482392118f078103008230c09020d8100f086c0413c2044102f080e04126202b9019d816841102199504ca8106a1187078102c0821e40a4a0381026481104162900638e6086b84165204810620830441b0207e10d948205a099704cb019041d5e1882002e809dc7c840a161a0100ca83a021117088b0439c21fc0e9606690020836043a720b81024081684188208210762821cc0c0206650055c10e402ad08738300870040fb70049020b41d2e0c02074b03ed819940f8e1e95043941f6e0fb600ab009d801240ead010f81c083324021e058083abc1d5c08820063026081f9c19920881074a873220eaf078101c08097e0b021b2902408304439020d29045d404ee0c02013b0e0080714104207a783d380102065f078101c080cbc04d100ab83c08180436020d8105c082ea409020c4106088160410f205250f3282084058203a901c08700400920cc90e6486a54015602e1034a8132201571a95054a82c520fcf0781015c8320407021e410e2041f6e02820cc103ed87304052a1ae1059480124090205a10620830441b020ac103e281f843652004103f386c020e970141044a81f1c0fb61c95002481d2c015602e083a5c1d2c01fe1a11012f81f441a720c9502408168418820081031c874e40fe60757002041f1e05020601033281f1c092a0c4904f086f8438220c41060882e04082200410d2083322117f08410d70822ca11770b2903cf421fe1c42087f045bc071411c908b3857081e7a0ec70c0103b181daa0eaf1b0103fb87c520e970781069480ea409020c1102c0818e4175203810d80811043b021f14809dc05040c021c0103ed820840dc20895024083104012a013a83edc1e040c021c01041083ba40dc2048102d0831041b021ae90dc0800bc0f961b0103ed87c5210ff00410455c36043e020ba902408220418221cc1064080ea40f3f0141004581e7c04921c4104748330201970d4102008128411420fe100654222e1c42088b0020836043a720b810f80812040b420c4104408160416721cc1041083b14128a0d390df08320413c20239045582f943ed20165004986dc406d21f69044f80f941e2a059f00e8821fa113f06010024870043f4a0378843fc7d24090a081f043f80bfe0f020141038a80bfc3ef1088f8d8a82c5211571f21019083884115603150d8482c243af2030906bc874543c120e09068a819c40bc508ab84558223c1c42089f00b2422ae01261b710ef487c84064208ab004482dc40a2a0bf1048a81d2a115703210455816fe0ea201150f0a82e8436a20e15036381a440a320541016886c441a821ec1020086c840ca21e11030a816fc1f2208968455c22ac0ead08af83c787702115704390fa4813143429075783ab86ac4103e08878504828520eaf0321030081d5c00921c01051c8094c12e2088683abc7d2402ae02150d08817c40ead074b8504810e41be21f4900ab83b44042a096102f381d7c0be2074a82dfc7c840f0208a70fa4834641cd203810d8c86804084201850e0a816fa114f02810300801243c8a1c01048c87784063108a3844d81d5a113f0e21060a810540d4a) (ReplayFast.packedGroup 6 0x317806182284062e069684b1c1e04197208b901c04254e35c20ae104a94257e050206010e6086b8409020c41056081f840dc2013f00108256e08721ee100a1c050c1e010957849a86d0212a70141024781ffc1cc204d500b480f5411220cc08247c123c0281094f866087254380101838622871140e66022f007880c8434121be50da08128418a20b4106a087b04068201910494875040305022f8d22804d40ed101838f9083f0413920183035887214190a022f07144060e348a1b6903b487ea4073d087383c08050434ca04650415c20ac198106f781a08250e3a8201ee838fc24bc3b6209378034824dc0e3e09430e8a82d640dee0c1884a1c7c8406420943018a86c2416121d790184835e41c120d150338808240b921f5502f18160e17ca058284a1c250c0e4e1de9043941c9e1be21f550f1a41bde3eaa0942838fc0a040676007306c082e0409020c41004080b040e3e0f008439c1e0405020873037b83c0401020db903f086f141422048102d08310411020c1106c080784158200b903e286e040e320211002086c0400e606c1040f8249c07021b19058883324124609e1033c81c9c03061f55012c87c94129d018387e086d640eb204290ce08270403061cf101114253e0a360818837bc01bc188202c1037b41c7e1b12071e837bc1e0402820601058880e0c10ee062b066486c041d720f4506c4836043a721f01024081684110208790e6081b141ac20c8105d883ee40fb60a69071a81bda10e702810fb480da4095e0f0100378310405820b11066487de41b121f55007c4249e0bd21f550cf44207e142a1f550174412be010207e10240831041b0200410360800bc06f10073803981e021287044304a1812ba0bd71f2101908022416e2051505f8837c41da2075f06b88004409220d4102008098411420fe102b8817aa095f1f210190812bc103e094b804482dc40a2a0bf10768835c409220d41013086b041142057103488250403a203d1017b807e43781081f840f818d43bd21a150d1a82c4412960781014083c0401020db903f0812040b420c4106c082b04017207c50dc08010436020cc90360867640702002f022083064124e09230439836940b65081f8ef48207a1297006f043b831041d72062a84a3c73a40a9e02e88257c2d64142a0df10dac87de43bd204ae84a1c2f943ed203e5041980744103f1f21040f80ece02b203b28221c0c84146a075106f482e8436a205e904f486c440ae204010130878441fc2049103a7c77a40aae074f02e041e1e1e2a02eb835587c82126f19c90322824dc34121de907b480bac050600f103c3402fe0f6607e28175c1e040c020063047d80bac02c6051f062082e0400821b01022081fdc07020081001a87e0409020f1905608290400421a490e0082f84046a1c350e6a40bae0f020281010b812041b021c8100f081e5400821b010cec811841e4a04410780836e40fc21bc502d08310411020c35021a8665437021bb1041a80e0409921be9001a829a43f0200f10df281e2413920ce9039780bac13c21f2100a081804017e0f81066086e943faa08eb022183f5417c208c90e0082da41472039501e881d8c37821a01002d86984134a05490f6081f5437a902eb829c80504017e004307c08330417aa01610d928778405d502178140802043c72093f0780424de17ca1f6901b48167c07ca01d10140824dc188207e1039283c04127e0283010b87de2127f078100a0811841b121b0104318360409020065043c814940c7204c90f2a80f54127e08550dd2424fe00c200f3048f424de17021b01049b824ee05060f2501bc424de042e08328355c1aac3ea1093380a08210435c2028f046d814aa09871f2103f78142c0b0a04c28497c28240a470163062086e043baa0dd505c0817543c9200410d808148c01bf0781014081b0400de0381078082c9401020c6902408675401bd05238eb481e0413aa0a69029b831a403aa0461079281fdc0cd605228495c7c2407c1092787e087b541daa0c19036a801a41f5205c104708063c33010383814080d140706006e8491c201c0c01091f873c8695212371f6901f24245e00d2020a83edc18041e8a0be10fdc402ae0fce0cc08445c0a041872057900348222a065f0281079c824e435aa06ee8475c050402c20ad5032041bbe00821d3905c08168418820ec501608164c3e9106bf802d810ea02770321009d81fbc0a161d85074080b543681088b81408222c1e720939039c801041b021d3905c087c041752048102d08310411020c11043c8730410420ec506b086b1405820c8101d481afa095f072f02574060e1f8201030ce0800040b820851018341afe1c4206bf0479c164c1fc90707838381e020d7f0e2105d883f940d7e08f30e6a400fe3ed204ae81d9c6ac436b203e3824287da407c508f383cf8127a10e70cd5022387b2416b209c101e34222e11160873047980ecc007e028300e2865e40082018306c0874e4090205a1043c83b141ac21ac505d881bba050707690faa81e22007f0281001f80a0c3482004105c08310437c208eb04f040a0e0f020157062086e04170200410d80819a405060380801fc18040cca0049029782824007e09e103c080a0411d600410d80819a43482090b019780a0e164a01410504804fc18821e490d708135418d208d501414242e0c02002f0fd283104380200d50160810ca07670e2104b287d543b4a08e500e2801041b021d3902408168410f20d6105d881bce0ee207e501d8423ce0f020e2102788018c11f608f3022083c94006e09e10379810543c1206210df880ecc0ad70381019d82392076701410710819a400821d390f808168411020f550cd4877a407661b710288876943fca00c9029b805a40ad607548379c1bcc0cd200410e9c816841d8a090b0300802ac0fb604950e0041bce0c0208c703798243e38020049008740ece0c020e210334801041b021d390f80812040b420881012a818e41d8a0c8101d9800543f2a0a39024a802ac01970ba50eaa8355401961b5481d9c18041c42)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5a9053142a9e159207b484a9c792412a50aa3858881dc41482016901ed80b0213bf1a4906c48277a153f0a0904af8278c05a60c410f2482a2a14ff008905b883a2405120a7e8089c2c44022609da854dc2c440ee20fb8854bc0ddc3d5104d7854180b4e3702008f062081f840dc2095b009f4109e1f82042701698271c3fb205c10cc0820c401420d41013080d043582003106508765408421bb5026b40b4e378208a106a0872843302042100918770205df0771029d80bba152701410541812cc1517078100a0805a409aa04b50ff2825ce12e60cc08541c295c0f010a7f87e0829fc15061a3505458282400d200250549866040ba20fe10418802841a821ec102008098406820af1045081cc409a2091100188328408421c210e9881d2402be00a90598804d415021ea9067880744176a0da9016942a4e3b8205190177803c2151f1d21013b835040be50a8b86f88067e004a03b500cf42a0e1f821db50543837c41b6a0d71000881d7c1a8204010e90822843c221c21030786e0418821fd903a486f040002096102bc82a0c13f50a8784b18282437020c4104f1427ee050207e104fd429fe14fe078105048278c18821b81052b4278e0fc202c103708278c027d0a838588803c214ff046906f8429ee159205b4853bc11a414e7092f049b429be004a046902f5429ae0c0202c10370815ca14cf0c4100dfc792414c5022b8540808ac037d0a6384fb80a3a14bf1f8906f84296e174a06a6852bc0cd4166a0380827dc7da403a1042783a487084084e09fe8301c180c02c504bf825f813ea14a70ac101608293e09020c4100408292e170209ee83f7c270433821d708229c7c841f821c21021083ca416c20452809dc3a043e42032102108130c027607ef0394825c437a10a478f9080c84062a017e8521c2d84081502e3804081f84142204810620830441a521ae101088276a147f0069051f866d4014609b506dc81f84036a05a10620800940c36004b837482ba4072d0a3f851f87364000e0ee9037081684188206e905748167c0bc601b5030d80e5e3812027102dd80e5c009609d906a48193c09d20b690cec80b8a147f059f02f1805fc03690a3b815586602146f0d810508827ba14670ac90d0a428be0c1e09ef07b440a5e06420d710008812441a8204010130812841fc205710da080a5c0b810a2b82018001a132f1de904cb4289e1a8204488415c1e04105601408511c2a6401220a7905ca871e213df0f8904f74287e050206010f5a83ad413c1029f872880a7c366107c386a481f0a053f1f2107e0827443862029e850dc3c0414071a39038d4284e370204030509409fe3e420fc10518809fa026f1f210ef48132c00b6013705018283c01820811035a8285e19c21a00809bc030c11420d410e50835c4084208110794804da142705810d948120418220d2905948276a141f078f0e1040f9e3e4200c1040880ac407cd0a0b87c486722140f0a070273c1d8c078204e68503c084c0ee71f21006081dcc102107778da4822aa099704e70f84830040996076b0200815440eed09db8d5a8022c13b50a038190835c40022075f06a081004094208a107f080d9e3b821fe10f8480d9a0e3f088b038f4013e140a004e84ffc6b0411421bc1065a87f64038109fb831583c020dc71f2107e086e8432e200e10fb0822c43bd206e2849bc222c126d09f780a08262c07120ab500b4427ce39420ca106a080d04094208a1005081b7a0a971f0902a586f020f1f1ca10f0883284080e0d41020080d0409420011005081e3a0dc71d190e50832841a820341025082284014206e284f7c26dc0081092f8445824ba13d70d4104508030a0a071ca10f08832841a82040101a08128400e200a102814279e148209e384ad8008213bf060307804253e0492094f07304276e049209d784eb83982129f0141030080ad4352a094e845fc6e040c1e08be84ebc05040c021cb5034a833043d2a1c008089c044c148109d38439871021377084104dd420ae15b20b9504154273e17a20e508301c180c0c0109cb8002878a2102f0d2901d48120418220581004082ea4102d060b847d8001a0dcf1d210373835043fc2060a84dfc02040fc204810620826fa138f1f2107e080c8416e20371042287f640b82198106a08748435820001065a8765213870007041081b84042204810620830441b020a110020826dc01e109bf8e40834a413771ae103cf426de0502006f00e283c020a970ca1026380d040aa200a102e041fbe3e4207ef02858152c0709018784558061c360106e781908748410020d410200866040a4206e68199c31043702060e83e1c70e409d1032f814083b6419920d89078080714065e08de83dbc2e043c9200de81dfc0a040c0207e1016081b841e0203bf06644269e064209a707004061e0502070100c381eda13471de904d14269e08e21dd084d1c0504134607c9018b8269c11b2000703e18075e104206e101aa8009409020c410e4086b84198201d70e3280ccc090909a784c78269a13670cc104d7c12d402d109a38dc28268c135702d90003823ec3e4a0197005f4268e131e09a30e9a8269e132607c284d1c264c0f860693845a8030c11420d410242802d4377200d103494263e06aa1db104c7801a407c6099f850486d62133719c104e081402132f0d1104c14261e07621f350d5c4263e131e098706208262c36b2006901f14264e15920f3484c5c1e0402821b8104208792435c20cc1029b8090409aa0d35039a80e04366a1aa884c7c1e040d72098f0dac82cd4066a098b01c04263e1306060f04c5c6e041882098780a186722130707c90fe4825fc062f1d35018b425fe0322091106488350408020261025083f84092208ae84adc0a0412b6060084bdc07140d820977878087fa407010973869a80e0201bf0963002086c04038a00de80a1c0a040c0207e1016081b84027e0021076c865e4028504fb84b180a04092604fb04a98010436020c4103f080b04027e002104b7c690412d7034507804259e362a05950660814d40701) (ReplayFast.packedGroup 6 0x5906fa83664061a05990cf282964354a060901f882bec160f00a305838020215f70afb063a8287c173209af056f4224e0f021b81042087924388204d500b481e9411250b078240825ae0f2a025b05f442bee15f600278013803dc020601ef01b742bee17320be903b882c441fa2076102d08668415f61cd9052042bbe1a821b2100f742bee05020771058883f440f2a07610240816843d8a1e990cd0829e43ac20d4503834299e050206010531803943eca00df02498758409b20a66806fc0d843e1a0a6705ba4298e15161f0d05318028a15170a8b00a0400ae136a0de50d8042b7e02820601056f830a41bca0df506cc80c340b3219e50d80800ac01bd0af380a081804168a0cc506f282bca16070141030082c0c168a0cc506f282bdc15f50b038581826be02820601056f830a41bca0d9902cc86794135e05810498812040b420ac105e2802e415de1cd904b542c0e17320ade84d7c05040c020adf06fa83664061a0599006f407ee14ea00f507868703408ea1b99026983794185206ba857fc050415fe000d0ffa871d40e1a0de5061482bac3602004100fd81604365204810608872040b520b29046d83304071209ae80fdc6c340d820adb03dd42bae1b021f010240822040b021cc10cd482a4a15ff0aff03ba82bac36e90aff80a082bfc18ea1bf50545c134c15160c41012080e2403f50aff80a08180415d60b4506628379415ee0afb0579c2bcc36010afb857d82bce3a7205a106b082bca15f700410f7481eec1536010b808582c3215ef05810240836c415e70a9b0f7442bbe0502002101a28149a15d70141030082b7c1bea0d9901868166433ca0b9906f2830a401be05810498812040b420d8105e2802e43602096b0e6c868e40a4d096b8140829e40b66050d0e624037e050200df06c0874e41702048102d08310401021e9903b080b0412d60a410010810e41e0219e106a2829e212d707810e6c829e407d21a1901c087f943a1a0d0d0d3a4037e36020041006f8736412d60c410f2481eec17d1096b814081f841b8a07f7053c816cc07d2050d06a48203a01bf0281006f831040fc202c10520800840872096a806fc792401be0be88573c2aac125d0ae382508228404750adf8140818041bca0ad3007287d94121a1d6106148299a0a07006900c08140a143f0483002c804343c1a1f990d1283e641c1a02a1006bc282401ad04838034804ec1596036f02418038e3e4209c10ce08746415f204bb030682a1401c60ad107a087f44341a0d410200866040a42069b02e040dbe1f821c21004f83c8400020acf004d81a6c06dd0a67853380b0201af02d30269831043c9200d68269c1b8409a50adb83c0805040b5219a905068120411020c1102c0873043e02020d01c086c040fb204b30e2042a2e153e02d30003820840dc204810620816a435c20a8a855dc31a40b521e49024083104104204d380038278a14c70081053181f8215a702d305694120e0a161d4102418009a15971ca1007b8129e1a8204a1034d404ee100201f3008141b6e0f4a1c408319c180414ea00f50e06818ca092702810300803943eca00f507ba81dd419920a09056080b0409020c4102c08730409250ad385558278c12be0c410249c7924152501f380f981a6a15af1ae5056b8124c181a040d0406800343fea1c7504da82b4a09270141024983fd41f8a07f500ba86fd4141209b5036d4124e141204928071c718417ea1ec101a080fd43bea0fa103f54124e028206010249837d40b3205f504ba8666433ea0c7504da8038a09771f210d00812ec1149049383c080504092609f500fa87bd41dea06f504da8278c18821e490fda831a20927049304da879d408ea0cf5009d8028a09270493025382b2a079f00550d7a82bd215970781014082b2c05ea1cf501e7833d20cbf023b03b54289e138200670e1083e84144e1ca0856bc0a040c0200e50fb2813d411ea00f50fba83dd40eea1b750504809d416ea0ac1056b80b020277008103f081204188205a90dc08035e35c20a928249c1e04050203750eba835d40aea197504ba805d43cea0a09013a8124c357103cf813a8124c3f6a0ea904a98010415460c41016081b84027e002101e7839d40b4200790eb441b5e1d520674836dc09d40db60d290570812041882058101608258c14820439036b4140e3e42032102818035c08421c21009d81d24134a0acf02078197c0352023b0da08134c1fc21a010200801c40755065f8f90817040ed60fe10d00810040e52065e84f3c7a640172048102d082b041b720ee904f34038e04ea1fb5075482a8c34ea0ac9007181b5c1cc20abb02b4831043bc9013b84508698416420d410f6081004016a0a290454830040a42040f009d4140e394209eb028142b2e12be048f055b42b4e15a60a750253c11d4141202750fda8129a15a70ad30e3a8282412be048f056542b4e04ea0ad3050481ed415b60ac9050f4035e01ae1c20856dc078437c20ad78240831040b02096304a94035e1f82009f079082b3c081e00d701b78026c00010ad38504812fa0faf08bf062081f5a159f1f2107e0814841682040101a0820043a820001004d8680215971c75063a811d414120ab68345c7c841f8204a10290814a41a820401013080f64394201910ddc81bc410020b2100948108438421bc1034582a0433e204eb8000874c40f2204ea8563c12840a420b4106a08100406820191040087504053d0ac3871082afe15920fe4855dc0a040fc202c105208008408720f01036b80d141cc21b0102b4874e40b421ac4855bc135c153d0a7f8f90829fc064107cb83c08050417020875042086b8415c209bb03e586c0419820e61061482494355207d9003a82f5208af0c29022b4297e1c420a5f04ac814243c1206090d50806d408d20209050487e243f6a0de5055b4297e14be069b0710835641fe21bf101f8877c43b6a046906f2837c414121fb5055bc2aac153d0a5f871081a6c37e21db502348297a15670ac907da42abe09b20aab846c8001c104206e10531c12041882))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa3b81908268403421d8d0ef4828ec03dd07738ef48190c0ed6005b03b9403de3e420fc10ce08040c01ee09c10e8c82d841e520001025d82144150a00c68495c3f04150209a906d48000437820f8d04954190e0ed601ee8339c77a40ce5077b83bd80c820cb71f2107e08196c36620e510d1882f44340201510000874841a82054104a081a440ef20642832dc7a4406820e9104a08196c0d2106738f9083f040ce60eb1035881f0435621b5104c18267a0ce7067303c187854391a0b4f03a1c6c841a820b5305bb42d3e169e0a0902f442d3e16a60b4e8339c0c84134201a10ec682604330200a106a080d0436420ca1021d874d4024a067303a1805ca0f0707830e9a8071c024a03e500f5422be36421d4106a080d041ae2198105a0822ba03d701eb03394066e141206a88339c28243ef10b7b826582dec1a821ca10cc08114c3b820d21037387c2404cd0b7b8e908228416f5078385c98071e371a076b03bf80f9c0ee70a0901a440f9e064203e703b98204408420a0500e3872820ed71b210600875040ed60d41020080d043302078285c9c2e5c17250b4f8f9082d3c3c2204010008803040ce6019b0d0042d3e3e4204210e1080f9c134a04910d008098406620b4e821dc3f840142040101a0824441942070280afc3f0416ee0d410e908228401860ae300508057c068200010650810ea15c70ae302e04273e1f820fe100af810040002091104e742e6e39820c81059d42e4e171e0b9285cbc1bc41f62003106a08100404c21b210488832a40e070e51038186cc21727032105bb83504364208a1006181cbc043e0691072886cc40e06040704c880e44050d0b8f87e087b540a250b8b8541824ca170f048106d842c9e16be0b27002fc3f0410d21ed503c686e343bd20069001282a040de20fb1001883504080202610d9082444195201ef01cf86cc43b6207038f90810843842033101bb42c9e3e420fc10593811ae1d6206b10d5886d440f9203170ef48044a0e67051104cb4044e004a021f0e8842c9e164e0be50e9a80094391a1d8d037a8044c0e660b8301a48144408d609e705c6870e418520d49038181ae4141e0b1905ec836940b82075f03b58017c02650b8385b180d7e0bf6024f862086e04049d05fb8df080b04027e00210301c0a040c02060300b1817840bf50b2b85648185203d7051103c7807ac01360b2a8593c0c84164e06c783a8837a4071a1e71070a872343bd206c700f78189e36420d4102a0839120d8f1db105bb8350436421d2103638391405a21b110f6081004020a1e11022981e82164f032105938268403420f990ec6877a40c4e037f01af8285206ff051104c083f840266040100cd80dfa06bf1be5003480d7c0bff014306c683104185205ff0127c2a0c037d0627835c8344415160a148593c2dcc0dea1de9003482c9a142f02b1050b4044e12be04d3062082b8402261a448593c2adc06920511039f42ade12be04b3055b42d8e1592058c85b9c2dcc3bd20b6284fbc1e04370208410f2486b8413ee0381025982c9c35510b738ef482dca054706730d004196e0ef2065a85b9c12dc16e505f787e0800043b62009a825bc7c841f820069010f812dc36620e510198805440bee0d410e90812840002079100c6866343c220ca9065087b040802026101a08194436220031005081a44128202a3031383e420bef1db105bb42dce00d20b730f90809ec3402021f0d98839443aa21a31025b817dc1a821ca104d882dfc38a105f787e087484131a00010ec882dfc3c220ca90200809843622003102fb4087e03221e91010f8350406820e9103488093c03ed0b7f8f9083f041662015101bb8063216f7045302a5c152c080d0b778f9083f043942019102108708436620e51059880cc411120791000142dce3b6209c1007b8708216df078100a0827d403ea0c6907ac42dae18521d9885b3c2b241852011885afc7a940f321f99062c811d43bd20b3705af42d8e00d20b6285afc01a416bd0b63813d807ba16bf1d65013d807bc096d03b7838086c04076e04e885adc05a409aa0b5b0d9a82ad412e50b5b83c082d6c3d1a07a501c042d6e028204b300b4813543d1a053505abc1cd4198104b38259805020bff1b8106208180c02c61de102ff41ede02860c410dc081eda16a70125078a42d3e19221b3085a5c0b443d820cd1026881e1a061f010101b4806040e82030f052840f0e38020cc107468231407850b478dc082d0e10821ae1059d42cfe11021f18859dc71041056064081f5c70e407d50b378012811d2166701c50fa440c7e0f021b0103f98281e0fb20bd483bdc20440ee6077a8595c7c8406421b9103bf82cac140e004f04084122e141607c8810dc3e243619027b813d80c843a82021b0245409ee06421b210ea0835040682198102a082d041282069103138264404f5026387c483da2078f19c1056880f1c38c2026300614084e00d203af0cc0817441fc20d410f608100436420c8904f8824443622021304a080c7c0d210a3b851d8260203670ac100d986682165f1c390cdc42cae3722077f033942c9e0f4a04d48591c0d7c0d190b1f858f8096a163707810140835d4351a0175058d42c7e0ec200d380698290216370a8d0193c2c443ee2077101d880c9c027d005380298128215f71e49057d419ce37220549040840d6e338203c6813fc09fc1ca104b7825b82b1c0d22035b01e886f040ce60b210490835040802034100c8830041a42029e858bc0c84146a028d05d086d4411ae1c8d025bc15041d220d4101a086c843d2204b68589c272c11c10b0f8fda833d216170de5049942b7e0502060103f080b04014600e50fb282dd215cf0de5057340d9e064205410d8883504080204a1045083f8406ce05c084b3c1e040282016904b3813520a770281030080394191a048d052081dc4158219a102408168439820761029d8096a15ff0a1f057f42bee16220a41056081204398202ee84d7c77a4135e0a670f108216415f609af844682364011a0ac90249869d415a50afb80a08180414ce) (ReplayFast.packedGroup 6 0x1f010d808010412f608e485d7c37940c990bab86148243212af0e2100b242b5e077606b284cfc360409020e3901384277e0c160a37014142d3e109202c28573c2e94079d092f82658142c03d503cf8ef486e1414121db104d780f3c12e60de5025282aac125d03cf81e7825cc094a0de50573826ee1376017305a7425ce05020973062081f84058206e100038050c004209df0117425ce0f0201410dc08792435c204b304b38135402d2022f0d268293412e503cf819080e3436a21e71070a8235c1656054106a086c84079e00e780f78039a079f0ae70e46400fe13e6076b00f782e9a13a709d30320426de10821ae10147812cc13a5078b82858114a0c1704d90305428de09b20007041081b8404220481062083044146d09e78ed88039a0a071db103b58142c0a0508f78dc0828ac11ed09bb84dd8279c1b020481041081e2a13cf19c903db828ac13dd09bb8508830440422078b800381edc33910b27859380b6409b208d90003820841dd206e10108812040b420c41060883604390205a9061a86e0435c20a110ed881e2a08df1fb5059b419ae022607c883c5c0c840f16074f83a8837a4071a1e150da88316408b21e71070a827a40a821b1102b883504080202610d90878441fc204910ef481d3c01ce05e9035c807bc391a09a382598010416761c41018fc011c063d078b8f9083f040f160eb10358872140f821ea50fc686ac402b209a305cbc77a40226060f03e44067e004a019f05cb819ac068605c10ee083504052e04a1023742ade157205b9005541e2e0642078b04a3c268403421f9907cc8701433020fe106a08100436421b110ef4803ac142a0b970ec68258c11f607f304a342e5e004a01ef021d41e2e3bd2078b0517c1e6407320a2f0dc680094172d078b83c582e8a15c70025013d82ddc08760d41057141e2e0d72078b03218257c156e043f03bfc282415250ab7835480d2413de078883c5c1e04028209f500fa82aec0f160f588593c1e0402820b27025282adc3b62077f04dd86b24338a1ea503cc87e643bd209e7035c826dc026e04cb0285803dc37320c29003480d9c007e1d64850bc2acc0f1f06bb02fd426de12be06a900cd8287c03f5095f83b58016a13cf01eb04f38257c033509e784f380f9c039e09b703c78283c115e1b99058c8285c079d03e783548287c3f6a01fa83bfc1e04028209f500fa87e3407320f990ef481dfa142f0da503af8285a0eff077f03b580f9c110f0f5904c7c7ed4157503e7802d80f9a15770a09055d426ee1376098f0ef4803ac110d098f8ef48263c133e0ad704ab4139e094204cf06a082694028d095785d182d643f6a095685d1c2e8c047709f305d3c7c8406421c2104d281d24159e0ba706a0866040b82023b00d482484368203410273834840bed0ba78f9086c843a4205f685d1c7c84178200c303b18228412420d4101a0872841a420b9f8e10826940e9205f782fb8680203d704cb05bd8030c1142092106a080d0439420d21022942b5e0d720de5056b8282408e501c78542812ea15af0281038f8222c15ae08bf0455826fc18821b01078080b04068a0cc9058881e2212af0b5906f2824ba133f1b590fda8267a131f1f2104c781ae40e421f4104cf86804364204a90600875041a821ec1020080d04377219810e30824a416420b4106f283f0405020321032f821a43daa0ed501268260c1852071f04458061e115609bf00c383c0400821b01036a80f941ee219d9023086a04134e08e104ab83062133f0fc103e083794133d098f8f9083f0406421a3503bd83ac40d6207c100ac83794131e033783bf8030410220a050da080cdc0941077b84af801a4064208af0335835040942077b0008812440802026107f0815c43b8205c100d486d041322091b03484257e136e08af03c781dfc142d09b780618228416420d410200830040cd509bb8ef4826ec136d066b8e50835c4142f00c1050b82042137702d30307426de1bca09b704dd424be1466092e84dbc134c18820b81002083da4162209b7033582902137709bb04af405ce15921c4c84afc257c15a70ad3038f42d3e16f60b1785b382ee4159200f7008c4267e3e42099f07e0426ee3e420fc10075826ec133e095f038f8073c185201338fb48313211ef028102c08149c011e048101a2823da01d7032104d080684356200ea84ddc7c841f82073f04cfc3ac40d621c8504cf4257e12be04d3062082e04089a08410570826ec0081073f803481cfa0f9704c503eb426ee0f02014104dd82b24011607cb01248225411d21aa90fc0803120faf0439039c87d2215a70ad3023942ade0642075106f480454071a1e150da88316408b21e71070a877a4156e0e250e9a876c40fae0a7384f48039e0a8202d10d88835043d8204010d9087484020a1e1107f08114c01cd07d7835c81f5c16560a7283ebc1f5c00b61f410d90804cc1a821dc10db0868d40f410ab7855b81ae41bca0627058b41f5e0fae05e8858bc016c162e05e88577c670410a203a0855bc3794156e0aef0151c0a8c36420c0106a08100439420d710db086604100204210e1082044169e1e2503d082602169f0a4307e040a8e0f06040104268004401821f21015187c841562004d07ec83c52142f1f2102108285c384107838f908784410021c2104d2868040d7e05f68577c17a43f6a0b178595824ba0faf0b2b03eb42ade36e20511055b817a2164f032105938057e1c4a015f03a88785436a21c8d078a801a40d220b1705778150202bf1de90ed88057a11470799054982d6202bf032103398268403421ab10ec682604147619810155810ea0ce7067303c686e34172f0b8f037882bbc172d067383398057c00d208a304124057e0c86015e83b9c2824151506738f9083f041d6206b103e480c5c02250b278f9083f04164e1b71033981ae40ee60eb10358872140f821ea50fc686ac436a2099f80ac8268a0ee70a3b03b986e341a220a0905ac4260e3d92044704e080e820ee7032103b98031e0ea20de90e46807bc36420d4102a0801a413d1)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x70107808210c0eae07e085dbc7c843faa0a850e208680439021be9057c812043a320bb70110815e4014d0517800b8145c044200a685cdc36043e02048104408160439820c8107108710413a61fd50cb2805941202001f01a98015a116f0c2905a3831040fc208b70020836043e020481044081604173508b7814083dc4116e0f01041c868e4014e1f21071080594133e19f10cb282a041b521bc1010380f4401a21c150529422de1c4208b68295c14ac028109db87108276c116e0281050383c0213b70e21004081f8409020c4106c082c2c3b4a09db047282eec12c90a0783c0805041c420a07023087fa412ca08e5036080e04176e1b2902408304439020b2904ed876940966052b846d814ac0c8109db8faa81cfa140f0e210d808360409020bb304af87692133f0d49038080edc133e1b00856dc1e04141a0adb060887e04041a06408567c1d24159d004780238281a14a719f1004d815ea0a77053b04af41c3e3d4202a103874261e1c42098703f886fc4122a0469052986b9413b600f08529c01a414be072704ef824dc01e20dcd05298127a14bf04fb02f54261e08ce0987052f83a9435621b5101978034e08d2044a84c3c261c03910a5f8190810dc14be00bb81e68268403420469005d4297e0a0e0a5f03224119e1c420c15020a81a9408ce00148093c0cbc33910a5f87108297c0a0e09e300934297e1c420b33005b8049e065e041484c3c3884002a090d019742cce1c1a1f4d005b8243213c70e0d0fa68118c1219094f8190877341f410817847d8018c102e094e8197c1b0c17970469037141b0e0d860a0f82a6825340a120a0e820bc3d0415dd06c3854381b0c146e0469020b8379414a6071f06e68127c17950417813a8276a0f071b2103c14276e142602e30525831040dc209db003982f2a093f0c29047d8018c1776033b06c0874e41702048102d0831040b9a1ec5004083b141ac21ac5069c8050c0f02028100a08180416220cc906c4869241e0219cd0e0080714093e0417019787cd4139a0381066087904039909db86c082ea409020c110e6080ea413b506c383618278c0667033300034278e1bca0b1103078160437020481062082b0419920d890d2480a040c0207e10f6681b8413c60f010e008071416661f4503078160409020d8106d88261a0d87006905e58236414020201036142a1e00b21aa503048788410b2070e85e5c68d416220bca835fc116c09420b4106a080d0439421d41035f41b0e0c0206c3054381424024d06c3830083fc4024d0a878543828dc0a9a094d0507c6894029a070f82348257a150f0281030081ae4150e054d076682534344a014d0366811a43eaa00b703878283c0e1a1acd058c80fac0c1e06c3005c42a1e150e06008527c05040c020df5018682b3404b60795052780b3205df06010093c28dc150f1c010199c0ccc0dc10bcb85e587564150e0469054d42a1e0f0202810543873340e9a1b4d05a687424069a00090086875340a7601268543c2a1c00b20a590d52818243c4203f1042c814ec163d0a8783c080504150e080904fa807d434b21f8d048480e64101a1f7507cc8116408260f59029dc14ec08b5041385048104c0ce90a87823482a1c05de049307a640bbe05de07590f26837c436b205e9050a82d6404120de5052f8128418a2052106a087b0408021ca1076082004199a0fa1006981e040a860c410dc082e0410821bb1031886c041762016701c081f6408e61c4082a1c0a040c0204cd03f087ce41b8a1be1006a80b040b8a0cc90ea2801ec08ee042905018248c1e021cc904f080ce40a8607068069c0a040d72060f01b78160412621b81023b810a4090205a10620820a43cd20ac1005c823340fc21f3903e58221e14360cc88543c1aa403361fb50551414ee09420b4106a080d0439421d41002d81afe384206bf0567c2694159d0bcb8140818040dc60bcb0fb2813d41d4a0109007a803340fe21f75070683dd43e9a0775066482b04058204810620816043c92053b04af83d320a770a0904b1814ea17970781014082f2c0e9a1b4d05a687424069a000900868753412be012786a681dc41412012685e5c2f2c0a9a094d0284829d41fe2080d0d1280034029a1ff501778257c3c9902ef850482904158202c10240831040b021cc10f248258c05dd0bcb83c08050417960b1f054d82a1c13ea01f5044342a6e0282060105a28331406b20a9b05048034a150f0a8701f387e6418b2088a81f3c0f9c111603c7050a40f9e078e05e88543c2564150e02088445c222c3d4a079906ac8066c07cd088b8445837c4150f0a090543804fc18820afa8445c222c0f6d03c7854381dca11170b59050482a1c135d07b786f281edc36b20ba3035c811cc111507b7850481eda163f01410300837d4061a1f59050482c7a17970ba505e580164354a06090f1080fc410b2095e85e5c7c8406420bcb072682564062a1b090584875e41af21d150484838241a2a1aa10338817241bca03c70faa8113a078f03c705e787722078f09c101e34113e00d205e301b4827641492044f038f830a43b9209c101ad4113e0d72060f02278204408ae09310ee4800440ebe05a10e1c8352408020da5005c82f643c220b190e1042f2e3e42032105e58202416e203710422835640a2a0bf1048a877c43c6a06cb0712801a43eaa05ea8365c21ac11160c2902ac867040fde1ac10760835043d8219810d3081b2a10d706b9053f42f2e17961ea1035082a8405420a190faa821ac0e7d0bcb85e582c9a179f0c2905098183c11150bcb85e18249c103e0bc704afc257c17450bc78faa87c9217871f55060c41b8e01620ba103714059e0d8201668445c0a041116071f03bb80b8c36020383078042efe16b20ba283e5c07140f950b338140818040cca0ed90535836241e020139059942eee067600728069c034c1ac1048f80a081604365208030240830440b520b290247805a409aa04b501ea83302176f07810140816040102097685d9c1e0405020e2102c080204398204b3059d832041102) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9042287fc41ab20ff103f886fc407e21df105f981ede3e1a088d04da8028c3b6a07e1062086e040f6e1db102da82e2c122d07b786f880ed40bd50bf385f9837c409e605eb01da800e43b6a07b706f2821ac126e0c2904c341ede0f6e09de85f9c2fcc0072017f0eda829ec17cd017f8252804d43c6a0a090615c147c1506097285f9c29ec182d0c0386038300c08f60bf306154300e1806073f00bf811ca18071f210190825641805017f8593830ce3f120b628193c2b240a590b1b857186dc416350c1783c080a0417fe04a5060b835d4351a092d068487fc415c6073f0db882a34064e0e2c860bc7c8406420c17040482dc406e2012d0222835641d120e7102f582e941866017f05bc8296c02f20bf7062081b84000e050f850480d7a02ff017f028781ae414b607728287c3f040a1e1e350ffc81dfc065609cf0168815c41d22034b0f6080984068202e7008887a44112e0e5101a887e141b4202c684e7c1a4407221db105478273c3b81077f83bf830fc0d2205f10504876c407150c3f87e08150436220e9101a583504080203410e90878441f621e91061b82a041ca20351000082cc408420c3b8db880d7a0eff0007041081b8409020c4102d486e0435c2077e80bfc3f04378208a10490835040682019102a0834840d22054f0f1a87fe402fe02d7872880e4c05ad0c338efc81a9c18650c3787e080d2c1ca21d91016b430ce084e017f835c81dca084f1db102134305e182e017f0617c2fac0eb1017f86158256402fd0c2b8f908087c04f60b27030dc0e7c03de073f0337812dc1489017f8f9080c84062a1b090ebc819c43312017f01048736409b20007068883ba40dc2061b0613c16841882004a860bc7c8406420c17060382c9c12b203150484805fc184704d90003870a40dc21f1906208220437021ae105418307e09660c1b835f80a3a182f1f7106038682417e50bff85ff825640cb21e2d06ac811d40e7e0b270609c7e240d510bff85ff8301e3b6206e285ffc2ffc17f608090ff8876d40bd61f8905f340b3e000e0a37037080b3c12c50be786f287ed413860be682f5c13cc0bd50bfb85fd8301a17ff1f21019080c5436120b090ebc8342417fd0bfb839f8223c15ae0b268447c37943ce90c0783c080a0402820c070605c75d41aea05750d46834243cea073f071687e2435720d810e9c812040b4205250e60835843b620c0b04a081a44151a0b6903d9817c40c5a1a4d0d168223c19810c07860382c9c17f60c0f839f80eec06910c0b8ed881cba12870fc10e78837241285073f828881cfa17f70ba505fd4301e3e4203210601c0c5436120b090ebc82ffe1212067102f1806d217f70b270359c7e240d650bf78dc082a0c136d0bf38f9082c9c17df021f013d80e7c3ee21ff900f781da4096f0a31025b868020bc70de502f142fae0a2206e285f3c7ed43f12071e854fc756408d20a9f0023c7e2410510a9f854f82f8e3f6a060f0dac81d641be205e9050a82d643702069b0620812840bf60d410db88728417c508f783c0817ec11ee0c4105c0821d410821ae105a3800ac00821c4104e98011a153f0a9f04144256e1772095a85f1c1ae43bd20ace85efc1afc0b190bdb822d8070c39410acf85678708217af06bf030a42f4e0d7e08288365c190c177d04578ef48069a06b7054d00a682e8a177f1b5905df4049e36b20511009342f3e0a22032e8227c183c3702051f062081b84000e0143014141ede00121ff1028a82fc409e60333043542bee069a010d06a680f1e0a22095e8445c2e9415a70ad30fe2833d43cea088b062086e0410821ae10541812cc155609d3044682e0a111707e103708028c000e0b828569c26d43f6a0a2d011682aac15a503cf81e782c9a12871d3100c640f6e07b609428381c77a40e05054386c08150c3e0103e78fd4814fa169f0601058882dd434920b4f0e0042b9e15ce0b2680dbc01a408d208af0d1a8067a09c71f2102188138a09d71f21027583f02169f08c505a742dde0e1a090d04a1c2b7c09a50b9f850487d620d7f0ab700a042bce0c021c2d017282bcc185a1f21056481afc0cc208b50e9a8030c09be0b2104908100406820c010690807bc173d06bf835f800e4004a0ae3034d8128416820d4101a08250c16ed0ae3813d807bc15c506bf835f8224e007e1d59034d812841682089306a080d0418821ca10ea086e54059a01ef0210834643dd2077100db4059e0f9607e783eb81a6c102f04cb00f782dea0faf04a1029082d041a82040101a08728410021d4100c541f2e0cc208b50e9a8030c09be0b2104908100406820c0106908062e03de04528579c28240d7f035904af834440d7d070f8252876c4346a070e8581c2b2c0455070f8ef481c3c174a0a09050f82c0c15e5070f838780d6212b7077302148174c188207e10f66810b437c21b950166803540dc20c9501888256c0e720eb904fd82c440aa5095b8140805040c0209e10ef0868e4077e1c0107808256c1246018b0308813140f9607d700318205c1d921c35033482ad419820d9503f38220410590abb83c08050413ea01f50fba800b415760f5882a1c120411021cc10640814aa093f0b190e628746436320f29025d4174e0ba6078084d9c236c1365046382318294c140f04a70e504294e0276036f01158038a13370aab01af408ae3e4209c10ce08746438420b610794812ec150a060d020b835040de2198103e687f343e1207eb0115877d411a2034105fa8266a082f0fc10e9087f4408a2041700004071e18520ac900e381d5e03e6080080e3c046408d2069b056580dbc09420c510290835043d8204010cc087184341a0b2107e083d04090601c704288740400021bc105b087c243a320fcd03e64071e138200178f9087464002e0f2900e342ede05021bcd05e683c02173702810710801a408d2069b0e228769409420c51029082d041a821ec1020080d04394200b50ddc81bc438c208010d0682c843a8208b7000a80dbc1fca0f41056482e6c3602004105db8145c10a209010053865940af2) (ReplayFast.packedGroup 6 0xb090ebc835e41c120d15033886624036a03b50688828fa0e6703210399828d4071a1b510f3883854391a0025015541cce0e660a6f0eda41cce0e6600eb01da876320e67073301da81e0a0e67073303c1c1f2412bd0733801281cca0d870039036186822037f01bf02abc27a40a821b1102ab8350408021f4103c141cce0e7e1f2107e083ac40d6207328093c00e4024d07bb8190866b4135a0a150df2811a401d6003901da81b0c3b1901bf801c80ed40c8a032f0e46429be076a0a6e828bc2f2c0eb102ab846b81504055600e68089c044c0d36031b0e884014e14120aa6855fc190c1745081784bc8205a125f097904974293e346a0a4f055f8014c111a05170710806fc188207e105db81eea0a2f0e210eac81a6c09420c510290835043d82040103788718410021a0d05908145a00a70fc107108014c3ab21e81034d871140942052105a082bac1a82040101a087284032200b50ddc81bc410020b210ea082dfc33b21db1023f80054116e064d00f787aa408421c21059881d24014d047f81b7807bc01c50b7f871086c040c9a01ef047281dc402d205a9050681204182205810e6080834152600150ed880dba15270c29059d4014e15860053003182bac00820a9302598120415b61c8105ab4014e1c4207bb832d81932157f0e2104b282afc15860e2103dd806fc188207e105db8014a0f770e2103dd8014e096e064c83ddc2bac36020041054981204390205a905ab82ca418221b2903dd42d5e028204b300b481354388204b505ab41eee1c4207bb047242a4e39820a93025982b6a157f1d59034d8128418a2052106a087b04080206f10e3082004341a0b21055f40e7e026a01ef01cf8014c16fe047e855fc3884157e0e21028bc23940ee2016902d48283409020c1102c087304041a1c41059d8274c3faa00150cb2824041e8205168527c77a41c420a4f05d740f0e0282060100d687ab407850a4f8710805e432ca0165032d81a6c0942052105a0835040802034100c886ee40de208010ea0807bc158e0ead0527876c40d15094384a186802149f001f0340826a4014e09d10f5482ed43ba10057802b8293c1547062504a683fc43bd20aa6802bc1424149d0aa782478293c05021aad0356871d4136a0565003480f3c3ab20de5057580104154e0adb0549805a40902077100214123e05020a4f0d5681534344a014d024780b6409b208d90d7280f3c0d361d590250831440a420b4106a087b04080203410e508718410021a0d0ea0807bc361a077100b4816a4141a04810608816043982020d059d8274c3882070d0d6687f5406de090105568015a091f048f003480f3c0d361d59029082d04080203410666875041f4201ef0d8682c440ee20aa300b487c34111a05a90f248283401be04810620830443a8a05810e60808341676006705bb4123e1d5202ad02478254c188202c1036d822341852002105bb87514144e01ef0254830043d8204010760833341f42007b8ed8801ea144f1db1051341b6e0db605a90cd482834090208810608873041552020d03cf4293e149e088d05334293e149e049305454293e11b20a66836dc1e0415260169026a812043fca1c81036d80e02160f014103008388400b20df5018686794159a0a590d52818243c4203f1042c827943bd20b070527831d404b60b1f016c8196a04b71d5905f481dc404b6016903b08168416190b1f858f82fa208df06f705a042c7e16220b1e8527c3794149e0be884f3c758406c20b748531c2b040902058105414228e064208a30404804b43fe20d59028a83fc417e209150531821ac3b6a1de9001282fca114703cf04ac834240a12090905c3c2e1c14c70a6305454135e1a321db1021040f3e131e054d031a872b40f32039901e78135c06c20adf062086e043c921ae1045140f3e079e1b8d04da82a2a079f002501e74263e0f0201410569827d403ea1a590fc683bd4101a0f99022c8263c15fe06f48569c198c1c4a0be5001280da43ed20ad304f3807ec08de088a850fc7ed40f9101fb8fda871d215a70781014080dd432ea0ad284f3c279c0cb21ea5062c82cdc136a01fa84f3c28941115066381908198c071a0ba10da8832b418b2014d0f388385411ae03cf035c877a413cd0663833181894129a040d053a86894143e09b50e3a82bfe3bd2065a825bc12dc3e410a1f8ef48287c15fe09ae825bc04d4043e027b01cf807bc096d0aff8252876c415fd0a1f8fda826be0cb61c748549c160439820a928331c77a40cc606590f52878b43f32065b04d7407ee03f61db1050f4198e0cc60c1702568783413650c17860380f3a18070c03060b4198e0d7206630f0682e1a0cc71f2107e08198c095a0eb10358876c417161ea903e4821ae136a02d304b142e2e0322072b04884198e13660b87826b80d8415be0b23862082c6e37020a8281e7c0f3c14c7088d0531426be0f020281011d822b4015a1f2d0796833d4136a1fb504d742f7e1622077106f0426be346a0a090ed88287c0e5a0c2904d78736414020007077481684017208cd0511426be365a0b110551804fc084604b2811dc1e0402821db1011d827d403ea06f504c7c26d4131d0a1781008001c165a08210240836c4012a074507dc408ee1412023b04da87ed4079e0de507da8285c15920a010100818ca047704750d1a808ec0d7209ae84d9c1e04050203750eba835d40aea032d0d46874b432ea092d0684805d413660bdf058d426ce007209b3032dc76c4007d09b38f3a826d41bca03270d5c836043e020481044087304190219a9028187ed409661db100a082ffc143e0a0904d981a3217ff0b7b0296814ac01ee068c858dc09ec16361e7504da80c9c17fd0b1b858d807bc0cb61f0d059182a341a5a07c303b882c4437120b8701d842f7e00721f710fc48087c04f60bdf04968198c3ce90bdf84e48198c38ea06f5023a8300c17f61f0d0051802040fc21bc502408310411021c810dc086b84150604b305ef819021807088d06014198e3e42039f00f7812dc0cc50bf3871082024088a)))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x601007287d9413cd0adf81b082b7a182f0281030083ad41d9a1a2502b6865b40e1a0c29060b8250e3bd2012f05048123a025f097900b340d4e3ee2048c824bc125c3d02069b04b68128418a20521029482d041a821ec1020080984068203d90e50806440de208a904948200402521d4101a9817de1f8205e300f7817dc3d52012f0540826a4128600010f1482cc40f5e04e300c6404be11a2012e82fbc7c8434620bd102fb404be16261ea881a9c24043e420fc1034d8711412da04a10628814840a520b4106a087b040802026101a0805b4016a06f10f988718412521e6d040086834164201290ea082a0406a61e290e94804bc130a0e6d05e8819b4340200010054869b414da05e3013640d4e1f82001f0cf886f0406a6000107a0827e438da03a0824bc7c841f82069b0e228128418a20521029482d041a821ec102008098406820191063681bc411e205410dd6824a41d82046d040083334164201290ea08125c34620bd10d0080004035e0a81034f8302414cd01af8468836a436f201af0de080894048904978f9083f041c420e510e888061434020a850f7c8125c11a20da904d486f04000209d106c8878a40f5e0fa9043683c1407c2092b0036876b4129e01c0824bc125c0d3f0fc1034d8128418a2052106a087b040802019103788150412520801059082a04003e19f10de081a7c00010a678de0830c434a2024480cdc7ea41f52012e854bc310437020b5b83c08050410821e490d7082d6a0f971f2107e081f2c03de04210e10813ac1662009b054b408ee0f020141071083eb40d921ac90fd6878b414ea00f5037283c34381a023b00db81a6c0d5204a105a08350406821ca10ea082cdc03360a670f86813641bca047500f7838640ee20b1105208135c0365023b849b81dbc0aca006900db81aa40476081700cd8263a126f01b705edc1aa4166f1f71070c4299e14ce02d9046c86b9404020a01000382084036e04810354872040c6607ad0fda8756408ea05e304c74299e0aca006900db81aa414ce0ab3059b4299e111a09b5056f811d4188205e304208299c131d0bdf85ef86cb208af0511022b82f6c0dc5053b8086814ea182f0a83019a824c40b420bc5005c82334398a0a2284d7c7ed40c990b1f858f8293a11170e2101e38769214ff1b71053f42c7e36e20ba2812dc3884036e1da48545c2b7c028509438f9083f0413a21c3104a18000209270565059b429fe1412053b07ac4299e3ab207ac8513c25e4081d050f8f9083f041d6206b10f5440cbe094a032e859bc06fc0d720b3703c581454073201b7028782d620f171f21003481e2c1c9a090900db8143c0411068b8fda806d20f17032103c5828d408b201b70287817a20f17032103c5866b41f3201b70287828520f17078b034581b6c144e0a6706f8877a40a220a7e8533c06dc14ce0acf834d812841a821ca10ef4876c4159d0a67857f82baa144f1f210cb8806dc0eb106db8f9080a14036e1b5883c5c2e940f02014102878202413ea01f50d2c87e340f16095382f187ed40de9078b85048228c0bf61d590620879240ce906638e5082b3a04ff0135013f86cc2166f078100a083eb412b206c90d64819643d4a079906ac87e6418b201b7003481aa43f6a0475059b8178c0336066302fd875641882084103d6406fe037e0d5900db81e2a037f1f2100df83934121201b703b980822037f01bf034582a7e3bd20069054f829bc036e0b77850a81d6436b205e905ac8256e3b620a77855f81a6c09420b4106a080d0439421d4100f782b3a08df1db1001342f4e3ab20bd303204009e004e0acb009d80dbc08de069a8537c245409e60a6f06f842a7e153e04f30eda829dc1be10a9f80db828540eb21b5902f482d64069201270eac87a04153e08f70db8820cc12b600df8231810a20d17080900db83d62037f0ba500df41eee06de00f70381c3f04188a1c45034d8128418a2052106a087b0408021bad045487184341a0f41011580404175a030f01d68005c06a61dad011080f841f1a000080e1c009415ce0b8f85c781a6c038606f080dfc2aec0ee505e38ef481f9e12f207e6802bc77a417161b7104bc8015a171706e30503874620f17019b03c74103e125e040f02508148416820d41020080d04394208010ea081e2a036f0ba500db427ae032209eb05c5414ee3bd2053a8197c3e24065d0c0382708049406f10a3f8ef4814440a7506c3809280a7a036f1f210190838840aca00690234806dc12b203150d8482c243af203090e84835e41a121d1502848242402121e090704818241a2a1aa1033881b0c3e1a088d04da877a40a220a3e8361c1b0c036a002501da877a4180506c38252877a4372206c302cf8178a036f03210710806dc3d42075106f48785417421d4d0da8832b418b204590fa681054055e1c8d04da877a40a2201be8157c0094076a02af046b8150436220e9106a08100406821b210f0887a440a22070280dbc0c841c4201b700588043435621e0d0fcc83e641c1a02a100b8806241b5a1c89060a81eec04271d8d001280ed43bd2021283ddc26d43bd2051103dd406de036e068b006f82ddc179f05ad05e742dde1c4201270033c0e94179d00df871080334024e06208345c38841d4a01270352406de094a002501da877a40a220d11028b825fc0d2e01b68093c2bac024e00a784da83f240f921b8d05e7c77a4078d0127809383034081a0a75040687fd438ea021b0d86877a4179d01278ef48049c116f0fc903e486e34078d0127857d8049c08ff04ad0496872b4078d0afb8e6682d3415f5012785fd82fac024e071f8fc680e64078d0127809381e640a220263019783da2024f03c70f5286a94024e048b059342fee1d4206a1055080f1a16ff0a170f0c42bae36b2075901a487d641c5a06a907ac80d643c9a0d4d05ac826d43bd20aeb023982dfc10660bfb001c83794089e071e85bfc6dc4177e06b906f281c7c1066003905fd42bae000e06e1062086e0410660bfb03c1c00e40c1e09de851fc7c8406420469039980c543612) (ReplayFast.packedGroup 6 0x3e8449c6dd43f120b6a8387c0bb411c90af385b582a6c06b1098b87108279439ca0f6504c58769213ef0e2103b6800343fea09f6854dc18041c42098b0f50873b41d4207f50350805d435420aa10ef880a8439ca1de900348282415361f0d04da82bcc37e90a9b854d8136411b2070f0dfa876c411250a9b8f7482c4415350af38ed882bca13170e2104c582edc0a9a063501a6872b43a2a051503108335419da1de903c58159400d20a3300e1806fc37190bb7871082edc3a9a0cad055f81052176f0321071082edc335a09ad00588043435621e0d0d12830543bd2056502a982b0a176f006905db877a40f02028107108015c399a074d0da682d343a1200090db682d5c17bf0de504ad833d216af0b57062080b3417bd005787108015c05a606a507b6878240eda1bf10710820bc149d02d383c080a0405a604ad06ba815d4351a0d090ff88124c0aca098f0eac8042c15190b5784208792435c20b568085c2c440ee203b10085805a20927049304da81f9c3ce9049382f1825e4144e1e7502968379409da0c1f06c087c040d1a04810440804ec15961cc1064080dbc0e0604b305ff40b4e3e42032104fb81e2c05a61b0902498291e09b2099a8249c124c1c4a0a4705d9c379403690a478252805e416b6097306208291c093707e1016081b84027e014300108126c030502d3816982b9e133604d905ad83104028600f085adc6e0416b5049b81408126c0c0102d38f9083f0405a60eb1035882abc09260e25057382c7e1bca09730089427de129a050907f882daa00af1f2107e08388437421971007087d84125a005701d242ede11da0ac900768264c38520bb685adc792435c20b5a85dbc16d40a5a1f6d071082dac105e0e2105b581db4149d098b871086dc413160a0907b64307e1bca076684c5c15943bd20e2104c5828240c41098b81908388413160a35014682e843a9a1b5100a681054183e05530e464307e136a0b2b00df4262e1c42098b050487822037f0de500df4262e3e420fc104c58307c17371971007087d8401620b8a860fc3884183e0a090df8406fe037e09a38003820841dd206e10108812040b420c4106088360439020c350dc086b84142209a2860fc3884183e0a09060a42b0e02e61d8d04da83794037e02cf816786f92183f0e21060f828240d490c1f871082dac0eda006904ed829dc0c9a1b8506f28307c15860e21032682e6c176e07e10de28310411021ae10147812cc13ed0b9b871082e6c163e09f307f282ecc01c60014860fc3884105d09db87108289c0bc6064d06f282b0c105e0e2107f28276c176e07e10de28310411021ae1060f4276e1c420b9b05d982c0c00290bb385d98276c0f4d0b9b8eac82e6a13170e21050486db213ef06bf07f241f2e0cc208b50e9a8030c09be08a10590824841a82040101a080f6403220c01069081f2a16d70b4f07a682dac141209e784f382b040582048106208160439821e4905adc12cc16b601690046827dc0a6a098a83b3c01041b02076702a142dae3f6a0b6b0dba42d3e0502060105a783ad41d9a056d0cb6879340c061b710ec482a9c03f61fb505b54180e370a0069030181c34185205530e3a807ec1bca00530551c2a8c06b609f303da824cc188204cd06e281714093e0a228551c75640d360b470250831041a8204cd06e28171439420a23024f8139a0c07013b05658180c03f607bb050482a8a169f0069016986dc414120b4e860bc12940c060c1682a9c129416d50b4f84198045c169e04d9046c86b9404020a010003820840dc2048106208720437021ae1036580d24024e02ef81778154a0d9706cb0eac8274a169f0b4f01a48379409a50b4f826982b7e02f20865024b81b2a022f1f0d0446826d401460349004081f840d96048106208756439021b810d708274e092e069b04328128413a60d41035c8198a05a702d3025282dac004a05e3008b80d84336a0b6d0f868028c15be008105088310409020c110d7082b040fa20211032d805040d36049703c4812841682086506a080d04394201910ea080e7c148a0b4f01e18330434ca064e808bc196c0502069b024b81e240942052105a08219416220d41020080d0402f203d90e508064410021d4101cf807bc148a04d300038045c04220d890608876c4142204210e1083c040af204ea8269c11cc09250b6b830182daa05a702d30127c7c34136a024f01a440b4e01ae034901698134c188208410d7086e140c1e0565009383794153e08d9000382cfc17a50a9f854f876c4038d0ae7845182b9c15170a8b0eac82a5a11470de50d2240f6e0f02028100a08388413ea01f501b6820343eea1d6d074c83d6400d203db037a826d43f6a0de50451825be16de05a90f24866a409020c41044080204104202c1009f87c04000e00210015825bc008108a385bf810bc09250b7f8d7282dfa07b707e7050480f6c11461d590f0c819d416221e4902098310415bd03db8d7280f6c0dad0603855f8180c1c1a048f04bc8009a091f0a0902478298c13cd0603830182e1e14120b8683c5c7c34049f088d012782b7a0c071a25023742afe029a1f4d055f8180c111a00d6855fc7c3401ad0603830182aee0fc21bc506208220437021ae10541812cc17af0bd7014742dae004a0c1783c080504182e09f500fa820343eea0f99022c82dac157606b90ef4801a4157e078b0156805e435320953024b829fc079d078b82b281e2c12a600070410829fc114604810eac816a40ce90abf805180204090205a9055f8254c14fe08a30eac819d2157f0a09036b42aee157600a30040877a4090205a905b78395436e21d59055f4305e182e014d0fa6835b418520773054186e04188207e10301c028c01ad0c17860b8180c12860e0d06c6830a40ee707730117c7c34014607e1062086e0435c204b305a141d9e0ece04b28301c180c111a0bab006b4180e150605810dc081204188201e1056081b841412008f856f8279c011e051f009f8001c3b6206030545805e43bd21be50034808bc0ce604970db44279e0502)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x415055f82d2e0f0a07ed0dfc82f94169602448197c3884065e0c150e7286fc41c42025b0ed2801a43bd20e2101f981934135e0aa6812dc2e9404b5032f8197827dc036e1de9055f825ac37e909f780db80eea02170e2101f882794036e0aeb857587d6216af014105ab8042c17da02c5002c817d412ea03f1042c827dc18ea1de9051f87d6400a6019a8085c042c01ea0b6a8085c042c1ab20c59011d4042e0f02010b0eba87fc43c1a0cad04fb828fc1c5a02d3054d4042e1c42010b020a86fc43ada0e2100db8262c3b4a09f704d74042e02160af30197c77c4173d0af380a082e7c1fea1ea10150877a4147e03590579827dc0c05010b8004804343a9a07f50085877a4094a032f04e983532065f051101974042e02160cf485abc3884399a092d032c80e9414b20ea105cfc77a4157d010b8710827dc00121ff106ac81fc437e203f10ef88042a16d71de905b54042e3bd2010a811dc77a4047509f78ef4808ec12b6005900868783413ed023b8fcc808ea16d70e21027a823d41eca0775055f40cbe0a76032e855fc2afc0b5a0ea5008481fc43eea0e0d0fa6828fc16d50abf8f9082afc1c9a0d79048483454173d0abf819080cbc146a0459055f806dc0bd10abf85d281adc157d032f8f9083f0402161bed0cb887d8434b200b1019781d6400d203f3041783f22065f045707e486e44136a032f04e44042e0642010b0cd686ac41f3209f70ec6806dc105e0a1484fbc06dc12d5010b8085825341fe2080d04fb828fc004a0b5684fbc71d4036e1e4d0fc4827da0217010b05d281b6c036e046905f94042e3e420fc1008580a141d6206b10fc686d64037e03db03e487e24143e0a9a81edc0094094e01910e88800e41536050f835c8143a0217010b0404801a407b5010b808581e9c1be20b4f056b8009415ed07a783d38274c01c603f28085c06fc1be2006900858274a17e704fb05f9406fe1c4201bf0449812b4125a0d0907b6825d412be086b851f838b212bf0ba504e980d6e0cb61db103e54224e1c42089306bc8242402121e09030482e7e036e020905cf87e2412d601b485cfc2a6c00d203f303454224e02820e21044982fb414b21aa504f282e7c160f0a3f0fac42e7e174a0b9f058387e2418ea0069008542c1e160e0069008580d6a11270e21044987394074a06a50eb68222c174a0e21003480fcc0c9a035b05534224e112605ad075287dd40eea095f05d282daa11271f2107e08224c1d6206b104a687e340d4205650034806dc0db6066b050482a6c0d72086b03e4800940a1e09eb04bc82b4a0cd700390fc4819aa11270c07051f801a41126012684b5c01a407e50bf3803482fca037f02810cf687424037d010b801282fca112703f304e942fce0aca0bf300a0818041c4201b701ed8224c1bea030d04ba827943eb2010b05418160409020b9f04b54042e02160aeb8fb882fa211270e210449838b43b4a0f4d05754224e1c42089307b683d9407e604d28449c0a04112603ed04d94305e3ee20a8c8449c0fcc112604d281edc38841dea1d6d001683d6407e603da8575c0fcc15d509d381ad8274a09a70e2101ad82a6c13a60a4e8449c1dd411260f4c81f9c3884004a03f302d6804243eea0f65070681dd416d70b6b07a640fce06420e2101f9826b401620f99015083054142a04d3060b40fce07e60bb7010440fce1c4203f30e7280e940eda1d6d0ed286e140cb6069b0250831440a42052905a0835043d820401013080d0407b21ca100c881bc4115209290400804a43a8201ef01408388404fe096504ab81b0c0072096d04c582394150609cb02c0824c4370202b90237812040b420c410440836c40dd207e10e5c817dc04e2196500bc835240f860b2f0cec877b41bda1ea9078083dc40de503f3857b8189434b20ea103ac80fcc170d0af780a08180416ae0ff505a28331406b20a97057982bdc15050b5785ab82a5e17a604a105a0819bc1a820341056381a8a17a7069b002b42dae06a60b6a854fc388415360039054f82cfe0eda1f710d8642a7e3e420fc1054f80f9e050a0eb1035881f04062e07c902428049402250a9f871082a7c0787062100c1c7dc41ed10a9f871082a7c0def03a50df881934004a06f68563c728403221d4101cf41bde1c420165002b81a6c168206f705634272e1c4209cb000a42a7e3e4200a3011787dc43ff2008103f086f1409020c4104408720435c20bf70147812cc0d7e1c410fea82a7c18070c0300c1865c407850183803487c840642018305b8817b40ab21e3501f382de2153f0fc904e940f0e01da018380c18015a09a71f710df24066e1c42019b0553827943f12010a80cdc18041c421c2d075081a84154209d30e7242a9e154e089382d683a94019a08928553c38840e1e0a9a84e9c274c3f1203db055382a6c0fe2019a81edc202407b509d38dba81bd40d5e0a9a81adc2c3c05a6060300298288c06b609ae8511c7ed43b69035b81ed82b5c16d500538fda831d2154f02810cf6833d43f120a9a8301c7ed437e903db8f7a83bd413da03da80cdc1dd4112509cb8710811bc101200090ff883fc40fe21bf10ef881e9a07cf09010fd480f9c03da1eed0776835043d82034100c881bc40dda1aed0e8882a041396019a83d3c1a9c170d00e3857681f2a176f0e2104ac874241a1205090484804243c1206090d5082824176e0a830dc0831040fc200a302d58035a176f05ab05db42fce0aca0bf28085c2e7c160d070f8fc481c3a07b703db04c7c7e240de90a4f83878193211270e21047a8224c1ec909af8710826ba105f1f890fda82a6a05a71fb50f3a42d5e07b60b6a8093c38843b4a0f590fac83d341c5a035900934015e00d2065a80dfc17d4037d095f837183d643eb20f4d035481d643bd20127809382d3a0dc71de9028881b8c12bd01278093812de0cde06a3003480094096d012781fd801a4024d01bf83c083884115a00ad0e6682d34069a1b6d008687534037e0ac380db8154e1a9a1f710d96406fe3bd21db1029d83534153601c38fda833d400d2) (ReplayFast.packedGroup 6 0x1c5002082e0418820e1d0160807fc148106eb83c0805043f7203b1044881bac3e921b1d058e4089e038a00408341c66143681067f8e2082ae40fb20380835dc1aec02c50687822087322004700230de0408ce0f020035018e42a6e05020f1904a2812040b4200810e9c811e41e020a9b0d804008e3e121dc081f7c10043419058b878887a6438aa058a81c7c0c840a821b110149c3504080204a107f0813be3b8205c10ff0813ba01df1ab503c44046e382a00d080d1c3f04150206670de0836a40bf21e01030f4199e07a205af012283fe43c01067b82d0834e2064703b90d288099206af0451045086f041a021d0101d04095e3e420fc10758872143ba1068f80a082a64198201490e6081204129102f387e083b543c01036b8f9080c8406d602f3019081a3c0d220541016886c441d220d410f608100406821b210e90821c43fa21cd10250822843a9219b1008283ec41fc21e91012b80d5c06461e01033d8199c3e4201a3008d40a2e3c5208e08347c7c841f821de9034780a2c3e4200ef014980e3c1ea201a380d187c8407de1f21001187c84364208710d0080e141c9202328347c1a3c1ea20687024281be43e420321033f86b440d0a1a5103418089c130a0233013740dae3e420fc101b587c841f82064b0190805e40c2602da8005c180410420e6502e34184e3bd20fc103098002c3e420321007d80644377206f10db0866040a82069104a080a6c0b7605f30ec4874720c5f1f2107e080c8412b21b090584875e406120d790484838240b1206710cc4818bc0b4506db8e4083e020b4f0d1d01f4418be3bd2062f02d381b6a0b2f1c010430827820db706db02cb4169e0b4e063707e080a040c8e06790255870740a8e0d410778815040d220979029b81ae4074e039307c84151e0a8e1a08829bc3f0405020163062086e0410820ae90f2486b840a6e0abf0e04816ec3412054706a0818fa157f063707e08702433e21a0902a3835043302054102e081a44128200510f2886f0434c209210f6080d04157e0d21000040e9e0b761a0902a3835040322054101d386cc20a8f08a10de0828e40a8e060100f08704409020c1104108104438020ed90520414de0cf20539029b8702404e205bb01408180438520eb9001d8350411421bc1051c8700410420ee90108812040b420c1105608284400420f0106c480d140b9201bb027f8276200770fc10e5081bc433021c21021082a040b821dc1028e831e40245053783c08050438520d11010480a3c0a6e05b901c08330415b2003a82d3c169c0b56020906888166c0c2e055b816587722028f0d4100a34171e0b4a1c0082e7c173c0b8e055a82c3c18041b020b810240831043c7208210df08018413c20ee102c34171e3f6a060f02c086e0409020c41048e81b84000e05c7054c811ec0c0f1a1d00b14173e05020c3902e7811ec0c0e05cb02f78171c0db605d682e5c1e04050219d902e58074c0b8e05db036d8177a17e71c0902d741b6e12f21c1c84e9c025c33020d41022882bce338209c105684262e33c2057e854dc7b6413c1053783c080504003a1b35029b833020737039b03c0408ee3c3a091905b5c2b540239039b801a87e043c3902bf84a0815041a821cd10708878a43a51009b8f9083f0401360b310d00868c43d5104db8f9086804395204da80cdc15e41e01026b8d908350404d5096b833682382074703a3077c4083e064209a100d081f32069709a50d004092e1ae2037386a08748205bf1a1d06208387208470141030081874064a1c01066081b840845041b8cbc83f54083501ff854c8687207471ec1050e40ace06721cc880ddc1ba435d204e90e388699401d1034f81a787702054f0505048283014043902bb8cbc83c02061702810300839e43f4a0f010e0082844182202108165c7c840642023302c482a240ce219890165408ce06420233018580aec3e420fc10fb0812c401621e89063880a9c059601ba8185c7c841f82032104d080c2c3ec204b10f44831c4054e02cb0159408ce3e420321004483a2405120e710344808ca05971f21019080b2c3e420321011986c2416120309070480e8c03fe02df0e8080dcc1f8208a10de08092c0d2202d101a587b041b221a7101f087c24383902338f9083f0406420233010787c840642037105f8825ac3b12041c84b5c25ac0d2205410d8883504080208a10f0883ec41fc21dc102e0801fc37821a89054083f343841096b87e0825ac033602bf06a080644330205410728801fc12821bc1049080d041a42039a815fc3f043a4208a1000086f0410a2007f02e883f8410621ec10200809840ca20911001886cc4057d019b87e080e4c1a8208a10de08740400fe0fe104188100404c20911001886cc43b220a8084b5c089407221dc102e887b040a0a0c1d020e427de0b420f548007c3f04103a08510eec8003c37810aa78f608141207e70e0106184096e0af2000080a7c3c0413c2014f004042afe35e21fb101688744412820bd104a8808c2065f09f90de04099e1a42026680d5c06ac1fc10ac3800e87fb2126f0f1101f44042e3d8201f0806bc050439c20fed02d242c9e1a820401025083f8402dd0a9f82f08278201e702810300802043c72082107808700401e501b7848080da41c5100cf82408033a173f0b9f07e0420be396a0cc085cfc78540001006b8ce082704130201c1003542d5e1c420b5704ac874241a121d150f048182435420b9e85abc3f041c420b57025681f04169a1ea5035286a940d420b9e85abc3f041c420b5702a687b540c6a034d0e5681e640a2a039900668188419aa1e21067682a84105e01b705ac420be174a082f0dc682a7c0a26069b059342a7e3e1a088d005181f843bd20c41058d82a7a0a2704a106a081bc4004a1de9028942c9e164e0039006b42c9e03060b2685abc388416ae0039008583564126e06e48085c388402160009056186db202170e21008587fc41eda0c1700db838b202170e210085875b4005a09ed05cf4042e06420e21008580cbc3d42075106f4804543ce2))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xfa5062a875541aaa1b5506a08100411420fe10de0804fc1c421c39034380054160202468343c050403ce0cc10ce682e7403990247871080054048e007e809fc04fc3f2900ff8d2683302027f0141022a8079c11b60cc083fdc1e0405020601071081104070207fb02c086e0406761c010240831041b02039d02d482b040fa200410d20823941992013f0e34803fc0d0d01e780a08079c1caa1b2500b08179a01ff08bb00f381d2e07120e54845dc050419821d9d0120839520da7078101c081b4c1175068783c082a64343a091d06ce81204110205810f32816740702068706644220e1106087f843f81d2c0cd2004106c0874e417020ba902408168418820c110f328730410420d390df083874058203a904f08024c01fe07c70f4a80bfa01ff0141030087004009200ff038b8330201ff1c95007f868420e2f04330d4a80bfe016601fe81d1c1d240745037b8cce80fda113f09e10459c078437c20481062087304116508bb82c086ca409020c110e40822ea0b7f086f0e204184e133a019d0309420fe1f821e110400820fa1167084104594220e1c4208830020836043a720b810f80812040b420c4104408160416721cc1041083b14128a0d610f4e834e437c202c1064082784047205bf05f287da402ca00930db880da43ed2089f01f283c540b3e06f900e887d24090a07bf01bd80bfa0b7f1f210190838840b7e03150d8482c243af2030906bc874543c120e09068a819c40b9d05bf82df81c5c1c4200ae85b5c05040c020a99048c87874046a0b6a8057c02bc02c905bf804986dc43bd21f210190816fc011203710222821140a2a0bf1048a8214a0b7f032102df809dc19aa020300ab83a74071e069100e580f92040706010024870043bc2031904538685204ef1f2107e080c8404ee01a10ee6802c4356203af0cc0802841a8203410d908748435820ca1034e800040e921d190eb8870841e520202813bc0c840c0202770024870041472025304b881f8a04ef03210fa48332402ae0d190ea28258404ee028704b880d0c04a602b706a081124358202a70d4e83e841f821f1d000087f640e9201c08153c38843fc21dc102e887b04054d08a7814080504153200490f228229c16d61e1c8429c107410a6197900784214e1f821f4900ab8346412c20277000082a9c0a321a1102f88214c0d210aa78ee086c14154e05d08429c6c4408021e1104294072e0642014102f88094434220f69028c838c43b8201e70cc0833041a820a6500e5402be1c420c15020a81a940c421bf10ef4838840ade05410d8883504080204a107f0877040b8200af0ff082a720adf069104a0809440add07178db88024c048f0e2104bc82a72110702810710819a4348201c50441823920407060d0d004220e34121be50322803c43b62037b07b48220c3bd207e383ad815bc0fc5037b819082f9406d21f6901f2812141ea2037900178310437c200d501608055c13c209610219870e43a3a02df0278831340ade09c104b887f8406f6020307a08091a0f27079303c440b7e1f82071302e0866041a821d21045087524000208670de04041e0f0206010020836043a720b810240816841882058102e682ce43cca0821076286f840582031904f087784053a1c9d0e008012408661f49073480e040b2a044100e64209e10861d688411c1e043b0207d9002a87e5210b71a490664420fe0002085383a48746202a7028100a98165c18820b81003786c043db209e1023c870440b420c11064e81044013a0cc882cbc180437c206e102cb4219e0bf2084f865a827e210df078103ec809a20adf014103008388416d20de502b7821bc109d085786c483b94093a0cc88437c21bc0282060107108215c393202e507508739410ce1f8903df80d6210af08570429820fc3f120dd903df8216a10af028103008388410ae078100a08208c104d04878000826a4003d08238190805041c42082302434211e113a000a8411c0c8410461b410250831440a520d410f6080984377219810fd8804a40b821e51042381efc020d08238190829941aa205c10cc0817441a821ec10e68813440ef21e0103df8208a0f2f1a4902ca83e920f7f0ba503c94201e0f020281030081f4c07021fe9022083c0434820f39066482784100d0a9f854f8332201670ba90059830440c5203a9012441f4e05020601002086c040d820669078087b64068a09e1066481f3e17c2009c8059c05041b020ba9024083044398203a90660868a4049100f38480814020da70781069482aa4075204810440830440b021cc1064082ea4070206d30fc08010205f70281004080bec01e509f78360829341572004103aa827dc3a7107df856c811040b2a1b0100e683604090205cc83adc7c841f820e21075887214034a1ea5075281a94354a06a100ac82a94054a1ca503ad86d640fbe00b303e780c840fa6032103df835443ca21b410250814841a8204010cc082c843b821bc10f8487c720ea71fd900e741d1e190a1a81024241e4e0642079302e1c7c841f82032102e181d1c0ea501cf8f8486f020e8f032103a380c84039e0796822fc3ae4342106cf87e0838841e3a0c048389c06a43fb2073a8137c1e040282004106c0874e41702048102d0831040b021cc107aa81c7437c2038106608278415860754839dc05bc378101cf80e781cec05020141030083e2404de071307e280a6439320099003481b3c1e02006f0d1c831040582045f001080b7c0e020461038b822620e270713029383c340d75052780a0818040a4e070b0037831041b8a02c100b181bfc0041052783c080a040c020f010293802041b7207e10508812040b420c41060883604158200b9010886c0400820a41001081b041db20381039181f6437b202db0e0087784067205b2816dc05040c020d9902cc801520c271ca90f02405be064208a1059083504080219810290805ba0e270281038983c0401020481048e807fa0e2707130309801ba0e270069038980b7e15321b01016f82e020c270c41070e807fa0c97036904a0409be32f2) (ReplayFast.packedGroup 6 0xee1036080e043fd20061058c83fa4088e1ec901218170208370eb9005581e040282062d02f881d14072a08950d9282da41f520e55036a80754164a03868055c0504149a025d0d26802aa11df028103008054c13c208770cf0815fc34720235018c873540f3f078105b5871740e2a031c8479c0e3c0a9d039b85b580e6c063908838140830e40af2006901408180411060f39049c81ce40272004106c0874e417021f0105d4812040b420c4104408304410f21cc1041083b14373a0d610d6280b04190203a90e00823cc0c02079f02c98332417620c490059800dc39a9006b84d08773400d60d8c843fc3cd415ca1f6902b7c1cbc0add079f871083f920e570d55039586d5211e70e21047982ec40f3e1cd48375c7da40add023f8f9080c84062a1b090584875e41af20e09011f41e7e0f3e06ea8441c220c10fe08ef020d810cc33921be504e48212c0b921e35060c867a43bd21db10140814bc3482004106c082e0409020c41041086f840e75052f8140805040c020a9902978242c13c201e1023c86f843822048102d08310418221b39004082ce43d321e6504a287a741702041103f98010436020cc9013480514399203390332816cc0475052f8300820840a5e048100f082b04153d084b8d0483da401e206450ef4876c40502084b04818690400820d8105c081204188208210df08237c13c1090380ab83104170200410334800bc19d21b690d4083ea4120603d1039780e5210970961048141cee121609e08481c3e74120600a501dc81cea086701c50cbc801041b020b810240831043cca02c102198055a12170281046f801040cd21a4100e28051433921be50485827240c02084b0ef08700412c207690db483ea41205084b83b486da41f52084b04b08240a10970141030082a64380205e1066482b043342048102d082ce4128a1e9d011dc0c6404761cd4846fc0a040c020d810e9c82e04090205a1062082ce43cca09450f4e80b0408661c0100ab877843c8a1979018c82dac39a9041b83c080a0402820e21060a81054074a06a50f048188437e209650faa8769411ca01c50020836043a720b8102408168418820581059c838e410f21cc1041083d54128a0d610f4e86b141a721be105d88278404720a9d0ec48106c07020a4d01d8818b43c8a0c5503aa824940e89041b8ef483f040282060107108106c3f4a1d810e1c87004002a0961062a8237c02060cc1000082994173a027100b78212c37820b6906808317410f5041b8140818041c42196507d48106c0cca1de1018c800dc3c8a0b6b07f2400de07621fb90d2681d12083706010e008258405bd08ef83c08388409e20063047d823bc08820f25020d800dc13c208c7020a878240c421bf102b5838843bd20b270ec482a72118f06010463819a400821d3905c08168418820ec506b080b040d0e07fb0024865e43802049501ff41fee0f021f49066486c7414aa1f3501d880ffa118f0601046381fec121d0b278300838840cd2004106c0874e43e02048102d08220404aa06390762835841a720c810cd482c9c002a1f95051c81254119e00ca8593c18041c421de10e0082c9c11ce08fe8593c388411ca0b2701894106e123a0e1d0240831040b02008105c081fdc008103ff81ff8106c0c020a990e0081fec009206690020874e417021f0102d08310411020ec50f4e86b141a7202c10cd487d2419920e690e348079c08ba0d950d084106e0c0206650ef08231c0cd2004106c082e043e02048106208220410ba087902928055c1902041b0d8a8017417aa1c408467c0a040c0208e7033287784118e06690020836043a720b8102408168418820b3904a287a74063208cf00498055c36e21e450cbc82dac1ed21be503228072416021a0900788112c1051091381e880f8211cf0e2103fd819a400821d3905c087c040b420c41044083b141ac20d39070e832040d0e03130472423be15321b0106c0874e417021f01024081684188208810f6282ce43d320e39012a821e40a4a1e65031c83b14373a0d610d62834e437c20e1d016083204335209e1011c823bc01261b7104738244c343a078100a081804380207fb0024827540cd21cc50fa486c741cd2071507888188c03ce0e550660839041fda08e28311c01740c8108e783c0805040c020a9905b481254380209610024833243a8a0b550fce8239c0cd21f490d8e868741caa01e703114239e11ce0141037581bea120702df07ce41bae038a06ea8477c05040c020e21060a81054074a06a50f048188437e208ef0ed282394038a090307108232c0627078100a081804380207fb0189423be174a08ef00ad8231c0ff508ef83008388416d204950e008258411de0669059381324153a010f0d8a869543b1202df0e1c82c040029010f822a87952164f0141062a8237c149a0cc10d8a82c9a11df078100a082a6411de1b0106c0874e417021f010240816841882088102c0821e40a4a1e6506b0838743352038102ca811543caa04c900e28315411be0cc10e7081e7409a908e780248239c021e1b010e9c819ec0f02014106c0874e43e02048102d0822040b021b9d0cd480e040b2a01e7066087674164f1ce1072a4239e028201c50020874e43e0205a10440835841a720c81047341fee0f020601071081fec36020d810e9c82e043e02048102d0831041102058102e687b1404aa05250f32820841d8a0d61069c8387405820c810cd480e04380209610593804fc00920687066482e940b2a1d450461807143aaa1f4906aa86d541a320d41020086b04114208d2809fc3884082a1bf1009f4234e01261b71017b804fc3c2a0ba10da8877a4107d0b27819083884134201a1060a8024c0d0e1b7105d2870141fc204010daa87552027f1f21019083884027e1b090584875e43a2a1e09034382e943bd21d5502cf835541a82017a809fc0c8402820e21009f8188400920093034386dc4174a059500f3833041d3a0a650ef4875541aaa0b270daa404fe02820e21009f8234c0d0f0a990d0e8024a027f0e2105d2816541186)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x91782408002a060f0781014086dc4060e00410d8086764122e0461022083c040fc20843862086e041086038080f1c6f0434a2039481e9c1804013a03d2848bc245c056601e3013982a6c029e078101408180407061ed90ff48054c10ee09e1011a8078408f2048102d0816041eba0381011987e043869014f814081c043872014e8139c14e40f020281013980e0c068a1fe90477812040b02008101c087e04051e0c410df086774058207d28139c0a040e020d49013983c0207070781014083c0401020db90240816843cb201310eb48275404d108ef8d6e82b0411dd01e383c081b0403c61fe901c180e0433aa0581049886ca4090205a10608872040b52043505948050411b60cc100ea81d2a03c70781014083c0401020db903f086f141422048102d08310411020c110e408078415820131005c81f143702002f038c808440702086f0dec815cc03c609e082b9c15cc0c0102b38140818040566087f008183c0401020db90508812040b420c1100f082b040f8a021104f0815ce3bc2092302b940ace05020141030082a64056603450f6c814340b16030b066482b043342048102d082ce43d321c55038e83c4401221fed053c809e40cca1c7882c5c05040c020a9904f08054c03c20665024082ce40b1502b383c080a0415320f010040836e4378a048102d082204390201e10d6e82b04178a0131005c819540f8a08cd038c83c44056609e10e1c8778404d21bd904118236c38f102b38300814e40f9e0707015983322122f1de9048b80bec073605390413820ea10ff0601020f801bc07060c4105f082b743fd9041f814083c0401020db90240816840dba0ac103e28107a104f0281075c8209c0d82087f005583c0400de0c410315402ae0f020141004081f84378a04810620822040b520db1004a86e0437621ae101c082ec4164a00ab072a83ee4364a0744843fc1e040502060107ea8675410fe0f010040836e40fc20a1102408168418820c1102d48233435d21ddd0dc0800bc042203810e0082c94108e0e5502d28035c14b9087f83c0805040e021fe9003780e04188205810498817141bba06570240816840b521ae904238169414ba03d5006b83952108f0141054c8227401ae05dd072a4209e0f02028100a082a64104e07cf0d6e8327433ba09dd02408168418820881004082ce400ca0b0d0eea807743dba0edd078080c643ad202330ff487e0414d208468413c1e0405020141054c8209c068a1fe903158332418820ac10cd086e040baa1e4902408168407020b3904a287a74006a1f81053480c64108f055d008e8225402c208468413c0a041e020081024087964104d083b81408180410760f010040836e4090205a1036e86b74158207c5020f81f3c19921cc9033287fb2083f06010ff6819941db2041e841dc0a04068a1fe9041d801bc18820add0160815de0aee1fec841dc1e0406160cc9056080b0409020c4102c0820ea0617060105f081f3c3fda02dd06088737207370781014082a6c073609e100f086f8409020c4102c0802041e021fe9041dc20ec0701039b81408180404721ed90780802041b721bc50508812040b4208810608833743cb20ac1026e81f140e320211018c8248c1992015d01cd87134342a0827076c8700406160a390034821fc088e028b03cd823720517068105724111e088e079b0f8487704330205d106a087b0439a20e110d3880f8401ba03d10fae80a2c06f10447822387da43a3903078140818041b021d3905c087c04090205a10620822040b021ec50040878e416721e99071c86e2400ca087902928730438aa06390410839941eba0945038e83584193a075d0f4e86b1437c202c10640866a41e020839043182ec43bd2030700a98278410ee1a39011a80c640f3e023e8183c19e40a72030703e7833240c56071b075c808fe01da023f011140c1e060e091702bf80bee0612023f8e8a801a4047d057f87e08088c116200b10d4e801a40b0e00ed03ed8195c01ff062b051c8057401fd086383c0805040c02046106c48332410c60103076c815fc380202fb03cb8158c070206c105268157c1982026f056186d74123e1b25032040e1e3d5a038682afc035c362a0e54848fc05041982026f000e82d740712035c83cbc1e04028203190f2e827540f2e0595018e875743caa0cc106ae839540db2016102ae87fb210c7060102648218c0f9e009d0f2a827840cca1b15048f4088e17621de901118157c00d71a39038d8278411df07cf06644157e0c020319048b8157c02a609e1043b839e4046a079f0e26823bc06d2095c82afc0c840a7207cf0664875141dc2027102af801ac11de1f6901b480de204470307048b8040c0a720223066a8106c1235010380a983b6410ed0223833c814e41f8203210111826840342069d06c682604020609c100508000406820b61011b4088e11de1d3503008161c0fb61c010315805bc14720ee100ae86c643fd200ff003086974163219c1011140c1e0c021a39038d8158c13c20cc905f0805ba11df08ef033c814e40836030680b7c1e04070206c100b740c1e00d2030703e7818ac1d721cd483e7c1f3c0c01030783c0818040b0e07db0e00818ac14720ee100ae80c1c0ac6038100b7c29340c5a074500a082254364a084780ea83952060f0307007f86974108e19c104e081c04044600610d8c8797201ff014103cd87c243b82198102e8835043d821a7101f0817c403ee062d0532803fa060f0447018386f0411420d41037882a02060f1f090183877020f371bc1045081e6c02dd04478d2e86704060e05c082c3c1e04028206010360809c407021fe902c387fb40cca096107a282f840abe0cc907dc875140e361a4d066082994088e0323048383972088f084700b786f041b521d010ee24211e0cba09010d2e4241e0646065d0d2e83ea4120d032380b786f040646071301fb4161e0f020a99075c8195c0b0e062b077083fa410aa1a190cea8395409d200d7052e8211a0837078107e087b54049a0c19074e801a4071e0f690d0a8195c0836) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x69014b4128e369208bf062081f8437c20e1d0cee80b0412ee1b29060882ca401161a1d025140a5e064202970060820440d6a038f04a081a44084a1b41025083504136200b50ddc823c4087a00d101f940a4e0642004f06b880a4c00210a0b8f9083f04026e04ad075881ac4390a0b4d0f52825343f1a0ea50d5281a8402b20aa5050581294132d0a0b83e4826d41bca0a0b030781604370204810620824740dc20007054c867241f1204ae850dc2324383102878ff080a1a11d70a9904758047200e70781014086c04008207d3003941cde050207e10f9c8371437c219dd006a80b040b8a0737050d80a041872073903b141cde0c0206830664819943bc20737004e4181e188201ff870e812be343a014282c1c1ca40b61097783c080a040c1e0777044186c040fa609768505c26ac1415004f8f9080c8401820811058281ad40a92004e84bdc07040da70cb50de040cee1106033a8059c1f4c0701045f876c8117a0dbf0e110494835043d8219810628869840dbd093b8441824ea1157040107f0801ba0e8f0fc90183c220c060d007380e2825da105f01410d7082b8404920e610d4a820ba0b6f0fc10cc0820c41a8202610e9086b04006200010540820f40a3a0304839bc1ce413c104c787e0874841bf2000101fbc2f441df104438221869440c96039501fb8219c098e073705fc82a0208870443054083f0406421a5101ca8219c000219f10f14830c40b6e058f04b880eae34621ca88341c0efc347206568221c0c8408860da1034187c841b4203ab003940dee3fb2037a839bc7c841f82075b0e948122433f2003d0fee4131e3e421e2903ad874a409121fdc8349c7c843c0a061306e482a14384101d783a4815120eb70da90470416de06421a5106d4823841c220d410cc0815043b82099101ca4020e0106068102e8816dc134d09ab8ef4826aa07c708710708872a41c5109ab80a0826ac0f92031701f182364000e075b00eb40f8e0ffe03e284d5c6e14135607ff0349874d407c7099303ad41a4e1326075b034941ffe064209710dc2876c400d207ff01f186d643e3a04c70ff08770433020fe106a08100410e20e110652824440e6e04a5045281d1c13260883019d822ac00821b010ce4802cc0d820b69036987604190a07af047082404395107478e1082c6413821d25061481e8c0e8d07ff835c81ffc1fc204010488800443f9207c90fda86d6401820b050f8e41ffe3b821fe10f8e402ce0f020281005981ffc10060c410d80801040fc2097a8039c1614340104438f90819241c921a00819dc0c1c3b62093a84c5c262c0501093b8034824ec067604430e8a82d6400e60c188221c7c8406420443018a86c2416121d790184835e41c120d150338808240b921f5502e78160a088704430393877a4095d00738faa8110a0677033b0039807fc170104af83c080a04095e06070780802041b7207e10508812040b420c4106088360403c2091d0560804c40172065503e286e04042200410d80801cc0d82081f0493800bc0702086f0dec8146c1fba0a450fbc821941f52057304f081804083e072f075c80e54380203d1051c81e6a0a371f55012c87c9401f20e5d02b98146c10fe09e0828dc18041532057304f083ae438021a1d00108146c06720bd9040c415ce0ae61f950491828e41992079b00ae81a040aed01ff86208387403fe016282bbc244c00df1dc102e087c240e2509138cc0817441a821ec10450869c437821f090489412be05021f6901b4812bc1e02006f06208040c0a720577032b87de406f21f55038080e1c01f1057780378040c18820add0160815dc0fba1f550414415de1b1205768221c110c07661f210190815bc129607bf066a877a40f020281074e8181c1e02008103f08120418820d810dc080104360206c101c0800bc088206d50479830620c0f0a990037831041c3a060683b1c248c13c107bf8ef481efa042f071b0664415be16b20a1506f886d643ef21de902b740ece17ca1f6901f2820cc03a207bf8f9081efc0765093b8ce48191412761a090ef48085a0f270839078040a0e37ba0a850f024085e1ed202170141803c40f2502878f8480a1a042f08fb010b40f4e06aa0cc0810bc1e040502021702408360435ba0ac10d80811841e4a0441078081f8418821b8101c086fa401e21f21019086f940f1209c90db4833a41f3a03d304b081cbc0e26076302e0868043302054906a0812840a6208a1013986f0436821a51012880e5212770be50fb480da40b3e03e500e880a0412760c4103f081c941e02093f01418170c3ef1093b85c086c04127605c3041940c1e3e420fc105d280c1c3d6202850358872140f821ab10da8801a4032e1db10ce481e04050206010ef487c74071e072b02c38310437020b8100378010436020f010360802041b720a110242800bc0702048102d083044190a044103ec86f6403c20ac1005c81f14042200f30f92874941f520573015982f64072a09e1075c8369407a21c0102e0828e4068d058781408180417ba04cd03f081c943e72042d06e282b7437c219dd0160817140dc20ddd07808040c0cf2053902c38321401e61d25038d8158c19920be10e00828e410c61b010230812143e4a0fa901ca80f440f35086386c0874e43e02048102d0822040b020065043c814943982063906b081d74358a0c810cd48218c1762016e8079c0c841c4219c104e0824040b82198106a0811441c2200f3047086b441f521a510eaa8094a0b0f0601000d81c0436020d810e9c87c04090205a10440816041c721b89043c814943982063906b081d743352086305d88161c0fb600ff0e0040c1e06420307051a80a340ea2011505d0879c400d21db10322877a40a461f2101408235c0a8202d10d88815c41a821ec102008098436420cd10268878441fc2011102e08369433820d6d00ef8185409860f150499831040fc20f010081819e40d5505238fb483c5203bf03dd000d870e41a920f810019831043e720dc50df080fa403be09e08183c0c1c0a45027383bc801141a61) (ReplayFast.packedGroup 6 0x1f2107e0810ec1d6206b103e086ac436a207c9018b87f24122208ab0f8e410ee08760b930f0a872340e860ebd00b180d2c39420d410e9082d4c053d043b819082684034206bd0ec682604330200a106a080d0436421d210650810ec08a601250e8e42e4e17261d3502a58049407ca1d1d05bd42e4e1726054b8dc681dac1e7a0a1301a58030c0a95005f803083c020697034b0f9042d7e16be005f0f9083f0408d60b730012872343b1a06f5014b82e0a16e7032105b981b1a053f029f078a42dce06420b7304d0806841f321d8d0ef48050c06fe0a150df2801a4059605fe80a1c07bc36420d410cc081a7412f2098085b9c2dcc0dea1de900348050c0a3d0297814b80d220a3f027b079e8101e12f2028705478101c08a50143835c809ec00b60349079e825e406ce09410d2281ecc02861abd06208147c3c921ae102598259a02c7019104888350408021d210f088114a0aef01790fe2421fe0c960f3c80fbc07dc3b120367044d82094067a037880fbc1974067a0f3c8325c20ac3b12038f0cc08192c0d220d4100fb41e6e3e421ef9030681512083f1f21027c82be4043905738140827840b260f0106c4801820a3708e10244872a203ef07790d28807da005f09d10d9841d8e3ed20a2c8257c6a940d42000684cbc2da43c0903f3839c87872052f0f3d055e8282a165f0d490597424de1d5202ad0124420ae3b12006e805fc7624017d004f855e8013a1137089b034842c4e1f820541016886c441d220d410f608100406821d210e688384434e20fb10f488121c37820da90d2882a0433e2000105e8874441625048787e080f440d021f0901f083e34090d08db854c830a4060e1cd905008001c10420ee9037087c64090205a1062082204390200b9046686e0435c20b0b014781c6411b61c790415824da07bf0de501ef4153e03de1c208397c1cbc0a9d03df855580c1a06ef069d02414097e35ca02bd03bb83034081a080d000687fd438ea09b5012f41dde397a0f3d065e87cf4097a08bd005e826d40eed080783a48269400050777813a81dda04bf1f3d079e809d40e7a0776844fc7ed41852089e83bbc7ed4034e08b3845f822cc137e0777012f83104360200410cee803540582080680d3c2b2411b9004b8f908012c06410397820e81a6a079706010730809240d2a03ca8025c022416e20371074480a240d1203f680c7c1804367a0b3d0e004078e33020fe106a08100411421b1100f14108e067a07f28417c04d43c69084f8200874f2138f0a430509874841a821ca10cc08108416c209c681fbc18ac028e0c2902ac418ae0946041c8007c085c0839014783f782704028e1ac0810bc29ec094501a387a082b4212ef04690045c0c1c1275024b8d6083b041a821ec10cc0869840ea502bb8140838843a8a0f050664820e405750533865a80bda094704a3035c814cc0495075382e081d4c3b81024b82b2801a404960ba50dc28022c147a0505069e835043d8204010e9087344358208a1029e807c405a2093d042681fbc114a05590012816d40c02093300688310437c206e104bb86f0412c21c010ef08278403a206790103804f40345008b82da8022c1a8203290e5086604114a02170007867441a421ec101a083b04124207ef02ac824cc1882062a8007c3f04001e0000810bc2d843a3209c102ac824cc188207e10f9c83714058205c5010b4003e0502083903a48003c0ab20933052b831040c7a07e10df0809841e021e3d039c8278404721de10e1c81a0c16f21d4501fb4003e338207ef042881f341d820e3d031e877d43e121ec102008098406821a6104ce868f417ea1bc100078213a01171d210d6081fbc0ab20a5787e080a0412660c4103f087ce41b8a1be1016081714042e0001041c81d241e020305039c8751413c21de103414085e0502057905b083c04080a1a3900ae8085a04970df10688811a412761db48299c296c1be20d110299876d209470a1302da8128c00720a5b06f8811a4009d04a38251837c409f6046905218092c1b6904a383c083f0409460d410e50828f43842042103a48270416c205590000867443d820ec103158310437020a570499418ae0502060103f086f840dc209770de0825843e121c01060e8778402ba062b04f0425de14721df903418751405ed04a38e90813ec14850607848c814640f990a13850983f020c57062b039c83c02138f1dc104e38073a14870fc1052180d3e1f821ca10cc6832a41a821ec1013086b041142050500188030c069e000105b0810141e3a0f8d054086f04376a02f681a7c3f040e9209ff018287c24107a0c1d011e82a02097f09b5025f41d7e3e420321018a818ba009f1f2101908013c01120b71028a803041ae20d4104508030c3bd2075e80bbc7c24044a0c1c83afc1d7c02ed004f8f9080c841c42004f04ac80c5436120b090ebc874241af20d090e8a81424121201090f0481824354206710cc4811ec3bd2034f014986b940c0e04a300928702209470a9900da826d409450a138450824841a8203410e5083484148704210e108290a0c0f060700da826d4369208bf062081f8437c219dd01608284c12ed0607854c86824356a02e300518181c35c20ae1004583984105e02490e5a81a540b920b690211827643f520e5103d78063c03210293803480a4c336a00a304da836e40fc201b502d083104004a055b002540a4e05261cd9000383ba40dc205a1062081ba415d2059f02e7806d40ab6039681a7c38943e1a04d90156801a41bca034e8149c167c0b9e034f8317806d214270a130d0441d7e0ea6075e8027c3884141606a50310804da12371d4503414282e1f821b850505821a41daa078d0e1e830f43bd2091b0ff082c14009e005b003480d3c3641004f8f90803041ae2001106a08100436421e1101a5c108438420f2901a54246e12360d110027874d40525004f8f908013c1ae20011024883504080202610d9087844192201a70210839441e520376848dc0c841236005b0d90875041a8203410cc082d043682006901ef4246e1236))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb9e8073c2e94128d00878cc0802841a8203410d9083284010d056782b380282137708d103c34108e09de042280d5c7c8403560fc081efc7c841f821b7105d1806ae1d6206b10f8e87aa40356082a83e9c79641b02004103e9875a2128f05650ef48251a0c4f04d900038100e08060932846bc2da40b7901a780a0817c4118a0395066082da4362a08c90cde839520db701410d70826f409660cc10d26816e406b9057383c080a041a921c39032b827843d5a07390780877b40ae6061907f486e2407020481055c81b6a128f1b8504a3876c4034e08d704b983794094a0aab03134235e11ae097302528379407be09ba846bc0c84071a1b510f388385411ae0b2b02a083504364200e701ef87232034f0e9d075e81a743e3a01a7001f80f7c1e7909478db88251c0eb60a33055b81a743e3a0ebd061482e8c0c8604830d2e42ade02e60b2b04c980ebe09de0b3b80f5807bc162d075b83ad8220c167606bd0d5880eba16771f2107e082cec0b021b2902408304439020b29055b83ac40d621c8503e080d9c0dbe082b0259866040ba20d410f6087f4408a204a102688025c38821fd5004186704138201a28041c74941a920c8503d787d7401050ab7855b8061e09de01868441c1a74110503af855b80ebc330200a106a080d0436420ca101a5807bc14d60a3a855bc13bc06ce082b0cc0817441a821ec10fe88114409a20097055b41d6e36a208d7075e8150436220d41020086c843c22034b00f7829ac39190b3b844180e3c09de0b3b03c68061e084601870dc6429ae1bca033a8211c07bc06c50b3b8f9083f040642082b0125866040ba2083106a087b0404c208710fe881144131a008502508134400620097055b83ac40d621c85055280c1c026a1f250ce482cec3382042304e083214136e0f41062080d5c0cbe07e10160877e414a202bb00de8151216771d25059d87d7414d6075b024242cee167603948183c0c1c0f910b3b809a87c94339200830535c3214136e1c3906208164a0107032100f181de43682008302424164e050207e10df080b040dc209e102c9819e41e020a81041c836243d720a39053542ade174601ef007b80c1c171a058d04998310437c20ab70fe2870e413c20657033c81ce41d720825051c8244c07c7015d04fd4025e3e420fc106f2805e4012e06b10e4282a94090a0c85021181d6c3eba0779012b8234407c504238ce082704120200da804bc2e8c0c860577055bc1d3c104908838f8e83a741746076b00f783cf41bca088284a3c136411b20007041081b843e32021102408310411020c1106c08720437021ae105088251c156e0097021187c741746076b0259807bc167603770d2e4025e11ae1b1102598100416760fe1004b835b2084704ef01b38108a063f031f002042ade02820ab70d0a4108e3e420fc1021181b7c0d621c850147812cc16761c410e9287f5410e601b7064242ade051e04b3055b4108e174601ef007b8108c062e0b8c8211c108c13de1b6903a7833a2128f032104c480ebc330204b306a082cec3882045106c687f5415e5074f871081cac10561d550cc083ea41a820395045080f4437820da901bd41d6e072a03d103ad4021e0a16034a8277c6c843a820d4101a086604168204ee83adc38441142075b004342d7e16be02d9026c82364000e1ae505008080410420ee9037080844090205a10620830441b021c8102d4830d4332a1b810d70828443b62032103a787c841f820947075881ac4390a07c10f5287e34356201590552826ac172d094781908251c3bd20a2f05d181ae4026e08bd0321810fc1e7a08fb03f9819740e5e0e5c809bc04dc0996036700f78142c0c6600f705b78236c0b1a0349049982e3211b708db037587de216df078100a0807d406da0b6f0f5e805ac128200bf05b48286a11b708db03758313216bf0b5f025280a8c3b6200c703bd87a940f321f990ef481ffc0d721f3d009b8132c0a1600f70dcc830a400d203670375875920fff01eb0f9e4031e07320f990ef4822f402d6006901c78226c1849077b819081dec134201a10d58877a41302198100508350406821b21065081a74069606b906f2805cc1105077b8ef481dec018e07ff001140d8e06c60d410e5086604384204ef04d28133a06c71b21025080d2c06c604ee8011c2e8c030f0b590fda8061a0dcf1d21069081b9c1a8203410cc082484004507ff835c86e14030e0de503ff810ec00df03770539410ee0676025f07ee415ee016a1bb902bd40cde19a204d102bd41ffe01ee0b6704414107e3e420fc105b083c743a32041f0f7c812ea030f0de50d0a82b24110708b3019d4197e33820ad08063c6d643f6a00c683bdc2e943e42077b035c81c843e8200c70d0086c8409520c010ea0835043d82040101a086ee433021c61049482c8416820de507e080a040642065f043487b541daa024d04c1830a40676088300c34031e1f8207c106f28031a0ef71f2107e080c84009e077b075881ac4390a07c100ac82a941bca07ff019b4189e146603068017c2dec0996050a8063c7c841f820eb1035887214018d0a738614869720547032103a8837a4022a038d0f0a86d4418b204590f38838543bd202a30712874d43b620a73035c800bc1656008a8151c0a8c0d720de503138016c087605e88151c379402be02a302f487ed408770565059580c1a005f0b2b04594057e12f20ebc85afc0c8416be015e8135c6c841802026b06a08100417a201910400800bc173d0b5f8f9083f0416be1b71021d81ae400de0eb10358872140f821ea50fc686ac436a200c780ac82a941355006f851d801bc19da1b8d0ef4807bc36421d4106a080d0433020b41074e801a409dd006f8190801bc018d04ef827780c8200df1de90321811d40dea076b02858016c06920f3d007b82e3408560bb90614801a40502006f0cc0820c41a82026104c6800c410fe1fc50e1c822ac1502058d0499831040fc21be1032b827841472073903c987ae21157067904f086f8418820317849981632050702830f90410ee3bd2) (ReplayFast.packedGroup 6 0x7d3018c819fc18820bdd03f0810b410fa0f01041c8000416c21d190f7c812ec37d20185018e821dc0cf20eb901f180be210ef0b6b043b419fe0f021b8105c082104051e067f001541f4e16721f39038c812041882088106c08078435ba0ac10dc086f1400e607d2851bc001c146e0821024083604008600408059c0a0418720579039c802cc000e060b041083ba40dc2048102d0831041b021c81009886e04136e05bf0015402ce3e420781034d812840a420b4106a081004068219810590820fc3a820d19079486804363200b3047580c64020e08430f9c402ce0f020f1904a287b74090205a104408160401021d39023c8668413ba00b28475c1e043c3a0919055c81464070207cd02c087f6409021bc10e408137412c208ea8503c7c841f820281050381f3c34ea0c2d05a381d5c188204cd03f087ce41b8a0add0160817140dc20f11000381a6c09420c510290814a4168204e706a087b040802026101a081bc4375a09290590804a43a820a03061c815e40002083f07948680436320a850dee8731407d6095d04d4878141c521a510277878a214070281030083c04007e0a0300818332417c21fec83e7c3f0405020141054c8174c18820bdd026681f840e4a1f3902168371415ba1be10cee803540582087d02e281b841bba07cf03ab8297c39b20a010003812640d3604a106288148416820d410f6081004068206f10dd6824a416421d410229871e403260f01041c8000416c21d19058c82f641a9208990672867c40dbe0a8080c9c7c8405020c3902bc820fc1e521a01067286c64150a1bdd0e6282f641a920899036f87814090e0192804bc1904012e0040852fc7c8405020a5f045981a6c0942052105a08350408020341037886eb416421d4100358278438721a390e4e83c04388205790e4083204107e0481044083ca40b021f010d00800ac00821b1903fb8203a00d70679039c87c4415020ce5032081b7c003608988459c1e040502060104cd822cc0cae09e1033281ce400fa1f1104fd83c0400d609f7032083f54390205630067422ce050205390ef0868e40d060f0100838018c12450a5f81408180414be08b303778195c13c20707033281ce406720d1d04fd83c0400d6056304318010400e60bbb056d8675412620e5502d0810d403a906ef87e080a040c021de10d1c870040d060f0100248248c0af20063000081bbc0e920726852fc0a0402820601054c8326409321fbd07de871e4023a069b03838297c0a421a39020083c040af2083e83e7c05040c020df506cc816640eae019a8383c1e0405020a7901f4827840e0e0b190d0c81ce40a1a0d450e8c86c0419920d1906c081f3c13ee00ce8393c34643a31019b87e080a0414be1d19058c81d2414f200010d1c8066a14bf0fc1068c82d8412320001029c820e40e0d052b82c086ca409020c110e4082ca40a550813854c810a43eb20f4d07ac8353406b20b470620838740dc200070d0e817ea06af09c10ce080d5c3e1207cc8031c018c0a561c81064081204110205810f808204a0a170ba303b58142a08cf0e21023381fc437e209150234801a414be072704ef807fc01e10467823382a1c086e0ea50d5886d44179600d28543c2a1c039104378190810dc0176050705998191213c70bcb0ce442cce1c420b3302838278c0c1d0b33871082ccc016e060f85e581052150f0e21000a8243417970bcb0507c283c150e060f051b811a405c60de5019d8207c03fe0927023d82f0c16bd0927819080a34124d081f8190826b403fe081e8171c09d405c501ff85dd807fc170102e38171807fc1495060f81998183c03fe1b8085e1c2f0c14150927849382f1a103f081f05e3407fe18820a9900ff4282e1416089b072e42f1e08d20b5e8505c11a414160bc702654116e1db20fd502cb814e400c104cb82658116c0942052105a083504080203410e50820043a82005a806dc7b0404c21c6106308036a00b7005b02294226e08d21f5505af40f2e3902084106408120418820881041080b04155203cb066441cae0d72004a836fc36a409df04870de04192e0b2a1cc883a7c0d9c0e9e064a81c7c20ac3b12038f0277866040ba20fe1041881b9c13e606df0395835043d820401013082bc41bf208710e688263409420c890450875240ca205050cd8827c400e20031044d802fc3e1a01f7001c82ebc17560de50dba42ebe1c420bae85d5c039c1bca04cb01a4407de0c9601f6844dc223411360bab023b8132c15ad089b8710830a40029047785af8039c09960476805fc3884150200bf044d81d6c050e064d05c686dd4014607e1026583104062e03488143c0a041c4209b50de682f341eca001507808132c0fc21da507f2831041615089b801c8226c050e033f026580d8c0a06041f07c841d6e0502060103ad87d943dca1b750db280dec0e261bc1022181d941e4a07ab05b480b7c33e20b6481bdc1a0416c900bf8f9083f04064200bf01bd86f043e120c090fc8808f40002039503de80294377a0ef90da082ef4340203bd02c1808720eb70fc10140838840eb6008b000a8259411f6006305a18659438720f250d8083604090200810f1c86e240d1e07130de08206c13f202df0ea2815e401520f01003082c643a31081b81908050416d2081b030c86d043b7a03d28347c18043bf209610fc887004072a1ead040d808c216870e21032582d0c174a1d5485a1c388409961da483adc38840c9a0b8d0d5e82d7c01ce034903ad869141686068f038982e9a0d1f0681041242d0e02821fc50e1c835240b260c410dc08210416860f81036c81a3c035a064e81bdc0ee406f500978640822043e01008b85af8039c13be008a8241c38843b4a08e506de82592174f04430de041d6e13be075b01da86e34391a1d8d04f981dac00b60ba68265c07ac0996005a8321c16bc37810ab78250831440a420d410f60810040de2092905908007c032608e083adc277c076a07c881ebc694407ad003f814081f843e720dc50df086774058205c5003583c02173f1ea90ee882f4433e2)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1350f1a803c404160559061583f0405021b71020e8271c049605b5035c83614027a0e6d05648189c09461e7d073e805e416f201d1055380dcc3b8205c1028c836943fb21bc10450869841642092106a087b04080203410e50828f40cfa05410494834840b6e1d4506c480c1416321a7d03a481014000206cf02bc815ec1e0205f106dc81f840b420c41005c81b6c172a0bd882dbc0a040c0205b700ae865e41db204050091820e413520f010349836e414220b6902d0830443bba021102e3416de19920ac10cd080b04090205a106208149439820821069c87924096605b702f88069c072a0b69000540dce3302037300f1416de0c021dc102e0814641b4a06db0d088002c3aba1c0080f1c66040ba20fe104188078c1a821ec10200809843eba08a10d38800c40dbe06128553c7c240d020aa70ee082d840b6d020b85dc830ac36e2020a80a3c76c4028d047b853d809ea093f0c07024f811ec17de021e824fc127c0e7e0c3302394127e3e42032104ac8127a18670b5f061942b8e15c60979065e409ee14a604a50609824b41a121ff1013d807bc080e0cbc8609c7c8406420c1304048022416e203710096811141ab20e890144839c40d1205eb05d2830bc05ae0b79052d805e417ee0c4103708001c0c5f062f01af40b5e05ae041d07e0825e43e120aa7054780cfc3b820b6104188000404c209a9018140b5e1f821bc10450824841a82034100c8802d40a820d21034880b5c0d720d85020e825e40b6a00d101b58003c000e040301054225e188209328617c77e40d4e0c2f0d28836a4128205410d8883a44112e0d41020080d043a4208a107f087a44186e0d85020e825e41626007f033b80afa185f0b790617805e4084e06b904cd818be36e2062a8617c1364000e06e1062082fda18270c1306178087c12b2062e810fc7c84043e027b05af8186a0c5f1f21019080c5436121d790338866240c5e02090e6c81364000e0d11077481b840ab60c268609c7c8406420c13060382d7c12b203150484818bc18450c138fb88301c34120bee8529c294c12b206590f168356408ea073f05af8304a14a70c0705298223c10121ff10eda817ac3f1209c386f287ed413860be28447c223c18150a538f9080c84062a1b090584875e41a120a528447c1cfc111e0ad705af4302e0f02028100a08302c0f460b5f060782e940d6507a38f9080c84093f03150d8482c243af20a538484819c40b9e01b48359c2d7c0d65030f8e1c82fdc188206e100038195a17df1f2105af82fba0b9f0de502e742f8e3f6a1f89019d4011e3ab2046906228011c17c60a03847b86dc40c2a0a0282b3c27043382056703e64280e0b6a0a030ef4871340d3604a10628814841a821ec1020080ca4394208a90e308683402561a150187404ae02561f208187c04641e820f350ce080c3c14a50a03814082ee4168e0c41026681f843e720dc5056e80b040b8a08290501830e4389a1f21034d812840a420b4106a081004068203290e50820043a821de9024f804ae3d120c710452804aa093f1de9024f8685411ba0f35004b4127e06d21a15046e83cd408a6095d024f81e8a04bf0bb904198204c04bd004f83008700410b61a490ef08245e122e0ac0842dc180412c21f090e0080f8402ba085a839bc01dc3b2903a380f7839b439220291025480e8c000500638d90812a418020d410f608100403221bb904948200412d60b9e84f1c6d640a2209e28039c1444179503338190800243fe2051505f8839c409e60333039540fae18520d4901f587a640172048102d087204052a04b30e204251e128e0b5e82a1c150c00820073003181cda01cf00e705af426de370209b68457c01a408d208af00278067a0a9f09c10ce08151435820ec106a087b04394204a902a742cbe15920c29008c8201c39420ca106a080d043fa200a107a080d5a100f04210e1082d841e520806808fc3f0413820aef008f8746216070ac9061640ede02ce1cbc81a5c114438c20d410f6087284095201ef01a54132e094a1db10dc2872f419ca1de90265801a4076e1f69058182ee410260b2e81dbc75643ed20b2f0581c026416050b2f8597868e4076e074f044c40ede1a9203b68597c0a040e9e089906a482cbc00661b890620812040fc20d810f748089c1e01025f8140818041fba1a5d012f82c2c0a5603970620812840a420bdd026681f840e4a1f3902168371415ba1be10cee80354058205c50370837741a820401045987284100206ef032b827840e0e0665039c80ce41e02003f02b18218c00e5081383c080a040282060104098025c13ea01f50f7a87dd4005a09ed0ecc80b241caa05a905868792433520a0d02408168418820881060886ce401021e9904108251437c21f0101068001c005600410e20819041a920c2500f98278404721de10d1c87274077e1c010780821bc3a8a096100a2813c41232051903cd407ce05020679029c81ce41d721f11032b83c0413f60a3902868057414f20da500f94025e0f02028103008025c0e9a1f2d0796867b40bea07f5053e81cb43eda0b0b0620810b41b8a1be1006a80b0410fa06e1000382dac0cf20539032b829e4145a0a3906d280ce41992015d00f9c07cc37821f09048981f3212470f71002042dae13c20b6b048c808e402ae0cc9028c825843a8a09230516813c40f37079b0de0807ce03e60b2083cdc3f0406421fd903e686604106200a106a08098406821b210e908341435821d4900188328408a609f9054081e6c04fa19f10d028075c00010097814081804140e00e50fb283dd40eea1c7d063e8243408fa0b470620813341b8a02c102e28332439b2069b0250831440a4204e706a087b0408021ca1037886604375a1e6d040082c84093e052b004b81e0402820a9901c082b640fbe1c4105ec86d9439020da50e3c812040f9a05dd02e687c24039a1bc10ec080ee4333a0b6503b281b7c13f10097855c8025c0d82048c8503c7c841f820281050382e64013201190059828dc0d3604a102908139c1a8204010e50831b41002) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5c50370832543bd2061503c080a040282052b042b81a0c007e0f010d1c81c6c13c20cc90f88803f400fa06410e4080df4041a048102d08304439820f5503ae82834110e0cc10d268395406ba0d7d03aa80e0410aa0b25022d4221e172a08868341c7c840af2073904f0808e438721de101ee81a0c3a8a03a306a0821c41c22051b03294221e0f02028100a0800fc1e021a39038d827840cae0887068e82f6400160fe901ea80e04149a0e54842bc0a0410ae0b9501f983c04347205a7032b40fce0f020579039c80fcc13c20381011c870e43bc21b1901ee81a0c3a8a03a306a0821c43952065281d1c72840a82080701d18091210af078101408050410ae0c39039c8278402ae1de1045381a0c07e60381032582b6438821c8101068120418221cc105068079c198103f3855c839a407e5085783c080a04007e0f01078a820e43472071b04f08195c19920679042b87f541a920ad901ee80e0437d205cf0403807bc05221b2100018350413a2057a82e7c7284331a0d410f608194c13a20336842bc1e040502014103008710407d200910e4080df4041a1f7d028683fa4090205a1060880e0400ca05250e6083d540eba0a0d052682ae419820e5500ea8215c1dca035d07be82d740ea90517819081294067605170eac81df400d21e8102e78280a17c70321028b866b4135a1f9907cc80a840aca033b0034825fc3ab21e81050a82f8c0b9f05cf05a34145e02820601028b83fd41f8a02990e4c83a840d421aa105074145e0f020141028b83eb412b206c90ce2819643d4a0d5903f480f1436fa0b7d0ef48204c174a092f03c7810fc36e21f3d0e4080df41902020d02408168411020c11004080194128a1b9d0f8082aa4141a00410d8083dc40ede0ea9049b8398407961d9d072a875f403a903cb86be80f2a0edf1f2107e080a0400d2076f0e2281a6c09420521029482d041a820401013080d04394200b50ddc81bc4375a08010590804a43a8204e707da875943ed2049f0d00803443df207330e8c800041a32083901f983c020edf076f01d7424be3d02092f0f9e4204e147e06a8828bc1e04028205170404827d403ea1a590fc6824243bd20813051f83d6210270ba5045e825e4081e081302b2801a402d603ae8409c75641caa0a0d06088083438820d490d4c801a406d20812828bc159406761d5902a18145c36e208f682a1c7c841c9a097f010482d1c188207e10df086774058205430e144145e0a2e097702cf837c20a2f051702cfc6e140b3d05cf862081f8437c219dd01608150a0b3f0b47062081f8437c219dd01608150c008f006900234150e0a560542824fc7c841e521c1500c2820fc0e6719f10540838040dbe02f2828bc145c370a097f0dac877a400d2025f00234283e3be204ca84bfc2e9412fd0bcb87c482f2a065f06010e0081a0c12c21d4501974165e06421c4d030a86d02110f02810300804e417c2088680abc0a0402ae0597045383c0212ff1f210190838840aca00690234825fc12b203150d8482c243af203090e84835e41a121d1502848242402121e090704818241a2a1aa103388283c3e1a088d04da877a40a2207328507c283c036a002501da877a4093d0a0f8252877a437220a0f02cf8173a12ff03210710825fc3d42075106f48785417421d4d0da8832b418b204590fa681054055e1c8d04da877a40a22014e84bfc0c841c42097f00588043435621e0d0fcc83e641c1a02a100b8806241b5a1c89060a8084c136a1de90288803aa12ff097f0457822dc179e0e2100538019a116f0e2100668029c0c4108af871083a94014e06a484bfc1294004a03b50ef4814441a22051704bf81a5c115d00a783c18029c116e0c0d0206829d4101a1ff50e3a8086c361a1de90039422de3bd208b7057d811fc17f60beb038f80f1c0f320511013182f2c1ed103c781e387a94354a09e3024582d7a0f071b5903ac80d243eb20e2d035483d6406b21e4d06a682d64136a1de903c1811cc177e08330447800e41bca044f019d42efe36e20bbf035c8379406760833001c8223a0f07000703708310437020833044781e0a052709b50fc4833220e671f210190811a40e6603150d8482c243af20d790704834540ce2198900da80ed41a2202928507c00e4141e1a0880a7c053c0aad09e3801c8278a01d703210cd6826b4142a1be50234803ac007203b5050787632029f003901da8191417961c8c82fdc07bc08a6069c85f1c011c17c5031b818d81a6a142f0f41008f4004e06420d01000981f340552057d0da040fae32fa08e48017c38841539050b8ed88142a04f71db101bb4127e093e027a85bdc12f412f20b7b001783794145a00f703a781cb407d6097c81d7c1e0402821db101d7827d403ea036d00be83a640dea09b5045e82dec005e1fb5016482b241bca0a170634816a43c920481062082084000e05fa850bc0a04105600f70cc0817443b320d410f608734409a21e19050b8053c188207e103b580714184a0f0103a78262c133e1a9883b5c01043a7205a106b086b140762062d076c81d12029f0b81042086c0400820f7100e2830940e9e02f30d4c83524029e0f81033c871941c0103af85d181ae4075e0475079e81dac128e002f059d803dc3e1a00a302c682e34112e07e081d7c26d4128e1f3d001780ebc01ee0fb50dcc83794087e1c8104208320409020c4104408020410421be10f808001c360200410eb281d3c138a1c39041b8195a15c70781014080dd43aea0d7502ba874b432ea092d0684805d415c60039032d879d4136a0de5019386ae41b021f0102408220439820c81028187ed409661db1065e82ffa15c70ae30f3a826d4064e0a52824fc2234093d07b78f9080c841c420809004482dc406e204450004821143fe20d5907f881fc437e203f10ef883a2405120e71034481edc08f60df10279817ac076a00390eda80ccc1bca072b049d830a408cd0333826c80ccc13bd047b823d800e404161db5053d8270a08bf045f04fd430ae05020cc905608120401021e39002f4082e094a) (ReplayFast.packedGroup 6 0xf41057e82bca0d070bb9034141e1e004a1fb50e4641a0e050203950f4087ed415061c8d02c086e0409020c4100f081f840d060f010d1c827840cf207868341c1a0c0c29066381908198c335a00b10d5883e6412fe0a150ef480d7c36e2020f034e8028403b608068331c198c07de0953061d82b3c1be21de902888012a159f097f056782bfc0f050c3b8f90865c412fe075884a9c7c84050a097f0dac4198e3bd206630404869643f1a08bd04a94198e3e420fc10331865c401c21f61061d82e2a0cc71f2107e08198c050a0eb103588287c06be00250f5480c6c07bd066381af86dc400960ba3034d812841a8206628025c0c841ce2004a8491c07ac09cf04e7034d41dbe12b206590f5281e641ab21f99062c825fc00d206a903c7c7ed4087f047502f187cf210af078100a08215c12b206c90ce2819643d4a079906ac87e6418b2097f003481aa43bd21b85021f81e3c3902037d064086dc43e7a048102d082204010209450f808178c0ede0923023a4215e3e420321042b83934062a1b090584875e406120d790e8a824241c120d1502c482a240ce2198904bf801a40412033b0eac87a04383a099b0db8877a40a860025031d4150e036a05430ee482bcc1382045106a080ca439420132831dc1b4c3b920b47062081f8437c206e1031d8350411421c29030082fcc02f6084d04b087c2408021c01017e8778413c21c09033c81ce407a203e301f0418ee1f8202810ddc870a417e61a61049087b04068209290690818ec38721a3904ec83c0409ee025a831dc3f04050209e10e04819e40e720e010780827440c750bf3818782fcc3781030f851c87f64061e065704ec808e434a21d2901978213c033906d387e082bcc338209c102288718417ea0d410f6080d04394219810ce8869843bea1d1903e682d843f9a1f09000081b4c00f5033b8ef480cec094a00250609804d413361c1d0db88092c126609d30ee4424ce12660d410e5087cc4147a19810384817043b8207530d308248438521ec101a0823f41a421a05052b873f43f9a1d188499c228438520933062081d4c0ba21ec1026882fcc02f71bc100bd828e40cad033b819d806d210af085701f7877a400d200470537825fc16ed00478023813cc3b6a097706f84011e12fe0a1503ac86d640bd20b5901a48029c3ab21e810023823dc36e20833012f8037a07df080904bf83d6210af0ba5042b80fbc06ee08090d2c87e3407320f99022c87664117a0b0104bc801a4081e05678565804ec0f75037787e0877a400d203770f6a809340a2a0cd5067686e340676069b062887b0438c2098281bbc3f040642037704d08262401621ab106c68266c0d3a1b710107866041382056706a082d843a42045105778000206ef1f2101bb865c417420747034d87a0409420d410d4e80ca439420979009540dde3e42032101bb8022416e203710422824541d120289073881a24083a0979025140dde3e42062b01bb86d441ada1c8d00af80cec008e1d59075e819fc188219c104e081f843e72042d018c8105c1a8203290e50866043a32080703e683ca40c0e1fcd0452867440c1a007703f54105e3fa20451020b83d040cbe03a102bc87f5412021c41000d80f720c0f0fc101408346416c20001020b820e41a820f010cc081ce40c0d03778f9086e1413361b7101bb80564154a1d25018382b2c1382069b0250835040652013384528708206ef03770d2e82e3406761d5900998281a06ef0acb009d80ddc0f7501cf8306875c200271fd1067e8683418c20d410f608100404c219810e308148414c207cd00098073a01b719d1006d813f207df04a50f9083f0400d2002501f7865c401c21f61005882e84123503ef8ef480fbc10121f8d01cc83e6408b205e3045e40fbe3e42032102cf80fbc01120b7101b88211417e20915074480a241ce20689031740fbe0642062b007383114388a03ef04c486ac41b1a069d04bc8083c0142034101a58131c1942011e81f7c0c8406de0751008a86d441ada0ebd04bc827043382034b026380fbc3942198d06a087b043fa20cd1026883d04137603a081f7c201c023e01ef07a080fbc1801036f8f9081a6c09420c51029082d041a821ec1020080d04394201910cc0823f41d8208010ea080dbc154a1d250f8e81a5c12f201350d02827040fde19c10e8c87f340f99036f82f1807bc34ba099b0db880dba0b3f0515066a833b4171d085785dc8215c0c6a051501cc8335419da006902cf877a4171d059f8dc680cec3ab2059e85c7c009401ce0b8e842bc7c841f820857014283ac40d621c8500d287e3435621b5105528145c00d207c903158009401ce1d59062281a6c168e04a10628877a418820d410f608044c0de208a90494876e4026a096d0e54867243e4a07af0642870e40b250857842b8202434b20f99022c822f400d205e305f181bd210af0321042b80f34335a09a100d0802c400d21de902fd82f8c3b1905fb84cd86dc40d3a07cd02638660401420d4101a086c84194205fa842bc7c841f820517042b8251c02cf1971007087d8412371de9041fc2e2c12f21a9c84a3c00fc3b6a00690ef4818ac13361b71079e810ac128e1d59034d82d1c09420c510290814a418820d410f608100404c207e10df087284377206f10dd68287410020b2100948139c0b1a083f05b087464104a09a5024f812ea107f1f2107e080a040002083f041c81d241e520f01025d81ce437ba09e1011c8778412360ef88315c06043d020946801fc77a43b621f210190800fc01120b7101b883a2405120e710344818aa007f003f0499831040fc207250df080b040dc201670441800943ab2069b0295812840a420b4106a081004068203d90e508064410021d4101cf807bc1cba04210e10813ac0ae6009b032e4131e3a42080106a08100439420c0100f78201a08170fc10e908102c098d003f80b38237210af0321051a81d441bd2011505d0879c40efa1c8d00348009401ce1d590f408266c168e0ebd0db8831040fc207250f9c810b41b8a1be1006a80b0410fa)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x69007b822fc10560922807bc2b2408f9082b8115820ac01ee198102e882434071e0d410f60811f411a21cd10668813440ece1f2107b882d940e9e02f304d38046c1c01022b8eac808ac012d08bf8d72822fc029602928229c0af4144e1fb5022986dd2106702810300820cc1d6a0ecd02b6865b43c9a013b0ec481cf202771b850034804ec0e1a0c29021f871d403f60de5039e82a8a087f0025021f404ee02760acb023781eec0e79083380348093c36e20833008b838940202018105b1800943ed203690215801bc0ace0b668215c10ac136a076f0003820840dc2021102408310418220d810dc08284412c607f301bc42d8e35ca0b630252826d413ae1af506e681ddc113e0ac9059742d8e08a602ad05b18223412f50117808b82234136a00a303f08310437021b85021f82a0c1e7a022f0491808ac17190117808b86e14087e094706f287ed413ae01c700734251e1e7a0923035c8039c0d3604a10628814840a520d410f608100404c21bb9037886eb4125208010590804a404560b6705c68251c0aee0825024381b7c093e1bc1025d869440505043f8252811bc087d0117826c82364000e0821077481b843e3202110240816841882088106088360439020c350dc086b8414220a93018fc129413350a93825982a0c15261c41032081afc063e058c8419c20cc022e0adf026c8236435ca020105008001c104206e102408310439021b810d7081b2c069200a7017742b7e15be034906f2811ca15bf0473056f4093e049e04a504cd8178c1fb9047382398275a13371b850229c11bc137d024f81278114c1fba099b0fda83cf213370f3d06f28266c1852027b0d2e4114e370a056501ab8029c06920de50eac81a6c0942052105a083504080203410e50820043a820979022981ae40e0604730515810a206af097901ab83894011a04d9045181ae4124508a384518039c1515035781ab80d7c16ce035f009d82b2c013e0703058b41f9e0f02028100a08388413ea036d040687dd43ada0e9907ac801a40fce06f504da87ed41bca096f05bf810bc13ad07e783f3822f208df00630034811bc041f069d00c5c25e40316020e81abc001c06ae0aaa8031c0c840ea20de9008a80e34029a1f4d0f3881df41c2a0063055d83af412f207d68031c389402f20f1501ee83af400d2090104bc8018c03de1b210254835043d8205410494809141cda08e08031c018c013e01630e50866341a821ec10e908384409a20b9f04b581b0a15770069055d8028c13ae0007075e81b843e320979001280aac188208810eac86e0435c20a8305eb426fe004a043e8591c2234014607e10591826fa087f043f07cc81164117a1de90097410fe0642043f03a8837a4022a014d0fa6879c40efa0d6d061480bac00d204da8175c1ae415061b810ef4831040fc206e100518001c13ae0ebd00bc825e41e2a03dd01758201a09b7022f007383af43ab209790ef4828ac02f20f1501ee80bac100e01ef0e4880a44364204a9026d835043d8205410494809141cda07ae8175c7284331a0d410f60821c41c220cd1026880eac11a202ea8515c275c14560b46821fc0c84087e008f04db8268403421de9003481a7412f207cd00c5c660401420d4101a086c843a420ca100c5426de136e006902f180af2136f1de90034826dc3e1a088d005181f8418821ae1025982d1c0bc61a5c84dbc039c136e05e3024b869740cba0c2900bc800fa136f04d9046c8001c092e06e102f183104136e065c8047c1ae4011e0a7306148363214e7006902f1829ca011f0a8302c086e0409020c4100f082b040fc206e1004786dc43bd20ba3034e8201c19420341003480284041d0ba385d181e3c01450ba385d181e3e124602bc85d1c001c13ae017900348178c0cba049705d1410fe344a1de9039e804ba075708e101d5874a20b2f0c4100cdc13340fc2042d06e28066a12f700a301a481bd412f609be859bc38843f5a1e2d053a803d40dca0f0d0e06801a412fe06a9059b8165c1bca043e85edc25fc17b5059782cb80b6411b202010500825fc0d52078f03194165e0aca006902cb82acc0edd059784da810fa0faf07d702cb42d8e16c609d68135c1e040dfa0595013580d720b2f0ac902cb4030e3a6a00c3000b8284a042f1f2101908022416e2037105f883a2405120e7103448085a165f011904e086704165e01cf007b80e8400260f408231c08ac03d60a1300618118a06af0b230370425ee01460b2303f0409ae003a038080c7c31040dc2018e8043c388412fe1da4802fc0a041dd2021102d08304400320a11002f412fe04ea04be8285c0c8436e2050b051382684034200690f408021c0e21050b834e87a040a1500638031809aa13af056503b74200e0b021b810d948200c09020c410608834a40dc20b2904eb42bce1f8209c10ce082bcc08a21c6105fa835043d8203410e508660433a21a610efa8030c3a3207cd05b087c243f9a097b00004073e3e42045105fa83504068203290e50866043bea009f0e8c81f3415f21fcd00e782292045719c104e0803dc002e0013011583d0439420ca106a080d0401420356800bc1984116a00c3026f8698414c21ec101308718418c20f41000b4027e08421c21004f83ca416c20f21000142f2e094a0bca83b7c215c0d72076f0331818d40f1a1d15028a80e6419aa0ced0034825fc16b21de901af86dc41d3a04e700c34198e3e42032100348198c1c9a03150d8482c243af2030906bc824241c120d1504bf808243bd2035f0db887074061e0025034540c3e0c020a130e1482a0c0b021b8103698120418821dc900f081b84061e1bc104b087c2438021de104f0819e40e7209fb0e04805740b5e03d1042680f84080202fc8331c0c840cc60a3503a8837a4022a038d05d086d4408b21e7103be86bf412fe05e90ef481e1c06be1f210db883af43f6a0a830e4681604370204c701a58120418820807056081f843942198d0f08835043d8204010d9087f441a0a008506688134412221b11013f819140576068306b68153c340a) (ReplayFast.packedGroup 6 0x2810573812b41aea0575068487fc4197a04928573c7c840642013b03c582b9c3612056505238275c1c4a0bb30252805e416b60973062081d7c09350ae7857387c841f82024f075881ac4155e09d707128228c163d013b84a6814241fe2045280b3c7c841f821ba100b34264e11da088d0d7a86e14159200ed04c9870a40b6a052d009d87db408a6002e809dc25e40bc6052d0fb6804ec06ae09da809dc0a040c020e210766830340eda056d0cb6804ea0a17078101408388436e2050b0256835d4125a0d090e5687fc41eda1e0d0656832f43bd20a27060f81a341382002703e58030a004f002702b34307e1852052d060f826d4063d0c1f860f80c7e14ee1e748285c15943bd20fc107108142c0a9a1ed50126818d4069a078d0e8a814540c420069074e828cc063e1b8d02cf80d2c045e0982818fc26d410ad050b8190838840a160a35014682e843a9a1b5100a6810541656031f0e4642cae136a0b2b042b4142e3e42032107108142c062a1b090584875e406121d0906bc814243c120e0900348707415e61dc90614808bc10ae01b50012870241f82062703b7805e413b204f70329826a41b5206430f60807c40b5e08a104908350406821bb906908187a0b5f1bc101e8816bc3772084d06a0810043a4202fd04954190e09a21a6103214194e150206f100f8835043d82065302c781344040d04f787e08234433e20681027b824a4033a1ec102008674434c21d3d000086f043fb21a510433413de1f8204f70e948000434a202668313c189c3851085786f28215a0a171f2107e08142c17361f2101908388413ce008905b880dc40bda084507f886fc417e20e890144839c40d120069020e86e14042e1db50012829ec0f6e1d59025187c3409b21e7d073e805e403a20b7903f7815641f8205b5045d83104058206e1064a8137c11a209a906d4814fc3d8201f10168820bc0002057905b0827440dbe08a106a0831b4147a057b017c86c140be2015d00788146408bd082f8e90820041a420d41020080d04016a1bb9051e86eb41ef209210068820ba09bf04df0cf881a04069e1d210ce8834841a821ec101a081bc41d820921000f40d3e1f82034f000082f440e9209ff01eb835043d820a3d07608036a11770fc10dc086ff410820bfd02ea879240c621ae104de80ff43bca08bb03338137c33e2068101d586f0411421a610590824841a821ec1020080d04394201910454824a41a421ca90000813dc17a206930002825b43a2103ab87e087f6434a203ab000082f4410ce084f030940eae3a4219d10400834841a821ec1020080d04394206f10cc0815041152092907608184c124207cd01d580bdc3ae219d9028c82fe43a8a0b190122839b401e20421068c8290c1992001f0cbc8017a1487078100a082b043342048102d087a64128a1c3504fe816e415720bd9066080e040bba01cc826fc3f04150204df0378807c41f620d410f60810043a420e110d60822840a0a0a430205877e43fb205330d2880bdc3ae2000103098751416321a7d02bc86764080a015d06154102e1f82053f0de0873c417a2074903498258408161d71006d82da43a8a0da5048b4199e11a209a906d4814fc3d820ec10333414fe1f8219d106688134434c20001006886f04040f09d101034199e1c421af100f887bb408da05d101688199c060a0f050fd4804d40a7d066787e082c640cce0a430000869f413a206df045083504016a1bb902bd803441d5a0e0105da874420dbf06df0de0867f43e12026102fe86c120ccf06010e90820041a420d41020080d04016a1bb9051e86eb41ef20921006886f0412c21f090333805dc040e1b05060e81f3401e2013507b88346402ba0da5001b878d410b60ac10cd0812040b420821076287004009e1f490d24837b41855085b81408216c1992082106c4812041e021e690fa4422ee01020db90508812040b420c11078c82b040fa200b90eee8084411761d210ce8820041a420d410f6081004068200b50ddc81bc4147a05410dd683b041ef2092100688007c11a20da90417c6f040cce0177042d820ba003f0601000f80bdc37821d45051c8332438020ed90078422ee0f020fc100a081804069e0a43045d87a343faa0b95056c8330407020535072a8075409e203370e8c8346416c21c350f0e800043bfa0dfd04d482f44380203d70d2487b040b4a092904cb40cde1f820e2103a4869f4000219f104e880cdc3d8201f10760811b415020da90782876543b5a1b05051e817f41a8202610450867f40dbd0337828280cdc360a05f1028c809aa1177078107e0805040c0209fd02dc82ae419820381069a822ec11ae0b1903a482f640122000106d28347403fa19f104e88700405860ed902f883324066e1d45039b4235e1f821d1905b08000413520bd101eb87b04115209290760872a43ae21e0506d28235a07af05050d3080f5c01b703050eb8875143b5a0cc900ae8307207af1ac1071e83504080206f100ce80f5c0d2507ef8ce0827040fde09010760877d401b61ec101a080d3c19fa0bf5050b4128e094600a303f08306c378904a382518001c0dc21f19060dc3104110205b50d708306a042f09b506f28215c11b20216842bc215c134509e787108279c35621a25060a801a40d3a018b00b9c05cc3b1a09b506f28215c059d09e78f9083f041c4209e7075881ac4390a094d0352801a4132604af03e48009402260a2b0f86805e4090a00e7064281a6c1d5a04a1055b8350411a21bb9012b428ae145600a303f086f14188208810d7080a3c096606bf079a428ae01ce1d590622828ac06dd04af8252826d41bca08570257820841dd206e10f8c80844090205a106208220418220d810e40830d437021ae1050882a4a13cf0e21022981db400d2002f04ed4142e0f0202810710873343e5a0f2d0f7e82d3400121b6d00868142c00d204bd02f18248c19ea09b506f281d8c13ce022b811582dea13cf0ac90fb64114e050206010419803943eca0efd07a68114c13ce1b71015e8289c087e1b7504da837941016)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x909068a81a2a0d6f032100e1828d417421b51022c81adc12fe05e8835bc2e940d6e0b030dc287ed400c501c38f9083f040f061bed0cb887d840c4a1a5900588070c3ab2045703ac82f2c055a018f04e442f2e00d2083f04f983f2208af0ba5022b83f24372209b505e5827220f07032103c1866b435620f9904cd8763412fe09f3050a4266e094a097f050a8293c1692099a83c1c1e0c129a0ff10406804ec147e002501fd404ee38ea097f0f2687e240275078383c182e9412a6097f0234813ea0f071f2107e081e0c050a0eb1035887e3436b201c3025381f243f120a1f05814129e004a04a700c88744400720b03028741e0e0f06080907ac8029c00d207e683c1c1e0c08a60df1041982b5c00d20025054b4114e08a601eb03578038c107d04538f9080c8401120b7101b8817b41d120289073881a2408a602d9000381b84188206af0dc080094150606a702854114e08a60b03035c82c8c00d21e8105418288c083a05810dc08009412f204810620836c41582009503f081b84014603f70f3e839f402f20b7900e88051c0ab20667026f41e0e0386078306f842c8e3b6202ad059180fda0f07006903c181aba09f704fb03db4070e1c4201c30603812b4125a0d0907b6825d410d60ba5035780d6a180f0e210603835e4121201090f04818240d17097f010481a2c16921f890527806d20d170b0302b2801a4107e068a8603c05041c420c0705f682964354a09e5058382e9406cd0c0787108301c39ca03a50352875b411160ba502b28388400d2083f032682c3c0e1d0c078603816b41d4a1f7503ba81b8c174a03528603c7c841f820c07075881ac43f1a006904bf8254c0356066a8603c301c147e00690373812da149f0069041f41ede00d207b680e1c0a0433da1d0900e141e0e004a07b68373c1594107e06ae83dbc15940f6e0e2104bf81f9c0dce09e501b3c0d9c017906e7871081b9c1c5a1da507a681e0a0dcf0e21037383db41eca083f052741b9e050206e701f682b8a0dcf083f03738293a0fcf0e21077a875b4005a0f59041f81f9a0f07083f03c141abe161e06ae8527c3884161e0b0303578293a0dcf0775037383d32107f0e210012820fc0b5a01090fba83d941c1a077501a9c0d4c1e99083f8190820fc135a00b10107420fe3e4203210710820fc062a1b090ebc80c240a1209090f0486a84041208030e04816ac16060a830e0e86e0412f206d30620830a40fc206e100518001c0cc6017904ec8284c09ee065306d48190c021605ae8401c1ae4100506d3836987722107f0e21041f80e941c4205e3054e420fe3e420fc1054b803843ec2083e854bc0fec0bc61cbc81fdc0fec152d06a7871081a9c17a604a105a08350406821ca100c88750400ae1ff902f180e7c1cb90453871081a9e0d4e1bf081a9c0d4c08a50b3f871082c0c00720b3f0f9083f0407ce0e2101e183884045e06f6802bc015c0d360483025082d041a8203410563408be3e4200a3011787dc43ff2008103f086f1409020c4104408720435c20bf70147812cc0d7e1c410fea8300c1f9206ae840bc18041c420817038786794159a0a590d528788413ca09b50fc4802f400d20a26840bc18041c421c2d075081a84154206af0e7241c3e0e1e06e782d683a94019a06e68387c38840e1e0b028357c1abc3f1207e7040b82c0c0fe2098e83f3c20240fcd06af8dba81bd40d5e0b028587c2c3c05a6060300298288c135e07e7056b8114a102f02810cf6833d43f120b0283f3c7bd41dea09ed03f34263e0eea06e68369c7c8406421b090584801a43b6206d30e0e41ede0aca07b681b3c25e406cd07e783f38263a0dcf0e21047a81b9c1ec909f38fc487ed41605080382d582c0a031f197d028582a0c3702018f04014029e03d60b4903f340fee0fce0452825bc38843b4a0f590fac83d341c5a0359025b4070e0bea01c28371c1b8c1eb21f5907a681aa40eb21de9025bc20cc096e03fb00348029a038707810710822b4015a1ccd05a680d3436da010d0ea68070c0aa7097f02a94070e3bd21db1029d83534160601c280d5c2c0c0d720069050f80094035503678140801a406ce09f301f6825d41c5a08170f3a87e240f6509f38300827cc01de19e502fa87d64169208170231403be01de0d4d040b81a8a01df00ef03ba83d3403d70b490229403be01de01eb0013403be169200ee84f9c27cc1a9a1f5901ac83d3408a6066f0053427ce102e06a304f983dd40eea06e78dba87e2408a509f3856b8118e027607b3063a826d403d60a268351c0a0433da05f503fa833d43f1201eb0285419be0072066e83d9c2c0c03d706b900f5419be004a0941033781ecc0d450a2780a081804004e0df506cc81664144e1f588013c114c16060358853bc388413ca1ce507b28142c3b49013b871081db4001a1ff5009d4289e144e0979053b831d41bca00270564869d2004f1a75001382e6408c61d5904f981b9c10be019b0620800cc0332074f00f2400ce1a9200328231c118c0ba6036900cc4118e08c61a7482e9c174c38720d4906208371407d10463823182e64140e05d304f981b9c0b2d0b0380a0818041c42050b0f5080a6439321ced075081fd40d4201750d5082a843be202a10e72877a400d20b0304da80edc37e90b038581872f2076f1db101db42c0e0bc61bf506f282c0c0995050b87108142c1326054d031a80d34395a1d15028a8188419aa0ced0ef481e2c0aca0069051982e3c10ae1b8c84c9c0c841c420993051a80a3417421d4d0da8832b4029a04150ef486e1416b60c4103708001c087e04bf0031c723400c609be821fc10fc16561c8c84c9c0c841c4209930cd6826b40162010d0d5887834344a0c15034e877a40aca006900c5818ac02e5018b84da8062c3b190173821f805ca1327006904c9877a40f02028107108059c0ffa1ccd0f9683cb43dfa0b4d0e848002436da0bdf0dc282b9c19ea09b5025e825e40ec6022b049142b9e0bc604bc80b3c388402ce0ae7035283db43c12076d0df883884153a097904ed42b9e0f02) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xb1b059f4060e03060039058187ed41d3a1de904bc8108c3719018380c182d7a06a70e2101a9800e415d60d5905ed81b9215d70e210575800240aa61b6c8575c388415d61ff107b68305c12fe0e2c8575c388415d61d6d0016827b413350aeb81908388415d606030f5081d441bd201150f38810540d6e0b4a8301c38840c060c150e7286fc41c4200870ed280fac00d21de90710820fc0c9a09af038740fae1c4203ea8043c2e94010d0603830180eec12fe1de9035b80d6437ea0b49052740eee12fe03ba8575c388407e209e504bf82baa06a7014101a981e0c17da02c5002c817d412ea03f1042c8256c18ea1de9051f87d6400a6081683c1c1e0c01ea01c283c1c1e0c1ab20c59059b41e0e0f0207830eba87fc43c1a0cad04ad828fc1c5a02d3058141e0e1c420783020a86fc43ada0e2104bf829dc3b4a095b04d741e0e0f0600270301c77c41335002780a08266c1fea1ea10150877a4147e035900138256c0c0507838004804343a9a07f503c1877a4094a053b0357835320a770511029d41e0e0f060cf481a9c3884399a092d032c80e9414b20ea104cdc77a40d6d078387108256c00121ff106ac81fc437e203f10ef881e0a03871de900e141e0e3bd2078284adc77a41c420b3704ad80164021a1e0d04cd42cde3f320b3684cdc3e640542099b060a4070e1c4204f5047a83d940eea06b6829dc14ec038506b7835b816b41d4a010903f887dd41c1a1f4d051f80d4a0d6f1f21035b839341af2) (ReplayFast.packedGroup 2 0x353871080d4c12b21d090684874543c1206090d508266a06a70fc1071080d4c095a07c105a687a940d4a1aa503508266a06a70fc1071080d4c0a9a1ed5031a80d34395a0799028a80e64019a0621066a8788419da0aa104f9825fc16b109f385d2827cc371a00a300348144c0d3601828051c7c34111a00a303f0877a41882)))))))

private def bank4 : ReplayFast.Store4 := ReplayFast.fromStore2 bank
private def certifiedSet : List Nat := [0x600200100200000100000a020000041080020000100100020000, 0x500200100200000100000a020000041080020000100100020000, 0x4000000000000000000000000000000, 0x1000000000000000000000000000000000000000000000000]
private def outputSlots : List Nat := [1451, 425, 2046, 4094]

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem checkOutputs :
    List.map (ReplayFast.get4 (ReplayFast.runProg 8 (ReplayFast.evenMask 8)
      (bank4, ReplayFast.get4 bank4 0) pr).1) outputSlots = certifiedSet := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem certifiedValid {p : Path} {w : List Nat}
    (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w)
    (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56))
    (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    ∀ c ∈ certifiedSet, Valid (CertH5.Sinz.extAssign p w) c := by
  intro c hc
  have hg : ReplayFast.Good4 (CertH5.Sinz.extAssign p w) bank4 :=
    ReplayFast.good4_fromStore2 (Replay.init (bankLink m sz extraU0 extraU1))
  have hs := (ReplayFast.runProg_sound (st := (bank4, ReplayFast.get4 bank4 0))
    8 8 hg (hg 0) pr).1
  rw [← checkOutputs] at hc
  rcases List.mem_map.mp hc with ⟨i, hi, rfl⟩
  exact hs i
end Packed33Bank.Shared0


namespace Packed33Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| pos 16 ||| pos 22 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 61 ||| pos 72 ||| neg 84 ||| pos 90 ||| neg 96 ||| neg 102 ||| pos 103)) (b8 : f 8 = true) (b16 : f 16 = false) (b22 : f 22 = false) (b32 : f 32 = true) (b39 : f 39 = true) (b42 : f 42 = false) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b61 : f 61 = true) (b72 : f 72 = false) (b84 : f 84 = true) (b90 : f 90 = false) (b96 : f 96 = true) (b102 : f 102 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 32, 44, 65, 79, 84, 90, 113, 121, 123, 144, 169, 180, 193, 205, 206] := by
    by_contra hno
    have : (neg 8 ||| pos 16 ||| pos 22 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 61 ||| pos 72 ||| neg 84 ||| pos 90 ||| neg 96 ||| neg 102 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 32 ||| 2 ^ 44 ||| 2 ^ 65 ||| 2 ^ 79 ||| 2 ^ 84 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 121 ||| 2 ^ 123 ||| 2 ^ 144 ||| 2 ^ 169 ||| 2 ^ 180 ||| 2 ^ 193 ||| 2 ^ 205 ||| 2 ^ 206).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h32 : (2 ^ 32 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h44 : (2 ^ 44 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h123 : (2 ^ 123 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h144 : (2 ^ 144 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h180 : (2 ^ 180 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h205 : (2 ^ 205 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h32, h44, h65, h79, h84, h90, h113, h121, h123, h144, h169, h180, h193, h205, h206]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 32/2=16 by decide, show 32%2=0 by decide] at ek; simp [b16] at ek
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 123/2=61 by decide, show 123%2=1 by decide] at ek; simp [b61] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 180/2=90 by decide, show 180%2=0 by decide] at ek; simp [b90] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 205/2=102 by decide, show 205%2=1 by decide] at ek; simp [b102] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek

end Packed33Bank.L0Data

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
theorem Packed33Bank.L0Proof : Packed33Bank.R2.H1 := by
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
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result : Valid (CertH5.Sinz.extAssign p w) (neg 8 ||| pos 16 ||| pos 22 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 61 ||| pos 72 ||| neg 84 ||| pos 90 ||| neg 96 ||| neg 102 ||| pos 103) :=
    Packed33Bank.Shared0.certifiedValid m sz extraU0 extraU1 _ (by decide +kernel)
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b16 : CertH5.Sinz.extAssign p w 16 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (16 : Nat) = CertH5.slot 15 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (15, true, false) (by decide)).mp ⟨i, (coord (q i) 15 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b61 : CertH5.Sinz.extAssign p w 61 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (61 : Nat) = CertH5.slot 60 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b90 : CertH5.Sinz.extAssign p w 90 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (25, false, false) (by decide)).mp ⟨i, (coord (q i) 25 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b102 : CertH5.Sinz.extAssign p w 102 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (102 : Nat) = CertH5.slot 37 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b8 b16 b22 b32 b39 b42 b45 b56 b60 b61 b72 b84 b90 b96 b102 b103


namespace Packed33Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| pos 16 ||| pos 22 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 61 ||| pos 72 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 102 ||| pos 103)) (b8 : f 8 = true) (b16 : f 16 = false) (b22 : f 22 = false) (b32 : f 32 = true) (b39 : f 39 = true) (b42 : f 42 = false) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b61 : f 61 = true) (b72 : f 72 = false) (b84 : f 84 = true) (b90 : f 90 = false) (b96 : f 96 = true) (b102 : f 102 = false) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 32, 44, 65, 79, 84, 90, 113, 121, 123, 144, 169, 180, 193, 204, 206] := by
    by_contra hno
    have : (neg 8 ||| pos 16 ||| pos 22 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 61 ||| pos 72 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 102 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 32 ||| 2 ^ 44 ||| 2 ^ 65 ||| 2 ^ 79 ||| 2 ^ 84 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 121 ||| 2 ^ 123 ||| 2 ^ 144 ||| 2 ^ 169 ||| 2 ^ 180 ||| 2 ^ 193 ||| 2 ^ 204 ||| 2 ^ 206).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h32 : (2 ^ 32 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h44 : (2 ^ 44 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h123 : (2 ^ 123 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h144 : (2 ^ 144 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h180 : (2 ^ 180 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h204 : (2 ^ 204 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h32, h44, h65, h79, h84, h90, h113, h121, h123, h144, h169, h180, h193, h204, h206]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 32/2=16 by decide, show 32%2=0 by decide] at ek; simp [b16] at ek
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 123/2=61 by decide, show 123%2=1 by decide] at ek; simp [b61] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 180/2=90 by decide, show 180%2=0 by decide] at ek; simp [b90] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 204/2=102 by decide, show 204%2=0 by decide] at ek; simp [b102] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek

end Packed33Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L1Proof : Packed33Bank.R2.H2 := by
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
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result : Valid (CertH5.Sinz.extAssign p w) (neg 8 ||| pos 16 ||| pos 22 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 61 ||| pos 72 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 102 ||| pos 103) :=
    Packed33Bank.Shared0.certifiedValid m sz extraU0 extraU1 _ (by decide +kernel)
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b16 : CertH5.Sinz.extAssign p w 16 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (16 : Nat) = CertH5.slot 15 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (15, true, false) (by decide)).mp ⟨i, (coord (q i) 15 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b61 : CertH5.Sinz.extAssign p w 61 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (61 : Nat) = CertH5.slot 60 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b90 : CertH5.Sinz.extAssign p w 90 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (25, false, false) (by decide)).mp ⟨i, (coord (q i) 25 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b102 : CertH5.Sinz.extAssign p w 102 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (102 : Nat) = CertH5.slot 37 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, false, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b8 b16 b22 b32 b39 b42 b45 b56 b60 b61 b72 b84 b90 b96 b102 b103


namespace Packed33Bank.L2Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 61)) (b61 : f 61 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [122] := by
    by_contra hno
    have : (pos 61).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change (2 ^ 122).testBit k = false
      exact Nat.testBit_two_pow_of_ne (by omega)
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl
  · rw [show 122/2=61 by decide, show 122%2=0 by decide] at ek; simp [b61] at ek

end Packed33Bank.L2Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L2Proof : Packed33Bank.R1.H2 := by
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
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result : Valid (CertH5.Sinz.extAssign p w) (pos 61) :=
    Packed33Bank.Shared0.certifiedValid m sz extraU0 extraU1 _ (by decide +kernel)
  have b61 : CertH5.Sinz.extAssign p w 61 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (61 : Nat) = CertH5.slot 60 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (60, true, false) (by decide)).mp ⟨i, (coord (q i) 60 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L2Data.block (CertH5.Sinz.extAssign p w) result b61


namespace Packed33Bank.L3Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 96)) (b96 : f 96 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [192] := by
    by_contra hno
    have : (pos 96).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change (2 ^ 192).testBit k = false
      exact Nat.testBit_two_pow_of_ne (by omega)
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl
  · rw [show 192/2=96 by decide, show 192%2=0 by decide] at ek; simp [b96] at ek

end Packed33Bank.L3Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L3Proof : Packed33Bank.R0.H2 := by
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
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result : Valid (CertH5.Sinz.extAssign p w) (pos 96) :=
    Packed33Bank.Shared0.certifiedValid m sz extraU0 extraU1 _ (by decide +kernel)
  have b96 : CertH5.Sinz.extAssign p w 96 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (31, false, false) (by decide)).mp ⟨i, (coord (q i) 31 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L3Data.block (CertH5.Sinz.extAssign p w) result b96


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 :=
  (Packed33Bank.R0.main (Packed33Bank.R1.main (Packed33Bank.R2.main Packed33Bank.L0Proof Packed33Bank.L1Proof) Packed33Bank.L2Proof) Packed33Bank.L3Proof)
