import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
  (∀ z ∈ ([(59,false,true),(59,true,false),(7,true,true),(45,true,true),(31,true,true),(7,false,false),(55,true,true),(38,true,true),(41,false,true),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(59,false,false),(59,true,false),(7,true,true),(45,true,true),(31,true,true),(7,false,false),(55,true,true),(38,true,true),(41,false,true),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  (∀ z ∈ ([(3,true,true),(59,false,true),(59,true,false),(7,true,true),(45,true,true),(31,true,true),(7,false,false),(55,true,true),(38,true,true),(41,false,true),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(3,true,false),(59,false,true),(59,true,false),(7,true,true),(45,true,true),(31,true,true),(7,false,false),(55,true,true),(38,true,true),(41,false,true),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed34Bank.R0.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (3 : Nat).testBit h.val) ∧ (s i == s 0) = true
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (leaf 1275125763)) (.fork (leaf 2348867587) (.fork (leaf 1275158531) (leaf 2348900355))))) (.fork (.fork (.fork (leaf 4496384003) (leaf 4496580611)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 13087334531)))) (.fork (.fork (leaf 9866141827) (.fork (leaf 13087367299) (leaf 10939949187))) (.fork (leaf 13087563907) (.fork (leaf 955748349207967563039883952259) (leaf 1089541)))))) (.fork (.fork (.fork (.fork (leaf 7147429601283) (leaf 11545476112387)) (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 90718904295555)))) (.fork (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 90719709601923))) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443))))) (.fork (.fork (.fork (leaf 12644987756547) (leaf 21441080778755)) (.fork (leaf 39033266823171) (.fork (leaf 39033669476355) (leaf 21442020302851)))) (.fork (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 78624276406403))) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227))))))) (.fork (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)) (.fork (leaf 1122313) (.fork (leaf 13745036271623) (leaf 22541129293831)))) (.fork (.fork (leaf 40133315338247) (.fork (leaf 22541666164743) (leaf 40133852209159))) (.fork (leaf 40134925950983) (.fork (leaf 13745036271621) (leaf 22541129293829))))) (.fork (.fork (.fork (leaf 40133315338245) (leaf 22541666164741)) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 22541666230281)))) (.fork (.fork (leaf 40133852274697) (.fork (leaf 40134926016521) (leaf 40134926082057))) (.fork (leaf 79791760605869319544422404) (.fork (leaf 92919001325703) (leaf 110511187370119)))))) (.fork (.fork (.fork (.fork (leaf 110512261111943) (leaf 92919001325701)) (.fork (leaf 110511187370117) (.fork (leaf 110512261111941) (leaf 110512261243017)))) (.fork (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051))) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283))))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 111610833232003)) (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 24740152582149)))) (.fork (.fork (leaf 42332338626565) (.fork (leaf 24740957921293) (leaf 42333143965709))) (.fork (leaf 42334217707533) (.fork (leaf 42334217674757) (leaf 81000834017453136196747268)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112711552835717) (leaf 112711552966797)) (.fork (leaf 119690002524450360552145028) (.fork (leaf 119691183188128672001376388) (leaf 1171471)))) (.fork (.fork (leaf 43431850270727) (leaf 25840603766799)) (.fork (leaf 43432789811215) (.fork (leaf 43433863553039) (leaf 43432789794823))))) (.fork (.fork (.fork (leaf 43433863667727) (leaf 120295719821861886777966726)) (.fork (leaf 9346855575561) (.fork (leaf 82209907429036952849072140) (leaf 1204243)))) (.fork (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267))) (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459)))))) (.fork (.fork (.fork (.fork (leaf 116008879808643) (leaf 1220629)) (.fork (leaf 29139004497941) (.fork (leaf 29138736029701) (leaf 83418980732527781374738436)))) (.fork (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317))) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053))))) (.fork (.fork (.fork (leaf 117108525670533) (leaf 117110136348821)) (.fork (leaf 117110136283269) (.fork (leaf 1237015) (leaf 30238650343447)))) (.fork (.fork (leaf 30238247673863) (.fork (leaf 84023517546404981246148614) (leaf 87421443301511))) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))))))) (.fork (.fork (.fork (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 118208171532423) (.fork (leaf 118209782210711) (leaf 118209782145159)))) (.fork (.fork (leaf 122712686017380005652349062) (.fork (leaf 1253401) (leaf 48929945346057))) (.fork (leaf 31337759285257) (.fork (leaf 48929945329673) (leaf 48932092846089))))) (.fork (.fork (.fork (leaf 84628054252200188107210772) (leaf 123317222723171364021371016)) (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536)))) (.fork (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154))) (.fork (leaf 2080612379) (.fork (leaf 1946378259) (leaf 1946378251)))))) (.fork (.fork (.fork (.fork (leaf 3959660571) (leaf 1812094987)) (.fork (leaf 3959644179) (.fork (leaf 3959644171) (leaf 6107127819)))) (.fork (.fork (leaf 698225385127853240133640929290) (.fork (leaf 12550660251) (leaf 14698143899))) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 14698111115))))) (.fork (.fork (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 51129237069845)))) (.fork (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 51131384569883))) (.fork (leaf 88521223397517) (.fork (leaf 86322065875085) (leaf 121506572230797))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124527476834463938610626700) (leaf 1302559)) (.fork (leaf 17044242358287) (.fork (leaf 34636696870927) (leaf 52228882915343)))) (.fork (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)) (.fork (leaf 122606218076311) (.fork (leaf 1318945) (leaf 53330676293663))))) (.fork (.fork (.fork (leaf 53330676293661) (leaf 53330676293657)) (.fork (leaf 53330676293649) (.fork (leaf 106113677910169) (leaf 106113677893785)))) (.fork (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563)))))) (.fork (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 55528088969221)))) (.fork (.fork (leaf 55528357404677) (.fork (leaf 55528894275589) (leaf 88253503491431971867082756))) (.fork (leaf 88255274378863047984037892) (.fork (leaf 88255274414891845003001860) (leaf 99517413531813))))) (.fork (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181)))) (.fork (.fork (leaf 125906229436549) (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188))) (.fork (leaf 1368103) (.fork (leaf 88858040197222780681601030) (leaf 88859811084653856798556166))))))) (.fork (.fork (.fork (.fork (.fork (leaf 88859811120682653817520134) (leaf 100617059377319)) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719)))) (.fork (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 127005875298439))) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 31338833158153))))) (.fork (.fork (.fork (leaf 89464347826477860678582308) (leaf 97318121824421)) (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978084) (leaf 128154696997156145060937864)))) (.fork (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 1400875))) (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 1417261)))))) (.fork (.fork (.fork (.fork (leaf 33538124898317) (leaf 59926403964941)) (.fork (leaf 59927477723149) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)))) (.fork (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444))) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012))))) (.fork (.fork (.fork (leaf 129363770408741611182047372) (leaf 129363770408739961713229964)) (.fork (leaf 1433647) (.fork (leaf 34637770743823) (leaf 61026049810447)))) (.fork (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950))) (.fork (leaf 91277957943850287122169870) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)) (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 62126769446959)))) (.fork (.fork (leaf 62126769446957) (leaf 62126769446953)) (.fork (leaf 62126769446929) (.fork (leaf 106114751783085) (leaf 106114751783081))))) (.fork (.fork (.fork (leaf 106114751766697) (leaf 92487031319406406267060242)) (.fork (leaf 131177380490087439629828242) (.fork (leaf 64325524299827) (leaf 93089501971846011145191444)))) (.fork (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420))) (.fork (leaf 93091568025198314593222676) (.fork (leaf 134702322458773) (leaf 131781917195880447467733156)))))) (.fork (.fork (.fork (.fork (leaf 131781917195880447467618452) (leaf 65424767508503)) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)))) (.fork (.fork (leaf 93696104730988573316399126) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414))) (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558581))))) (.fork (.fork (.fork (leaf 35737953558569) (leaf 35737953558553)) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 35737953443865)))) (.fork (.fork (leaf 94300641405253634983526424) (.fork (leaf 106115288719529) (leaf 136902151184567))) (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 106115288604825))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136902151184553) (leaf 136902151184537)) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011)))) (.fork (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243))) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443))))) (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221977629)) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917)))) (.fork (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589))) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 35738356211759)))))) (.fork (.fork (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063)))) (.fork (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047))) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 192))))) (.fork (.fork (.fork (leaf 4362592317) (leaf 4362592313)) (.fork (leaf 4362592289) (.fork (leaf 4362575929) (leaf 4362543153)))) (.fork (.fork (leaf 4362543137) (.fork (leaf 4362477601) (leaf 792320313167227029817276104736))) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12953575585) (leaf 17248559295)) (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 12953559201)))) (.fork (.fork (leaf 12953526449) (leaf 12953460897)) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))))) (.fork (.fork (.fork (leaf 1597507) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491)))) (.fork (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808731320451))) (.fork (leaf 55530505183301) (.fork (leaf 55530505150469) (leaf 97926681115941660810297348)))))) (.fork (.fork (.fork (.fork (leaf 97926681115943859833552900) (leaf 117111747322053)) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173)))) (.fork (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 1630279))) (.fork (leaf 56630151028807) (.fork (leaf 98531217821732469624815622) (leaf 118211393167559))))) (.fork (.fork (.fork (leaf 127007486189767) (leaf 113812943986823)) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135)))) (.fork (.fork (leaf 127008023044231) (.fork (leaf 1646665) (leaf 57730333745223))) (.fork (leaf 48933166964745) (.fork (leaf 48933166948361) (leaf 57730333745161))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99135754527527676485877828) (leaf 128107132035271)) (.fork (leaf 128107132035269) (.fork (leaf 137825513366366805143617672) (leaf 137826103698205960868233352)))) (.fork (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722))) (.fork (leaf 138430640403999518663131274) (.fork (leaf 1679437) (leaf 59929625469003))))) (.fork (.fork (.fork (leaf 51132458688525) (leaf 59929625468997)) (.fork (leaf 59929625468941) (.fork (leaf 100344827885064449117683724) (leaf 114912724033677)))) (.fork (.fork (leaf 130306960662733) (.fork (leaf 121510062301325) (leaf 130306155323533))) (.fork (leaf 139035177109791426989342916) (.fork (leaf 139035177055746581992079500) (leaf 139035177109789777520525452)))))) (.fork (.fork (.fork (.fork (leaf 1695823) (leaf 61029271330887)) (.fork (leaf 52232104501263) (.fork (leaf 61029271330831) (leaf 100949364644900102929465414)))) (.fork (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358))) (.fork (leaf 100949364644900102929432590) (.fork (leaf 131406606508239) (leaf 62128917192783))))) (.fork (.fork (.fork (leaf 62128917192781) (leaf 62128917192777)) (.fork (leaf 62128917192721) (.fork (leaf 114912858317001) (leaf 140244250521373594172883088)))) (.fork (.fork (leaf 1744981) (.fork (leaf 102762974708232082422267924) (leaf 134704470319301))) (.fork (leaf 117112149942421) (.fork (leaf 134705007206597) (leaf 134705007206549)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)) (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896930263274913940) (leaf 122609976631495)))) (.fork (.fork (leaf 135804116164807) (leaf 135804116066455)) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902))))) (.fork (.fork (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)) (.fork (leaf 1777753) (.fork (leaf 53332287332425) (leaf 53332287332377)))) (.fork (.fork (leaf 53332287234073) (.fork (leaf 103972048106303450790821912) (leaf 119311441764553))) (.fork (leaf 136903762043093) (.fork (leaf 119311441764505) (leaf 136903762043081)))))) (.fork (.fork (.fork (.fork (leaf 119311441666201) (leaf 136903762043033)) (.fork (leaf 136903762026697) (.fork (leaf 119311307448473) (leaf 136903762026649)))) (.fork (.fork (leaf 136903761928345) (.fork (leaf 1794139) (leaf 67626206978075))) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771))))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 1810525)) (.fork (leaf 53332555767885) (.fork (leaf 68725987057749) (leaf 53332555767837)))) (.fork (.fork (leaf 68725987057741) (.fork (leaf 53332555702301) (leaf 68725987057693))) (.fork (leaf 105181121517887267174711324) (.fork (leaf 139103053717709) (leaf 139103053717661))))))) (.fork (.fork (.fork (.fork (.fork (leaf 143871470702081848601313436) (leaf 1826911)) (.fork (leaf 69825498701903) (.fork (leaf 53332689936415) (leaf 69825498701855)))) (.fork (.fork (leaf 122609976598687) (.fork (leaf 1843297) (leaf 53332690051161))) (.fork (leaf 53332690051105) (.fork (leaf 106390194929471083827036192) (leaf 98))))) (.fork (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307)))) (.fork (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035))) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435)))))) (.fork (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)) (.fork (leaf 15772459235) (.fork (leaf 16309346531) (leaf 15772442819)))) (.fork (.fork (leaf 15772442787) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954))) (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 57731139264581))))) (.fork (.fork (.fork (leaf 57731139264549) (leaf 64328745918563)) (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031205)))) (.fork (.fork (leaf 107598678076773038304034852) (.fork (leaf 134705544192197) (leaf 134705544192165))) (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 61029942616163))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65427989127267) (leaf 57731273482311)) (.fork (leaf 57731273482279) (.fork (leaf 65428391780451) (leaf 61029808365639)))) (.fork (.fork (leaf 61029808365607) (leaf 65427854876743)) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510))))) (.fork (.fork (.fork (leaf 135805726941411) (leaf 131407143526567)) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631)))) (.fork (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 62129454243913))) (.fork (leaf 62129454243881) (.fork (leaf 62129454227529) (leaf 62129454227497)))))) (.fork (.fork (.fork (.fork (leaf 62129453998121) (leaf 108807751456828358694338600)) (.fork (leaf 136904835915977) (.fork (leaf 136904835915945) (leaf 128108608430249)))) (.fork (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521))) (.fork (leaf 136904835670185) (.fork (leaf 138004616012003) (leaf 138004750229731))))) (.fork (.fork (.fork (leaf 138004481728715) (leaf 138004481728683)) (.fork (leaf 1941613) (.fork (leaf 68727060930661) (leaf 62129722662989)))) (.fork (.fork (leaf 62129722662957) (.fork (leaf 68727060930637) (leaf 68727060930605))) (.fork (leaf 62129722466349) (.fork (leaf 110016824868412175078228012) (leaf 130307497500845))))))) (.fork (.fork (.fork (.fork (.fork (leaf 148706731317236538923385004) (leaf 1957999)) (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 62129856897071)))) (.fork (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463))) (.fork (leaf 140203773452495) (.fork (leaf 140203773452463) (leaf 149311710749391465442230478))))) (.fork (.fork (.fork (leaf 1974385) (leaf 62129856946281)) (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)))) (.fork (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179)))))) (.fork (.fork (.fork (.fork (leaf 138005018599603) (leaf 2007157)) (.fork (leaf 112434676557187077582389332) (.fork (leaf 112434676557187077582389300) (leaf 112434676557187077582258228)))) (.fork (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021))) (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869))))) (.fork (.fork (.fork (leaf 139104664461493) (leaf 2023543)) (.fork (leaf 69826975162423) (.fork (leaf 113039213253971786519593046) (leaf 113038991888536552793096246)))) (.fork (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183))) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204310323383) (leaf 152334099125940578825339096)) (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152333840858011647692439736)))) (.fork (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851))))) (.fork (.fork (.fork (leaf 8389615731) (leaf 8389615675)) (.fork (leaf 8523833403) (.fork (leaf 8255332443) (leaf 8255332411)))) (.fork (.fork (leaf 935920755438411884356153589818) (.fork (leaf 16846315739) (leaf 16846250203))) (.fork (leaf 16846250171) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)))))) (.fork (.fork (.fork (.fork (leaf 68727732084845) (leaf 68727732084829)) (.fork (leaf 68727732019293) (.fork (leaf 68727731888189) (leaf 153543024963568506460930236)))) (.fork (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991))) (.fork (leaf 69827243728959) (.fork (leaf 69827243663455) (leaf 69827243663423))))) (.fork (.fork (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)) (.fork (leaf 140204578889967) (.fork (leaf 140204578693311) (leaf 141304358969537)))) (.fork (.fork (leaf 141304224751809) (.fork (leaf 4210947) (leaf 4235779))) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 4309251)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867)))) (.fork (.fork (leaf 4227337) (.fork (leaf 4309257) (leaf 4227341))) (.fork (leaf 4243725) (.fork (leaf 4227345) (leaf 4260113))))) (.fork (.fork (.fork (leaf 4309265) (leaf 4342033)) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4210967)))) (.fork (.fork (leaf 4227353) (.fork (leaf 4276505) (leaf 4210971))) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659)))))) (.fork (.fork (.fork (.fork (leaf 4342043) (leaf 4210975)) (.fork (leaf 4260127) (.fork (leaf 4292895) (leaf 4227365)))) (.fork (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4260135))) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521))))) (.fork (.fork (.fork (leaf 4210987) (leaf 4243755)) (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4358443)))) (.fork (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4210991))) (.fork (leaf 4260143) (.fork (leaf 4210995) (leaf 4325683))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4276535)))) (.fork (.fork (leaf 4227385) (leaf 4276537)) (.fork (leaf 4227389) (.fork (leaf 4243773) (leaf 4227393))))) (.fork (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4227397)))) (.fork (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4260167))) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553)))))) (.fork (.fork (.fork (.fork (leaf 4211019) (leaf 4243787)) (.fork (leaf 4292939) (.fork (leaf 4309323) (leaf 4342091)))) (.fork (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4211023))) (.fork (leaf 4260175) (.fork (leaf 4309327) (leaf 4227413))))) (.fork (.fork (.fork (leaf 4227417) (leaf 4260185)) (.fork (leaf 4276569) (.fork (leaf 4325721) (leaf 4227421)))) (.fork (.fork (leaf 4243805) (.fork (leaf 4325725) (leaf 4227425))) (.fork (leaf 4260193) (.fork (leaf 4292961) (leaf 4325729))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342113) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4358499)))) (.fork (.fork (leaf 4243813) (.fork (leaf 4211047) (leaf 4227433))) (.fork (leaf 4276585) (.fork (leaf 4227437) (leaf 4243821))))) (.fork (.fork (.fork (leaf 4309357) (leaf 4227441)) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361)))) (.fork (.fork (leaf 4358513) (.fork (leaf 4227445) (leaf 4243829))) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4211067)))))) (.fork (.fork (.fork (.fork (leaf 4243835) (leaf 4292987)) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4211071)))) (.fork (.fork (leaf 4325759) (.fork (leaf 4407683) (leaf 4432411))) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219))))) (.fork (.fork (.fork (leaf 4497955) (leaf 4530727)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4440453)))) (.fork (.fork (leaf 4407687) (.fork (leaf 4473223) (leaf 4424077))) (.fork (leaf 4440461) (.fork (leaf 4407695) (leaf 4407703)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424089) (leaf 4456857)) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707)))) (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4538779) (.fork (leaf 4440477) (leaf 4424101))))) (.fork (.fork (.fork (leaf 4440485) (leaf 4407719)) (.fork (leaf 4456871) (.fork (leaf 4424105) (leaf 4456873)))) (.fork (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4424109))) (.fork (leaf 4440493) (.fork (leaf 4555181) (leaf 4407727)))))) (.fork (.fork (.fork (.fork (leaf 4456879) (leaf 4489647)) (.fork (leaf 4407731) (.fork (leaf 4440499) (leaf 4473267)))) (.fork (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4407735))) (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4555191))))) (.fork (.fork (.fork (leaf 4424129) (leaf 4424137)) (.fork (leaf 4456905) (.fork (leaf 4506057) (leaf 4538825)))) (.fork (.fork (leaf 4407755) (.fork (leaf 4424141) (leaf 4440525))) (.fork (leaf 4538829) (.fork (leaf 4424145) (leaf 4489681))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424149) (leaf 4440533)) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4538839)))) (.fork (.fork (leaf 4424157) (.fork (leaf 4407779) (leaf 4440547))) (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4424165))))) (.fork (.fork (.fork (leaf 4440549) (leaf 4407783)) (.fork (leaf 4440557) (.fork (leaf 4407791) (leaf 4424185)))) (.fork (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489))) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571)))))) (.fork (.fork (.fork (.fork (leaf 4489723) (leaf 4555259)) (.fork (leaf 4440573) (.fork (leaf 1204235) (leaf 1138707)))) (.fork (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731))) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435))))) (.fork (.fork (.fork (leaf 11274616843) (leaf 11275427880)) (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070)))) (.fork (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12214255627))) (.fork (leaf 12214951990) (.fork (leaf 483339) (leaf 1531915))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1138747) (leaf 1532043)) (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755)))) (.fork (.fork (leaf 1597579) (leaf 13422362635)) (.fork (leaf 13422911560) (.fork (leaf 13691347020) (leaf 1794059))))) (.fork (.fork (.fork (leaf 1138779) (leaf 1925131)) (.fork (leaf 1925259) (.fork (leaf 942091) (leaf 1990667)))) (.fork (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 10200743955))) (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315)))))) (.fork (.fork (.fork (.fork (leaf 1204259) (leaf 1335443)) (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 11543085075)))) (.fork (.fork (leaf 11677319187) (.fork (leaf 12080021523) (leaf 12214255635))) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283))))) (.fork (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587)))) (.fork (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13690830867))) (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 1925139))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925267) (leaf 942099)) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803)))) (.fork (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 92369177608216))) (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 10201030680))))) (.fork (.fork (.fork (leaf 12550602776) (leaf 10201096216)) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 112160387203096)))) (.fork (.fork (leaf 10201292824) (.fork (leaf 14698086424) (leaf 15771828248))) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 11274616867)))))) (.fork (.fork (.fork (.fork (leaf 11275624488) (leaf 11543085091)) (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678)))) (.fork (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651))) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939))))) (.fork (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659)))) (.fork (.fork (leaf 13423108168) (.fork (leaf 13691543628) (leaf 745507))) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1925155) (leaf 1925283)) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411)))) (.fork (.fork (leaf 1990819) (leaf 95668786282536)) (.fork (leaf 98967321215016) (.fork (leaf 100066832859176) (leaf 11274772520))))) (.fork (.fork (.fork (leaf 12550733864) (leaf 11274838056)) (.fork (leaf 13087604776) (.fork (leaf 109962437656616) (leaf 11275034664)))) (.fork (.fork (leaf 14698217512) (.fork (leaf 15771959336) (leaf 11275231272))) (.fork (leaf 16308830248) (.fork (leaf 95669054717996) (leaf 11543207980)))))) (.fork (.fork (.fork (.fork (leaf 12550766636) (leaf 11543273516)) (.fork (leaf 109962706092076) (.fork (leaf 14698250284) (leaf 15771992108)))) (.fork (.fork (leaf 11543666732) (.fork (leaf 11677425710) (leaf 12550783022))) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806))))) (.fork (.fork (.fork (leaf 112161863598126) (leaf 14698266670)) (.fork (leaf 15772008494) (.fork (leaf 11677884462) (leaf 12080078900)))) (.fork (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 13087703092))) (.fork (leaf 109963242962996) (.fork (leaf 14698315828) (leaf 15772057652))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12080537652) (leaf 12214296630)) (.fork (leaf 12550848566) (.fork (leaf 12214362166) (leaf 13087719478)))) (.fork (.fork (leaf 109963377180726) (.fork (leaf 14698332214) (leaf 15772074038))) (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 548923))))) (.fork (.fork (.fork (leaf 1597499) (leaf 1531971)) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776)))) (.fork (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 1794107))) (.fork (leaf 1531995) (.fork (leaf 1925179) (leaf 1925307)))))) (.fork (.fork (.fork (.fork (leaf 942139) (leaf 1990715)) (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 13422362691)))) (.fork (.fork (leaf 13423370312) (.fork (leaf 745539) (leaf 1794115))) (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 1925187))))) (.fork (.fork (.fork (leaf 1925315) (leaf 942147)) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851)))) (.fork (.fork (leaf 112163608428616) (.fork (leaf 14698479688) (leaf 15772221512))) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 14698512460)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15772254284) (leaf 13691150412)) (.fork (leaf 1925211) (.fork (leaf 1990747) (leaf 1794163)))) (.fork (.fork (leaf 1925235) (leaf 469803011)) (.fork (leaf 738254851) (.fork (leaf 4496351235) (leaf 2348965891))))) (.fork (.fork (.fork (leaf 4496449539) (leaf 9329221763)) (.fork (leaf 9866092675) (.fork (leaf 9329238147) (leaf 9866109059)))) (.fork (.fork (leaf 10939883651) (.fork (leaf 13087432835) (leaf 11545744547843))) (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963)))))) (.fork (.fork (.fork (.fork (leaf 37934560485379) (leaf 37935634227203)) (.fork (leaf 78582687194285503361908741) (.fork (leaf 81922811273347) (leaf 108311090339971)))) (.fork (.fork (leaf 108312969388163) (.fork (leaf 12645390409731) (leaf 21441483431939))) (.fork (leaf 79187223900077411688054791) (.fork (leaf 83022322917507) (leaf 91818415939715))))) (.fork (.fork (.fork (leaf 91818818592899) (leaf 118482109776547054372307076)) (.fork (leaf 112710479093893) (.fork (leaf 119691183116071077963448452) (leaf 17043571204103)))) (.fork (.fork (leaf 25839664226311) (.fork (leaf 96217938911367) (leaf 113811198828687))) (.fork (leaf 120295719893919480815894662) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752))))))) (.fork (.fork (.fork (.fork (.fork (leaf 98416693764227) (leaf 15944596496389)) (.fork (leaf 46731190542357) (.fork (leaf 46730922074117) (leaf 83418980840616371454885892)))) (.fork (.fork (leaf 122108149311589196837830788) (.fork (leaf 17044108140551) (leaf 84023517438318590189256710))) (.fork (leaf 84023517546408279781031942) (.fork (leaf 100615985488007) (leaf 48929945346069))))) (.fork (.fork (.fork (leaf 48932092846103) (leaf 48932092846101)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210760)))) (.fork (.fork (leaf 84628054252200188107194376) (.fork (leaf 88520954929289) (leaf 6107144219))) (.fork (leaf 2080595987) (.fork (leaf 6107127827) (leaf 6107389979)))))) (.fork (.fork (.fork (.fork (leaf 10671595675) (leaf 10537361555)) (.fork (leaf 10537361547) (.fork (leaf 14698127515) (leaf 10671579283)))) (.fork (.fork (leaf 10403078283) (.fork (leaf 12550627467) (leaf 33537051025429))) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 88521357615255))))) (.fork (.fork (.fork (leaf 122606352326811) (leaf 125132013540254747425161358)) (.fork (leaf 125736550106432867944038544) (.fork (leaf 29140078370853) (leaf 24741763391493)))) (.fork (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389))) (.fork (leaf 88255274414894044227608610) (.fork (leaf 88255274414894044026257412) (leaf 99517413499013)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 125906229502117) (leaf 125905692565637)) (.fork (leaf 126945623549545180858433668) (.fork (leaf 30239724216359) (leaf 25841275035655)))) (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 88859811120685952352403462))))) (.fork (.fork (.fork (leaf 100617059360903) (leaf 127005875364007)) (.fork (leaf 127550160255335989672951942) (.fork (leaf 127550160291364786691915910) (leaf 31338833174565)))) (.fork (.fork (leaf 57727112241189) (.fork (leaf 89462576903014139050622984) (leaf 89464347790445215167578120))) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 92919941079177)))))) (.fork (.fork (.fork (.fork (leaf 128104447402121) (leaf 128104447385737)) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 59927477723173)))) (.fork (.fork (leaf 59926403915789) (.fork (leaf 129363770408741611181998220) (leaf 61027123585067))) (.fork (leaf 34637770711055) (.fork (leaf 61027123585063) (leaf 61027123585039))))) (.fork (.fork (.fork (leaf 91277957943850287122137102) (leaf 131403384938639)) (.fork (leaf 129968307114531869905174670) (.fork (leaf 130572843752768134553338000) (leaf 92487031319405306755432466)))) (.fork (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 33538661834773))) (.fork (leaf 33538661720085) (.fork (leaf 64325524299797) (leaf 93091568025198314593337380))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134702859460787) (leaf 99517816152213)) (.fork (leaf 134702322573477) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733140)))) (.fork (.fork (leaf 131781917177864399489368212) (.fork (leaf 1499191) (leaf 34638307680279))) (.fork (leaf 34638307581975) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334))))) (.fork (.fork (.fork (leaf 135802505322675) (leaf 135802505322663)) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453874649108426571926) (leaf 1548349)))) (.fork (.fork (leaf 68723839311901) (.fork (leaf 139101174472885) (leaf 134200063987519584241811612))) (.fork (leaf 1564735) (.fork (leaf 96114251522628260181950494) (leaf 17248559293)))))) (.fork (.fork (.fork (.fork (leaf 12953526433) (leaf 17248559289)) (.fork (leaf 1613893) (.fork (leaf 42336097181701) (leaf 55531042054213)))) (.fork (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 97926681115943860034904130))) (.fork (leaf 125908377247941) (.fork (leaf 117111747289221) (leaf 136617030250594996665729156))))) (.fork (.fork (.fork (leaf 43435608825863) (leaf 56629748359175)) (.fork (leaf 127008023109831) (.fork (leaf 137221566956385805480247430) (leaf 99135164195684672269221896)))) (.fork (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))) (.fork (leaf 114912455614601) (.fork (leaf 114912455598217) (leaf 51132458688581))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 51132458639373) (leaf 121509793800333)) (.fork (leaf 139034586759936223286427788) (.fork (leaf 43435743043599) (leaf 61028197523471)))) (.fork (.fork (leaf 1712209) (leaf 64327672078421)) (.fork (leaf 51133264076821) (.fork (leaf 51132995510293) (leaf 141453323896930263275028628))))) (.fork (.fork (.fork (leaf 118211661586583) (leaf 135804653068487)) (.fork (leaf 121510330736797) (.fork (leaf 140202699579599) (leaf 140202699579551)))) (.fork (.fork (leaf 16309330147) (.fork (leaf 15369789603) (leaf 15772475619))) (.fork (leaf 15504007331) (.fork (leaf 16309379299) (leaf 16309313731)))))) (.fork (.fork (.fork (.fork (leaf 16309313699) (leaf 64328477483107)) (.fork (leaf 55531981545509) (.fork (leaf 130307766132963) (leaf 134705812644067)))) (.fork (.fork (leaf 128108474425509) (.fork (leaf 130307497681061) (leaf 135805324288227))) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 131407143526599))))) (.fork (.fork (.fork (leaf 147497805479605312215908520) (leaf 139104127590605)) (.fork (leaf 139104127393965) (.fork (leaf 148707174052606756505026764) (leaf 138005018599635)))) (.fork (.fork (leaf 136905775554793) (.fork (leaf 136905641238713) (leaf 8523833459))) (.fork (leaf 17114833147) (.fork (leaf 16980599019) (leaf 16980598971))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16846315755) (leaf 16846315707)) (.fork (leaf 68727732019261) (.fork (leaf 154147487882384119948886206) (leaf 4243717)))) (.fork (.fork (leaf 4210951) (.fork (leaf 4292881) (leaf 4260119))) (.fork (leaf 4276503) (.fork (leaf 4260121) (leaf 4325657))))) (.fork (.fork (.fork (leaf 4276517) (leaf 4276519)) (.fork (leaf 4358441) (.fork (leaf 4276531) (leaf 4276533)))) (.fork (.fork (leaf 4211007) (.fork (leaf 4260159) (leaf 4276549))) (.fork (leaf 4342089) (.fork (leaf 4292957) (leaf 4309353)))))) (.fork (.fork (.fork (.fork (leaf 4276597) (leaf 4260223)) (.fork (leaf 4505987) (.fork (leaf 4424073) (leaf 4456841)))) (.fork (.fork (leaf 4505993) (.fork (leaf 4456847) (leaf 4424085))) (.fork (leaf 4440469) (.fork (leaf 4473241) (leaf 4424093))))) (.fork (.fork (.fork (leaf 4407711) (leaf 4456863)) (.fork (leaf 4456865) (.fork (leaf 4473253) (leaf 4473257)))) (.fork (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027))) (.fork (leaf 4489645) (.fork (leaf 4489649) (leaf 4522419)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 4555189)) (.fork (leaf 4440509) (.fork (leaf 4456897) (leaf 4489665)))) (.fork (.fork (leaf 4424133) (leaf 4407751)) (.fork (leaf 4489677) (.fork (leaf 4538837) (leaf 4506083))))) (.fork (.fork (.fork (leaf 4456935) (leaf 4424169)) (.fork (leaf 4506089) (.fork (leaf 4424173) (leaf 4522491)))) (.fork (.fork (leaf 4424189) (.fork (leaf 4407807) (leaf 4456959))) (.fork (leaf 1794187) (.fork (leaf 11543928876) (leaf 11678146606)))))) (.fork (.fork (.fork (.fork (leaf 12080799796) (leaf 12215017526)) (.fork (leaf 13691412556) (.fork (leaf 1794195) (leaf 98966247473176)))) (.fork (.fork (leaf 100065759117336) (.fork (leaf 112161460944936) (leaf 98967589650476))) (.fork (leaf 100067101294636) (.fork (leaf 16308863020) (leaf 100067235512366))))) (.fork (.fork (.fork (leaf 16308879406) (leaf 100067638165556)) (.fork (leaf 112162266251316) (.fork (leaf 16308928564) (leaf 13690830915)))) (.fork (.fork (leaf 13422518344) (.fork (leaf 16309125196) (leaf 1925339))) (.fork (leaf 1990875) (.fork (leaf 77524764762243) (leaf 83417800140907063963435012))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128104447402149) (leaf 135801968418967)) (.fork (leaf 106115288703145) (.fork (leaf 125907840311429) (leaf 137826103698209809360273604)))) (.fork (.fork (leaf 140244250521373594172850320) (.fork (leaf 102158438020456222074355730) (leaf 139104664461525))) (.fork (leaf 139104664330421) (.fork (leaf 134705544077493) (leaf 140204310323415))))) (.fork (.fork (.fork (leaf 135805189939383) (leaf 4211027)) (.fork (leaf 4243797) (.fork (leaf 4456839) (leaf 4522395)))) (.fork (.fork (leaf 4522421) (.fork (leaf 4489675) (leaf 4473317))) (.fork (leaf 4506085) (.fork (leaf 4489725) (leaf 16643981323)))))) (.fork (.fork (.fork (.fork (leaf 16644137080) (leaf 16643981331)) (.fork (leaf 16644202616) (.fork (leaf 136349643374616) (leaf 16643981347)))) (.fork (.fork (leaf 16644333688) (.fork (leaf 136350717116456) (leaf 136350985551916))) (.fork (leaf 136351119769646) (.fork (leaf 136351522422836) (leaf 136351656640566))))) (.fork (.fork (.fork (leaf 16643981371) (leaf 16644530296)) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 136352864600136)))) (.fork (.fork (leaf 136353133035596) (.fork (leaf 16643981403) (leaf 16644792440))) (.fork (leaf 16644923512) (.fork (leaf 16643981427) (leaf 16644989048))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [17, 27, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.sepC 20 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 26 0 [27, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 27 0 0 (by decide))), (sz.lift (by decide) (m.bitC 27 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 36 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 3 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 1 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 15, 3] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [17, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 3] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 45, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [43, 45, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [57, 51, 27] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), (sz.lift (by decide) (m.bitC 18 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 33 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), (sz.lift (by decide) (m.bitC 51 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 2 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 15 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 23 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 49 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed34Bank.Shared0


namespace Packed34Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed34Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x20c1c0d0606810302036000c1ff507fa03fae1bf40bf501fa0efac1be80bea09f401f5e1ef40ef5037a0d7ac15e805ea1cf40cf5c09e811ea00f41f7583dd01dd436e816ebe03741d7506ba815d025d601741e75073a033ae1a740a75013a0e3ac18e808ea08740075e1fb40fb503da0ddac1768076a1db40db5c0b68136a01b41eb583ad01ad43568156bf015a0e5a832d40968116b005a0f9a83cd01cd70d9a059a80cd074d60d340535049a009af0f1a071a818d028d602341c35061a021ae083400350fea07eac0fa837aa0bd403d5f0eea06ea8175413a803ab0f6a076a81b506b57056a016a87350335604d408d5006a0faaf07aa03aa86d502d5603541d5506aa02aae095401550f2a072ac0ca834aa0a540255fc38a818aa0455042a002ac3f281f2a07941b95c1728072a1d940d9581650265403283d2bc1d280d2a1a940a9580a5072541928092b8225002543e281e2b038a0d8a82c500c57c3a281a2a0515048a008ac3c281c2a06140a15c0428382a0c1404158205000543fc81fcbc0fc837ca0be403e58779037940bc813cb807907b941dc80dcb0d72057280b907397e0ce404e50472803907d960f6407650db205b2e03641d6506b202b2c12c802ca1e640e65e06641a6505320132c38c818ca04640865c00c83f4a0fa407a586e902e9407483b4be0da405a504d200d2c3d481d4a06a41aa5c1548054a1ca40ca581290229401483e4bc1e480e4a1b240b2580c9074941a480a4b8249004943c481c4b03120512808907097f830901094104a00241fc583f101f143788178b80f1077141b880b8b04e200e287b103b1781b106b141588058b0e62066281310231700620fa283d101d161b440b4501a20ea2f835101514128a01441e458391019143488148b8091071141888088b0422002287e103e1781e106e141708070b0ec206c281610261700c20f4283a101a161a840a8501420e42fc1908090a088500420f82c1e080e0a1b040b05c06083a0a0d0405058241004143c081c0bc0c08140a02041c058301010141008000b87fe03fe40ff037f305fc01fc877e037e7c0bf013f201f81ef983be01be435f015f380be073e419f009f3047c007c87de03de781de06de416f006f30ebc06bc815e025e700bc0f3c839e019e61a780a79013c0e3cfe0c780479043c801e07ee60fb807b90ddc05dce03b81db906dc02dcc137003721eb80eb9e06b81ab9055c015cc3970197204b808b9c01703e720f38073986ce02ce406703a73e0d380539049c804e078e60e380639051c011ce1c380c39021c041cc00703fb20fd807d9e1bd80bd901ec0eecc1bb00bb209d801d9c3db01db206d81ad982b600b6439b019b3f026c046c803643eb01eb303ac0dac82d600d670eac06ac81560256601581e59072c032cf0d2c052c8096071660c580459042c002ce1f980f9903cc0dccc173007321d980d99f02cc04cc806607a660e9806990d4c054ce02981c99064c024cc113001321f180f19e07181b19058c018cc3a301a3205180919c02303c320e18061982860086438301833fe04180819000c87fa03fa607e81be905f401f4e1de80de902f404f4c03d03dd20ee806e9e1ae80ae901740e74c19d009d208e800e9c3ed01ed207681b6982da00da43ad01ad3e0568096900b4879a039a606681a6905340134e1c680c6902340434c00d03f520fa807a9e1ba80ba901d40ed4c1b500b5209a801a9c3d501d5206a81aa982aa00aa439501953f02540454802a43e501e5303940d9482ca00ca70e940694814a024a601281e2907140314f05140114870a030a60428082900140fe4e0fc807c90de405e4c07903b920dc805c9f04e400e487b241d900d930d64056480b207327066402648232003261f480f4903a40da4f05a401a48752035260548094900a40f24e0e4806490d240524c049038920c480449fc109000921f8907c403c4c3710171203881d89c1b100b120988018987a203a240d103513c151005121c880c8981220222401103e1383c201c243610161301840e84834201427c121002121e0907040304c141004121c080c09c0810101200081ff183fc01fc437e017e3c07e03be20df005f1827c007c43de01de381bc06bc415e005e30e780678813c023c7e00f01f7107b881dc06dc60b7003710eb806b8e0570097100b80f38c1ce00ce21a700a71e02701c7106380238c10e000e21fb00fb1c0f6037620bb003b1876c036c40b601363e01b01eb107580358c3560156202b01cb1c1960096208b000b187cc03cc40e603663c166006621d300d31814c024c402603c63838c018c4146004630e180618810c020c7f800c07f441fa207d01bd182f400f443ba01ba381740274403a03da30768036886b402b4780b40734419a009a30468006887d403d4703a80da882d400d461d500d5102a804a8f8054079441ca206501a5182940094438a018a381140214400a03f2307c803c886e402e4780e4076441b200b2304c800c887a403a4703480d4882a400a461c900c9102480448fc01203e220f1103880d88c162006221d100d11c0a20122201101e1183840184414200423c3820182204100811800407f841fc00fc386f802f8407c03bc306f002f0827800787c3dc01dc206e01ae182b800b8439c019c381380238401c03ec307b003b086d802d8780d8075841ac00ac304b000b087980398703300d308298009861c600c6102300430fe00601fa107d081e806e860ba003a10ed006d0e05a009a100d00f50c1d400d421aa00aa1e02a01ca106500250c114001421f200f21c0e4036420b2003218748034840a401243e01201e21071081880288602201c2106100210e082000210fe007e0c0f8037820bc003c1e1dc00dc102e004e0c03803d820ec006c1c3580158202c01cc183300130411800183f0fa007a081d043680168301a00ea083500150704a000a087900390606401a4105200120f0e20062081100210600401f8107c003c0e1b800b8101c00ec0c1b000b0209800181f0f40074081a006a060a8002810e400640e0480088100400f80c1e000e021b000b01e03001d0106800280c120002021e000e01c0c00140202001c0183000100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x20711f448b4a613e60cf306f982f6c117623909894cdd4414620d0b1714c33cc6c5308f31f58498a610920ad305c582cec4453315105644f0a61b4230f106c88b0c450513829842c839e250533bf106c783da45f913fc9878a83c7a5f930c0106248325417da2f490bf782d441ea23ac90474830a4100e0a0705dd829ec1b8e0c7b1964839024d930cf3070d4eb264e9222c91964c3dd46e9122c98600831241c820dbb063d82eec14f60dfb05038f98417112f49865c8a5226e930ab5060649d2618020c4906e383f1c17760e7b06dd8201c2ff6364107204a52618920c9519248ca24115208e90468830a462820cfa9924c25045892344919044b1264212344986c188e2416de20711824c23cc13e61ff30679837cc10160bdb045d82d6c47212389840082f645a223e8906798302c1a160be107e0828c27d130801047982cec1302239107e0889c265130ab5040e8a22410f60bfb05e38ac241819288994f88312261130f1f044282dba7e130bd1078f8221416de3f7110384ac2618020c4905c483e2415420ca90720823441b760bbb067d48426180209b50560824341f120fc7073d85fea64130c49064a822a411d20c29040382eec19f60dc71f28823427fe30f6d1b784bfc61af608269bf8cd14413e527f19a388277277e30ae105b782ad4158631d105e3821ec1c4e25509cf8c3db44d6129f1857d8389c11a20aa906264bbc61eea0e409b78c212415a6099d04ee83a7416ba0d5d1678c2b2418660a4b040582aea51e3346104004c3c6586220b09078c2f4414613f71864a8377415a608f304f987fcc19e60df3040582f6c11760b5b118888e441ec60b630bf783c141e3e267184d182e8c54e308bd0411830ca44e30a31061d8202c11153471842482b4c17160b3b14a882b2240e3080107d083584130137b185138389c124e0bbb043d835ec1b76080705fd83e1c55a2235094d8c389c10f60bc690d8c99041c813eb1840082584174209809358c212415a608f304f9833cc1be60b9b0425822ec133a09dd1ca882b2241630ab505268289c1c4e0bbb043d836ec100e0bfb05e38a4c41b1e0ae11ce882dba52630c49064a82074181a3a311b18c23a419d20c289d18c300417120f8905508d58278630c73062a4b0c6192a383107528363a70630c95057082a9416dd20318439830ca7fa31ff107ba831b26fa30b87043d82a1a77a30b6707a94af4617360c5b067985fcc1cb60b3b041d88e4273a30ac318e84a746133a0ac898e8c2ad43fda090c9f68c30041a72093904cc833641c812ad1860083124192a0c85054c832941af22c11072083354185209f1040e82e226ea30ad1040282f441e3d2b51856482e44130123519728832527aa30c01050887f841c812551864e8313272a30e9d14a8c3d741865315187ce830ca42a30a2905644f946136a090c9728c2de411aa09789328c2a641a713a5184798a94610c209809928c368c18652251845e830cc1ab6345186f9822ea48a3084904b4835a41591305185c58212c14960cf306f98202c17b60d5b055d88e461bba0ad307b182d8c1446092314c8c22f415460c3290c8c33cc11e60e6104c04da4610920a2b063582ee418aa08b90ff2820ac159217f306254e24619e60c6a9448c32741c9930918bf283e8c17a20c550635833cc1bd60e1b068682b3246230ddd07c18f5825a230801072d82d6c19e6080b068587fcc14620ed104c04d846192a0d39071c822141bb1321187798286a44230b9b11508316a58230c9506f2835e248230c5b04ee4e046121a0bbb06e34c04611e61ff306798202c17b60b5b1d204ef86171209a106fd82eec1ef53de187698d08419a608d3050983e4c1a6531e186fd87fec17760d7b077382b9c72413ae185ad8202c3fe532e1853d8379c68413ce185ee825ec51c20d7b043383ef251c30ed306dd831ec66420bbb053d83e4c16ce0de706998284c19a53d618621822f25ac30f891ab0c39c41c812561862482e241f120df107d8830a27cc30bf106144b98619e60bda9b30c2aac1d560cf3077982f6c12b63a409e30c202417da0b889a30c31841ec209809c30cee843fb20acb04e5833cc1be60e5b0fed8e902774308011ad08e90416b6080b0ff98c6826b43080105ed833cc11e631a187a08260243430c0105cc836641c820c9f066c82f1418bd32a1867982e6a45430cf30bf98396c10763a409250c2fc4171138a186cc8266461430fbd1050c3b641c813f2184b583d8c2fe6083a9390c2ee419320aee9590c390466430dbb063d82eec14f60b6706f38e486684208d29490c8d04171131219a108334a42430ddd04958396c117a0dfd1d10c7ff41df12a2185308238413012221841d831542fe6096a9a10c32541da60f7305b9834ca60430bdb07b14808613320d991ee04bf06140e0fbd13e0c29ec1f4d3bc1860082f7415320e991ee0c39045b830fbd04bd835ec10cd39c184f88268253830bbb06d34c7061e2a0c2890e0c33cc1cb53ec18643824e25d830bbb06434db0618020da7043382eec1af60dfb04bd83e2413820e409260c3bcc2fb538c1862483254100e0847061483c5417f137418ff882e224e830f6305b18ad0614463c8099a0c369c46830bbb06fd4f506117a09a305b183be417b60cf304954c5061776080690a0c29641eb22a41040f4d9061712264184f8830a27483384106ee4a9061c0a0fa3077c489061db20fbc9e20c2f7419860b4307de4910617b60b629c20c2d8c1ec60ea30611822f27f030f59049c4be061092091d056949e0618920bdd04d2821dc139e0edf061f82cfc1a8608c307de8369c1f4e0bbb053d837ec140e3a8185c483e2417e222818638830a279030ea3045e4b20610920ad30fe9820cc1591288187528325261030bdd07a18250c1f792f018be68348c1ec5270184618350c1f792b0185ee836ec12f60bbb06bd8321c10ce0d39046183ef262030e410614831ec14f60a069b00c200410920e3f07df837fc700122018400821241f5e0c6f04b78e00613020ac904f9837cc1095) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd5b078f85fbc1de60df30491831441d720d2b0425822ec18660ac9070a837e241eb0deb070d8396c1a1a3fa493bac2f6c19e60e5b06d08ad5246eb0c9507d183c7c110a0da11ada4e5d610020b9b062d833cc2fe608f306f58386c1cb6083b06868fe941a820da304c0828846a8a0ccc943ac20041bba0b830421822f41cb60b5b06798202c1a161ff305188350454a135b5857a82bb469aa0eff145a828c41a16088b06798202c1c360e5b059d830ec796b24b506b1822347f4924b585698e2d61b462c34945ac2b4c10a20a511aea8d0d41b4633351d9ac33cc566b0b3b161a4ccd610020ad3060582f841442363506ce8323418660ccd079d83bcc12353635842482b4c16ba0ac905258202c15762c3586ce830ca686b084905698f7541aba0b5d056482e2c14960cf3040582f6c157633d586b18388c18653dd58746832344da935d5856988b5465aa0b5d06ce83a34191a0c3306d189b561ac60ecd156ac9b2417b532d585d08d80245ab08bb1e6ac37cc13e63eb09a6ac32541e1a3c29187c8ad5416b62f050405832943fe63eb106c74ad561002084906ee82b4c76ca36e506798302c1c160a2b05ed835045c2a0fa307518368c12c608bd073e8de5412360ef305e583cec11720c33059482acc17720d509bcac20041092231505f08288410422295066682ca41a1a0d511a4a82fac10360ef304058252c18560c69045c82a5417712295842482d7416523495842482b4c15920d5106258292c2fe6080b041582aec11720c33198ac33941771231584248fac4174209f306f985fac1a1a30e505ae82ca46c012e1586ee8358c18fa08bd0bfe82ff4442b084905698b79412360d1b077985fcc1f160f3b04dd88f9419660b2906198af96159233e5870a839ca47cb084905ae8bb925bcb08490566827341a1a0b5d0ff585fcc18962ee5859482b226dcb080106ee823ac1bd60e1b06868e394159a34e58bfe8288414e938e586d18d51461cb0ccd064e821d4156a0e4d14d88283276cb0ddd05188342c1616088b067983bcc101608f306e5837ac1c360e2b061d834347f4a0fa307518258c117208bd073e83ee42fde3eb106c78dec4193a39249fd2cba641bb92fa58bfe822f26f4b08011ab48ea94178225a50518835041302263917a24969615a20bd11b9c83c7c1eb21ff9042382eec144e3f049d52c3774784a0a31076882f441ba20f1f1492833cc17b60b631d5483d8c1d4608bb045e837cc14460c9d04f985fbc7d620d8f1bd88e496156a0e4c9492c20041802084906248325411e60b8b04c082b2412820a29157c4f096578a0dd1101282f6c19e608f305c588012404b08491d5482aec10160b29052582b22578b08010600837741a82254507208bd1419e60bdb05b18eaa41ec60ea3045d822f41be60a2304f985fbc7d620a9906c7825e46f620b87043d82a1c7e0a0d3897a2c200411e60deb070d826041a1a0a210666835746a8b0b5d131449516100208490624832541b760c7b05dd829ec1bf60c8705138281c7e0a0d39049c828646b0a0cf3047982e2c1bd60e1b1f58826041a1a0d8f05108333416ba0ac905148a2a26b0b084906ee8382c11560bdb05b183d8c1f460ea3078f822f416b20a2304be83d7c2fde0d51064c838a41a520f9f05e2831127e0b080d14484bc161002084905698396c12b60d5b05ad833cc1de60df304058342c17b6091b042585fac11761ff3068689fe4400a0d4104c082884159a0ccd06d182d744451280587ce82b22600b0c99069c480161002084907688374456a127f986008212418920c951688828c412820d6105e88374416de0f1f0564828a451f20b6306c18dce455f30e4107dd831ec10f60a7b06238281c63823750947ccdee415a530f9860082124192a0ad306c8836341f1a2e59154c82f041b0227b9072d8356c16b60cf306f98202c1a160bdb0425822ec3fe60a3110388fac417a20dd105b78363c1e3e0ac9065288ae41b060b631bdcc368c62a127b9864a837745a720d83118882dbc154a373905188342c19e608eb06f58386c1a1a22b9078f83e8c159a17fd053a48ae618020f59049c8321c130e0bbb06bd8211c104e1ff90450828326e730ad105e883c7c1eb21ff9049c8f4e65d820846969ccd5a414620ad105e8837441e3e3c3906c78fac411e6263984f9833cc1be60bdb045d8eaa278730c9516ec839541eaa0ca507928dd4416de084706b082eec6c020cfb06838361c1452382904684b76610920c491d6c82f6c19e608f305c5881c415920b6f051489d6275b30c4906ee82d8c75520f630751822ec117a0df30511827cc2fde207107a882dbc4eb30f591c6087fe417760c4705238321c10f60a7b049c8301c11f61ff51ce0830a25cb30c95192c8fe646ad23f0905184c966192a0e5b05ad833cc10160d0b0ff9828c440e20bd118444fe66192a0ddd118882dbc110a0f1f05e883e8c14620d0b0445833cc10160deb070d830ec1a1a2e9985668358c2ffa0c7d045e4aa6618022c311af48250415820b5107608b4442fde261906c7894641b06231105b7834e4190e0e8705dd839ec100e17fb1a5449466100227291ab4828c47d120fc106798302c17c12619990c8fa245a523eb0990cc32541b06231105b7834e4190e0a8707438261c1776087b073d835ec108e08a706738209c155a226905aa8c4a26bd30c010624839041b760fbb063d82eec10f60a7b067d837ec1a0e0c8706e383c9c188e0a071a548363c48d217ef0468828a4195209ad1a348f9a41b06231105b7834e41e260c589ab4c342c11160cf304058c5a616760c3b1d544f9a612c23e8905d08d80419e60dd11934c342c1461226986c182834175a08d29a34c25845a2124698624832541ea20c2904d489ea417a23fc91ba849ea614620d0b0445833cc10160deb070d8396c16760c3b06868eaa41b060a0d043a833341aba26289d54c377415a60b6307b183a8c1b462a709a54c3124192a20a91454c30a411d224a09054c3124192a0ce9065483e224e53094105a88b4442fde) (ReplayFast.packedGroup 6 0xc0905c9825b261c70ddd04ca8914417160f8b19b18312a76c70bd910b18ff0a66c70cf3077985fcc17b60d2b04158dd741e723a2098b1cbbc41419216384008300410920c4907688374417a20ded1951833cc11e60b8b04c082b2412820a2906148d68c7a460e99075a834e4560209870720835ec1eea23229ad1c3004192a08531b218cc841baa0e411f5883b6411ea090f04f88ef8265470c01066d83b6c17b6362306b183a8c1c86087d1e918214c6c8633211a1083b9c17760c871e2148c8e104e0a0c9e91c300417ba0fbd12ae8369c17760c8706e3824e41d423e429b11c377417ba0ed3063e8390c164609fd05998cf0a68470cf31211c3b6c17b60d63063e8ba0a40470d5d17214ff0e48862ec305ed833cc171624511ede4cf0e7d860fbd074c834e4190e0e8705dd839ec1dce0ce713414fb0e4e860ed29761c377415a60f69123e833cc167620f506d183a8c186608bd0599821f417ba0ed306f68b50c1f7a274386d383e9c17760a7b05b38379c4d052d4385ba8214c6c863421077382eec1b8e3e43855a828325c87354504ee4d90e180208d319908339c1cf60e871e21c34e412720a9910504910e10020849072d8356c19e60df307058342c109624511f5e4ae0e1bba084305c1822f41ab60b5b06f98202c10961ff312288fa0e72da28749741c32cc1645368399418247a4d0734211d41c34cc172608d29941c9c0c12b60d5b0779837cc1a560ceb048d83f2c2fd63f03879c8343417a22d3c9381c2f446ff93b0385ee8201c140e2ddd05dd829ec190e0fa7069c824e41d3222409081c33cc7c0708f310384b80e1c260d329b01c2eec1eb23ec09d01c334c54070d1307de4c80e10a608d29101c3e8c16c60bdb06798372c125608eb06f58386c1e720d0d169e4dff6192a0d831188839bc154a0f691ede8c7f419e6247c92fece8f41f7939fd84008faf4109131fd86ee82b4c167620f5065183e8c1b460ea3048f830cc117a2cfd8599821f461fa0f59046c8957261fb0c950769824e4190e0bbb042383b9c180a0895069948df61bba0ad306b18f47418fa088d045e8fe9417fa091b068d83bcc2fe60f3b04dd8cf941865227d85698367418660da31986491f61002084907058342c7d79207d853a833327f7b365d04188321c17760efa9ddec2eec1cf60ee706738e4827b7b0801042485f6c18760ef304058242c11163ebd851883504617936bd9ab48200410920f690518835045e7a20bd1d5482cec19e60e0b185ec2ca41aa120bd85ed833cc5e892f3d85698e90414a20bdb1a1a833cc1b462b349e9ec31741d652d3d84008c4f41bb9253d84ee8357416ba2fdc989ec3e8c13f20acd068182c8414e9263d9bee837ea747b0e99069c4a8f615a60deb070d82cec1a1a0c3306d183b32707b0e9b042e4a0f62fb60ef304cd821727fbb0d2106344bf76431a0bda9beec2eec118d27dd86b883aa277bb0d5d06194af76159233dd85ae8277247bb0ba3050a837e25bbb0c0104038281c17760a7b0643831ec6b393edd85698ecd417b536dd86118eb724dbb3a9d04034eb7610860f62956ec37741aba0e7307018273259bb085512288a37416c538dd850483b1251bb2e6105c54c376654209dc906ecb2747ebb09dd05ae8ec726ebb0ddd042a891441ac60b630425831f41be60d5b045e4957617ba3bc107de834e45d820da69f2ec22ac18892e5d85d1830ca6cbb0d39049c8236477812a5d87dd821b410f60aa69e2ec36ec18f6097b05dd829ec1af60b6706f38219c17ba0ed319908d08410a60b9306698f6761f7a2d9d8509834ca6b3b265107204967617760a7b0643831ec1f4e0d39174ec390417320fbc934ec369c1f793a9d85dd82d9a553b087b07b34ca76192a08850642833ba593b0ad305cd8316c19e617f3059d820ec67a93f1d97f6837447a3a0d5d1d8ec212415a60d9d05ce8b3c27a3b084906ee82e7415920b8b07c5833cc1de60cdb05ed8246c1ac60c7d04468390c2ffa08cc9e0ec37741c360e5b17d282332703b084905ce8223415920fa904664bfb610920ad306d183674173a0c33055d8202c1496338c9af6c377417060843045e8396c12b60d5b067983bcc1be60b9b05ed8246c117634ed06d18fa3269db0ad306b18388c18660d5d04468d5b27edb0ddd077f8e73442da0b830421822f416b6080b0ff98e5b26adb09dd077a8233272db0801076882d841301216d8400832541efe3c29057683b4417a20dd1078f822146f5a0b5b040587fcc13020da104b08bc14194a0d8e9bd6c200418020849064a83774154a30cd1492833cc18160a2b063582f6c549a0d63063e822f42ffa3d2d045d832ec15760df30bf98202c13e6082b05258260411720ac91002825041c820f4113e685fbc11ca0db89e96c212415a637cd061983574193a222d056483e2c18960ef30bf98246c3fd60d0d0466488b610920f2906d082ad4691a324d07af82504102a0be10412831526f9b0cb3056949f36192a0dbb07dd82eec10f60d870623835e414aa08049ce6c32541bba0fa3075183d341e3e0885106682e6c19e60e5b045e8210c154a0f7f076883744524a30cd84088dce2419b0801064a82774193a0d6d142683dfc78520ed106e88a934429a08bb06f9827cc6c9a098090a6c325451f236011b26c2504156a0aa519264a9361b4230f89926c30041c9a0a2705dd836ec1c82081112d24a13610920ddd0421822f41ab60df30425822ec571b28f919c6c37441591238d8659830ca7b1b0ddd06f58386c1cb60d0d045e85ff41599218d8679898a27d1b0ddd05698210c117a0d5b06f9822ec5869228d8678833b2791b2b3505694b23617fa0e729a46c325416b20915049c8f4e42ff1208d856982e2c1c9608eb070d82cec586a330d8400821241bba0d5d04ee827341dea0b9d0bfe82b241c2a0c690690829d24c1b287507bf8bfd414620d0b0445833cc10160e1b072d82cec18763cb511ba883d25feb0849064a82b4c1b2228b5077f82bb446ea277506b1836846b6a2b5504428321412b6))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xac90ff18385418aa0e731903823b413260bb105a283e141b520ae51eea8348c1f71320784c988a3416893c078569830cc16760cf306858322c11560fab063582f6c14762f0107b182a74173a3b1d074687f8c63f60ae507c282224176131fb84248315417520a30977dc21241bba366118088deec74820bdb0fed833cc1be60b8b07258386c1d7609cb064d8c5ec117a0ea319bd82e741591337b86ee82d741b3a399b070a88e6c1ce609031c304c5ee1002084905ce82b2416ba0d9d054e8e66c1b460e1511cd8a3c413020e19164d833b250f70d5d13dd4c1ee1cb62e9b1fddc33cc1c4630209bddceeec4f770d9d1ccd4eeee1002084906ee82b4c13a60da306ae8ba6c16c60bdb0bed87f6c10760a9d05ce833cc1de60df30bf982e2c1c9608cb06e582cac11d60e1b049d83aec1c560cab043583d6c1c760bab064d825ac15920e15073988e6c1302363b061182234117a0e0304664d8ee1bba39db04768a0ec2fba0a93156e87f8c150a1fd1045c8d96a50770ddd045e8264c14ea0f350412833c4139a0c550fe88ee6c12b20d1905a28261411f939db840083d0410020ddd1bad8315451b617dd05498ab743fc60a850fe8822e468360b411c6dc3e1415c928db86ee822f41e6a0ced162d8264a6eb70ddd06ca8d56c117a0f35047e8304c178a09929aadc20041bba17dd054987f8c150a092505a0821126cb7080107a08d06c19120c550572836c41f092c5b84248315477360d19047e826144f361fd106d4825641689279b84fa8273277370c1305728246411f9239b840085f447fba09cc9acdc27741aba3f5c9ccdc2b4c5d360c331d208b98416752e9b85698396c1ab60cf306f982f6c11763c9b992882d8a593708010fec8308471370ce104c04a26e15a635ed1d8d88c441ab60df3045d8a2aa76373eab17b54ac6e18020c490458832c41b120e369a8dc2f741bf617fb05dd839ec1b4e0e8707de823641271261b85ac824e274370bdd06438feac17760853134e4b06e15060fbc9a0dc25441f71241b85ee8201c140e0e0705dd829ec1af60b6707d382f9c61552beb86ee822f41c860e5b06798336a6bd70a0d064a833741a260cd307a983dcc175a0e5d1375c344c19593aeb87098abae16ce0cd29975c34e46fa20a789e75c384c19a52ceb85dd82e64190e0d389c75c369c7d860bbb07b982d9c11a52f6b86ee82b4c1b3a3f2b19358837418660add059d83cec157637ab067983bcc10160bdb048d8292c1ac60c7d17d28e07264d70d5d1f8e8deaa78d70ed304038381c17760d7b05b382f9c5c0609529fd5c321c777a0e869bd5c8df417b60cf310464aeae1bba0b9b062d8b27419e617f306ae820ec1ac60c7d04468f0727d570da305698f23419e60d0b06ce82e74763a0c3306e8828c445aa0851199a4a2ae716a3f2a9855c3ef44157342119014fcae1cb6095b06ad833cc1de60df305ed8252c19d6091b0425822ec1ac6080106ee82b4c1c460c3319868e0742ffa21129515c3c3454262b8307b48d0aa58570b5d14024d0ae18920ed318658e52c1a3a0b1d078e8227416fe33e306b7837b467970c0111658b44c1e460eb5074c834e456020a8704c3821ec1af60e27041383934141a0b51177848b2e11b2085305ba824e410da0c871465c2eec194d30cb862483b4c18ca0a6504b28cf8c10de3d4b1689823644c253d4b879183a641a7237d1073c4e52e7e66314a94a5c214c1f79314b93458cf8c1cde301306e883b441002084906248db8c19e608f305c5837ac1c360b3b04c082b241a1a09410514830a412c20a0f050e8325415a608e913a48862c1aba3e8b0599830ca43173cf304664fa2e12ba0bf114908eb8a4d170ca306d183a8c67c60801042483124192a0ddd05ee82b4c1cde32b3045e821f447e60c33059d822ec15760cf306f98202c1736247d04f98292c1ba20f4d076882b2413ba09810514835b412823eb106148283c1e2a0ab5047489d24141a307307de8369c6f660bbb05f283dcc138e0bd491f9c2ccc76e60cf317798316c2fe60f0b1f79837444c513ef39cba828c25de70bdd1721835b459e63ec307de82dd47c853cf3843a8f90a59e70bdd07698371c1f8e0bbb073d8369c1dce0ce7123983ef24ee72b8d04244edce17ba0ed305cd891f41ba20f4d0768827741f3a0d6d110082504156a37b307de8c1cc141a0dc707e382eec1cf60ee70673891ce1a66342106c98234a60e70c0105ee823d419062b209bd9c3004192a0ed306d382e9c1f4e086705dd821ec14f60d7b06e38311c1bce097b0506834cc1c82089507508301265670849072d8356c19e60df307058342c109608bb15c68e7f27e670bd91d994bcce16a20dc1045683932766708490624832541bba0bdd05698de4c40a636e30679823cc17160deb070d82cec1a1a26d3061983574783a0ecd043e831f41ba22d1306b182b2411b2083b0514824e42fe60c29064383a1c18b60f1505dd839ec4a7a084707738339c1ada0c051a1083c0c11a526d386ee82f7415a60ed304e982ccc6ea617dd043e8864c5a2608830631824e45c260d329ba9c200418020ddd07698398c117a3d8d04fe83b445a260981074c825041a722b0107208321c1d0e0f5905dd839ec61fa0d6707738339c14c609731a108344c1aa5205386ee82b4c68460e5a9bc9c2b4c19460da307518864c1cb60d5b0679837cc19b608bb07218b3f418652193842483124192a0ddd0569822f410fa2d13046c824e461fa0c87059982eec18660847059d82aec180a0cf3040583c5448fa0a4b06148374442a12d1385ee83ef44aba360306d34a44e1d9a08cd1089c388414e93e13856e8f0725c270c8705dd83b9a4c2709391e9c82fe25427341317f18904c183d3c13842182e0c11793413858f8904e1f4630e31409c2f446027247d06798f6f441e92fe395c18da0c76c635e304d78cf8e462223e385ad8202c3fe620709af1c3e8c6dc60cf306e5824ac11d60deb070d8fc0a6dc70ddd121182b4a75c70c010769836ec194e0ee70720834cc1eea) (ReplayFast.packedGroup 6 0xc9506ee82f746a3e22e71e2f8360c10860b83045e8396c12b60cf30779831ac17b60d2b12078358c1f46081f04428dc7c593e0939069c8850411b221a11b6083ef278bf0f6305ed85f6c10760cf3077985fcc1cb60f5b04b58903c192a0bdd1b678dc7c593e24cf068983c4c1c26362f064f8fb0c17260b7305e283ef411a60c5f05b38202415b20b1514474b27e18920c95076a823a419d20939069c830a44342241a9b8fc321c1d0e3a1b05dd839ec1a260ee706738c4826a3f0bdd06dd831ec12f60bbb053d835ec16ce0de704338d084429e08d31c5b8334c1b262a029a0fcfa3c17b617db041d833cc1de617f304658372c15560e1b072d8236c12760b3b075d83d2c1c560cab07ad838ec18b60da11b774bbbe708e09889b77c200410920ad31e47830cc6bda0e310498834c416620817073b83804160209b306d183574183a09dd04f0822dc6c5e2c4f1a5783124192a0df504fa8273418620bd1045c83adc475e3baf07398324c15260db704048245416b20d8905c48271418e208e90663830a410f60c069dd7c2b4c1f660815134748ebe1bba08bd04ac8fabc435e0a9505c283df41b0921af9e6b839ca7d5f0c1304db823f412e20b1906c4821e410120a9505a2836da695f0c95074a836541ce60c9304fa8273418620bd1045c83adc10f20885055b8a33c1ee60b5305b38339c17760e7b06d383a1c429e388e9b17c32541bba0bdd076985f8c1a260e13069983b9c1bce0bbb053d8321c16ce0fa710a783ef413fa0853045e8234c166a08fd04ea828641a7125cf85c78203c146e0c17068783a3c1e1e3c8e9b67c3124192a214f13c083e9c11d20ce9053d8281c185124cf93878dd04551d28cf85ee83b4c7c9e214f16a782eec1dce3421069982e4c7f56364312fe4b53e17ba0c8705b3834e41ea60e9914a54853e4e020bdc9f27c3b4c1b4e0fa705dd829ec16ce0de71a108ea3c1a652c4f85ee837ec4e1e0bbb04618350c4d39204f869b8273c125e3c8e9bc7c38fc167e0faf12078d084184a0fc5064f8317c1e260a5305a94a63e1ec63e8f052183eba7d1f0f6317c08d7b26d1f0f4d051849a3e1cb20b029d47c2e4c16a52a8f86008f1744e1e2d609e47cd23c5c1e2bf69a47c210c491f221115fb4e23e7f02365c9447cdf741389308f864a83a94171d3f0f8ff2831525e1f0cd31b87c9b741851270f86fd87fec17760d7b077382b9c62412d0f86e382d9c17ce0a0d1a1083eb411a5210f878d8803a7c1f32110bed4b83e1bba0b9b062d833cc2fe60e5b041d8b03a781f325106b14b03e117a0ea306b14903e10920ad306d282e9418a9200f8716833b27fef0ced0fed837cc193527f787b28361277ef0e0904b64afde10020ddd1acd835b471ce0d83144d82ba41dd209e906f482fa41a2e0b37076782f3c1c5e0b2f0657824041e020c3d049e8c6dc7fe208ed14bb82b4c1d2a0e2504128390c19b60cf3049d82cec1d76099306ce82b74528d2977842483674173a0add1edb8368c436e0ac9070a8c1dc19e60e4b0555823ac1c36093b075d8ab5a60ef08ab07d5831ac17b60a3b062a8358c3fc60d2304448e36a7b6f0ad3061982cec19e60cdb05708390a636f2cb70407486de17160f8b067983bcc17b60ceb048d8358c14ea088d04664b2de192a0ea5159b492de553a08a69c5bc3b4c1b760c7b05dd829ec16ce0de706998d08479d52b3785698f174486e0a430716833b41e360c9b0679837cc17160e4b04758386c16761fdb053a836741866227d06d18e0741ac52437842788b9c153a0ad3174b8ee5c4eae09d306d183574173a2dd7040a828545dcd2dd784248315459ae0cf305c58392c155608eb070d824ec1d760ac9156bccc341ce60da91e6bc2d1413252cd78645822ac1f560bdb051d82ec41ac61fe307c28348c15c927579fcb82a54192a0ad306ce82e7418660b3b079d833cc1de60c8b0455828ec1a560eab069d82ec43fc62a41074983e14129e0f4505a782214119e3ed105298feaa7f2f0c551d8e87f94182a2ee69dcbc2b4c18d60e6b04b5833cc1be617f3070d82cec1936083b06768e2d469d92e97874a836541b3a0b9d056e8885c1b46389705a782f14724e21469c4bc325412e20f131e8b8348c149e0c850772832641a720945127382a1a7a2f0d6305ed85f6c19e60ef3049583aec1c562a41073982ee419260a4f194e8feac60092217864a82b4c18660b3b079d833cc1de62147069583aac1a760bc5152083a4c169e094f0662825c4110a08f106c485fec6a360e7b06cc83a1c1a712ee784678253c14a63fab1573c3254110a261a9173c3004182217e107204d39e1ece24e7843d83d1a71cf080106ee8c1ec4f0e2d67177d83ba413d20de905f482404187a093d15c34b59e15a60dc5074a83654674e366118088deec74820e2505ed87f6c19e60df307258386c16760c9b161a8200410920da306ae82a74173a0ac911cd8260419c20cec99d3c20041bba0ee904f482fa41a2e0b370767838bc165e0caf0480830f4127a3fc7047683894104a0a250fe78213c119e0b4f078982b0c14a60f5305b383d9c1776087b040383d1c7c4e0da306ae82d8c17b639278679824ec1d76099307394f89e18920c95056983674763a0c3304d482cec18520cf304f282dc417b60945178083264149d3fc7840782e7410920ac905ae83674153a084905698dd1c598e0c33059d83cec19e60ef3068582f6c1d560d3b07b183a4c1d1a0cc506d4828c2598f0da305b182f6c19e60e4b075d839cc1a8a2f4786e8831a26e8f0ad304678202414a6324710a3833cc12760b3b075d8264c528f0c3318a3c368c1ce521478645822ac1b560a3b05d8824943fc608449923c30941b420b4f04b883c4c1b12384786fd87fec17760d7b077382b9c68420b5293c3c2e2c7f76338695c3c3674530d3387856982e2c14960cf3040582f6c15763c9a94c3c2124780e0da306ae82d8c17b617db0fed820ec153a0b9d067983bcc1be617f305c582aac12760ebb0545838ac1956086b071d8326c12d6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe1306d383ef4429e4d80bc28c281c14f60c7b07d388b9c429e3b02b028c20041e821fd8bfc8c25c41e26080905298bbbaef23097107898d47c589e22e707c456e4618aa3891047952e461de617f304ed820ec16460f62bec8c2bac151a17f4b6c8c33cc17b60b6307d18dc7ca6425721044f566467c9e3080b4c8c3e2417120a7128c8c7fc41c816191869d83a4a83233c1306ee5fa46173a5a90af48c201c48360bbb06da8371c1e4e09a705b38d7aab523080106ee82b4cdac24091041a830d412ae0adf075f9aa846b360d9d056e953041b463b1d061983cec1de6091b3048c37441999409197c09dc441c2e0acf2d5053c46104a7c60bb88c212415a658e104d283694174a0fa504328215c14ae087704e783b7c187e0e3f059f85f4cd2220faf071292a84438252a0b488c2f64a4220825062a94a8412d60cf30bf98232c1556093b041d8358c1f460ea30749823141e8a0af104ac54846192a0c5f240894f841cb60cf305ed8358c19460fa307768207c78ba08852e50520461b06214f07b18369c1f4e083b05dd829ec2fe60b6706f3825ac1dda0a531a108903c16a60a25212054f86ebc2081f07d18358c17b60cf3049591d02ebc30c95044282d64a9c20bdf047696b841ac617db041d83bcc2fe60e2b04b58903c144a0c9f07768dc7c14720a19139056b861bba0ea3045e8210c6dba0b35110887f6c13ba0df306a6827ac2fe954e187768dc7c78ba4121157356386b542080104248377416220f11064882804153a0d9d39b0833cc16d60c1b05ed826341ec63e8f053e822d2e6c30ad3070d82cec18660da306ae83b32dac308010424832541b8a6e61064082a041e220c9104648332482c20aa5078b505861b3a7f4111889b602dcc30c95343098984a5420cf3072d8be04b5420acf062f92a841a4a0faeb130c3254164a0e5ebe30c200410920ddd04f482fa4159e0a2f056487f9419e20b44b430c200410920c95055282294c7420e810567828bc169e52a115fb833cc14b6428105c58202c1eca0ac906b58fc3ac7434ea104008377415a60835061a82b7c1d7e6aa11acd8367415ba54c106d18ec7418661fe5067883cec1de6094b17a353a86a5420cf304798a3c412de0faf2d50cafdcd5430d9d214052a86481e23111f9054a8618d60b9b12078be0457ed5ca1864a8245416b20c011b8f8294c55ce0a390660839041c120f2104e283014158e0a7b052357c86192a0a53068a828241389572186008325417ba0885069c824e411b20f59174e54c86192a0da71f6182eec1ee63aeab690c2ed41c814d2186248325416aa0b15068a8f1ac1851592187b882512d24308070614524861096712186f9827cc51e1612186788231282430c010708820441c816e21842482b4c123a0d9d054e82e7490426221047182e3c611e7c813fe058886192a4421261083a94f90272c0a610c28dc182e0d0f078796a0288431fd705fb82cfc14fe5a80a410c375c1dee0e3f07df87ffcb5017fc1b96085f5c106e0df70bfb82abc1e7e0e7f0bff823fc103a614134e05cf0618020dfb0bfd8d46c17760e7b06da836ec1d0e0fc70506834e41eea0b9907205a70618924a0106c18c2041ec60da707d382f6c17760a7b0679837ec140e0b8b30608b2041f1209a911405cb06ca827b413e608207417bd7cc1a1408207411ae0cbf05bb8afdaa9830d63156a8233289830dbb063d82eec14f60dfb05038f184c1830c491b1883252fe830ad3072d8356c19e60df305ed822ec781d474185e8837e2f683534104d283b7c187e694105ef54d06cd024d413e2083b5c19ee09bf2d405350618ae0fb704ef96a02ca830917069b8273c2f9e5a80b4a0df10414ae08772f20985067aa2097b294099602bc834a0106c18c20415860f6306d383e9c10760bbb053d85fcc16ce0de704b58de3a84830f13064f5f1061b427b81342099104102e0b572d405910685024a010718825dc57ed684186c183d8c17b61fdb041d833cc1be617f3059d8326c18b647810676827728f033bdd05695ee0610020849064082a041a220f11064887f9c94020d8336c0c8cfc1ec54d81876982b9c17ce2472b2c0c3254e3020bdcbcc0c342c19e60e5b11888d5a2e3030dbb04bd8e2dc66420bbb06bd82dcc1b260b6704338e80acd0317d506ab839dcb503428115fb5aa067aa2097b1e2e94a061af60867184050a06597e0ad2be40c20041bba25cf368085f54106a0c3504ab82d5c14ee09770be782b7c13be09bf07df831fc14fe09ed23808360c14865a01063751c0610920ad307b189e1c17b60ac9067982d741c360b3b192882332da030ddd056989afc167a08e3057183b8c106617d7041b837dc2fee0aaf079f839fc2ffe1fff051e8307443fe0d83052183dbcb403351f117392806192a0bdd3800823a417e224cf05c48344c1c260dfb0ffd8fb0c17760d7b07de83b9c15ce20aab800c3124192a0bdd1aff8344c1c26241b1f61830a41f7a0ce906388214c63c20f889affc3124192a24cf06ea833a45e1d21ff842483d8c17b6083b067985fcc11e60e8b05c58392c11960dcb049582aac1c36096b056482d741b42277e9bbfcd47c45cd277f840088dfc1ede337f87308e26a46ff0bd9153f83e8c182a1fd111cd8fefc18d20df9042f83bc41e72267f85e28359418a92a7f84008227c677e08df0ff28fefc10be0bc507a282314124209589fdfc25c41e262c4f06c4823c472da0c6899dfc325410120a53048a82d64138a08c7066382eec10f60c8705d38853c55cd26bf8569882fc1c2e093705678afdc597f0b9b062d833cc2fe60b3b041d8f03a417f080104248a4fc1e220c9104648fa3c6bda233f85ed8e66c19e60da306ae8386c1d99293f90278f0fc647e263f04d2830fc687d263f9e4783edc19ee343e991fc2fdc167e3c8e9e1fc3bdc1c7e3c8e9a1fc212418920c9505698d07c174a0865052b821dc1dbe0c1d1a6f83ebc531e083b0bf9825ac481e0c2507e28327c18be0f1304b88294c1012384704c48375411d20ce91b8782d4a69bf) (ReplayFast.packedGroup 6 0xd7b0ff8825ec1c817da9b0608906c100e0b1305dd8abaaab53612905ee596a617760ee71a105e6a64c1a0ad11fb65a6a617ba0ed3359492ca41b3e0a9f3f54d8f4478ba62a906fd87fec4e1e0bbb06bd83b9c15ce3421046982e4c10a63d9cb154d5344180142a987738379c17ce0bbb053d835ec1bf60c7b07039c2a2f1530bbb04038369ca05270a986008312417120f890538821c443616f2985ee836ec12f60bbb06bd82d9c10ce5b29bce48334ad6530b9f2594c325417ba5e2904ea914a494520dbb04bd82eec1af60b670433984a28a530bdd06fd87fec17760d7b06d382b9cc25308d306698214cd1a15e29860082f74e4524a2906fd85fec8c530bbb073d8369cd4530e872414528a6d3220c00b914c2f741b76097b05dd835ec1bf60c8705b38219c1f120d3906cc829141f7a085307a9520a61a7238a1049c540a63ff60d7b32e4500a61bba0dfd164657f261bba0c7d073e82ee2ef9308e50628836e2cf930bbb073d836ec1d0e3ed0b5e4c248c66294bc9850e8305ae7930a1d051b54f2615a609d307118fb741ec55dc9860e87fb4191d4dc98bf6837b4191d55c993e08379acb930bdd13879e72612260b1335285a72616767eb0a4e4c3c9c114e0bbb043d83b9c1ece5ec99a109bb2611a60cd3068999d22ad930b9b062d833cc2fe60e5b059d820ec755172c9842482b4c16520e8d3da45f32612263ec2ae64c3d3413b96cc9857e8b06a999308f304f987fcc19e60df3040582f6cf7e168c985ed820ec19e617f3074e82674fe930c5b13f857d26156a6130b7a4c200417b60cf305b08e942ce930bdd29908a52af6930cb3042e56d2616c22a50b5a4c377415a60f6305b18db741c46554905518300c18667c313ec8555261bba0ad3045e968c41cb60873186e52526139e17cf0617824bcac92231106ad837cc9092084b1228559261bba0ad312478914459ba0b8b04258292c19e60df3040582f6c1ab60abb07b19d12618460e2314c85912617b60cf30479921c2b0930f631f078263290932311072d833ccc0930b9b15fb501261bba0f0d04f69ac241b060a43062183e0cf3124b890be788f8c11794b89a9c4825dc67c55389a1c498304b311438984038281c1c0e0bbb053d835ec16ce0fa705f39bc22f3130fbf19f156626e3127688b4c4c396c93130cf306855c62618020c49064a8310411620cb10752979441311768987b49aa24b6120c9507529aa0494016a8984248377415a609cf0be7824bc117a0e5b06ad833cc1be60c6b078d83a6c1736084b045d833b413ba5709042e9022615920ab3043483152de130c9505ee83a94a2a157099b7199c261f3a7008a384c32541d4a61d0ad84c32fc67c56b0984008377497e22f813c049d024106a0c35041e9f82419e60e1b27049142616ba6090bc84c2f7461020a0d06698234c1a260c8307de5042618e22640bf04c2b4c1db60bdb2258538261c360add13148368c119946098569830cc16460b3b067983b6ae413245105c58212c14960cf306f98202c17b668f0ba04cf80c19e60bdb27f8510263fb63aa8bc04c2b7c1ed2240f1081831aae0130ad306198212415a60c73062a83ca470794ff19038827cc3fe60df304059efc611760b5b1d545afc61d460b62a5f8c212415a6091d353897bc412ee17cf07df832fcb3e20c94aaf8c3e6c97220c5aa2f8c2b4c13a666f0acf8c3a94c2824a0138f8cc204a3e30fa731e8829ec140e60c0af78c2b4ce1e209d305e9933c4cde308490569832cc15660f63041d8bf742fe6096b062d9bf4418a95cf1872d82cec75514cf184b4891445fba084b0525837cc101668f186ad82aec755170f1a73897dc41ad22451389882e2abee30ad32eb8833cc17360bdb04ee82d8c10e60c33045d837cc1ab60f4d1b5e58dc6135a0da705dd83c9abae30849056982cec18667eb104ee83e6c18b60a5b077985fcc1016099b041d835ac10ba0b6307948f0c29ce30849056983694174a0d4907b4976c418a96a7185699aac4f1626bb106b4962c417a67071042e5b1c619e60aeb076d82f6c1ec60b630591835f4d0e30d4d0bfa521c666fe0800b838c37741d36099b06cd833cc1de617f3047983b2c2fb60ddb164d83d8c16fa0b22b5d8c212415a609dd3ad88352417a6240f2ed8c217414d60ef304cd5d6c610920ad33d58833cc16767eb104e9832cc1566262907b1821a444417eb1842482b4c186634710439829cc1e52222105b15eac61bba633105695aac610020ddd056987f54106a083d0bfa83bac13d60ef306f98276c3fb644b1974183d8af1630ce12c98562c61bba2451166e82e2c10960cf306f982b2c16d60aeb05ed827cc1ab62c9b07b182df4117a0a03060198144196a17f4b198c2b2c1db60bdb07b182d8c19660b23043982df4186637f1164d564c61002219105cd524c642060b9ab898c217419e60e9ab098c30b412194131860098504c3a2308106d38219c17760d7b06fd825ec5ac15a3186ee8894415a54a31878883244e6c1523185c4895842fe20e40be18c33cc16755c31864a837541aaa60c104038301c140e0bbb043d829ec16ce0cc706a38294c1d8a0b53078983a12dfa3086904ee53f46192a09152fa855f463fca08c4b3e8c300418920f8905c4839c418e20bf10ff88c402c7a30c0106248369c1f4e086705dd829ec1af60dfb0503825ec1f120b8905f887fc4a3a358d106145874618020c4905ee99604bca20f8905c4839c418e20e4104f893542b5a30bdd06fd87fec17760d7b06d383b9c15ce342104698f78418a60fbcaa68c3e2417121ff12468963461f620e40b468c2c4c1f7948d186008312417e21ff106149ad441c815f5184048294cff220b8906fd82eec1c8e08c7074283b12d6a3080707038906c17760d7b07da8b43afaa30eb104b882e1410bd4d5186148201c140e0e0705dd829ec1af60b6707d382f9ca2a3342106698344c1c266a50af28c2f741bf61ffb138782eec1af60d1307098369cd4a34d8107de5294617ba0c7107c4837ec3ff62c4f05dd835ec1a26)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xccb06959dba455ce09dd07b183564190a089f07d482be43fde0eb905185b11615860ded27745d116192a6c850552926141ada08ed047f82b0c6e3e53211a8f90484ae42089f1f5882e84161208f30579827cc19e60ef306f98342c18d60ccb069583aac10960fcb164095f44182a09d106ac8315414620af9055c83ce2930b08491f588258411e609f30679837cc1c160d0b063582e6c17b6084b04ee83d8c59020fa90434828c418aa09b9074683542b90b2a2104005b21610920a493a42c28a483f154858561832dac90b0ac3044b51216192a0aa50427562161d320a9918505221678ba53213df48300418925f49050697a441b6a0bb5061499d241c8208dd060498fa41c2655f8b982d74141da5530585ee83b4c13c60de307a9574161b8e0fc705dd839ec1dce0ce71a108234c19a60b931701524161e260e44b882c24e415b20cd9174e5041671d60c94bf02c3894144a0daeb702c2d9ccf920ce6bb02c344c1b6a0eacb302c325417ba0a532690970141ea608d30689827541f7a0ad9049c5701618020c49064a82f7416ce0f6705dd821ec100e0e47046383d1c18520a092f9083b1419b20ad90742839041f7a0f13217483dc41f3208d504a252fe618020bdd049a834d410fe095f0529821b4194e75e90553557e617ba0d1333a483ef416ea4d810506835ec1a5a0ea70436507e6a1b20dc5074a836541c4a082505129e6e41dc25d79367c98be4158608ef0437973e2c5f317df067f83bb4e9f15cf985769d3e2d9f30b7f0561835bae9f30c9537bc820bc157e0f7f06af8367c1cde0a5310a78369c1e260bbb21bc8f93adef30c95056182dbc14de0c4f06d782ebc61020a5306d3964e417760f1321bcc3dcc16ce0b52aebcc300418920ed33f3c8319414ca0e65072b831dc1b9e0ddf0bef821bc153e6739052f5f9e618920c9505ee83b4ca8f209e306f182f8c14660c370ffb833fc19be0ded07a982d9c177608070463830a41a2a38dcaa3cc3224bf71647986008325417ba17e90ff483064189e0f4f066783c4c14a672b8afdcc20041bba0da126dc827a41bd20e2f0597830f4127a084f046787f3c1bda0a531fd58ab9cf732094ea6dcdd8e4fb3175b985ee826f41b7a0bd73c9c5e6e618020c9505ee90ae42fd21fe9060c8373c1a5e0f2f07578313c1e9e0ccf078983bb414a60ee1041782b0ce5736d393e5c82354147142b98770912e2f9730c87074382eec1cf60ee706738d0841aa544b98600831241da675390632829941cca0e57063b8377c2fbe086f054f8297c1586673986f68294c1e260f53369c82d9c13320bbb06dd8231c1c820cd905625b4e61c8a34e707a95d4e61bba5639051e824f4bc71793984fb983a2b2730b6f06b7829bc1b5e0f132cc8584e61bba0d6306fe83d8abc730ad307ce938e645aa0c32bb1ccb8a417355639860083124192a0bdd31ec8238c106e17f7073f85ffc3ffe08ff07b78217c11be0ded05618294c78ba3fab20908fb4413aa08d5393482d9c1ece0bbb043d8201c118e0da707a3830a4be420cd9056c820e41c820fbd058996482c7b355d92aac8377419122fdd32ac91fa416c555d9a2ec83e74b46145d98400832541bba0ee904f4837a41a2e0b3705e7838bc165e0caf04278233c169e1fcf332c837b415860a531e2e8feac82423ed1157383214129e0a4f0628836e414560e2b067983bcc12560b3b07cd950641df150d98400837749d320ae90774827a41bd20d17059b83b3c179e0e2f0597822bc195e0c3d049e82b84109e4459332c8bf74e2b265592aacc8634173565598424827741652262906798342c6d1d715984248358c16520f2907ce82e744c5246090679828ac1b716659864a835b411da1fcf055282b0ca642371f1a8f90484ae42094f07d19ce6419e6092b05e8827e288b30c950569826cc13a6639906b6823b43f9e0aa505618e2dca642371f209095c84129e0a153dccc2e8c1df2092b06799ce6619b60bdb28cc58e66e3325d993eccc357413b95d9987cd8316c14b60ef30bf98202c1c5609db041d835acef926198b8ccc3ca410915199872182d8ac3330ad3062a831cc1ac60b9d059153a66fe325f1906ee8238c106e17f7055783cfc1cfe17ff0fff87f74147a0ae13a4c5726652260800b64cc314411ca0878ba4cc3dbc192a0ee1047f8390c15860aa50ff69960482423eb136c8823cafe332e29066d57c661bba3eb105708258411e609f305f987fcc73e20cf306f985fcc10160d0b05a5828ac11560c6b05ed828ec1f9608bb079582d6c7552741906b1831f482320b9d390c5046615a609b105b2831548c320f33049183c64188946198569830cc3fc60815054282e12e43308991b718314411ca77c905188315411f208b8ba0cc2e74ce1154198569827741f3a2030bc0cc2fbcb03333cb058f5a0661a16088b06798202c1cb63168a00cc3ca478622628aff4c31f43fc56fe9845b93fa678ba4120bbf4cf17482423d51050751fa618fa0d62bdf4c371c1f8e0bbb073d83b9c19ce5ec8b1f4c3d4c12da7de9946582d9abbd30cb31a385b7a6190e65a906695d7a61776087b05b38279c724179e9864a82a946a3d69e9a0c882d6c10161ff31f41587a6c18270a8a0f4c30b41cea0e0caf74c325486d20bdca774da9a4824176e986008325417ba42e939348d0841ee60ee71f6182eec190e4828a174c300417ba0b6723148339a99d30c0106248325415220e91044b8365c192e0c85064c83b9465d560e987b4989a281d30c9505ee837541daa60c104038281c17760a7b064382d9c1f4e0d39049c8234cd9920cd2a1b4da5a41baa60c104038281c1c0e0bbb053d835ec16ce0fa72d945a5a68552342137949e2a417ba0dfb05b39c2a419a60a07070382c4c12260a7b06bd83e9cd4a16a69863d8cb84de51726986699f324ab51626985ee83b4c1d8609c306e182f0c12660abd3cd482dba88d30c0105ee914a4fb52086f27d482eec1b760da72ad48339c1cf66a28a7d4c3004190e0b67069c8334cab52099905228219c1b12) (ReplayFast.packedGroup 6 0x1fdd051e9ea946c520cf3066d92f52a0eb65353dda8ca7413de77b5211a9c6d415a577b58569832cc1ec647b5971482f6af76b43b518288fac4846a08f30491833cc604143b584008377415a61fd5051a83404107a0e3d050f954d415ea6eb53b5a9c6d617160a4b06798202c17b60abb3a9a5bad612464ea507b15dad6a66a09dd339a82894104a0e9f072f9d2d419e634710776828a4f3d253211b8f9b114cc0974b584248342c16960a2b058d83a6c17b60a3b39cc822645e0208133b9a82ca4ef920cf905185dcd610ba0f09049659cd6109275d506798342c17b66635209a83d8aa66b0ad305cd8316c19e617f3059d820ecea6b73d50619554d61dc20cbeb29ac3774a46a083d071e83b849c6a085b06f982b6c1c85413584dc82394146209d10564538d613ba0e4321ea8336acc6b08490685831ac18aa0869056482ca441e15235b6a2930d4846b0ad33b1c82774c86a4e38a61add8e410922c2b04ee590d68faa0848a21ad064475c25c84ac1ac212415a63eb10479827cc19e60df3063582e6c109608bb04ee9ef54186647d587ae90752f7ab0849056983e7481114bd587708390ae7ab0e0505d182d8ac7ab090535e450f5619e62022beeac20041bba1fd5041a85fd2ebab45f134e455756da720f5305b382eec1b7608c706d397314158951d5a56a90482c3ab0a5d075950756e90a0ac8bf6ac30041c1a090d07ba9b482edab0db5185055b561a460d62b36ac281c76060a7b07d38f102d5ab51f110a752b563fda6580b96ac24e4b98a0d38b16ad03a4938942d585dd8369c429d5cd5860091304c1aa3c60ba6ac35041aa154d58400821241bba0a81058883c44117a698905185435612460d62b06ac20242ff60e7b0743824e41a720cd9056c909541c8147558ff9921c2f6ab6bf1045e56d5617ba671533ca82f7c3f9a5855052c8336415b20b59040f83814b4aa7a55068782da4852a0c87074382eec1cf60da7067383ef410fa7e150679831ac481e0a25322a8327af4ab60c1292a5695618020bdd0773896741bcd52559a1083074a8a94255860082f74173209c107de8cd041d1154559e709d852c8ab342105898294c1aa55855849c8321c1d0e0bbb073d836ec2ff6779507708343c183a4f44bbcad83041dc20d0eb3cad5c541a1e0b6905e690a54190e0e8705dd839ec1dce0ce71a1087fb47bc20cd31fd58384ca2c94595860082f7414b20cd9056c82d641c820fbd040f821f417320fb53f0a833cc18d60bdb120782894193e0b13077e83f0c1ec6613915f550a561a722ae7049c958541432081f052c8336415b20c9f07028ef04144a240f0577831ac14d60cf307799f8541c560a2305dc55c56c1827d14b38ac300417ba0807050382eec14f60c87063d83e9ce20a0d38be8ac2f749c2a0dbb063d825ec17760a7b06bd8321c16ce0de70433824e415b20fbd050e8f782fc2b0ddd072d884847a814e15850e9d856b5a24f44ab0ac2f741a7209391f688366415b22dc0a50ac2094178a0d0f064f82444143a5ee8ae0ac32541bba088506428207c15de09a30511822f2b02b57a520908fb44dc0a0c871fd582eec1f260c533eb298e929fcb0c9504048294c14da0ca7055383a9c1776087b06bd837ec1f76094707638f5441d0a45a506aa82e22abcb09c50704839028bcb0a5322d28231c198e0bbb043d82d9c174e308104695fb9610f60fbaaf72d16944c7a3c60a772c37744ce20ad2ab72ca0f4707a2e9b3e188eaa2b5cb0da305b15ab96192a0ea535405cb96e60a0a0ca972c2f74c7a230811e2e98aa41bf617fb0ffd89c3c17760e7b06bd83b9c1f8e0ae71a108283411a60cfd14a55fd961802310106245bd96553a0e26a7b2c2ed41ae20a0d04d682ab41c260dad2afc5ad9619e60df3072d82cec8811636587169012492917d6585ee83b4c1b4e0ee707de8224c1a656565878d8326c19e60df3072d82cec3fb62390a8b2c2f741da60da7077383ef41ca60d32a732c3b4c68423d3d06995999616a60f531a109572461016a6586ee82c8c117a21c1076d589961092401905695f196b34a0ad305658272c19e60df3042d87f6c13ba5de907b15a196af4a3d512f748c2041b4e0fa705dd829ec1bf60a07306093d12af4b097b29409a9a28f4b0c0105ee836d4176a0fbd0720833d477ed63a586d383b9c61023120aed2c2fecdb4b087b045353696192a0dd5306089b7416a545a58529820241d8959a585658272c19e60df3059d8216c3fb67ea5aa0c82d8abd4b08092e189fe429d4b083b0bf98316c4a7966a58679821cc48817aa586ee82b4c1a7a0b3d04718338c15c60ee30fe9820cc106e0df70bfb82abc1e7e0e7f0bff87ffc3fba0a3d06e99af14804a0da13d92835b415c20b8f18479c7c413c208fea392d042482617b25b01296894ef8a0c1d249882774193a20710424823cc13e661c50679837cc11560b6b057582f6c10960b63056483ca412520b9d3ea882e1413fe50c5042f83c4c998a3081055a98dc2b44b084906ca85f6440e208f304f9833cc1be60a2b076d82f6c10960fcb05b183d8c15920b2905ce82c8c1b720fa3045c58096926233dca012c2b84171e0da1060e95f148e1177c5857082e3aaf8b4389306059f1619a608d305c98b67448356bc5864a83dbcae8a0b8f065291714fb8b22e704bd835ec10ce214f0bf68f172cb8b63d110a751716898a79c5aa629d312b38b0dfb14e09bb12938b63d11e2e9bb14c55161c58424827cc1be6084b14e85bb1617ba0dfb0bfd87fec4e1e0bbb073d835ec1dce0e8705738d0841a72093936648234ab98b0c011c5082f72998b6871047f5d3162fda4708aa62c5fb481d164c587d482772898b214f07d3829ec140e60c10bf698f42a18b08010460832d2818b0c2905c483e2413e23560a7a2d48c418017745ada482002ae8b744506e283a54104a0a25046f8217c19120da126a282124e90a5d4585649b51679aa084aa6a2c2124192a0a5307708fac4174208ff047982bcc15860ded067983bccd4d23fab068582e6c17b6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17db041d833cc1de617f305c582cec1d76099b062d830cc9d3a5e9d30ce8277410ba094934e45867610020849251889142bd3b08490724821729d3b669d04ca905b4628d669da0b6827728d3b0b63304e83da4d6926c9d072d8356c19e60df30635822ece0116c9d9d549327610920b3b055d833cc10160e9b05cd8292c10ba0e492a6694632c13b0801042482b4c1e220c9104a48368c18660b3b079d833cc1de60e9b048d98c74f3da5a30b18ecdb7410b9431d86d98200cb4615d1d86ee822f4196a0c030bfa5547615a609dd045982ecc1865591d84008212412620d310544828dac23b0c9d06565047610020f4106a0836e2dc3b0c0105ee85f541c6a0935069a82ef41aae0e7705e7821fc12fe0b053a0e5087617760e7b040385fec983b60c130b65d076192a0ea50bf69efb41cd260c10403820b417760dc73ff69bfb2803b0ac305065ffb61b060a0d29f65bfb6afda0abf3bf6d3324ee8957ed850682b0c9992516cbdf6c2f34c7da0d8307b49cb94a7db69e9055f58fb6ac9272093a7693324d3da1fdb2752837cc1936774506765e7b61d460c7505665a7b61ec60b6331668368c1f460e1f27e88257c10920ddd0569832741966498d3736830ccadca0eb104b882df412fa0b3b07948267c19e60bc51f2e5d3b6ad920e9d056999db418660b3b055d833cc10160e0b068582f6c1496084904ce82b24c59a0dd1218659db6b6da0cf305ed96b92b6db084906ee82e2c11d60deb070d8396c16760ebb06869a5b41aba0da32e4c82334133a0e0315f25a5b616da440d346488e42a2db20710537585b675020c48a0b6c357473357e6d87119b882bcdb68192d365b9b616466a6523048276c154640cca336c3d8cb82a0b62ad36c200410920b110788828c2a4db0849056982194b6aa0faeae36c300440420bdca636c3074bd49746d8fe693b32a8db0c0105ee829042fd20819060c834dc139e17cf049782abc1d5e0c952bd6833541daa7dacabd6d2eb41b8a0e2507e28303c835a0ccea5d6c20b4b09a0c0f10388c124c6c97dad841696134181e20713060823cc6092080706798393c17760bdb06c383d8c1f860e78a0d6c3254105a0da104f0881c4105e08f304f987fcc19e60df3040582f6c11760b5b05b183d8c9dca5ee5048a8353a995b0a2504128367c1abe0f131f689b814dbd168ada5968334a915b0c9505ee8275415aa40ad84698334c10a62a02b796c294c15894f2db3a4836d44dd60bad397251cb615c20c6ebd96c2d7419995b2d864282214a0e94b2d870993fd2e65b0bdd07699c034a5ca0dfb0ffd89c3c16ea0bbb06bd83ef41dce0ae705098ea0ad25b5cd53aa699f441eea0b7506fd85fece7820bbb073d83c1c1d0e0dd9049c518b6f85a0dd530608201c1c0e0bbb06bd82d9c17ce474cbe16c2f74fd520ed2b616c325414860c6f055297f32c85b682d077694c8478ba544cb416c3bb46e3d482d86b6823b41e1e7fcd3cf488b9aff9b0c1d3be657f361b4279c5077083c3aef9b40e9238455f3618020bdd3762988341f120b8904038301c48361ff105dd821ec197a0e4106438221cab9b09c11b08597361aba0da3040a899fc18d60cf30475837ac1c360ebb0686900a4b9316ecdb438827729d9b4cc924385db3618020da7043382eec1af60dfb04bd83e2417120e7128c858b361ec60a2307b182d8c12460da30751968c2a99b68cd0424593361092305132b2833b4d19b5f4d15ee5233618020dbb06538ff441c8140cd926082d8afe9b248f041f57d361bba4ea507ce83d8c16c62e9b15a051d36cf8a0ed2bda6c30041bf617fb05dd839ec1b760fc718b150d361bba0ad3045e968c4cd4a0e5abaa6d3934c18263d133e8837ec17f617fb05dd821ec1cf60dbb058383a1c1f8e544d292653936100e0a071d8182eec14f60d0706438371c18f60fa72926c34e412720a0d2e62836d4176a0c58a626c369c130e544d860082f7412725885069c5613699923eb0b426c382c1a16430cb826c23cc13e60cf306f9831ac1096600cb7c6c23cc13e61ff30679837cc10160bdb045d82d6c971b0f63288682d8aa71b6485066b58e3617b60ad307b182d8c1966758ca6c6de144b319758da30482b4c13a608732af882772b31b17ed31065a636143a6864a4c6c3e24bb4a0aaca8c6c38b48319618d86598ba6a831b08492546829241652708d051893a9416c60da31314833cc17365cc8a546c212415a67ef504e9832cc1ec617db041d830ec5fba0ef30bf98202c12160c5b0445993148619708d868583c2c11160cf30bf98202c16760c5b061d9fa92ae1b0c0105ee836ec1b4e0e67072083ef4788208f5076c8260a861b750d04005f43617b6083b067985fccfe91750dba6a828c2aa1b0ddd058d83b6c17b60f630591825f41afa092ca886c3774e8920ad2a086c37ec85aa59c4af06d40341ec56e0d85e88880a9c1b0ddd056982e6c18b60cf30bf98396c1676083b07b19d12416c5620db2e29671417120f8906008312417e21ff11e2e94742881b0ddd04ee83a74133a6c711a385c03678ba62a8a806d3b9416c5600d842482b243fca0c5507b28e0f29feb0d1316795dfd617360f9b067983bcc1b960e2b045c98f5297eb0c0106e383f1c17760e7b06dd85fec17120f8906508d582abeb0fa306b182f6c19e60deb070d898a41a1a0b5d0fe883b3283eb359b3f7ad5bd410ba09dd04cd83bcc1f3556f5b8988d1c2cdeb0b25055282ebaf5eb0ad304e98374ce5e94af584cc95792e5eb0ddd207a820f41c7a0a1f04f78248ce1ea0cf3072582c24f1e944f585ae831a2f1eb0add131482744182a0c68b87ac336c17b60e4307b1503d610926c8536a282b2413526b75060a82b4c15667b759f5883224b7216b75848f82c7c95aa730529909272482420c010624832741b3a0d1f055a9cb94f2120f7505b38390417764f653490585d618920ed33a3a834741e3a09bf0bff960d4144a0b9f263a9ded4886a0b7f06ce82bfc1e260ab50ff68334c496e0caca63adb5148469747586ee941d41a7a) (ReplayFast.packedGroup 6 0x4ea306b69dfa4c8c654633a3182a3c1c1e6423055a9a58ebcc60a0ca4b1c321c1d0e0bbb073d8369c19ce7908af31c30041eea0b751de0895741a720f23064382a1c1776087b06dd8309c16f60e27053383904161a2f33077e5d18ec746692caa31db8346539646384008212460a262cd05ed85f6c18760cf307798202c1b960e5b07158222ce7460f9107a0828c417a20dd1045c9df24159173a39f4488014417963a386008325417ba0ed530608201c180e0a07338a939341776087b053d8321c110e0c7b07d395c8412720ea10741837629d4776fd28c65da8e1b8e082705dd835ec1b760da704c395c8295475623048894a8e143a40a2b151c377417b6383d04918da44c2720e7d15f55528e15a60bd124519788c13a609232afa5228e18a20f9d051892624547940a3864a92c8cda460c9534969d534c18208e9067483dd4100e2ceb3fb252c8eba460bdd34969d534c1820b7517e05748e192a6d23876a82754c7a2732caa91c2124149208e50628831e414560e2b067983bcc14d617db31328358abc47283d26e15b88e1bd60d0d1e0e5d88e1c2a4028ab11c38b4f4456623ad96832528c4776391ff85e88ea3aa0aed23e182f6c3fb6083b0679837cc2fe608f3064d8316c4a7a3eb106765908e1b8e082705dd835ec1b764c4ca411c200410920d6307d189dcc1172411d364c82f8415920a213d9659f0efb865234a3e1c3254898609d5044283214d3866c8530ba9ebd49b857dc3842497514182a7b74a6e1c2124707a740306798368c1716338d107a5a70e1bba0a8f048782ad49586401d043a83e8c17a20d63107a831f419e62beb068582ff4442a0a30a561c3f1c1cf60ce7345658b0e10920b9b062d833cc2fe60b8b078582b241ba23ef2a261d2b54818578c386e383f1c17760e7b07738339c684268aca061c300417ba682d299099d0c12720bb53b6a59d0e18020bdd341694c841a720939397282dd41d422e9ca1a1c2e2c10960a4b0679837cc10160bdb06ad82aec97197943842482b4c134a0da505d28219414ae0bb705678273c15be0e3f069f82cfc179a50832e218360c15860bdf3901835b411da0d0f1bbf8db3ab887604305ef9610c1ada08ed1e2e8343c45ce7fccac21dc80c83220b5b040587fccee896043864a82bd4dd060ed504ea82554110a0c85040f82bbc1ed26083062a9285418be0c0106f68f17414a65ad120908feac11a64105380682d9c1ece0d0f05dd821ec144a08c705338327c8b2a4af5071c5ba0e1bda3c5d2090949b418be4a15316a8343c16d20c550635829ac19e60ef307159a0b4a642642d069c824e4ae420aef050c82964103e0bb905119f852a1070aa5064a5820e18d60a6b04b5833cc1de617f3072d838ac1076466d2fe488482b6070f6904ee94c0c1d3a5d02a981cd7b4a9aa6d0307ce9740e1aba5a30b681c2b4c10ba0b3306598358c16ba0849064a82b241f460e31040b834dc1f6e0e77067b83bdc17ee08b7075b82a941dda3ec334168f1741b425720b901c2124c9fa0dc505ca83e54f00608c90664979b2e8070ad3042e830ccf8620e9abc01d27f41c620817069b83edc1cee0cf7077b82fdc9ffa0ee1051b53ff6f7fa0fc50612836dc98da09b6bdfec22dc1b4273fcb5fed383450f609dcb9fedff34183a214f1a8f8369c1f4e0bbb053d837ec140e60c13bc893d14136e0bc506db527f6e5fa0ddd3ba2823cc3fe60cf3040582f6c16b67b54bb7ecc14457a254ccb37ec300417ba0e3505de835dc1dbe7edcb97edbd241bba0f6305b1835f4ee8a08f3067982bac17366eccb27ec212415a6091d04248377415a6727d04d283694174a0857052b82edc10ee09cf076f830fc1c7e0b3f26be824141ed20c550635825ac19e617f3072d820ec4e814d7d864a82bbc160a567d068783a942fda5e7d07d79a9f482fa64491d20505f63fbe0e2d2024579f6192a0c853c289830498f9567d85b48315418d60cf3047997212d4fb0b5b040591d52e4fb0b053a3e549f6190e0e8705dd839ec100e17fb30b6531f66efe4d8cba3ec200410920c9506ee82b4ce3ba0c93245e8220416220f110448832443fce0917062b83b5c1bae1fd704a49aaf4dd7a7b3d05b182f6c10760cf30bf9824ac1cb60b3b062d822f418660bb311ee82a4c13ba0a9705cb836841cd20b6905928305c2fda4fd0b75ec377415a609d3382e82d8c100608bd3a5e8256ad57b0ddd0bee962f4b0ba0ad32a5e82d8c1b660c33079d9d2f61de66190aa5ec5f6c1de6099b28ee82172b17b0c23059a96122917b08010424920f41c620931059883cc4102e0fb7067b83bdc17ee0f69359e5ecf61bba431d05695acf61bba0ad3309e83d8c16c66b4906d98200c8a7a08230491822f44382638ca29ec2b4c18665a31059d8288c19e6550d264e584f6192a0ad305ed85f6c3fb6083b067983bcc1be617f3059d832ac1b160c5b2a8e9647413ba0ea505d9830ccb6ba0b85060e826dc12e20f131c23936941b420f88a41ed4f749fba0bdb041d833cc2fe645f134e4890429fbb0ddd07b182d8cd692080328c68af441446092321a682772a7bb0ddd0569825a448a22cdd04258292c1b66080306f98202c5fba0d5b055d8a9c41ec571dd871696b72a3bb0bdb067983a74e6c17edd860082f74126a0d3507ab82efc10fe097f3a0e8223ab5bb0801042496e741666585d0718824c416620b49040b834dc1f6e0e77067b83bdc17ee0e01342e965741ec617db0fed820ec1de60df30bf9832ac1b160c5b2dae9ad741ed209dcadaec2acc15a56b5d864a82b4c11660edd05c296474136e0ea5060e83c4c1b425ee91f278853c13c208b6acaec208c1c460ddd056983da4c4ba09dd065983d8c17b617db067983bcc1bd60e1b072d83dac1a1a08bd065a9e174f3d9625d85cd83e6c18b60cf3077985fcc1cb60f6b041d9747416c5785d85a685fd2b0bb0f6937ce5a17615d66b6504f55c1761bba0bdb06798386c1cb679ed045e5be768be20ad3065983d8c1876080b0445969b2b73b0849056991a7417b6))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbdd073183374172a608b05079f814104a584d2bd282ebc1b060a532082927241e2678c333329fb54ff160b6707b382eec10f60ca707338299cfa960a2d073a9cb941b6a0bb523d283ef41c820dcd04ec8260afa970c0105ee82ad4141a0f7505ba839041f7a0f71288582e341359494b86ee82b4c1a0a538b069e820cc2fae0df706e982f34ac970ded3a25827fc1ed27aa506c1838b4ab1678c3055a82e3c141a087536429c4c4c6e5744b8731833741e1a4b8b3d528360cd09778c3256a94c84fdaa49c93c199fe2e1a4e0b2705dd829ec1dce08e71a1098e94f21208d3079693cb297170b69304582e3aa7170bcd3c4583da4ed164b0b2cc5837b4c116658aaac5d7a2c1891658b8570828da8b170b9b388593832b317080128c582a04e31779812d365462ea5160ded062493a2cbd177f0b21458c2029d170ae107875da2e1c4a0fc506129542ca6165d0b29458343cc5160c9ea945ccf8ce811628b850e9bc2a85170da707d382eec14f60dfb0503983041f12472505c45e22e15c2508b04075a22ef8ca1fd8a445de42c481d708b99f196132a1170a1d3045dc7c48c5a0c94bf85d0e24c18261d0b785d7ba4af4a308106d383e9c17760a7b06fd8281cc3d14b0b842b82edcf011530ba5e48305c172e686504cb5742e146e09b706db9cf24d0c9550b878783a7cd31a0e5ebc85dc4841cd5590b8486838341d6a7652b885c87044621510b858983e641df9410b864a82f64154a0ac326f996fcc192a6bf3076a8275411aa088506f692b54f1864bf3055a8c744141a0c0105ee94c8416ea0f753c8483ef41c820b6707b38344c17320bbb043d838e41e0e09070533837641dfa6605042682e344fb95bf386f697e4ad7e70ded226152fce1da60c8707438feaccd260bbb073d8364cc1254df3862483b4c1c3a0d1d058e83c74113a0ed7067b838bc187e09bf0bff827241bda767304c782da4179a094d22b99abccb5e70b053e395abce192a0aff3ab99b214c5863ff1055a93acca9e60b1f04429a3caa9e70fa32c79894f415ba54a2ac79d43549b8568f387bc9da8c141a087531b9833cc14560bdb26e18248c19ca0d63309c8328c57d65fc9059c8d23416be0825315158dce10920b8b06f58386c15920d0d22845d5ce140a0e0504829e0628ae7584d050283814120a0b1f05f78e23c150e087b045388b2c5a260db513755d9ce1a120f690582838b4105a52b33c5983dd416ea0875073a971ccf8e742931d8d571ce10920c9506ee82bfc156a66332c9993acc1baa0ed524b1834e414325c6d05cf93f941aca0b5f32e682f14af67309126d9833cc11560f1b051d833b4bb667ef504949548cbfd20c44aed9c248c1f3a3690a6d9c2b4c1b960b3b045c830ccd79277f507158b90c1de6089b0676586ce1bba17dd06fe984e45cc26e22a759c3004192a0bef064299b54c8462a2b0506822847f7a74b2a959d5b24491e64cd057f82fbcdc1a54632c0c5d2ce163e0fa31409592ce57ee429312475e2cea1660bbb246682ed4cc660a0ca859c325417ba0dfb06438371c141a0db505da9cccc1f7a75333e29824e412e20ed507c45ccce18020ba70433821ec1af60aa704bd9464418d97533860082f741db20a83152e83902b2670bdd3b66926341f7a0e7124669ed3417763c61064383c9cd4a60afd0656598ce1b8e0bc705dd821ec919a08a7073882ab2a4670801042482a24168209b104c082b241f8244f4aa19c2e2c15564f10a219d10d4e405783384a6828b2b0670e6d06bd83a9a90676e1d04475c0ce1dbe7942a819c2774173a66e2a019c36841ed2082d35a982ddc99a60d833fe68323cd90a0c95056983bb4d05a53211e2e95c84123e22d539698275411aa0c85331199f0cf5ea48ad06f78359480a60c3305b383d9c1b3e09b305dd821ec1e260ee70bf396b4c8f6a0d62ad69c3f0c1a464e6506bf5cb4ec85a72d52656837bc1b3e583506b29f70a99a7584d38698323aa9a760c120748281c4f82214eac69d8f44429e3c5d2be65c34e18020c492ee48d47cff9a214f06d383e9c17760a7b06fd8281cc1824a5120625ad4e9aa6755306b69f54c146e6ad531715f54ed3d277ecaea9dab54ff996d53b7c69dd129aa708ed3aa9dc80c1b060b830421906441cb60d5b0679837cc1d360b9b05ed8212cb6055e53857a82f34f0a54e53aae683902eca70bdd04ba835d41f7a62531c088369ad4a70c011b0883904fdca0886b129c3004c8a60bdcbe29c32541a0e0c87049c838e4190a0c58b229c26d41d6a3dc0bc29c2b0c1ed242e307869f24c1ada4fe92fc95014e15a622d5172e57e4e95aa78c3064a82f741da60e63066e9030ca64248ad3f6a8275411aa0c8505b383d9c11ce0bbb043d829ec1dce09670bf382c9c145a0e752442900741b6a0bb533a483ef41146570d0431834cc1c2661d4b349c2f74190e0e8705dd839ec1b4e0ce707de8344cc74942939f558aeaaf9276bfd270994c4cfcda0ad31acd82e6c18b60cf30bf982cec10760c332ee49bc4ac1270ee70673834cc1c2663a4b789ddc4c12227fccbb89c3254efd23c5d206182214190a090f070782e8cada95313854e9744c173a0d9d20fa5744e17360cf305c58396c16760ebb04248377415a66e130619990d4d90a0ac93b11822f418fa4280b709c388cfd214e1384008212412620d31070092d8cadc60ded3c6192b5487c609dd064e8257481860c950731833741daa08d5064292724a6427ed52796922b416ce0f67047382eec10f60a7b065382bec120e0b270516839d4910a72e5043693d94165a0cd1075450f8e192a0ddd07cd8216c1de60df307a5838ac1b160a8906ca82094144a0db704db96054190a0ab706918394418f20e7d044c55b8ea5460a36b371c212415927d0d1a3883ea41ec60cf307468c9a2c5c77fcd051b50b8ee6c608f725b187fb418020bdd055a9e30c95aa0a0d341692724a6420f7505ba99d0cae4248ad072083ef416ce0b99064e82eec1c724f650783998141bb14b6386f69bfa2e6c74aa32c26825349992) (ReplayFast.packedGroup 6 0x7ffbb7fd830fca5156ffba94582f7c481e0dc5281559fee81f60ee12cfd5efee18020bdd071a824d41a6a0e7706bb83b7c177e0e7f36dd5b7ee109259fb071883d2419ee0df72ddd828dab3f70c49064a9dd1411e609f30ff9833cc1be6080b05ed822ec16b66cfb05e4821dc2fee0cb720c89c80c154a5e0d11c8835b4653a5cfba0868ac6ad9f758fb20c8993ec187e3aa8b27dde3ec1f5e3aa8bc7dde50cfaa558fb8bff9ea941ede0b8f18478360cff9940fbabbd96dec2fee0e7f047f9c5ac1edd577b8718839dc16ee716b045b56dee18020bdd36bd838d4126a0d3506bb83b7c177e6dbab6bdc300418920c953e3d822c419620ab105e483ddc196e548505528325417ba1fed299092724ec0a0fbd33a4929ec16ea0f7307369f7a4dd914a7b85ee83ef4ce920b752c1993602f8f76c7b061f9eeead8f70c95223d82a9482160b7f2edd511ee192a0d6f0737940ac1b8a08a53add83a941b5e0a0f23119b2147d6208f3067998124e09947bb8657936eaf777703307d756eee192a08b70652976eae777633b3adc54eee153e69a906ea83b5488d15dbbaf29900cadb770b81245d536ee187a626abaddd9bd4192955bbbcdd82f341ed25eeabcddc32541ada5ebb0787823b4197e0aa51a8f90484e2d55ebb864a83294cd760cbf04889c5aacd77482d10a79f714b57754d331e85aaee1efe403307375caee18020bdd0bea838d4126a0d3507ab839dc1aee0ddf05df821fc12fe0b8107b4922eeafb60d6d2945829bcae760d093ea99dcec157d4f3bb4f49b54aee770911241955cee192a088f2c26910d41eda0d83364282a948676633ba1498afda86770ad32f118274c1666703b0bf183c4c133e0a2507b29e8ec17760f27231d82b741bba0ad3064e832cc155a61b307588afac1cfa0c44a31dcb8a411557a3b862482b4c1da609fb07238231c194e0ee70742834cc1726086d0736829a41ae609093796832cc16b255f5070f5c0eec0760bbb201d580ee1e4e611ca01dc3b9c68420cd307b3821ec114e611cabedd176ce7b6088f29459d54ce2b60911055f5cf6eb09a44332c1a9d8e41b060abf06e28209413ba1fed04ae92fe28bb7495b05ec9d54c157e0ac3337e960d4144a1fed04cf83274141a0f1305e39b694195966db85ee83b4c13c60de336f55ab6e18020c49042082a4413220fc905eb830dc19ae538d27ad961348c46583536429d8e4144a08250ff692fcc99d20f97157383a5cdb3654f2a7adc285c143a659b2d7982b5c17ba0ab524e494c84e5ca0b75275283ef410fa0d1315f5984e41f860c9d279683934deca6664acadc3254190a3a3ca4add4a2ce2b77553044b823bc14de0b6f065b835bcd9d54e5b862483b4c10520c650532839941cae0c7706ef824fc117e5c5b2945821baf8b7458b15fb5716e192a0bd905529d54c2fbe0ac32dcd904841222081106dd82c3c1776583505a382894104a1fed054f8297c1e2649052e368314caba95b9ba6cd837b4b06a0a25041282a7c14be0f13052995752db370d9d263a5366e161e0a1d34cd9966e9d46459ba9e49383486865032b4cdc38b4e335499b86169642ae3375af30424832541bba083f055a9346c1432489b06ea83b5488d245e5054f8297c178a749b20f482834bcc60875077783594cb9a57b2ba4dc2f741b8e0fc705dd839ec1b4e0ce720565226eed9a671b200e83f1c104e4bf5073d835ec19ce09872456824e2ce370c0105ee83dd416ea0fbd05cc8344c1c827b4d06dd82e2417760fad1de85346e17ba4a1b3b669186c141a4ea505ba83ef410fa0d1315f5984e41f860efd06338299c1776087b06dd82fec7461461b841392fd41af60987071c5286e192a0dd5076a834e4130e2ff124b15706e18020c9505ee85fa43fd20b17079b8373c1a5e0f2f075783684c7d60bd93aa9820bcb7d60c0f065282b0c143a0e390643908741d0d5beb864a96134b06a0d83055290faac7d7528b062750fae144a08250ff6991e2dbd70c95075283684a51608ef3aa9833fc143a0ac307a99369415ce0d7b0ffd99f42fdd70a43390157baeded652eb063783414e5d60cbf387593a2c192a0ea5050e9aa02e5d7636b056954baeb9d6720305219f3ae160a7552ae75c2c14d9d70c9506d09c3ac1cde708b064783a94e8120d8326e49fc2ae1d70c95281583714114a0ea505929bcaaded70bd9058283254154a4b6b05619c5ac82420ded1e2e52dae15a64033065f98dae92d67dd50575827ac19e60df3059d8216c3fb609dd07b182d8c10e6238ca4b5c360cd859716b857a9042aa2d7080106ee83a0415d20ee904f482fa41a2e0937059b83b3c179e0e2f0597832bc187a0b053135da6ac1ada4bab042783684192a47ab040783db411da0e250fe7940ac114a0b25364282d3c119e54330679822ac1476088907c289fdc3fc547ab864a83a9413c2538b0fe752eae192a0bd936d582a94c55608ed2ea98203adb5779ab0407823b4890a1fcf1a8f90482f3570c9506529f712d35742ab042783684192a0aa5315583b84101e46ab076a85fb4c7a2214f3fe651aae2fda54d32cc685fb4c7a258d310a799c52c557410b0fe750aae17b20d0505e682b84101e70ab06e283f14184a08cf05a79a63413c21fceb855da22c51020a430fe782874d5ca502ab795dccac1d1e0a0f18478343c146e0f0f060b8341496570bcd29455ccae10920ad33e9582474aa557d2b842b82edc15be0faf06829222aaa57084906ee82b4cd8560d3d057183b8c2fae0df707b78237c10be0d0505e69b21492420ac9067887f94c2420aab0755826ac19e60ef306f98262c15e60d4b29195b0ae1002782b054083c5c1a0a0bcd38c55e0ae160a082d2396960d4cb1608b6a815cbe0492960c6f042783c5c116e0faf07b7837b4f7960b693b655ef2e179a5acb058282f7415a64ecb07869db2cb09a0d832c1a83db4d90a53213c6182ad4141a087505ba98dcc1f7a0cf3043e82f6c57d64dc30659984e29d9756cb3b65d822c141d56cbac268360c1cc60cdd342556b2e1802)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5c5aa29bd04dc134a0c5707db83b3c13be0a3f079f9c22a826f7637049782abc160a0f692f8b5d8de18020c49276b83e0410820d1107e48205c1a2e0a5705ab8275c106e0c37058283da4105a0da1341b8335ca98e2881376b5a0de15ea7fc7050b832541d4a0a1d29458225cd5b6648533eb992cc15ad67d7878682f74bb0e0e2d055a9e30c97e653210676900741e360c9b043a82dd419e60df307de82e2c1b960deb070d82cecc6e61fdb2cad83434b9e26e27064b5bb5ea82e4a16a76bd2b5c1aae0bcf076f836fc1cfe0b0504169caea95af0ddd05699761cf1ae0d3d059e8238c3fa617d7058283da4105a0da13f035e35e9cae0b0505e683da4f12e6b57040083774bb0e0e810774827a417d20e17049b82cdc159e0a2f20a35ad5e1b425d5704ab829dc15be0ebf361383c3abaaf61573aab8be04d2ad7557aec387f5c182e08d738b582b841e2d6957b8ab82cfca7cd7157a44b82fdc952d6157871887f9c10ee0af73613838da9caf5a570ff382cdc12ee0af70ffb90a5ab4af0c9505ee83b4c1d4a759704f18378c14661fd705fb832bc167e0a7f05ff83af4160a0f69041699b6c1b420d6d26d292cac180208ef250b82b0ca60a0b67067382b9c17760e7b06bd836ec100e0f07074387fec17124f4507c487fc49ca5759785829665c145e0f69041692f9ab32f729738cb8be04fd2d7197ae4b827841b427a17065f5fa5e105a0849254b823241ed20da13d0b9505c11ae0f17324b9d54a952f0f69344b5ca5e1c3a0ed704df90a5e160a0f692c4b5725ebb0e0957053b82b7c1d7e4496b24bc35b4c7cd4497aadd831baf12f1fcd3a635625e105a689786d094f9a912f5d8704169caecd84e0da107c79881abe2f0c0105ee82ba42fd21fe9048b82c5c1a6e0f3704e785f3c1a5e7d1706278cf8ca8d97d1785ec9185ca1060c9504169706c1b420d6d308b83b54e22e742706075c45e1586527d071c5845e18720c87074382eec1cf608070bfd9b09c983a0c0ea30bd705c105d7a17aec382bd4e2d6502aa50bd805cd82e5c17066b833fc16fe6abaae0bc7f34faa56c178bef93f9c3f9a6a86aa0bc3414f02e09e1046b5e05effce081707db82fdc16ee1fcd29f35805e157e1fcd395d5ff9edfce0bcd36135bf9eafce4fe78bef87f34aecd57e7841696f9c19ae0cff29f356f9ed68e0bf53a3652f9e1c2e0acf28b554f9ebb0e7e06b1f3c3124bb0e0bd928f3838c41b921fe7059b821dc12ee0af704169b09cbece0a053f035479ecdce09a5062b83edc1d9e09df051f82f34d84e5766b373d761ce2d654e710a7820b45f025d8705829211ca58e70e72ec383b5c11ae5abb3a635539ebb0e0b0504168be04908e52c728739c39e9d8e7e06a873d761c1dae08d73f859d31abecf0c492ec382f24b9f60cb6abb3c3124192a0ed304148319414ca0965072b831dc1bbe08bf076482c3c1d4a72c706b69019c1b060b0524b382b0cefda17dea4b3c21bc13c20c952ec385f7c6102207106d382e9c11e609f30ff98c1241776087b0679837cc10160eef06c38311c1a160bdb045d82d6c1ec60b632f0683f0c19460c1f0782835e4100a0d910568828c280cf57a7078682c149e767c5b2d799fd32af4f083f2dd385f7c160a7d52add3c2bd4b84e086f048882c149cb64f273c5396a9cb14e0d650716833b41e36089b064d82a6cbc460cf30779837cc2fe6092305c58372c1bd60e1b059d838ac3fb60a0b06869208ab54f0801064a83774bb0e0eef06429908cf0a2499b151582b44d09a0cf304758d394c6e578a787169229ab14f0c952ec394eea914f0ab504a695b24c99a5d8707779518cc8466962a793c843c19e60b8b06e5824ac11d60deb070d82cec1a1a7d2704ce8ffdcb9e17d27871683004192a5d87055a82534dc4e0eef079c83214c846785105068a8ac11420ad11fde8b4f4183d6e2786ee8239419da089b064d82a6c1de60df30bf9838ac3fb60a0b24118a3e418fa3e12ae13c3414a5156c27868482b84e84f5d8737e39009c2faa0b5704bb85f3c13be09bf053f92b1c18dd402785829ff1e8c466c8533e35bf1ee98e08ed20638277ce58d67c7842482c14b09a3eb105d0823cc15e609f3067983bcc1be60d0b074d82e6c17b6094b06758246c109617eb045d82b2416ba0dd10518889f4e5920d0d309c881f29d8f5d870bea82d5c12ee17cf04ef826fc14fe4ac7bcdd98b1ae58f0b05272d54b1e1c2e516ab163d761c16ae0a7704bb826fc14fe5eeaba63c2bd4a98f2f813f239bd1c818e4a470507831bc109e08b7078b910ca818f0ae904e785f3cf9d56f4786829ad1c15d20917069b8273c2f9e708b06075ad1ebb0e6d470bea82d5c12ee0adf04df829fce5d56d47840083774bb0e7eeb0774827a417d20e17068b824dc166e0acf05e79051e1c5e47babf23c23b4182e0a37040783c3c1a1e0c0f25238283c1a0a0a433a365291e17b248473e23823b4142e7786be23c3774bb0e7f870bea83cf412ae0b57053b825dc137e0a7f2add5211e10ae0877076f830fc160a7942bfc3c20049f0e0c813e7553e1ea2d67ceabbc3c3254bb0e08ed060b83e3c111e080f07878343c1c6e098f055282c1480655d8785ee83b4c137a0dbd07618270c1b860bc30719824cc1bae0bd7077b827dc165e0e3f07df837fc3ffe0abd05e682c141ed24a87057a9041ad50f0de126a952a1e1efe7c872c268360c67c673babe43c32541b1e0ea5050e83684a5160b6f05619ceec99927087071693c1ae10f0e5b06ad833cc1be60bdb045d9c41c1ec54f07a983833cc16765b0722cd8ffdc97195b07877f9918c78525463248354c1e1e360bdb05b183d8ce20e08bb06f98356ca20e0eff07d19918c7852329d2483cc3e46f497107b0838eaa2a20f0ced22cd5841ec31a0ad2a083df54c1efd7e07bdfd9881c1c620cf72303903ec1dc26dfaa303c325417b20ae104f0828dc16ee0ea528155881ecff60bd905708278440e208f30679831acb00e08770bfb94a2ab00f0ad33ffd820cc2ffe0dd3047f8c23cac95) (ReplayFast.packedGroup 2 0x582972dc192a4137395b82a9410dd72b7864a904dc1d4a0b0f05e6914dab96f413707b4820b41b425f370437914dc826e09a5062b83edc1d9e0dcf04ef828fc1e7e5766af9bc31241da65d87209b820a4134a0c6505328399418ae0e5707db831dc1d9e0dcf04ef8377c147e0f3f045f98f9c1ada)))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 4 ||| neg 8 ||| neg 32 ||| neg 39 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 4 ||| neg 8 ||| neg 32 ||| neg 39 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed34Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 4 ||| neg 8 ||| neg 32 ||| neg 39 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107 ||| neg 124)) (b4 : f 4 = true) (b8 : f 8 = true) (b32 : f 32 = true) (b39 : f 39 = true) (b43 : f 43 = false) (b46 : f 46 = true) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b60 : f 60 = false) (b64 : f 64 = false) (b72 : f 72 = false) (b106 : f 106 = true) (b107 : f 107 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [9, 17, 65, 79, 86, 93, 97, 106, 113, 120, 128, 144, 213, 215, 249] := by
    by_contra hno
    have : (neg 4 ||| neg 8 ||| neg 32 ||| neg 39 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 9 : Nat) ||| 2 ^ 17 ||| 2 ^ 65 ||| 2 ^ 79 ||| 2 ^ 86 ||| 2 ^ 93 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 120 ||| 2 ^ 128 ||| 2 ^ 144 ||| 2 ^ 213 ||| 2 ^ 215 ||| 2 ^ 249).testBit k = false
      have h9 : (2 ^ 9 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h93 : (2 ^ 93 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h144 : (2 ^ 144 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h9, h17, h65, h79, h86, h93, h97, h106, h113, h120, h128, h144, h213, h215, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 9/2=4 by decide, show 9%2=1 by decide] at ek; simp [b4] at ek
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 93/2=46 by decide, show 93%2=1 by decide] at ek; simp [b46] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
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
  have b4 : CertH5.Sinz.extAssign p w 4 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (4 : Nat) = CertH5.slot 3 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (3, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 3 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b46 : CertH5.Sinz.extAssign p w 46 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (46 : Nat) = CertH5.slot 45 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (45, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 45 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed34Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b4 b8 b32 b39 b43 b46 b48 b53 b56 b60 b64 b72 b106 b107 b124


namespace Packed34Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed34Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x8301ef4381a0c0c1bbd0206c1778101a000d0ffa07fae07f41bf505fa80ef00fd61df40df502fa827d007d787bd03bd40dea1af40af5876f00bd439ea0cf404f5c11e801ea1f7507ba03bac36e816ea03750eba06baf815d025d402ea1e740e75819d069d414ea02741c75c18e808ea087506de003ac3f681f6a05bd03da0ddaf05da01da876d41378037b06da02da826d403683d6b83ad01ad4356a0ab41ebd83af00ad4396a0cb404b5f822d002d43e6a06bc1abd83cd01cd4366a0b340335c3a68157a0d35029a049ac02683c6a0e35031a051af011a0e1a830d40868106b001a0fea83f540fa837ab82f500f543baa0dd405d58275007543daa0ed406d5f0d6a056a80b5439a819ab026a046a803543ea81eab81d506d5416aa03541d5583550155412aa01541e55e02bc1cbd072a8195069560a5402550e2a831501157042a002a87e5419781f2b03ca025e86e541728072bf8765036540b2a0994019587a503a540d2a08bc1a95c0178152a1f3d014a079ec3928192a0495044a004af0f8a078a81c543628162b018a0e8a834540a28122b81cf078541c2a06140a15808507054182a04140815f000a0ff283f940fc837cb05f201f2877940bc813cb807907b941dca06e41ae582b900b9439ca0ce41b3de0b3c04e5019e8239074f600e41f6507b281d906d9705b201b2875941ac80acb069e029e824f4027812cbf00b20f32839943c780ccb0d3205328099438c818cb8119038f410ca00641fa583e901e940c7a1ba40ba5e03a41da506d28169026960a3c023d0e1e830f00697021e0f5283a940d48354b041e001e82a9405483fbbe1ca40ca5025283f70229600a41f25079281f701c970d920dee82f7407b8164b01920eee874941a480a4bc12481bba01250f1202eec13b803ba0e250f6e0312e0a2402250e128309010960edc0825001287f101b77f86b702b741f8a07c41bc5016ec39b819ba03c50ee206e2e05c409c5026e807107b160ec406c50d6282b100b17823707314198a08c400c587d103d140e8a00dc1b45c1688068a1d4506a202a2c1288028a1e4507220faef819106914148a02441c45831101114108a00441f85c1f080f0a1b8505c207aec07083b0a058504c200c2f0f42074281a143508150b01420642812141108010b81d707c141e0a07041b0582c106d74060a1d040d05f814102414020a1e040b5d80d7038140c0a02041c05c1808080a1d5d04020002c1ab81ff207f90dfc05fcf01fc06fc817e413f003f302ae0f7c83be40df012bb86be02be402ba02f81cf9833e013e411f200f81f79f07bc03bc86de43cb816f3072e01bc8197434b83af3835e015e412f201780a5d879e039e40cf21a78025de1c5c1c79063c811e001e61fb80fb903dc86ee02ee701dc0edc831741b700b7304dc00dc87ae41d700d73f86ae02ae405721cb80cb98117012e411721f380f39c0e703672085d059c002ec3f381f3a079d019c0e9cf069c029c86e74127002730f1c071c818e414700473870e030e4087208380b9d80e7000e43fb20fd807d9f0dec05ec80f643bb01bb302ec04ec807643db01db381b606b6415b202d81cd981360236401b21d9c1f59e0f5807590dac82d600d661d580d5902ac8256005670f2c072c8196434b014b3012c0e2c8316408b010b3f002c06ce816743f30133b07cc03cc86e64173007338766036640b320998019987a603a64033a06981a99e0a9802990e4c832601266089800990f8c83c601c670d8c058c80c643a301a33028c048c87a7402301d3be069c1a9d0f0c8386018660a1802190e0c830601067040c000c87fa41fd00fd30df405f482a740538393bc193807d2049d06f402f4c13d003d21ee9044e0774e06e81ae90574802707c7602e81ce9078e81c7033a7fc3638163a031d02740474803a61f680f6903b486da02da701b40eb4835a40ad012d300b40f34839a40cd034d3c14d03a3a0269068e0e34c18d008d2086900340fd4e051c0fa903d486ea02ea603a81da906d4816a026a7c03503d520ea903540d54c155005521ca906540254e08a800a90f9483ca01ca61b280b290194874a034a7814a024a402521e280e29818a028a4123a011c0229c3850185204290f0e0414c00503f920fc903e40de4fc17901c3a061d050e01e4c3b901b9205c904e400e4e1ec8021d076481b206b260ac802c90e64833207077813202324183a00c81f4983d2010740e92081c1b49c169006921d4906a402a4c0038129201490f240ff6f83920192434920a4802498712031241fda044807edc37d817da03ed0ef60024c371017120ded01c402f6f0ec406c4816243d101d1304f600f681a2435103ddb83bb01bb4151202881c89832201224111200881f09fc35d81e120aed01760e76c19d80e1204ed0d840584e03080d0902848242004261e080e0903048282023b7803b008243eda1c080c0981020202400121ff00ff1c0fe037e20bf101f80ef8c1be00be209f100f80f78f83bc01bc435e20af002f183db073c419e204f008f1c01e03ee2076d0db607b8c0ee016da1b7105b801b8f01b60eb8835c40ae012e300b80eb6879c41ce00ce3869c029c404e21c700c71811c021c400e21fb00fb1f86ec02ec407621db00db1816c026c403621eb00eb1c0d601ada1ab1055802b6c12d802da02b10f360736f0e580658812c40cd834db04580536802c404d838db87cc031b41e62046c086d801b01cc436620b300331f0fd60e9883eb40f581a630dd605d680eb40a601263876b036b402621e300e31818c028c404621c300c31e05ac04310418800c07f460fd009ad00d681f406f4705e801e887ab41d580d5b0ee80d5681744155813a3fc03a03da20ed103680d6882b4602d01cd10668813400ab70e56046887d441958095b07a803a886d4416a006a3c3aa01aa208ad00560f96c12a01e5a072d0d9600a8e0b2c032d0e968394019460d2c052d0d28824b004b7c14a004a21c5106280228c10a03c5a00510fc80716e062c0a2d0116870b030b607901b9105c8810b00e47820b000b43f9a1d900d9181640264403221e900fcdc1d200f9a1a9105480148c3920379a0bcd01e60ee6fc1b981922049104480048c3e201e2207110d880588e031005cd0e88834401446091001110f088384027378184007343d9a0a1002118704030441d9a06cc0411c102000221fe107f003f0c37c017c203e10ef00d66f83780178413c201e01ee182b303b840dc202cc1ae1c3998199a04cd04660066c05c03e9a1ce1067007a6f0270047081d34369801c30fb007b081d8436c016c380d8075841ac20560096182d300d343a9a01600d4dfc0a98129a014d0f260530c04c038c20c6102300726e086000610fd083e801e861ba0064d05d0869300e878768029341b42024c05a18268006843d420ea006a1c3540154202a10e260e50c18981942044d02500426f822800284009a1f200f2181c806c84164203201d21c3f181f1a0d2103c60490c3718171a01210f100710f031005108088407183b1b0e10061083634084010438008016343f820fc007c186f002f0407821dc00dc1f81700270403821ec00ec181b006b04158202c0098dc3980198204c104600060c3e801e82084100200fc0f07c003c0806343d181d1b0dc0034682e0407003b03836006a34151a0e80068180a306a04150202801c8df0e400646812341118011b0f86078681c3436183e0383c001c04161a1b000b0180c3074043a1a0d0c050de090c0d0102808240004361e0c01010f00838003837030005008183404003803060002008283410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8891154829a42cd21e4918d4c2f2c3f960c2b06458262c2f161e3b0f6d82eec7b9122a98400859f415663ec906458222c179609ab0b3582b6c17b61ebb05c08f72412760b3b0b458362c10d60d6b0ff585cd416aa202919148238c15c609fd063987a3414160bc29914c2224494215f90f3c85d5419aa08c50f2487f242f892029855985b4c10160b65063985b7c15c617550f3c892827b93167d055987a4c2d2608e305718c72613fa0c1306394fb262cfa0ab306f5878ec2e6a1e930b498282c11c60ae30639836ec13161edb13a04c326106a16a31ec48fe24143e1ff90b4a87cd45c920c8b0655837ac3c7608b90b9a85a4c3cb20d0504c285a7a5c93167d055982b6c3d7616b90b558262c2fd60d3b0b9a87a4c2d260a0b063985d8c4e813f899cf88322c621208e30f4985ae41a76098b0b554f62611120a690b34879244be20bca94c4c31e419de16a315f887f8412d2083516848287c72020c550f2f87d442c961e4b04a582d2c1916168b04c585e2c15b60d2b0b5585cec2d7216930b0c8d1025a132ff1060c8c42472130c8b1484c592c3ea131098400859f411160adb05c0827f411b21e8d055c82aac2d561eab0b458262c2f160a1b069d87c6c6d023f8097f8c5ae42d5627f184c58252c3ea12bf1849085fe415ea0a1f1a788a7c44be30c8b1cf8c32ac2d7129f18b3e82b6c2d7216ab0f558262c2f160d3b0f8d87a4c2d263a8104718bf0269e308010b3e830645ae20c8b044582b6c170209fd046c87a3415723a810f5585e2c3e352d718f1d8da043e1a0afe9cb8c2a84750129719fa882b142dbe32d10f2f833941a1a1ecd06e685db41b1a27b09e38c22243f560deb0b7c85cd43cf21f550bd5879241b16082a9bd8c322c1bd527b1844987ef43dda09690f228c2c45b63083d04d64d6c63d7a1e4892d8c2224179609ab0f24879e42c220af905a8821ac7563168b0f254aac62eaa0d13042885cd41bd60c8b044d8366c179a1e6c9858c3004191208350ff0828842e221f1105e48287c1aaa1e9518e8833bc3c721fe9171885a7c2faa3a3104c24b8c62eaa095906898db42746308350449829d42e8a3cd1050287a4416a2164b0f258322c2d1609ab0435879e415f127d18b3e8228c42212bd1840082b6c13b60c8b0bc58592c17160b5114e8c2e44170131d1841a831e43f720d45049c4db4610a2173505428e4841bd532d186868e3443d993cd1841a8224c3cea1f850ba24e34619a60b1d044e8f14241a3168b04cd4fd4676a20cc513a84dd463dda0dcc93a8c28cc46a13b5185198854256a31e4904c882e0246a3083505b285ad41165355185ad8ab8411b53951841a829542e5131518f9e82f2242a30cd30f994f946106a0dd515284d94674a208349328c262c3eb53a518f2a87fe254a30a3305b24c94611b60a7c9128c29d46c213c518600820d4140e16070683829ec3cf608fb063d8289c192e1f410b99822c4176a08a491c8c222c17160c8b0bc5878ec13b6262094c8c222c170131918b598f184196608b306a989a463fa608f29d48c5c2455230a070683829ec11f60a97064b89582492309db0bc582e2a51230d7b0f4b8f18241231e7d0fbd8ec4411f60be70b814ec462d660c7b04bd8ad8414f60d7b0fe982c5c3d2e08f306a9832ca42230aa304fe4f8463e122e11865887d026c230a33045949846191217090f84825c416620bc89e08c35c417912c118645878ea6823176b0fb58322c2d161e3b0b6d898827fc31f710bae85c226fc323e1131082b6c19160cab055c48f861a76098b0b5582ae26bc316e318308da0273c30d7b06634a78618020d9904cc87d04173e0bd9067282d7a75c30c8b05ad4ab8619160d8b056d82cec4c412ce186b885c2269c309990f4c8e3862e0628e18fec87d0261c31feb0f498362c16752f618b7c8326417dd27618ff38250a76c31f4115b0c31ec12f60a7b06bd82c5c3d2e25619e30822ca72c33c6106594a58613aa098498b0c59f418d60adb04fe82d0c4cc308c30f824e98678c21e749530c2cec64c3173506c587faa78c308350b5987c2c2e1608f29c30c2b14194928618f1d87a4a60c328a104fc481863d3209991ed04be863e0e170313d0c35ec13cd3ba18600879f4153216991ed0c7d045b4317031ad0c7dec11f60be69cd0c29ec2dcd29a18bea82f22634309fd10d0c322c15b53ea18623821e25d430a7b06234da86180216e705f3829ec11f60a070fbd87c242c421f409250c5be43d2628a184358c2862d16093a9050c5dc42e113f21864585daa5e431e930b4989c8611c627409d90c5b9c56430a7b05034cc863cf61ec69190c27f42c2616930f82878ec72430c8b06354a4863cb209d91d108347a7c430dd90b814b8862e1236218f3882f224c4337c10b3e4e886188a0d130f824c8863fb217029110c79f410c60ba30b814d086504216929210c78ec2d253821868985a4a5043167d0fa685d3413ea2fc18561827f26f8316930f498284c3ec609fc99e0c276410f123c184448277415652dc18644879f43c2a1ef70b1782f7c3c7e1f3f06d187e8c2e0616e704f3829ec1af60a070f838d3062e121f0906b88a3063e620bc89860c59f42d261e931da08260c4e830a1304fe4ed061112167d055987d34169a085d0561827f42ec61f6304ee82cf24283167d0b2285a4c3d26344104be8360c2d720cb905728344c2db134418b3e827f42d860cb9055c87b9411313f819d4085d3410ba0c0c93c0c222415661fb30439879224703088906bf820fc3c9135818f3e8310c18b1398186458346a53031615041a4c6063fd216b890c0c79f42f4609a30b814da0611da16e30f494ea0619da16a305a64ca063f460da30b814f206120e2c818bbd8791a69031e7d063d87dec14f608fb062382f9c18f21fa30b8149c063e823b0185e4825ec1af61f069180c200411120d3f0fdf827fc640139018f3e85acc2cc60d6305fc8287a5c0308010444859bc12de1f6f1900c2e043c921e8b1600c262c3f95340184008222411160bcb05c0826fc3c91) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e490639830ac2f160bba9ebac25a463692d75960087b6a6aeb085105a8495d613fa176306394a5d62f160b4a98bac222415660bcb0f5d881143c9126758633879ec1b4d2a759b1087d0264eb088905598222c3d160c8b04c582d6c3f960dbb0b1e829f45f6b30450f244ded61ad20b6905e44eed6180217090f84821845c213db5850585cd25b6b0a1506774d6d613160dbb06394e6d6147a29b58605831ca636b363519fc486d63c920a310b044bad62c221f509b5ac5dc42f1a099c9d5ac79ec2c0d2ab58400831742c120a090f1885ec4170124b584638e2d63cf60a46945ac2c5c3e6530b585ad8322c15b627d112e24dcd61412273584c58272a766b080105ad8236c19160d8b04458352c6489253585ad8236c19160d8b056d87aec16763dc89b1ac219c18ce1667053d879ec11f60c7b058385b1c2c0e0da705638af52606b164b05a58322c2f160adb0f5d85cec77f12bd59eaa8287c410a21d5176a85d443ea20c110b0882e44460121d5976a8fb563f221750976ac592c16960c8b0bc587aec2e763dc90b918fd5259ab0a090554829f249ab08890b258322c179620d58b1e879227eab0a0d046e837326eab0c01063c821e43d320bd90fa048d563e621f089eaac3004106a25a50bf48dc542e9e2a9506778a15411ca1ee505728797c2dbe0b99062a85b743e821ff905b8831d42e1128558444820d469ca27d10b5c89b14195616ab0ba887d441916098b0f488ef14179617eb0f24828a41022173511ec82d542d3e094505c24aa5618020c89041a82d1415320c150ffc8d9443e820db505e4879c419ba17089b8ac3004191208351b72833bc168a0c99054c87fe46ca21e5f0fa085a543e6a0bc904f2834843e52241506458592c2ea23c158f4882e1410a2169e920ac20041112088b05e5859ac17021e490418820443ea21e4b04a58352c2d16098b06c5835ac13961feb0be287fc42e6a09a504624db961bca34e513e885ae419560c8b044582f2c4c4934e584008222415b61edb04ed8322c1316178b0b25832ac3f960b8b0ba887d443e723bc50b90895963c92081105c04a5961802083504b48b514143e21a506458592c2ea21f510ff08cfe410ce0a670b33829ec1af608fb063d85e1c158e25a50fe087d0412c20a59062a87fe410a209450b4f496966cf208349cd2c300416c21e610fa04869618020c89041a8222c17960adb1fa2833bc4fa226250ba782d843cc21f41063d825ec14f60d7b05038219c3e0e33f90ff0822443ea20bc91362835a411ca1ee505728797c2dbe09710b6e8d89615620d089312c200411120de5136285d443ea21fe119fc8219c2cce0a7b047d82c1c158e3bc50f248204453a13bc58644820d43e52179105e485a7c128a365092e2c59f43eb608db04c58362c2d560b3b1a624db1611521e489362c59f412960b4b04c585e2c2d56173b1a62c2ae42d721e930b4985b0c1b0609fc9fa2c300412c217610fa0831ec14f6086711a2c28347a8b083d05564b51618020b7910428fe1419de09610bb087d0418f60a7b0afd8219c688a33f89922c5d443ea209911622c30441701344586448324416520a0d05564c116147a204584de831ca7f0b0801044489f44730a0c8b044582f2c3d763dc90b9d85e2c4b0b0b4b1a824e6162cfa164b0655878ec3ea21e930b498238c11f209fd0b61832e2450b310506458592c19561e3b0fa885ae411f21e929042c200411120adb0f6d8276c1916098b0bc58592c3f960b8b1a82c5d443ea20c110b088ad42620b08010b3e8222c15b61ebb1ee4834ec131616ab0b5c82ae410320c1905c08236413f9280585ad8236c19160d8b056d87aec16763bf993e88f72257f30d3d06394cfe6141a1eac91fcc5f243c913df9860085c24140e16070f038241c1a0e0a7b0f3d835ec2ef608fb063d82c1c3f0e16c705e38249c19f608c70f938319c16ce0dc705538259c3c8e0ba7064b87d0411823a7910bc85db411da0ced057f85dfc62f31e0d06e6485e6196229711a3c85dfa6cf3080504da85fe274f30845052285914143e0cef163cc2a6418f13479841a89b6414ea0cb504da8e8e4143e35b9125c834d47b720cef05728d8442dbd3db984008fce4106935b98400820d42cfa16a30f918328c19de09fd06a282b6c13b6169f064585e2c12d2164b05c58c762497309690400820d452720cef1f9cc35142d3e2d390f1d85cec1916178b044582d2c63b12d398f4985a4c11c60ae3120c4a4e67f120c1918848322c3c761e93047c8b42274730801041a82514168a169f0b1c833bc12d216a31f6c88f64157216b906ac85fa417020805044587f84721123d98400832ac2d560c8b04c58222c129631d985c0836442ea13ed9857285b7c14661f64936ccbda4146a2f59050f8936415320b991fac833ba49b30835063c8e40419de0c551facc7b943cbd2f59855989fa46b3217e9063c833bc3dca0b39060c8797c50b23259056d87b6c1916098b0f1d836ec3d260ae3152cc784c18e5325993a0859f244b3164b05a58322c2f161ebb0b9d8f72250b308010b3e85a4c3c760c8b044582b6c17b60b8104fe87a34178616d310a84d666100237190f1d834ec1916098b0445831ac2d560b81124c833bc10f22a190f2c85a7c1a2620e8924cc20d415ca16df065c879641ab229610b4f4dc66106a1e930b498238c15c624190b4f8a86419de0ae50b6f82754130a1e59065c832ac19160adb0f5d8f72254330879063c87b643d3216df06728797a4833167d05598584c1226201984fe831cc3db6098b06dd49fa61002167d0b5187c8c19460cef04fe821e418f20adb0b6d8276c3cb21e99064585a2c2f161e5f0f1d829ac17160ce505c085b7c3db2169f1fb48324c41d30d9105424fda61a260a9297b4c30042cfa29890bf4828843c4230c9067787a64153208790f2f83314143e1e590f4a8b6a43e460ca304fe82b6c3db60c8b04c587eac1bd61e3b0fe582eac675217351dd485be4152616050f3c4eea62dc62db1057f4cea611120a690b34879225b53) (ReplayFast.packedGroup 6 0xc8b0b258a38c45c60dbb04c587a2c69c60b809171c20d4597a23011a71c2304141a0a1518714a38e3fc21f509871c3004135a0867053d831ec3e8209611dbe4ad8e1112167d0651827f43db6098b0fe5836ec52c72cbd18b1c7e443c9121638b79831ca7cc7167d044d8366c15b60bcd04fe87d0c3cd9226386458eab278c7167d05598328c13fa1edb04c5836ec770520638fd8859727f47278305594be8e2e861e0a9bd1c20d43db209d5043c88f74130923a3855982f2c14561e1b06cd87aec770631a38400822242cfa16bd053e835b43c9a093d0fa1879242daa0da906508263249473d430bbf8cf0c16a2164b0f2582d2c1916168b0bc5826ac1b360adb0f5d821ac2e7624430600832242cfa0aff14e18b2b452860d1305098784c19262ec304b085d843cf209fd0fa085a0c755a097b0f7c87ca41af60a1f0f8382244179133c38ff08fe0c15fe2cad17618970e79fa2d0314e1c226c1b360adb05e68ddf25d870c0106448784c528609610bb082b342ea21f410b25831ec12f60c8b053d835ec10ce1f071d56826b43e52315095a1c236c1b160d4b0ba84f50e2cfa1f2306518950e13fa2d03056d4a50e2c9a1e5d1d8182bfc7f060b510b2582d2c1916178b06cd82b6c3d76173b1221cc10c15260c2d1bbe4c10e156620438f098ee0a7f070ab30f088aa0a6f070c8b13c1c7aec77071e3d06394ae0e11120ab3134185af43d7a1e4905e5830ac1916178b0f1d82eec5d070a931b41c338c18e526838496828b451052a8393818fc0c3d7a1e3d0496828b418e61e131441c2a4c12da20839ae6878ea7e0708890f248b40c17952703968187aea76071fcd16568d2f47f7a26fd1681c322c6a07164b0ba84940e11120ab30f2482c4410560c2b06c585e2c2f560bbb0f3c831cc440717950b7c4f00e11120ab31afe82e6c2f36168b06c585f2c1376087b1efe85bcc2c520c7319fec792447fb16d50f054f7f611121ebd1b7e4d7f611121e6d06b682f343d7a169b06c5820ac6dfb16290f2449bf611360d9b05e68d3f46efa3cfd8b9d8a5d42ea134fd8f098c1f42cda083d064682834135a26750f664ddf671ba167c93bec7d0c13f93b7d8f48821445fba169f04ec836142d8e0a7b0433881f252fb080106008222419120835044582f2c17021e49046085f245d793c7d844488db41776178b0b148a1f618561e48983ec7af47559207d86668b6c27f7b0adb0f6d8276c1916098b0bc58592c3f960b8b16dec7d44537a175092dec34f43c9139bd864c831e2537b0801044482e443f222564975ec7d042cf6097b0f3d835ec3d8e1f0714d08f052597b2f3d05594d2f63fc20b2d0f968f7747eba0d211aee8dcf25e7b1e1315fc4dcf6106a167d1df685c8c4fa20cef050a8bf7416a2164b06458786c11360d9b05e68c8f42d3e0d130f3687d0c1319323d86008276410f20c4704a3829ec11f616c70bd3836142f421ecc97eec7a4410a2169f04ec8361410f223dd975085b1a7bbb35dd12ee8efb26bbb3909056d49776106a167d13e8833bc1a8a169f04288344c16a2164b05a58322c2f16089b06cd85cec179a38dd8f3682a4c3e86088304fe4fd761802326d1e8e823041842171105108af4454ba174f1df685c8c4fa20cef063c8311c3c8e0a7b0bbd82c1c120e296c952ecefb410020c89041a85c8c4fa20cef063c8311c148e1e4704a3829ec3cf6177b047d82fec160e16870b6382f1c124e0b67044b85e9c1792091d0b8e87b343e3a0cd30646832744bda0cc50b5a859d47ca23c15043485b7c16a20d510b258261419161e5904458212c170208710b504f47618020c890fa0831ec2cf6097b053d879ec1af615fb06c38311c134e0d670f6387c1c63da0a1f0648834a42e3a20851df685c8c4fa20cef063c8334c2cb13bed8fa88afb62c960b4b064585e2c5bdb1ebb0b9d88db24bdb17230f6682274116531ed8644820d411220bc90f948cbb410a2222d1e0a4cbb616a2164b05a58322c2f16089b06cd82b6c3d76173b05e688db42e461ecd0646859b42d7a3aac91b6c59f4156616930f498284c3c26257494b6c3224106a366d05e4835a459c1366d8644820d416d20d290f844c9b6106a08b50f5a8d1b258db303505a84d1b6106a3fad046087c4457a2232d050f4feb6180208350fa0831ec2cf60a7b0f3d8361c3e8e1ec71e0a82d442c960c8b056d88cb4106a362d1c804dab611120c290b044eab611120ab305e587aec57f21e489656ca5947aea1fe11d168a6042e9e1e691496820d4141a3d2d0f888287c410a232d9fc28b6d27a5b0c010fa0831ec14f608671ea24a4b63cba29cd06d3879ec18ce23449b16c2854102a0a589d16cde342e9e09691e16488b62faa169e9e16c3004191208350bae8f334143e1f110448897341ad20bc9058387c1c14f60d7b04d3825ec539a1f409ae6c322c1b3525cd9a668c734539b178d16664c73618020c890fa0831ec12f60a7b06bd8281c3e0e3c110b844f33616f23b4c9666c28342d9934cd860083224134e0ba7053d85dec18f60b0704838b8843e813b4d8fa8882142c960b4b064585e2c3d76173b1ee485c8c2dba3c4d137a830043c1a0c2106e687c24174e177b04834f136191208350494835a417920b07053d857ec134e317906484de363cd22d8c93c6c317451e93b8d847d85e9a571b0c5d0b1e828f47b1b3175053e4b636141a2a8d050f87d442c960c8b044582f2c15b639f51312897d419dd2a8d85bc8c4345dea1f51104288962691b167d055983794620a0c8b0655837ac3c7616b9055c87a4c2d260d830b6182b8c3ef209fd0b9a87b6c141635b49886c3004106a1781051087d44410a164b05a58c0d41916178b067787aec2e763dc90b918fd5411ba09a705d385e9c14f6177b047d87e1c112e094718e88894418f125f586318a7d273eb172314facfd541b4e1e7b06338f5125deb1723137a4dbd618ba3274937ac3224141a3f5506d3879ec3bf60c67064882ca4155938f58bc687d0251eb08890559858f414fa0a3d0f5e85af476eb))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3e7b04be87c0c5176223b0b1185c4c10f2303b04794f9ee10020c010b3e85acc112609fd1f318350c1722223b05c085a6411820c791a4087d04188e1e4704ec829ec2ef63a4b068b82a5c112e1f1304858f1843ea60b3294ddc59f4156629eb056d4faee156608130f098284c51760adb0f6d8322c131617db06dd87a8c42960c72945dc2224191208350b3e82acc13fa1f03111d8376410f23a4b0623833cc14f60c730b6387aec17761785064585e2c2faa3503061582f243f2223f8911dc79f42e063e7312e585b9a4877096d05368a0ee3e42098c981dc311c40770a7b054b4ff6e1bc61e7b0b8687d4c4ec13bdb843c88f743d0933db92ed8876c73b60b1e96edc328c3e4609fc92edc2a7c73b70d13132d8c76e10a225c290edcaaac56562c5b106d821bc75b727d1056d87b6c13b60c8b04c585e2c2c961fcb05c58cea45b7920db868988d6c191609ab06358786c11360d9b131548d6e2cfa31eb05594b56e180216b3063d87d9c152e1f41047985e3419e217d30bce4996e2cfa163519d482f2c2f96385b04154b16e1a7226eb04b48ce6a70b70c8b0b458362c3c760a6b0bd588dcc2cf226609dcdcc02c188d2b9b9c7a87b326737080106008222417221f9105ae8b46c1916088b05e582b6c3d760b810f248a6f411822cbd178d8906c2d32160d063c8d204128e1f41047d85e3468352f1b8b3e8350c13fa0883158dc2a4c2e76178b05a587d425a370c010bed830ec3c762beb05498284c3d461f03120d820cc57562b611e3082a5c14f60c4712d54d06e2f4e1ecc920dc30043cfa17031f3985b9c14f60c4704d3821e418c227aa95f5c59f43cfa16b3044187a8c3dc60d4306798b3aa53d70c8b18f5c30ec3c760a9304418ecaa6dd716bd1dd549bae63563b6b0f1d8322c179633a91e7e4b3ae4ed617030b4c831e451d70c470f23829ec2ef60a97044b8ccaa4ed7326b0b594edae2cfa0ab304b48d40c19161ebb14e18784c14260c7304fe833cc3e061e7d0b5982d7470d617031935c5b9c13ce0a7b06bd82c5c3d2e332a9c35c2e3410662bab1e3082a5c14f609a713d5c28343d993bab983e829f257570c0104598ad84112e177b0f23896ae18f20879054c8a38263570adb0f6d8322c1316164b0fe58cea42ea12aab8b3e8328c3e4609fd056d87b6c13b60c8b04c585e2c2c961fcb05c58cea44e5731131ea14ecae2de61ee29595cb4ac113d332b9e3088cae11e617d304594b4ae645616db0f6d85a2c13160a6b048d82e6c17560a9b1315c59e4179a08511c454c8ae10a224ca9115c79f4160e1f071ef9829ec1af60c4704f3831e410f2169919104df2e12d21f9116e5878ec1916088b05e58c44a5b973c7d0fa84d72e16a608f292e5c29ec13b23ea094e5c32cc63971f530b814872e106608b29f65c344c2d261e3b0645826ac18d61e1b044d8366c2cf20bcd1c454932e106a172313e882dbc142a09691e7e8b40c7695274b9a8585c0a7697167d055987aec5386081306898784c1426089f0639827f442970cf30f818e92c13b20dd91f394e92e106a16b3043c8311c14f616c7054b85e143faa08f29425c59f415660a9319e98220c185a09fd1bbe85d0c1736179b0b458362c1376087b11fe831ca53170ab30f1e831cc3c2631a29745cc1cc12a20c47053d82fea55170a7b0bbd82a5c112e25609645cafb412d217509245c5cf41be5388b84008ac2c2cf9308b853e85af43d7a280a9785c59f446da0a93044187b8a56170d130442879b41b860aa104c64d42e2d320c789285c2acc11360d9b0f5d82f3418e61e1304b64d82e2cb60b3c9305c24ec2d161e5b059e4c82e19420da89105c249c78170d27053d879ec114e16971d304a02e44c61e3a9805c29ec124d200b8b5885ca27fe716bd06394bfce3c9237f38f5e829f24fe70913056a8321257e70c89067f858fc17913df3860082c1c3e0e0a7b06bd8311c12f63d3290f9c2acc6f061e3a9779ccea414f936f38605829f24de71f631e794ebce13560c6b0b3c8321245e7363305834f3ce19461e929679c59f42d7a1e0b0f61835b251e70b3519d48ddcc2d253f73857882d925ee70c8b0b654ddce58220bca93b9ceb8414f93b7391198adce14fa1ebd1be948dce2cfa0b3519d482a4c2d261fcb04418262c3db609fc9f39c79f477421703063c8ba842dcd2a7384b58589264e70ab304d5831ac3d76167906398244c3e0928738489831ca60e70c79043c8376477412fb38b3a822ca6f67097b0fbd835ec11f63eb299d9c59ec3d3a1e7b04734b6ce18f6097b0fbd829ec1af608fb058b8face3d2e0be70f3e85acc56c23c61041985f4c19662cb38b818d2ce1aa608f29259c30043cfa16b30fc98214c3c3e1f33058b8225c14f6177b063d8791c7a672c790fa04b4ce14f60d7b0623825ec13ce0c791099c7d041b3217029719c5b9c2e053633853d82c5a4c671e7b0b8b4e8ce106a0d4505a287bba44670ab305ad8236c19160d8b0f5d82cec5d05303397a987e4467a616bd1be9c222415661e3d049e8edd267a708890b3e824f43c920bcb0be58322c2d1617db0f1d82e6c15260883061687a8c3e860a6c9969c59f41b360adb13be829b269a71e35061a8319271a70889049e830b43c921ea905364bd4e11120ab30f09878f4127a0c7305dd85e2c185631629aa9c59f43e460ca304fe82b6c2db61edb064585a2c13160b5b0f1d82e6c1b7634530f098f18a68a70ab305498338c18e616bd06168fa4a7f27167d057f8804c6d261f230651827f415b61edb04ed8322c1316178b0b2587f2c171631129f49c29f43c9a0a6c9b49c20d42efe0b91042887e442d3e0d451fde820d42cfa0a1515f18a5f41916164b061d878ec1526088304fe87d0c42260dbb05dd8262c2f1639138f45830ac622729bd0fa84844e11120ab3180987b8c18e616bd175a879242f96082b0b458362c1736169b1409c2f3414d930138b7982aca4027083506898284c3c26169f06a28cf8a57c7096117ee4cf8e10020835041e8ad8c2efe2cad05c887e44755a) (ReplayFast.packedGroup 6 0x8e9067485ba416ae08770517832bc1202177d067e8f9bc14ba0de50b7282794165e0ccf0fe782f3c19a60c63051987ccc162e1717053d879ec160e0a271fb78784c2d7a16930f1d8e3be19160abb0bdd883be1ba61e0a9fb7c3224106a0ab30f1e8df4c18e61f290f5d82f2419160a550f58878ec154a3681064c85b3a7cdf093d0444879243d7a1e3d061e8222415662eaf1ed7831cc3d7609bb064585a2c2c961e3b0fb585aec3d2609d304968299411520b509ed7c784c2d261e3b0645828ac2f761e0b0f528fabe3f220da89757c2acc197224af064582aec3d7617bb06e98b2be18e634af8f098782a495f174b04b5833ac3e76093105f28794c1449372f85588334c16122b2f85038341c14f608fb054b8325c4a5f3c610b994e4be1796288f10974c4be3c7a322e9097c2acc17960c2b064585e2c3c760bbb17eb4c8be11122f4f0f0985af42d261e3b049d834ec16760c3d049e8322c2d16098b06c582f2c2ed60abb0bdd87d2c10d60d6b0b75822ec14b61feb0f248794c2daa17350f058833c14ba0dd3049882e94184a08a9042a89a0c2dc61ef89067c374c40c60ba497a7c2acc18e61ebb06458592c3c76234f8f49824b43ea12d4f8559832ac2d560c8b04c587aec1a7616930f498784c6d05264f8444859f4682223911047898843c760d3b06458262c17960a2b06cd85eec2d56318f04fe8284c471e093d0f2448e3e2cfa1ebd0f1e8a8dc2daa1e0b04e18df82631f08010444824f43c921ebd0f1e8a8dc3c2616d51f1b82e043c3216b89a47c5af47e1d248f856d8d0dc511f0c8b06718a182411f2f0f1f87c78f4546d2f0f8400822242cfa0ab30f598784c2d7a34370b49878ec12760d3b059d830f4127a0c8b0b458262c1b160bcb051585cac1356166b0f0d8366c157617bb0fc5834ac10d60d6b0b758266c1bb608bb04e585c6c14b61feb0f2485b543c163e3705c089bdc3ec60c2d04fe87b0c14d926f78444859f44cee0a5d1dbb825f43da62cf30f618794c118a0a510454829b43cf20a2d04168eada76ef167d04fe8374c131a17f50b7287ec41ada173505288a4dc19b20d1905d2827142f05267784008bedc15820dc10696859742cfa0b4d054682eb413fa0dd306d487a945e6d2fb78b3e8f6dc7d6e167d04fe85fd45e6e0dd29edbc59f4436e09fd0bfa85e0c12a60ce506e9486de2cfa3eb78f61829b42cba082d05a64eade100224b70f6087fc43c6a09e504fc85c62496f3357185b85fc4178130b78b9a821542c620c24979bc22242e6a2937068c85e0c178a09c51c9b8294411520cd905d24e4de57060bc0949bc254c10aa09190bc14f8de10020c511905835b24c6f0a7d0b5e8adca546f0ab31a1b831cc4c422c110f5d4d0de15660adb0f6d8322c13161e3b06dd8bf5e54b216929bebc2acc6aa62dd713e887b6c13160dbb1e734b75e4dce3c969aebc3004191209d106e882c24176d21d78f3e8281c120e0a7b0bbd85b9c3c8e170306ec821e279af1ed9043c4b35e191216b3054a8de8c2ebd28d7840087d542dca22569fabc79f4188e2217053d820cc5c652b57849185c0a66af0d110f7c48d5e3cfa0b070f838221c14f60d7b047d82c5c13ce0d9716734b95e10020835047287f9414de1f55112bc7ec418ca0da90b908336248af167d04fe87a8c15b60c8b0bed4fe5e3d9a08350fde87d4c19661f330f8582274197a359696cbc2c2c11e535978fa9878724b2f0b531ccbc2c5c19652997863c892d43bf1219785a9832ca7d2f0a7b06cc8311c18f126978b7389dac14f61f0b058b822ca792f167d0559878f449ce29171db9831cc10fa1ebb04dd82eec77ce0c8b0b4585e2c3c760b9b061582a4c1106277d1c694a45e2d7a30331df34845e2d660b070443829ec11f60b1706cb8d72c1a65221786238aa2c3c8d2c179f1087a12682f0b710b844905e3cfa16b30fc9892cc133e1f3304ec8225c590208789df3ca12c3c760c8b11d148f9e3e520bc89ef3c59f416b608db11198322c1b1616bd059d82a4c11060c2d196949b9e3c263fa306458df4c45cf1f911a814f39e408624e69673c5c0c69cf3c6110e54939e15b616db0f6d8322c2d16098b0f1d858ac12360b9b0fe5836ec152608010b3e82acc19c60c7318d18e34c3e86283a9f33c7f3467b62aab04b48a99a74cf1ebd12de4a99e191216b3165388c9c1bba0bdd0bee87f7416fe2bc7047782d745f4f0c011b53888ec1bc6160d0b4c831e469020a4704a3879ec11f60c670bd3826b43d9a1f111c7a4da9e1bb2083305c6821e43d3a0c471e53c29ec3ecd2ca7864485acc3e2a0895054a8af1c3cde2727111d8376477b5272786f185a6418f224b505fc48c9e620e2d269e93c20cc2e052d2799e38970c46b60c8b044582f2c15b61ebb14de82acc3ea21e4b05a585a2c2f160a3b0b9d82a4c2de62f0a9c13c3004134e17e7058b87b34128637b30bc687e643e812bc79fde89f42678f08130f098284c4b8e2b0713e84971e2cfa0ab305b78ac1c13fa1f031263831cc3d760dbb05dd8322c1316178b0b258e44c6a0524c786798991c19162f4715a187e4475592f478f3e8eeac3f3a3d4713b585c0c171a27aa9ea3c79f42d6609a705d3829ec2ef616e7054b8225c6b0e17029b23ca58c111126478f3e85acc16b635030fc8831b417220a7d069e87e745c0208c105068ba1c2e0629870f668269c174e0a7b0bbd82a5c112e358784798f18417a608b294c3c30043cfa1f8d0f118ed825d0f0c01041a85acc2dce1ee704f382f9c14f61e7b06bd823ec134e1ec70f4b87dec3d9a08f30fa087f5418c217849583c222415b61edb06458262c2c961fcb06dd8a58c2ea13107869c8d81a420f1f1104908587413593607844483224106a167d0f3e82acc7d7629bb11ad8322c11160bcb044d8366c3d760bcd17bd831cc2d7a32d304b687c0c11061f91111d82a4c3c920dd9059d85f2410f20d8b05e48311c3c8e08db0bea829ec2ef6308b0b6382a5c112e1f9d0bc28f184184608b297bdc59f43cfa0ab30b5987acc19e6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x95f067285e943f4a08a1066c58c4615620cd335a082c241762311306d45d446106a1f710519827543db21f6504938349c14f61e7b062387b9cfe82285eaf08c2acca42209570bdb830bc9902461185ad8236c19160d8b0f5d82cecb3015211840082224902216e104f083124d48235532a08c78ec546e0c8b0f0985af41b36096ca408df504cfc277e12ff0878543c7e7be0aff0dd1042dee1e0f3df05df86111e1f3f3a2059f86161e0d3f3a205ef8611120c89041a82accf7420d150b8a87f5c3dee0bdf056e9eb842cde6141059d8362c3fd671810f7282b94173e0b5f066982ac414661f711597834242cea0d6905b4901042e657ae1841a859f43cfa7861102f99d842e460ca30f91827f415b616db064585a2c1bd61e3b05359c60415260d13068f83514f8c24661043c831e452420dd914f08da842e0567618f49878ec12760b3b064585a2c1b160adb06ed87face30208350f3e93b04f8c24661396087d4c19a60b532e1082e7c4ed617d30b85833942e0608b305af82c5c3ee217d905ea961028cc30c89041a831d41ad20b69043c831e4179229e111ab5f186188e1e471fab829ec2ef61f53054b8225c72c178618f3e831ec12f61f7b053d835ec11f60b170f4b82f9c78c27f413bd0c22cc4ffe0cb305e98c72af743080105599a9043c76093b069d82cec2e760c8b0b458262c1b16178b0b9585dac15b60abb0f5d85eec1a5616eb06ed822ec2d56171b0ff582d2cc942744106398d54c11a20a5705fb85c043c2616bd056e9af0414ee205f0fbd8b6cc11f60be73fa055286565e0d08b250c20041112083505599d10418e63553046882b442da20a5705fb878042e020bf30f0985af415ba6bc1053b97084ec421f510ba8878b41222085105a6879dc74660d77054698b0419b24e210f8582d5411aa08f7051987dc43db217330fb28c02c162d4e219fdf8782aec430a350f05859f43ea21e2d048882d34151a09fd06e98339412a60b190bc157086106a167d0f3e85acc2ca61f5305a9823cc152e1e97053d835ec188e0b1704f39fd042e060d430419827f4116616f50bc1829d42fd20c78b5e0c59f43ea209110ba8821443c5a0b4d0546827f4d3820ab90b5c85b642c3208d5042a85cd2d3830a350572883bae3831f4f0b47836dc2cae084f06a78293ce8814ec18644820d4fe822dc104f3835a416d20d7b0f8382f22e5837f81105097102c5831e7d0b5997d04fe8268c1053d82a5c78c208f30be98885c5756274ab460c79f4188e0b17063c87ccc2d323d26bfa0cca043cf95f418b5985b9c13ce0a7b06bd82c5c3d2e3c613e20823cad6831e7d05039fe0414f61fa306d18b8cafa831fb70b1782abce8814d41869f87cfc2cde71811e3087b9415ca0b9f05af8334c14661732b0a0c7a4cd48216a30b375790610021e3b0b9d8322c2f16088b05a59e90617020b910ba85a9063d2623c11aa95c90618da0b50a920cb6cc40bd62418bac835643da97c418be985ccab8830c0116d99fe047c217441b2209b604990164418651911066aa24c80bc20ccf0460e55841980587d92d08309110f7c52106106a16150fa7541063eaa1734b020c32cc808322f305e45fe06140e0d07053d823ec152e0c971cb059e06134e0b1706cb87b3478c2169d04595ce06126e080f1beb58e067e421e3aa1c0c5e9414e17d819068824eabb0352810b2e5b6062cfa0b5b046d8322c1b160adb059d9a602b3032a5905495a60613fa0a1305495c60611120ab3048a834542e697e81853d85f4c152e08f2a740c7c64113262810bca85cd28d0309510bc25ea063cfa16e7040b85c0c171a0b22a940c262c14b562818fac82d643da97c81866985ccab9030d950be25b2062de2179ca640c20042cfa26370fce8ee7c2e4637d70fb4823a419d20ae90b7482d5c10ee0a2f0497832bc3d5e0baf048087c042efa0cfd360082974d2020ab3051a837942dca1ea30bed8322c15761ebb0bdd8374c3c7a087d16575a40611121e3d049e821f494021e132600879242daa42010645828ac2ed61e1b06cd82aec2f76287ea500c2acc18e61ebb064590806195617db0f9c87a8ad80360010b4753006179617cb064585a2c3c76091b05cd82a4c131a0c2d0536540062d521750b000c20d42c2a29fe9fffc3474196637ff931982d9a4fff16b3063d825ec14f60d7b058b87a5c11e63c6110cb4e7fe1866209094ffc2acc5b66277f0b51827b42cba085b052d8322c13160bcb05158786c1b361ebb069d826343c7a0c7314c58784c71a60a9293bfc333c40be0c3d05598b0fc727e25bf0f598784c2d7a093d173f8235415aa2c5e973fc22242e6a2fbf064582f2c1456176b0f0d8366c157617bb0f248a1fe63461e0b04548fefe174a0dd297dfc5d2c12d60aeb0f1d87cec12620a930f29830942dc6085492dfcf4fc186a08350559878f4127a0c730f5d826ec1916168b0ba5825ac3e760a6b0fb585aec12621e531d108274c184a09cf0bd282f3c1a8a1fcf1baa828cc442d3d3f8b9a8df4c3eaa0cd5162f4e4fe15660deb0bf587fac1916098b06c58366c3d760a5b059d8597440863452961fc28d43c6a1e3d049e821f441be1e131def82f3c19ca38ef12574ef7e106a0ab106698fb7c2dc616cf05a28315419320c79055289e7c148d3edf8549878ec12760c8b0b45831ac2f76086b1d108782c2df216d30b678e8cc442e39bc906fc20d415660c730f5d826ec1916168b1257829ac3ed616bb06728e88413a60bcf04e78299415620d4505d882c24120e21d70bbd826643c8e0c78962fc7f3c139e245f85198885c50bf083506a28f35a40bf0c0106b0859843e81379f8b8b89e7e3cf60a269dcfc20042cfa248f16a78e4bc6d3e264f0474833a415d216e9048085df419fa312e9b4fc2acc11ca0a350f1a8f07c6822239110478988415ca0de50f1d834ec1916098b05158366c15761ebb0bdd85c6c14b6351f1dc14b47e7502165c9a8fc200411121e130b5e8782c187a093d0f248f8dc1702165d06e987bd4151a3a809e0fc20042cfa) (ReplayFast.packedGroup 6 0x4e28bcd4c20d414660dd5057887d92e3530c01041a879f41a8a0c79043c8376413b22132bb54c20d42dce276b053d87c2c4b2d5aa98689825642eaa0a9331c085e92c55377c905c050aa61a1a1f40be54c3224160e1f87049387d9c17920af10fb285e74171a178d0b1c522a6191208350b5a82f541baa7f29908b82f22be530c010644820d43cfa16b3378482c5c2e2e0a7b0f3d82c1c178e09270b7382a5c3f2e0a2705e48f18416160af1047987d9416ca0b53061c820e4198a17030fa08595410b25e2984d882a92dc530b0705e4538a610020c01044482d74ec121e9f308482bbc1bca0c3d286487b7ca5921e930b918b6ccdd921e4905e585f2c3f960c8b0b458262c2c961f6b0f459df24170208c133e487d02df9345c91b199ea02ef931759043882192cf934bc9040051f2610020c0129e487d0497930d2139e4d70c4170153c9840082304f48143c98400830043cb20da1043287d0410e208c105c0517263cfa1f33045982d4c3ea63c6113b585a5c2e061e7b05c698c22dd931ebd0faa87ec43f4a176b064585b2c3f56096b0575837acf71152c98f1d824ec1a760b3b064585a2c13160d8b05e5821ac1ad616eb04e587fac4f021ebd3dc454326106a16a50519827548e9217230f49878ec1916172b218451d2618022db32ca487ca43d7a083d2d448204c15261e3b06458786c1b367a890fa083484131a1f9106b656526180208890f3e8792417960c8b0ba585b2c3c760a9304099bc24162e17172a24829ec3cf616e730c482d9c187208390b8187d043ea6090d0be0820f42e3954498f3e8224c3f7a09ed378482c5c3e2e0897053d835ec2ef616e730c48259c174e0c390b81824346ea1478984ea96a22f71308010faa87ec42e6a1fa50fb5823ac2d16098b0545836ac3c561e7906d487fc418a20b812648833043df230b6b8c4c7d54a3131fb10fd25862618020927248487d942d8a0bb10b7887fc43e8208c106985ea2611825e40ad44c300419121e7d378482c5c2e2e0a7b0f3d82c1c2dce0b6705e494224187208390b8187d043ea6090d0b5885c72a11349093d4087ac419a6090d0b8e5bc263cfa1f33045982d4c3ea63c6113b585a5c2e061e7b05c6830e4c6130c17059150c2610021e93069d8262c2d560ab90b6c82804bc8145098f3d85dec1a4e0827288452426178e09272884c33141ac96109869c8318cb8122db30f6f9882448bd7609868982a4c3c760c8b05e5828ac3c360d9b13c087af4a6e16209860085d8412c21f40ae04d00243d461e930f1d8322c17960a2b0b9585dac3c360d9b13c087af4a6e228d6a004c5f6c3fb60c8b04c582f2c1456172b0bb5834ec4f020a930f5e8344c51ad73f1844482acc13ba1e3d061e824f4cde279f104c987d3c908245d125785e7c6106a6ef130f885854a3e171f1af98829f2a3e345d13b38587c61b6e165704278293ca7a16ef18b5b8223c3e7e0a7f29e859bc6116e0b0f069f87efc3ffe53d0a578dd9c4156e1eb70f878323c2f5e08bf0b3f82ffc3efe0cdd32d89b5c289e30c0105038241c43ae0a7b0bbd8243418f61e4705d387b3418f2178d06cc87d02aee30c470f23829ec2ef60b070483991c446aa0bc8a9b8c344c19aa0a511f1b826341ad96d7186449b5442e4621810f4985b9c13ce1e3b053d835ec19160a070f8382f2cc8e227810f8487ca451817671b1d89fec4f4e20cdd041f5e9c6cba20cdd3538c24dc157e080f2640549c6152620830536509c618f6097b053d835ec140e1f071ff0991c6191237b5041a5e1c615660adb0f6d8322c13161e3b06dd9660280e3085106425fec6af621e1505ef878fcdb62083eabd8daf4497627ab10b9b8783c1b7e53d0a5d8c5f5c2dee17df29e858ec61aae1fb70b17834bca7a16db1bd5887f5c3dee59b132d8ce6943ef675d13e98566c6daa2172310c08318c3d2616e704f382cec14f60d7b06c582c5c3d2e1feb26a051ac619a60b9ebd58db4c4de626cb131588295c2c6e53d0b158d9744daa208d10bfb93202d96317230f49878ec1a760b3b06458262c1b161ebb052d8236cbe62165d053e502c6157e080f1dcf57cc67fe60ab2b798c200411120a810b40833842dc209e1062b9b5442e467331aa0887a4aa66316b3064b8365c6b0d7d31841a9ff443cf96d31840082224bc626c31054085a0415c209370fb087d5c3ea251318b258322c15b627d115f6578c63cfa08d1052b8203c734a0c7b04bd87dec14f60d7b047d82c5c3d2e0be71e3088604ef415c31850887d42d8630801041a859f43cfa65d1264082dd42eea16370bfb82afcc5a239a50b919ff4618f61f7b13ff8ad8414f608fb0b8582f4c162e0be714e55af4612ea0a3705fb94f46cba24c80b1e8c234414ae080f2ee8ce6943ef62db33ae8c23ec17ce2180b2e8d1844156545d18400859f4e38258d104ba82dd42eea0c370b1b837dc2fee0d2f06ef85f7c1b7e1fbf063f829fc1aba62d10b9185a8cfaa2096eb168c222415661e931c97878ec3c920c8b0f5e993461b361ebb152c829b2b1a3167d0559978442dfa099305c985e4c10e60ab70f5b87c3c191e17af045f859fc17fe1fff0fbe82b74c8a217230b5182bbcfaa37861102f9b546106a1e7d2728835a41ae272c10b8487d4c16a60a07068389dac14f608fb0b8182a5c192e34e6a728c3224106a1e7d2e2887d4c16a6235713b582f242e060b690f98820cc55221f08ae28c3224106a72c10b3a82da4c0816451844487a4c3c76093b069d82cec2e760c8b0b458262c1b16178b04458232c17960a2b0b95826ac18d6176b06cd85bac2d56171b0ff582d2c3c921ebd28c89964415de5591bc308817acb230801214882e04b5220a350572829c47d5d519184009524415de429105c096a4415ca1ee50f6f8257c3ee20a331b9756a462d720ab9264885cd43eaa0cd50b6c50a462d1a0c511d40820b42cd94c91840c8286410a95491869c93c441a260cd505288f8dcc6220da906428257c14e216792f88c33943d2a1734a788c20043d3e75110f6f87d54c622)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa92a622c344c10a217510b258322c75e5784585ca89e04d08b0bcb0fe58322c1316164b0f459be12ff0b16930bd685d32df0b08010fa885d4417222c44b3c2c7f341b5a4079049e824b4daa21723268282d54820a1f550f6f9b6163ee20a33227c85c24140e0a7b05e38249cd30b0cc505b25261616b65679046d54616160e088711ab829ec11f60b0d33c053a163fa20ab104128257acd0b0bc9058387c1c110e0a7b06bd823ec162e09e706cb9f21678c20cb30fa982d4ca10974858f3e8281c1a0e7f81053d823ec3ea60b530b7394216a6621702b042c5c84170140858fe2820943d820930b782c322c11154f058f3e87cc43e120a0706839ad0414f608fb0fa982d4c2dce17033fa094cc2fa0b097b0fa05741610020dc1044c534161b5a4079340297814a209450585e59e416191659058b25878ec2ea20c6d0b4954416127a092d2082c9e0472120bcaaf02c7af4f4096e058f83835ec12f609e7102f9fd0444557a058496830b410021f910fa88592c191608cb051585cac2ed60d9b06d4859b412da0ca106898336487016805abfc8222c3d160c8b04c58592c3f96093d049689e043f220b50abfcc200411124af9054487af499f21f910b258792c12960d4b064585a2c13160d8b051585bac2d561feb06d485ae415721735045093de2a3f33b2110c0587e62fd241f985588334c154a0c270513829ec3cf60c7b0b038e6943e115af986d48322c14554af9849e89e0417960c8b0b25933e2f9f308350fb28f02c92114cf9840085d44b86229d0b27cc7b7c89f30ab106699c3e2b1f317a50fd285d6418e170f98fb8828cca94160f985588334cf0c26b41102f87c229ef34c9105c05dde6f3520bc8abbcc2224c6f217350f1489e0417960c8b061d878eceaf1637985f587facfaf3168b06c5828ec167675798f7187a4aaaf31e290b9a595e6107a0a3316d996a22b2f30d1b0b168253292f30c8b0f1d85a4c1a267c613b549c6a43d3d6e7986e2821529cf308a105c05d9e62ce21ff0ab3cc322c1b160bcb06a589e043c221f50a53cc20043d7a1f910ba88592c12960c8b04c5828ac2e561e1b06cd85aac1b520ab90fd882284a6e216d8a83cc289c756a0d08a03cc25a4f7717fb9864582f2abf735f4110c05bee63e121709045895ee62ee21f40b3dcc5aec13a547b996ed859f2f773080104449cfc483d247d90f408260411a20cd1056885e243f120849052b87edc2dee0bf70f0782c3c111e78b9205c85c8c3d2635510f1d834ec1916098b04ae87aec139674b906f28279414ee177706319fd0419a66a712fa08297419e671f0ba5cc302414ba40b10631922e2f173083504728285491730a770f1e9e1c44fa25fd8a05cc2accb4720de50b728279414ee08f70bbb9a4e43c7a65d1053e82574ed527c613e9885af4546e0c731aa99ce043d76620906459c6a43c763f6906bb5a4e6106a1f9d052e8203ced527c613e98988246eaa71a905a2835dc3cee0d1304888ac6ab4735fd91aa9948e4101d723993288272aa4731e3d3c3889f4412ba76a93e30829dcfa62620938d4835dc1a260a930f1d85cec1916178b0f5d82d2cbe6257d8afecc7a4c1a76098b04e587fc2afb30851134182d428fb3093d26ec5ef66101216090b72859c297b30b0711ab829ec121a09a706b382b9c162e3f96a6ecc20042cfa0ab3384c96b6416ea1775061b8377c137e65e9131b878f410fa52710f098df4c18e609bb0b4582e6cf5b31f910b3656b66478262d904ab830bcabd152d98b7292462c5b30889055993a643c2a0915068a82c542e2a0bd70feb87bdc2c5e0bdf0f1f834fc3e7e17b33bac859bc1bca79e910d0927a2eeb30d3922ac85b942e6a49e90ff58322c1b16172b0bb582aec16760a9306898284c13a61fa50bd2821c419b14559841a82d7cacb24459056d8322c3c760a9304098344c12ba0d1f16d983514ecd156598b919fd043d2616e704f382cec14f60d7b06c582c5c3d2e1feb04ae828cc78c271810b99827948d614459b02c8347c1a260a930f1d8322c18d64070b02cc20d41a8a1ed920cc820fc14ba4d990549824ec1676168b06c5821ac3fd6718104f282e7c12ba7c610bdc85fa45ec14d998b3e8284c13fa0ca3137985bd46aa20d3b053e8262c2f5a171b04a65066612ba7c6116d99882450bd4e99aaf4820041112167d057085b8413c21601061e878f4c9320c8b060d87a6c3c760d2d0f499a9041506080cb24cc2acc1b361ebb06398784c2d7a096cb84cc20041112083504729cc64150216810b708278418920a492d8c828543ead5b198f1e9e1c44fa27330b98cc20d4ac32591924f48322c15b623c12af4830bc16be79e90bf2859baf2330a15172b56466106a1fe50faf52466100208890b3e833a42dd20c2f0457879243eaa1fb105d25586610020889041a82854102a581906c0830bc115e0bcf24f49320419160cdb32e882f2c2f160d950f248206ca0815819a1f4820042cfa0ab305ba85dd41bbe09bf32f4898dc3c7a087d29388784c6fa60c730faa87ec41376168b0b158fabac7d30c8b1a0050fa693d20c8b056d917a43ede166f2af4d3204cbd31e3d32e8517a6d3d279e9b8c089f4461c169e9985a987a293d30deb05ad9c604c3d323c12640507a610020889041a859f415660afd0b7e8264c1b260b930bc987ecc10e60ab70f5b87c3c191e17af045f859fc17fe1fff06be87df413665d69047282854102a1fe505778257c3dbe5aa9049e9bb243c920bcb0be587f2c1916168b04c5825ac3ed61e8b3be482e042c620a190612575a6106a65a9052e98ea43d260a930b9185a8c10260d13057787a7c1a8a095d16d99d9a43dbe16e5049e9d1a2ecd3083504ea87b6418027c6105198a17c2f721fc10fa085bc43d421f650bc282c9c1af609c6ba34d41a414fa0b5b064582f2c1456172b0bb58a35c4f0150698400822243d7a17ad0f2482f2c3f960c8b04c585b2c1a361e8b0504858241a9a087104e082e02c7531e3b059d8322c1b16093d05e58236c6fe62780b2d4c7dfc127a) (ReplayFast.packedGroup 6 0xab32ada8c2d4e8ea1669275a836ccb4ea0b3cb8bac322c1a360c3b0f1d87a4c2d261ee304c185eb4129956758fa685d3415420dc105c0569d62cfa1e5b06ad85a2c1b160aab049d858ec2d721e9306c187b8ae8eb08890559829f4c0ea098906d99c60490eb0b3d05f585a2c3cb56075844482accdb6a0c8b0f5d9aed43d6616f304f98eab43d2609a915305aed611120ab306398c5d41816160b0f148a9842d256db58b3e9b2d4156575b58b7987a4aab6b08010b3e82acc1aea0b7505be825341636171b0b458262c14760d3b375acecac3d254eb58b3e8cea451e60bcb0fe58322c13160cab0f1d87b6c2d721e9306c1827f42d860ab8b65ac32ac18761e3b0f4985bcc3dc60d830b5c562d63cfa50b50b59522d612f21f84b85ac7aa43c9150b58fc98314c163940b5841a8227c128a081eb79ac2cf41916165abb9ac592c434226c4b39ac30ec3dc5473593d088602f66b1e7d0b598224c3f26085305fe98cd614c61f32a19ac30042e1217c106845b4d61ae20d08a69ac5bb41b9975358fc385b1c3c721784a29ac3004cb62534510c085b9c17ce0a7b047d8281c3ef63e10af1ac59f41b0617630b5c9119419160caaa31ac20042cfa0ab30b79970d411d20daf0b5c831ccef4a0caaae1ad40d415720cab0b558322c13160bcb04a582224e06a4835ad8a87922e06b50010444540d6100208890b3e82acc2d860d0530ea85ae419560aab064585a2c1796172b04d58226c1b361ebb0435828ec18e60d7d34ea89e043eaa09a90b5485b6415426754b4eac2224127a16292bd287b8ac3ab08010444859f41b0670d5226a973543c92093d0b148a4241916088b05c0820643dc60a3b0b458792cbe295cd585e587f2c1916098b0b2587a2c912944d5844487d542d5216d9168185caae1ab0801044482a842e427b5504d48d40c1916089b06cd99d562cda0c2d05e65ed56c4822d030f755ad5610020b81044582a2c1916168b0b658332cd2296d55840082f2c2f961fcb064585a2c131616cb0665827ac3d16624105c087b04d2297e558b3e8806415656e5584c587b6a9cab0a09391c829f2acab164b332ac322c1b36166cbd2ac20042cfa1e3b049d834ec1676173b064585a2c13160d8b0bc58222c11960bcb0b95826ac2cd61eeb044d8366c15b61ebb0525834ac1ad60a1b0f2d822ec139616ab0b8d8296c11b60b4b0b5c82ae4478208e9388a954549b2a5c15244a53656100208890559827c4de2a70953f4a878042d120b89063998a04da2a5564bf4ac21f4100208890b3e82acc18e631051d56834f415e61e3d051e833543eaa16a905e682314c74a649504be85b641542166cb24ac59f413fa5d0506e182d342cb94895b04a82002e12b08010f87982563ea21751056098212be2b5b1504445bc5611120a7d04d498a04d62a1f0f13c096c562c521f50b58ac200411120ab31d56878042d12556506399b45618321e3d3a8ac2c443ea1551584008222415c21f50bc8ac2a5c2e2e252eb48ac7fc41b4a1670b88ac200411120ab305d987acc2c160a0b0b6a82b5411aa0a7d3df29705493ca6a158b3e879e4d02a09fd06e182364b5ca6414ae0ac200411120cd1056887fc41b6d641584448792489ca0c293b3c5a056100208890b3e825f4170616d90b8082a8411421e491d40858f418521ff10b2e5ef96100208890b3e827c4ebca09fd0b6c82e0c1602170105508ea04f1c975e58400822242cfa097d06e182364fdca49e58b7082784c93151e58b848984416e21f40bf72c22243cf25ae5227285a2482ca1fcd06d69939414d95ae584008222410ba0b4d0f298370417020c0d066885b443c5a35e1041282262c9cb0c2d203c51396111278e58f24858f42cb968e58400822242cfa08e904fe82b6c2db61edb04ed824f41916168b04c585e2c19560aeb06f5858ac3f960b8b055c85cd43c924c9105c085c8411420da8aab2c20042cfa1e3b069d8322c13160adb0b55827f411d216b8a0b2c27b416797e65841982e72bccb093b059d85cec2d160d8b0bc58292c3fd60b4b0b9a87d442f2a1f950588589962cfa0ab304fe85d8c3d260b3b06c587facc8cb09f30b9a511962cfa0ab3056d87aec18e671813cf485fac1b06098b0b5585ae2df4b167d18d09c292ef4b0c8b0f5d55e962d720af90b55879e413161605069d85a4ae74b1f7128d254e961af21ff8b1d2c20043e960d6b2042576963fd21e950fe253696167a1e5b06ad8982c2d160d8b0f4982aac2c7631810f7154696106a1675055a991c4160e17070f83829ec3cf60d7b058b8349c3f8e6aa5851982d942e660cd3066258a9610461702a152c222416b670a53652c26a414f94ca5b3c29b5442e4664c510c09fd043efe0aef04f69dc92e14b0cab06f5830ec3c7616b90b9a87a4c3ef21ee2bb92d8b14140e1607053d879ec18f60afb058385a1c178e0a9705139fb141916088b046582f2c2e56176b044d8366c179a08893c1282a243d7a260b0b498344c3d3e56250f6f9e8948c495625841a82754db0946258faa87e92f44b08010444822a42cda168d05c085d443c96094b06a585a2c13160d8b0b7585aac3fd65a90bc12c2004191227810be482f241ae2674536c287b7cb1f217550f4f9771410ca0ab9063882aac3d560a010b4685a2c2f160a1b0f8d8303475015dc58400830042d661e590bac82e0411821f410b28821a414c217bd054e823cc16a62b2ebf62c32ac12d60c3b0f1d85ae43d2617e90f7187fa43ef2095f2742913e419a63860b162c300419121f090b84832c43e620d710bb889c02c98b0c01064485b9c13ce0be7053d835ec11f60a070f8387dec3e12170906b885dc4ae8b7a4505e459d16106a0b550bea837543d3e1edf04ac85e92a68b0c010644879f4fa6274850f8485c2419621f310fa0879c4cd0979458f3e8281c1a0e0a7b047d85b9c152e0c971e30822cc63224e45861985c0aec8b1f090b8485dc4e48a7a45859887d02b48b1f7105198ea42948b08d30b815c91618020c8906b885dc4179251850fa05b11618da)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x178b050d85c6c16961f4d0fa885b0418196b5d855987a4c2d260c1310b158d762d3209b932ae829ec162e08b33aaec79f4ed523d26b2aec79f417f616c7049387d9c2dce09650b81833dc10660b9d04268288c12a2178505bb85d549889465d84009e1743c760d3b0b9d8322c1316178b044585c6c16961f4d0ba685d443ea216c10f9082e02f0bb0889055987a4c2d264f9d06458592c2cb61f510b149be762de60b3ca7cec59f415660adb0f5d827f4130617630fa6831cc2e360a0b04c59de32873b35d71e40831e2bb3b5a9d0b075b6762cfa0ab30f4985a4c4de60ce3274e8304c15860c733bd2965e2a33b15fb0fa382a44180a0b632e8e87a4a9d3b167d0559827f4fcaa0adb060589dcab53b167d0f3e9d2146bae5d1d0f4985a4c4de60b6306718204c48320b77358e826e42d325f1d053d85b1c2dce17850b8187a441a862542af8ec7ef42d4e0d67057382c5c111a0cb3048e82d4c19796b1dae36879ecd7da16e7053d857ec3e8e4c6cae8ec200411121e3b0b9d8322c2f16088b05e582d2cc959691dadd6859dc983a74851aeb95bb4bbda0a7b06a38249c2dce6bed0f3d877ec118e0a27054885c943bf21f7706bc8339419ee1ed904b25b0761af21df8a60ec79f4e90a35d72b76977b414f609270b739afb43cf60a270ff385c943eee0ce5067b8259416ca09230b8191fb61bc6170d0fa98250ad7db1e7d052385c5c2f720cb304598248c63955ded8f3e85acc188e0c27058b85ee42e4a0cb304598248c3eee0b530fa985c0c19ca09e7067b835ec3fa61e97047955bb63cfa0c9904dc85a643eee0ce5067b82594124e0d27053d879ec162e1ee72722822cae9db616d0b0782834c6da48ed0b3b96eb4d15948ed8f3e87d846bae0a070b038241c14f61e7b0bbd85b9c16ce1e4705d382c7418f208790f668790c1a461702b1b6d55b4d15a1677111087d842dce2b211aeb555b643020c630b73859dc14f61ee506b39c5b63eee0cd3058e585b6ef5a5a6d10c08318c2dce1677053d87b94184e1f77066982292b4db726d1aeb87d84f8d9726d8503829ec2dce22213e36d8eb42ced5c6d8efd8231c98db0a9106025d1b63cfa1f611aeb8281c120e0a7b0bbd87d9c2dce1e47063c821e42d32170304918348c173977adba428d75c3ec2167731d696eb63dca1f770669822946f3e0cb2b1d6ddcd4b49a234ebed6c59f41566444119d48a3cc17961fcb06158322c1316178b0f1d87b6c17761e9320d6c7d8c19c631c8af56c20042cfa1e3b069d8322c1316088b056d85aac2e360ab930c6827f411b20dc305c087bd475016cad8f499f6041a5974ad840082224c95b17510fa8970c43c222b50b456c3004106a167d0f3e87f341aba5acd0b9185a8c154608a32516964b43dd20de9063b834bc13fa0adb31168322c18d20db5063a991c42c960b07053d87d443e8e1fe10efc564b6fc5a1ef70bfb8243c825a5c2cb096c248cea69412d86348af1afc5b6e2d3238988b2dc5b0b070f838221c14f60d7b047d82c5c13ce0d9738e6528b61a7e1fbf04ff8eb6ac45b5c2d2c16508b615b67c2d86458592ab85b0c010644820d41a8209d106e885854e90a0d08ac16c25a4805a4ecd041a85854bba26d50a016c22242cfa0ab30b17834bc155e09fd056d87b6c1916098b06f58216c2cb60b5b0fe5836ec2cba0a7d20e682cf4eb9b1e4904f9826a42e6945cdbd6697b32f39b167d055f88e045aea09fcb8e6c20d43cfa16153e425073646b60d3d36c657b36106a161529a253b36107e0abf06bf8af1acd9b1785199085a5af59b6ccd041a56b361002167d220688f04b71a754d05ba85dd416fa4cccb666c5854cb614ccdbba68322c1b36474d2266c7af4f5b178cd8f3e886043d9a0cb3045987d4c3c461702a066c7cc46c417f4d841a879543e625d4ca7a6c322c8e99774d8559830ec3c766eb4a3a6c366cf69b087d1d568784c14d94b4d9b2385a4ae69b0ab3063987b8c3d760c8b061d575363e7a1728b6a6c5fec3d8e4680baa6d8934aa9b33a932a6c2f2c3f960c2b06458262c2f161e3b337a545363d2616930444859f4156616f30b1497834167a0d830f2d968342d715a4d8f1d834ec1916098b044595a32c49b484d0645832ac3c76644d0f49531362d660a970fcb8b65ac89b167d3d4685ae4c11a0d8339065213615b677351be585d42c09b0d3b11b65013611120b3b13058362c3fd65578bbc6c22242fd6095b0b9a9ee363c520b3cadc6c2acc1bbe0db30bd9825a4e3020deb31bc8322c88c96d8d8559831cc11120ab3050585cd43c52360aacc6c322c15b61ebb18e45c6361b7609db11b6586363c760d3b06458262c111616ab0b8d9a832ad1b16ab3346c5ae4912a0ab8bd46c59f419561e3b2546c2ae42d861692a946d8234e41a09690559944343c760d3b06458262c1116089b223285aac179a17b30b5c964341571608d855987acc1b6630130f49878ec12760d3b064585a2c13160bcb0b95859ac11360d9b056d87aec1a5616ab0b8d8296c675216b9055c98994186a7e94ac86c20043c320b810b9099262a21b1e930b49978343c265e34af06c2accc6f2720d0f719c60418260c3b3bd2831cab41b168b05555a8362d726c0d055c5c8362cfa09fd2ab282b6c3d260c8b339a5b0361002167d0f0c82e0c72e20b80a206c2224156609dd3aba94fd42fee0d2f0fdf82afcafea0834affac5d6cfaf208daa7fac2acc3d666df4abfac5854cfeb65b136a89efd643025bf584f3993141af61f07323854fd615667af50f59836cc83ea6df5844482acc2de609f30f4982cec50160d8b0ff58236cd94a1734a8fac2b6c3d76236ca0fac29a46752280b0fe5830ac1316178b337ac7b6c1776236cbd7ad4dd4a5ea166919d49bcd4179552f58559923d419160b5b0f1d829f42d260c0b0639836ec13161edb06368b22ad1eb0a7b06b3523d611120ab30f5d831ccd76a0a7d0bad8236c19b6168b06c585e2c3cb60b3b040d82cf42d261e291eda54dd611120ab3048a8345413120969243a85cd2eaeb) (ReplayFast.packedGroup 6 0xa7d3df18ae32cfc70add046e8793af7c70c8b068d878ec3e9a174d0b49827d415860c0b3f2a5778e3eba0b5d0f275378e10020889040887f2417020b2104045678e3ea255430f495278e10020889055990b8c3d6616f3069e87a4c12760d3b140585a2c13160aa90fa58272c2e3608090fa6827041a6142e384008222481c61e3b069d8322c131608cb18ba8272c2e360a89061485d3410120ca10b385038e156616930605831cc3d76776386458346cff0967638b598249c152e269105b25ad8e4f421e96a5b1c300419120d4105a0827441ba20bd10be883324159216c90b8782a3c10820a4106a487d24c7460a7d041e82af412ba4e62af31c7d3413061e92a731d118c13ca0de50fbb859dcc4c67f410b73829ec1ace0cd3068e5898ee8c60cd332318229478c2203b06135d18e106a0bb53231c334c7ffd4463b83182edaf0c71e7d3fc09a18e2ea608d328425c18e80c60d0937d1970b280c7083506da831d496856fa38f3e8281c2c0e0a7b0f3d87d9c2dce0b67068e8210c2e0617c306ce58e8e2cfa0b5b0fad8236c4a6a0c8b04c58362c12ee172b056d87aec2d56171b06a582cec3d261693275185d8cdd476b5d04fe53a8e106a167d0559831cc12260c1305bb93a74128a0d8304c187d34181e58a30fae82edc13ca0de50fbb859dc18aa0c6334915628e10025b2305db85d449e460c630b3b832e415ca17210b6c53c8e106a69233de1831542cee1ee50fbb56c8e106a09e506f287ddc2cee0c55063194f0afa471ebb35da5748e1586174cb691c882c10694d23b3be8ae34191616cb068d85824b24717ed0fa65a48e106a1e7d0fde91af412ee46c3301182b74176e16e504f28379419ee1f770b3b82d141932172506138289c14f61e7b0b7382a5c130e0a47065385c5c78c217690bdc879d42fb21e650b818234c16656023841a94f0c176e6b43063a82d141a12167705729e51419ed7bc38fb08d75c873a7945064c99f72a78708350fde827c42dca09e506f2833dc3eee1677064c82d142e4a0c270513829ec3cf60a9704c38291c194e17171e3085da42f7208b30f32879d28d87798336c19650cce860a5d06079b30c107a70c33e61c2474141a160eb661c359c16ce0a7b0f3d82a5c2e2e78c39e30822cc19661f533aae5c30e2cfa0ab32e8e878f43d2616930fb1824b43ea2598d0b2559d0e106a0bb720ee82d14d6875c2d25a1c20d42cea0ab5375e58d0e16b608db06458362c15b61ebb059d88db2aa8708890559858a4125a6f9caca1c2224106a658306079710c16b61f5b046d8c2d41916098b06c5859dc179609cb06a582d142ea21f513e218582414121fc91b625f10ee8da0bb6ae21c20d414fa4ff52c2182edcb85a1675063a9d3b2b087478338218322cd769704384008312c2c9616cb0f1d87d442c1236ad0f49824b419820b10a3c1c22243d760bbb13818322c2f161ea90b65830ac6d5a1e48aec1c7aa42ea16d838fce9960c3cba0c0eaac1c330417016583ba6e97474db397983bc7e8303ccd061f9d2dfe82d6c3eb60c8b04c58222c179609cb23fe85b74176d6683841a9d80c18ba0bb73e81859dcc75a77352d2687d443d2616930ff082d8c9106094505bb8584c1226608d2f1a9c832910708353f81834242cea0ab536fe5fc0e3cfa0a070b038341cff020a7b0f3d823ec2dce0a9704638325c78c20c0504598790c7a4d7d03841a879f4168a1f611aeb90e74140e0d073fc08790c14f608fb1fab85b9c152e0c97043c85c0c78c2092304595d80e106a1e7d29fe859dc168a5bfd05ad87d6c11b60c8b04c58362c11160bcb04e58352c16761f510f4987f8416c647fd05db87d846bae439d05038581cff021e43053d879ec43ae0d47046394e928ffb0889155a886d2b7fb0a7d051e858f4f20a3174a9fecc2d4ee6a5a4d0ba8913f42d256dfd8f3e90df48d7a09773c7e8303c3ec2167731d69dcd4b49a1f510f4985a4c3fc20b63257e829ec3ece16e7051e978343e06170305c69f99295fb1e7d06c387d1c162e0c050459832cc3c860833052c953f62e0664fd8ba989daa89fb0c6d053e5e3f610ba677d053e830f4147a163d18ba8322c1896164b068d87d443e9a0df5058859df616b61f5b046d8322c13160d8b056d85c6c16763420a1bec79f46bae0a070b038241c1a0e79453fc0829ec3cf6177b047d8351c2d8e16e704638791c192e08b3333e90e7410f2567d8f218ad5accfb7c7d0b3b519f611161e8b05c58322c1316178b0f1d9c632c4fb0ab31cda829f2f8fb1e7d235e9dcd412ee5a4d0ba887d443d2616930f4887f8416c608130ffc835e4c25a1784bfdec78ec16760c8b06c5828f42c7a08db1ec651ef6b07a16770f7282b943eee0cf734de8d75cf37a08e110c085b9c3dce0a7b0f3d8309c1a4e7ebcbcdec5bece37a1efab4dec281c2c0e71bd853d879ec124e0a273f5ec2d943c6608a4b75ec27b4a17a46bd04bb55af62fb21702b35ec28349a6946bd840082224410a54bd1ee487aec1b760bbb06458262c2f16164b0f45830ac6a0954bd8400822243c76173b064585e2c11160bcb12c2542f616f274ed060794774f7ba160f311e9a2b42cee7f410b7387b9c13ce0a7b0f3d835ec140e1f4706b38239c168e1e971aeb836e41772613d0f1d85cec1916178b044582f2c16962dbcb09ec5acc3d26169305b18204c180a0bf906bc9b534e47a0b530f19823cc1b7a0d9cb91ec2c74195a0d1cb11ed60f42cee1ee50fbb8334c114a0a270f3d87bec2c0e08e11aeb560f6fe8216e70f73829ec3cf60a0706138349c6bae0db905dc825942e4a67dd867b833943eed7bdd8fe6957748bba16770f7282b943eee0cf70669828cc114a0b6518058309aabbb63ad0b3b91776fe8216e7053d8281ca33a0bb91aeb54776d23a6edd20eec59dcd15a63ad0b075bb763cfa5d9d3a428d75cc6ba7c613b5485ee4d7da1e7b0ff391fb4eaba170304598348c162e3ca705ce5d3762cfa465d04be943742d266b5d056187aec7302174ca86ec200412760d3b0b9d85a2c1316))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8db064585a2c13160d8b044582b6c3e9609cb06a585d443ea265cb29e5830bc8f7153cb8400822243c926d0b045493954101209e50660834c2cb970801044482624ae961f0126f15272e10020889053e93b2c1312574b0f809dbcadd97173b054953b2e15665ccb0617836cc8f720adb06458592c2cb61f51059e9550c3f9a7ccb86d6901e2b99708890f2487aa42ea2164b0f258252c1916168b04c58232cb51570cb85e58322c2c96165b05ad878ec2ea21f512e45829f2ae97088905449352c14fa16290fa88592c3c96094b064585a2c131608cb05e596a2a9a97088905ad87d6c11b60c8b04c58362c119609cb06a587d443f927bd8a0a5c20041112744b061787c044f1a0b5b0fad8236c1916098b06c58232c179609cb06a585d4498960a8905189ef629897316304445d12e8f723d43056d8276c1916178b0b2582d6c17160a7d061e9be14b7157f8baec1829f2bf17167d055982bf42dfa1fb3043987c3c13da758aadc5c31b446b56b8b841a879f43e6659d30ba98234c14ea276b0b8185f642f71758bb8c582d6c11b60c8b06c58222c17960d4b16de5c62e11120a7d39458322c11960bcb3685858a43ea21e4b04a585a2c13165a8b850d8272c2e36570ab945c592c2cb61e3b0ba887d44b917554336225b22e2e6a09f3059e5d22e106a0a153c305922e8f720adb0b6d87b6c9e260c8b0b458262c2d960c1b068d8332c3f960dbb268595c2e10020889368582a24127a0c291b56820242dca1671050083284ba170c0d06a65b42e6b620888a685c22241566163d17da5942efc160b6f0577859bc3ede1f57053b8333c12de0ced3b795f82e106a460b0bd7822fc3ffe1f4f060a949028c170801044482bb4f8160a810b4082b84126e420b9aee91ee2f817440b04278353c2d1e0a4f06db9dbcc3c9d440b841a83054a0161fb70b7b82c3ca481500baff987da4145e1eaf292057fce478245f30f0a858bc1bbe0d3f041f8817c8f72097b056d835ecdba62b61064587a5c173e0deb1e309c60419ca39ff05af517ced3e60d2f3b7985cbad3e7205f063d829ec162e5ef30bbf830fc5b655ef3bb7985f7c3f7e37b2bb79d1ee415b61edb04ed8322c1316178b0b2587f2c1716272ab179c2a8c114616a30fbf824dc165e080f3ce6553ce3cfa16b304818340c13261f9304298294c2d6e088f054782ebc3e7e0a7f0eff92accace60aed0f22825a411126e73047f85a8c8f7216ef056d87b6c13b61f3306458262c2f160b170b2585b2c3f960b8b053d831ec40be08cf052e93c4c9ce63d42b739caf1ca4e54e738fa89378ce169567384b487db4a76608cf0f22931ccc4e60de52939d09cc2ddd6273be39909ceab666208be39c5bbc691a30b53459531ce11fe0a5d243985bbc691a0de526918c2d491654873add985b9413ca0d5f0f9985c5c3cf60a2735d98787c4a6a0a7d24f1828f4bfc55bb3a6919960ad7670835062a832643e4953b384f887914bb6655b31cd2576ce11fe45b30b778817cab670c7b053d8a2d28b670835275987b941abe1f330b8b879ec144e46bd0f0f83154156208a4a759ddcd4b49a228531d685a4cf1fa74dd050994a32956708e521595cace141236ad055487922856708350b0a82854119e16ef0f348591415da30b515e38d234d16777352859522cee8ea5ead36ce542ce3ea25a4d31d689e34a2995f33846985e641bc60942bb99d91c4d8a55733845b9eccace6716ed06c682732f6670b0f251656cce106a44330f3e52ccedba66208b999c3004106a1e7d22999674c78c21f0b054b89dac14f60c472e49514ce18021e7d058b9464c112d4933860083224106a0de105f08235c3dae0cd705a28326418aa2996b319c25a493a54633841a879f42cea0c75323882c1c3e0e0a7b06bd8311c162e09e7063c821e41166567d0659510cedfa61675323882c1c3e0e0887053d835ec11f60b1704f39014adfa756531e309e14cc4a61e7d050382c5cd8a60cb30f838221c11a6175306bd823ec13ce5084b6e9c25ec51227852bae9cf184aea555d385bf87d8411dd45d38b3b87d84181d59d38659993f4eea549d38f3e85acc2cc61e6304b18358c3ee61dfd0ffe82bfce6a60ceeb369c30043cfa53932069879bcd9a60a7b063d85b9ceea608970bbd9fa4ad9a70c01062382c5c18f20cb33ba987a64164a0be70584823ec2ee21f7b0fa05034ec8e2235705838234c14f63996bba9dd64c3cf957538b59822cc196617d30ba9823cad6a70a7b054b8f182e6a7177f165685bb47f2624a2bea9c79f42d667f932fc98317c2f3e6553b2628b6cceca60a0706839fe0414f608fb054b8325c78c208b30be9820cc59657653bb2283002aca70a970f4b8365c14f60d7b047d8281c12f6088736295894e14f60b070b739324cd8a70c01064485c243e1208b10b988a9d2f0a71e7d063d87dec14f608fb058b82f9c80a7686306595fe4e2cbe5f93841a879f48b260a7529c997a4c18f61f7b053d823ec162e0be73ac954e4e3cfa0a070683829ec11f616e7064b9d64e11660cb30419929128b270c010f3e9ba4cbd260a0704839464e14f6177b0b739fa4e3c8e5c92af49dbee418016e938f3e831ec3ef60a7b047d8281c188e0b1705f387c2418f20999059285c0c10661f32ae49c31e469c20878a649c341c11f67862aa49c59f415660ae30471831cc48ae1f432d8987eec10f6168b06c58326c2f362812a789c2b6c3db60c8b04c582d6c3f962ef2ad89c59f416862fa2a589c59f4110616830b7c58c4e172a1611057c5f44e5ee60adaae89c58443ea2094b04c58272c6d5965138b838221c3cf608fb042b8365c5b2d7113853d85dec18f61e471baa5f84e15c62202af09c5b74131d6e138b6e8595a9c27167d04fe87b8c16860a92a309c5b741b6d7a138b3e82accb8260a9305718220c18e609fd056a8be8ab8270ab30489828f418e574138444822a42ea16413856087d4288270ab30f598338c43e61e92a409cb35c163d70138f1d82cecc0270c8b06c58236c57195fe38b3e82acccefa) (ReplayFast.packedGroup 6 0x167105498280411061f1912d89384a9d0f467d3a4394a1ccd0f164b05a58322c2f160adb16f652a1e3c523db51d5654a1e11121f51338387f243fe15c8784458322c990f164b2d8a5d21e2d9609cb06458262c1796094b2b035a21e2cfa0ab304ca85cd41a7a3aad046a8282c118a0a93041295c1e11061e52b383c20043ea24a3b040882c8417014b0784448dab42c5227f104e550c1e1316094abe83c2004111227d1056d8322c2c960aed251d85b84578d590786db83794b8294907b303829dae20f460705ad8236c19160d8b044582f2c1a960aed2b03cc44c9475660796d9988228c0f0889351d9cbecb5f61e4905e5830ac1916178b06258592c3f560deb0b2d878ec17760aed251d87d445b664006a403c20041412160905909560a800f62092ffd5ffee3fa21ff0affdc30042cfa1e7d055989e34aa8676a905498204c168624570f8185a0c2e06755d38fd9a7ec2e6a0a0b05828df4c4a0608c10fa083684df9169fb8559827cc54b171fb851a85b9413ca0a6f06378334c3e660b17053d9ea04d08a4c45061c821bab5f71f29041e90becdaf572fb96d998824734a098ea17dc5b9413ca0aed0600832242cfa1e7d16d99882414de0c6f05198334cd98676a90f9982c5c14f60b0705e487ac42e3a0a0d0410824342ede1f410b81974741b420d433d408915c1026088305495b5ee11122db331048e694131e0aed20bd82aa43d52087d38bdd28ec1412273504a5505ee11120ab3053e831749f76547b05aa87d542d5216d5066a829bc947627030639821bc14660b4b0b7996a242f1608133765551ee100208890b9a837ac3fd60c8b06c58222c1a964a3b0fa8822a41322455b05c053eee10020ab3061a827ccbb761ebb06dd89c0c1916098b04c88592c6c161e8b39e4576ee10020889041a82acc18e6533b0454826442f22086f265d87d448ab60b81044582a2c1916168b0b2d878ec3e561f6b0fdd9550cb6260a93122b83364102617f30f818d34ceaba47890537532ee1002164b0f258252c1a960c8b0b458262c1b16088b04d5859ac3f16086b06b585bac3cb608bb04e587fac17021e79059e87fc43d820a11298d54cee9476164b0f258322c2d160bcb05158786c1b361e5b3f6d514ee134e0ba7053d85dec152e08973c61544ee12d2743b0b5187dfc126e083f055f835fc165e080f351d518ee106a16b533668f182d4770aed15e3528ee15da1750b91dc22643e71523b853d879ec152e17173ae9570ee3e66179d1e5382c5ae877083505599942c15da48ab0fbf824dc107e0abf0bbf85cbc1afe0c3f05978203c16de69eb062e9d22c142a76a93e309646cb5b6175113818592c3c960d4b064585a2c1b160bcb05158786c1b361e5b0ff58236c470266db2f6d85cd413e67edb94c582cf2bdb71f55066a8337c113e0a3338cd59b6e146a0bf1043e836a2b5b708010444820d415667e9b0ff092e6cfcb623810f54822a4132217910b548227c1a8a455b05c08222c15161e8b064585a2c1316174b0b65837ac2cb61e3b0b1587cac3ed61fbb06dd87fc42e6a0d3106ca9550c18e60a932d8985fcc102628d73b348337a8ab7080105598330414221ff104e58262c2fd664653bc65f96e10020bcb0fe5830ac1916098b0bc585b2c12d60deb0f1d87a2c1776425b06608a74284b708010600820d42cfa1e7d0ff882c84170208c106088284415821f41040f83684168a17b9064c85a6418be170306a18915c11060c830549858941b2a6d8ca5cdc2004106a16e5066f828cce336089f0bc88364447021fcb04c587a2c17020c11040f82d1487d5719b841a835143db209d53e955fa6e10020c010444820d43ea2164b0f258252c1a960c8b0b458262c1b16088b05e5826ac2cd61f8b0435835ac2dd61e5b045d8272c3fd623810454826442f2216a905c08227c3cf208c106a287d041b4217b90bf494c6c3c6a09e5057c8317c1932081ea98dc200415661ff10b9a858c4138209f30fa28254c167a30b70b71892dab2370889054485f24be2a164b0f258252c1a960c8b0b458262c1b1608cb055d85eec10d609cb0ff598fac97d6087d0444859f43cfa0c290f148eab4cfd60a350b7296c4c19be245706e9828cc3e0608830b418782c915217030afc8244c2fb240b53e9559fae10021ff10b9a82c8411aa1670a5f5c21f41a7a093d128558fae2c520888a1f5c20d413ca16e5062f8337c18aa0c9905199ae2c2f721ed928955a7ae111208350b3e991ac1a860b43046182854ded60a890600822243cfa163d041e858a41852093d386587d4412fe786136619daa4a556094b0b818322c1316170d0fa98232c1396171d1b56820242f8216e50fa0834842ce16f6b855990dac2c960d4b05a58322c1b16178b046d85cec14fa0a9331b5c5bcc62e9436b8ba887d44ead60b5b3782941aaead70889041a82acc14fa1ea911c082f2c2f960c2b064585a2c2f160deb0f1d829ac17760a930b79824b418e6235b0b0585de419f22db30b9a87c142dca089f066f8351413aa1ed905199f4aac8d76bab1b7a91eacaf5617510fa889e34a0d70801044482d6c3eb60c8b04c582f2c139644aaabd5c592cc0260d4aa3d5c2224151224d52f8a5aeae1112167d05599c32ca5560c8b044582b6c13fa08833f5582a24be2a0d4b05a58362c2f1608db0b9d829f415260c0b1d565faae100223810f5e829f43eb608db04c58362c13960d4b0ba887d44e82658aaa955c22242c960b5b0ba887d4414fa1ea90b1488e02a9570c4735a9832ca895723813c55c22a4b15709912ac1820229157080104448328c14ba772b054085a0415c20ab721055dcae100208892fc588f0486561e8104c08334415a208093e8991ee286574e2b3c155f4ae180222170bdc87f043e8209a10fb28249c1a4e592b853d879ec162e169712b0544ae162e1717053d879ec1a8e08c7360e538ae100208890b3e835d416ea1efd06ef8340411020d4d068d85c6c1916098b04a587d6c2ea21f51053e87aa42c523400bc15d052ce19649cb05ad85d6c3eb6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ee339bbc784c15255377b7f390b8c14f94377ac3b965dcaaee0c630b77879bcf2ed5577861f823fc12ba4976bcbbc797492ed597785bf8318c11dd4977841a969dc2e5e16bf0bbf8337c18be0b6f05199fd042dce0cd3053d991dcbe815a77841a8318c19de0d6f0567831bc14de2181051985b9cd02e0a7b0669991de3e160b170b995e1deb6ae0aa4ac3bc3004191216b33ddb87c54112a0c95041b827dc3c5e1fdf061f879bc2f3e46170baf5eede191208350f3e85acca36e1f9304298294c1ae609b70547823fc13be0b5d0f9982c5c14f60b07049382f241baa3f72a8dbc32242d6671970fce824f4c56e0ddd0bee82dfc2cbe0adf067f8283419a60a330f0e8dffc3e6562b7b61b820d43cfa16b33d9b8780c2cc60d63065b85c3c3d5e0cef0f2f85b7ccc660cd3051991af43e660a1f0b8b83154168a0c990f3d8231c17f17b378644820d43cfa16b3231b9df5c12fe0d3706078337c18be0b6f0669828cced521f33058b85c5c14f61e7b05838249c152e179705e48f18411e679a90b2a85f64e6ae1702a31bc3004106a1e7d0f74827a417d20acf0be7820bc19a60a33224b5b0de18020c890f3e823d419ea1e370ffb8217c11be0cd3051987ccc162e0a7b058387d9c17920af105ce5df5e18020c8916d990d5ca7ae09d10be887ddcc88e160ea9ebd4d5c14666b57060083224106a1e7d0b599daa4d9860a0d226b837842fc20b57046b87b5c19a61f33058b85c5c14f61e7b040b82a5c18ce17971e30823cc2caa173d39ab837cc2d5a170305b182f8c119a17d905918335c10267816a26bc3004191216b33104831bc19a61f33058b829ec160e0927054b82f2411e679a90b9e836842e3a5b5784d887d02d6af176f059b98822e6af09e3124554d5e14de0dd7310450d5e106a6e570fe78367c19ee0a6f06eb9cccc2d7a1e1305a2835141bde091f2a5e91af410a20a9313819524adcaf1e7d05199515c2bfa0b8d11ab914ec3d9a0a0d052f85dbc166e160f15f98334c2fb20af10f998d8ccfe2d5457860083224106a1e7d0b598224c3f7a76a93661914ec2e061f53048687ccc3d9a0dcd058b85c5c3e2e0d8d053d879ec1af60a97040387f9c2f2e09671e30823cc3dda173d04f1837cc2e3a09430b2a827442c420db0b8cbdbf9c874d51978f3e8580c3c060cb72c0b57a5e3cfa08d32a7e53a5e180208350f3e9a25c3dd209e905f4878bc2d5e09af0fd782b3c2f9e082f066982574146648970b978318c892f4c17338b826d42f716897bc8b9225e14ba5316b84bc3224160e1687043482f22fe2f0c89041a82c1c124e0bc906ea87d92ce2f0c470f23829ec2ef60a97044b8f184166553178444858f4b62a167d0b258352c19160d8b046d8eab41afa718abc8bc3004191216b32bf387c54112a0c95041b827dc3fbe0c3f0f3785e7c2ebe0c63230bc2d7414660cd30f999305c162e1e99053d831ec124e1f4105ec83592982f1f251bcf87ccaa82f17b91dcd83592882f0ae33c0bd52f4152558178b87998cad02f0cef0477835bc18de0cd32fdc5005e2cfa0a9305a187a4adfcf08db06c58352cbe2957e7860083224106a1e7d31738264c3d6e0c8f0b3f82ffc3ffe1f7f05778257c3dbe0b5d0631828cc5b66221731048dd5414ea09b52ce982c5c2e2e0a7b0f3d82c1c124e16e7051382f24f3520bd90bec87ae43e8217030469978a2c5cf08890b148e42475595ce7a64382222d9cf08010444859f4cd4e1f690474833a415d20b57043b828bc125e0caf0f57836bc175e177d067e94d9c3e7216ab04c58252cb6295b678bf382c5cbe66755d0f9954d9e199e64673b338a02cd2ce7567113182d6aeacf0889053e858a4755a0c8b0b259c902d2cf08890549858a43c520d3d049e8eab4e69a0c8b0fd582be2eccf08350fce82974165e0a1506319daa4f8c2786131049c6a4139e0d1325d38322c18d6085104425519e168a7332b233c20d415660bf30f5994e9c3f3a0a5d05978285418c627ff3b549f184c41271a904e782b5412261f0506358322c974f17db0f1d9c69aa74f49a73ed390e9e2d7a0a7cbed3c5d6c11b60cdb0b458362c2f16086b051d82cec103663132f535269e3c520888b8d3c7a8c2d2551a784e58352c2c121fc90fa857a9e15661735050582a4c127a1ee2b353d251c2c7a694731539c91ad54f0851251d52a9e9d0e27d112489611ac54f167d05598264c1b260b930bc987adc191e17af045f859fc17fe1fff06be87df413660bb30fbf82374ae8e4b0731938322c3c36089b06cd94c9c127a0bcd043e9cc9e48760800a993c204cdc4d63278400822242c9616cb0495832ac12d60deb0fa8928ec102216110fe4828a4104a1ff10b9a8226416426b550f9c5b89e111608cb04d585dac3dd61e1b044d8366ce90e52870f258252c1a960b4b0b458262c1b16178b0fc5834ac10d60d6b050d828ec2d561feb0b9d9231c2e460c93049e85bfc179a1ff5050682004111208350689879e43d3e58c70b0f82514a38e0c350514820a4132a1ff13ce382e04113208a10f9c5e71e10020a0105e0859c42e7217a4a8e3c2004180208350b9a82d543daa77c905c0826341182083104128257c10fa08150b369f4c4ed52453b0f4887d042f1a1ecd21e485e148c7616c71b199dd4ab18f161105ca827e2918f08010f4985ae41572093d0f7182e5410321735312082e02ae8f0aef041a9a51c3efe1ea306318285411ba7d3131049651ce90e76a93e3094a1ce3520b4b0f4f9151e2f16173b1c105651e92f2088ab4a3c2974960d49478bed87f6c10760c8b04c58362c1116094b06e594a1aec8f0ab306398794c11aa08c504125691e15660a7d069e8a6d2e48f08890b1e93a1cb90e5846be23c29ec704d5c47860f9b11e5f4e0a9ea623c58fc2fde2ca7058f5911e19a60a0d366182c72b08f748729438592c3c960d4b05a58322c2d160d8b0bc58232c2cd60adb0695835ac147608bb0ff585cec4fa208010444859f415660c290f14834f4127a3aad0ff89a21c2e6a67eb046a82b541416) (ReplayFast.packedGroup 6 0x68dfb88f87d3c965e098b0f459927c3efe218104f382f9c1af608fb0f8387decc8e239a526525ad7e11ca711f24205cd7edabe1f4f06f28297494f25d5f861a909badabf09f1041a85854ccbe5dd10fbf82174dcbe1ebd2bcf93e7c191608cb051585cac1b36545eb72fc2b94f0de1edf0f0494692ccbf7bf50fbf82174a4be0ae5252fde1bce74a1edea92fd5e7c9f3e0c8b0465828ac2e560d9b043e9517e3f224a3b0f258252c1a96168b04c58362c2dd61e5b0b5585c6c3fd66591059e53e7e2c960cab334655e7e11160c8b0b259ee7e3f224a3aadcfd03348a696b9fa5f79327c11ca0de50f7282b943e9e095f0f6f92a7c3eba08893ca297a7c16b608db24c28322c1b165ff505e58352c5d6a1e48af4fc29f4ed3e450513c05da7e191217c9371682ac4f53f647105e4825c41a114a9f9bf982d6c11b63b3506458362cbfea088b278f5327e923e1f4f344f91c7ac93f16ab0b8d9e27e2d72691f055c5a27eee3e0c8b044587af414fa08db1d9a8362cbfea4f1f86a5933e2ee3f164b0f1d88d3c8549471fa42087d74a63e0c8b05ad9641414f9531f84448222c17961e493bf78262c2d56171b0b5c82ae4d23e1f7f3d66953bad23f567504005247e943e711fbd0f8322c11166b2f3f0fc2004139616ab0b04828242d720ab90f60939e2f43f08890b6582d6c59a94a1fb40f89e0417967cef064585b2c19560aeb06f5878ece14a16090b5c85cd46d026e78b40fc2004efde098b0f458272c2d561609050482ae410624e78bbf7c22242fd60d3b0b4987a4c3c5246350b9a52fbe100208350fce9ddbc11ca4841040a87f942c2a095f0f6f95bbc9a9e278105e585f2c3f960c8b0b458262c19561f6b0f459df242d7276ef850c82e02addf1f550fd8946242ed60c8b0b65832ac1bd617350b5c837143fe17cef85e58322c195616b936aa82ae2a9df1f4f04f893294dc5a6470ac77c32cc116617d31a5988d5aa1df0bcb0fe58322c1316164b0f45933e46c15776faf3787d3c14ba0c5d06f287dfcfa62656f26a789e0417961fcb06458262c2c961e8b23e48d82aaadf63793137595be3e524a7905aa830d43eaa7a55066a87b7c2d261e9f0409995e2bcdf09f13a429b8b4c8e2786f06d6969bcd8de7baead37d21bcd8de63793137830d4aef1626f8b9a909bef4aa1693231a87a4ad8df1fcd268297474f7720c35231a85a4af0df1ee50572993e412bd486f86449a114f08a27810be48584417921f5106b88792c1a12168b06b593a12f75f0c890f9482f243e620d0905d887dc43dbe1f550572918947e4270a4bad7c20d415de5d2f0fa783054bd5e69af902f87dec11f60be73fa087d745b657eafb2629fd02bd5f772f3757d3cbcde5d4eaf85038e684e55d56afb2628b6cce55e7652bd57c22243d16098b0fe588352e55f1e7d05038241c1a0e7f81053d85dec11f60a970f238325c78c20c79043c959f4116548af86008d3843cf950afad999329412be0ce52d2287b7ade5f1f5d2f6653cbe3eba4632bb97dfd0413ce0d7b0f83991c43eba64c4b597c262c965f1f5b1bf95ccbe179217090f84879c45c217d2fa8f283002ba5f09f12767823942dca09e50f6f8257ccf9e492eac97c2d74dba67332a497d40bc14666e2f3f17908bc3efd7e2f863182d7496656e2f841a908bc3efe0c6305ae9b74c442e7333142f82d143d3e161f2a5e8e082845f758b061e9d0bc14fa3b352ffa5d0be11120aa90f54928ec1296098b04e585c6cb2460808a817c2224bf9e4d4f228287922bf9f0a7d05ad8322c17964d4f13c059f3e106a1f9d052e87dfc18c67c613b549e18419a60a33310487cccb61e7333058b85c5c14aa1eb105a2829ec3cf6161f0513952f4154a16930f5c8266410267a80a767c2224106a5d4f050a9a33c3f3a0a5d0fbf8318cf8c276a93c3098824e3521e9f22678792417960c8b068992e9a899f1791251d9151c169568cf844499d3c3c920bcb0fe58322c1316164b0b6587a2cee9f1f512403928eace9f088931a7829f49caa08db04548362c1a964a3ab1a7c222415521ea938bd5753e11126d4f85449353e2f9270f6baa7c79f42d660893042182d4c14c608230fe19e6a41a4e17270f3d823ec2d2e0ce7047985ef42f39564f841a879f42d660893058385c1c3e0e0887053d879ec1af608fb050b82c5c1a4e1fc706cb8f1842e660cd3042182d4c198a0a6304798208c17aa0d64bfc7c20d43fca4f8eb7c7c318c11ad4f8f86ea82bc4d549578fab8783222cf1f0a0d0f7f51e3e106a0a15066756e3e106a0a15047752e3e19e2178d2e1d87b34121a755cbec7c5a64153238e0b6c7cb6cced52453b060083224cd7a1ecd25ec824341a1a0bc93aae87d04177a0cf12e1d82d4cd3ed4e8fb94785acaed1f1e7d0b5987e4c10a61f32bd47c3004191209d10be89c5b2e51f09a705d3829ec2ef60a97044b8f18411660cb30be98d72ac91f0cd30f925123e18020c8904e885f44f985488fbd2a90132e11f09b10b8e5423e10f217d905ec884cafe1f2697041a57c3e1bca09e5063753c3e162e7113044b55c3e160e09273bbc51c3e3ea6090d058e56c3e106a1e7d0519922a4ea1e1f33045987d4c14ea17030bec821e2ea1f0c010644820d43cfa0b170b8b829ec3cf60b0705e38249c144e0bc905789e6a416ca0bd90bec833143e8217030669914cc1362085904da82a92c41f76f73e5485a14e12d5c0f863087d02d81f0ab3063987aec1b760c8b04c5878ec3db627d13d4687a4cbc6a7e54b007c30043cfa08f5067a821fc11be0a330f4e87d9cb25608e6bdfbc3224106a0c7b0b3d825ec16f60a7b0f3d835ec2ef60b17069387c1c104e08b305e4833142d6a3f72b4fbc79f43ea6755d0b8182e34a6621ecd047d8207419ce1e9cbb7bc32243cfa0a332f949f2a414f60b170f99822cc3ea63c6111ab85c0c2d2e0bc905c6879ec15e208e70bce513de18620995041287fc491ef09a50b9a5c3de15666ce70472828d41bca16e504f293a5c17660bf30f5990ddc14ba537706519e0aa96ef))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x82f051987dc42eca0d270f3d85c1cc8e244f8f210c3224106a16b34de087854112a0c95041b824fc167eb541057285d7c14661f7132ff8249c1a4ec021853d879ec140e0b170b3d87b9c734a218117d985c231f831ef7048792d8d6a81d7c1cde082f7c177e087f5aa0837943dca0ae53edf8593b3783f34111e0a13056a821ee50572b0b042c9aaac171e0c30041912083568e099fd41bc20be106eb87b5c14661f71313f913e419a646bd05ea836d418ea9a01066b82c5c2e2e0a7b0f3d8249c118e1f650efc879642fd20cb8e8e0c20d43cfa0cb70efe87ff42dbe1e5f066982ac414661f7139bf9fffc14aa0d0920fc8281c1a0e17e9053d823ec19720927064b87965358317330b5a87d9355830ab3065585aac1916098b0fad834ec14fa636b0f4970b06d57e0ab30b4987a4de9821edb27898262c18160dbb10b17d307a982177f626075307c982e241053e7930616b677a54d20713061a6e53bec260c7f5c1a7e9740dc60f8304734a5b3310c085b9c13ce0a7b06bd8281c3e0e90c1b2389f4bbc1831f7b3ae89b74b8183167d38c0837ac2fd61feb06458262c1b160adb223285aac16764a8d04fe65d06cfea083f75a09c6041bd617eb06458262c1116649ef5a0c7b9415ca0b9f26df82d7be68323c16ea08213c1bca718106f585fac1916098b04459f87bba83b54106f287b942e9e1e570bc78334d2a81b541985abd10414f99541841aaa90416b61f5b046d8c2d4500a0c8b04c58362c3dca0ae506c782b6c3d7616ab059d85e3c3f1e0c550b49828cc10269a410f27a68054a020b170b8b87ac414f61e7b0b738289c43020aa50bf485e6419721e593d40669062cfa62bf37516a90614fa083d055ebd105c8821e4f4120b890615661e930b799038b048308890f1d85cec1916178b05e582d2c3c921ea9251d7d10615664ff536079fcfc62e9e4418600832243dca0ae50bc787e3c14669a01058b85c5c112e0a7b0f3d85dec18f60b070fb385b9c16ce0ba710c0afe076f02171d0f58826c41792578f0fa083684971db7818600879f4121a0d0d0b8187d04189a6c80fdc0c22241512098906c485f24d17e08e506f287b9415ca4b6304ae999fd14021f8f0bc787a3c2e9e0c4f04678593c169e1e576ac0636062dce0a9710c08e583ab030c010644820d43cfa0a330669a94059602b2815b40829ec160e16870fc387a9c3ece0a972bc7b3c0417921e590bc08375415e20cb97b0085e7410d20d230526879442c71b6818644820d4184e0b170b9987ccc2d6a0bb5053a9593cda460aa505e485fa4f3521e59065c6ca0618020c89041a879f41362cf01053d87d1c162e17330f9985ad4176a0a750f858f184ac9e6d232fa085a5c3d2e099705e4879ec1af6177b05789e6a43d0e097b0ba382d9410461f41049285c0c10720ba10fc1835e410d20bf9055e8363c4a6a0a7ce780c300419120835063d82c1c2d0e0a972bc787d0417921e59067882e841baa0cb97b00821a396030c010644820d42cea0db50b9982c5c2e2e0a7b0f3d831ec160e1f672bc78289c17921e59057885ea41972179d0bf483184f0eda501860083224106a9a01058b85c5c14f61e7b063d82c1c3ece16e7054b95e3c144e0bc910c0879641baa0af1065c85fa5ec02179d310785e341b6a7876fb00c59f42d660abd0bde829f411e6280506798d544cba20d832ffa66806106a17330f9987c2cbf718a01864485acd98020ddd05ee85f7415be165f051987dc41b3a0cd3055887d9cd1ea0d1ce600c79f42d6647ff04818340c3f26085306298294c16e609b706af8277cfffec800f400c581d50031e7b05b372006effe1f71047fac00615620d0905038f14414f6178d0fb382e72ffff08350b3a991c445e61732bbffd53fc2cf957ffaee89efd4b66547ff864485accab7e79ff0f8a82254192a175f21ffc5e7c19a60ab104528309c14f6092732ffc28cc3ee20b64bcffc59f49efe7dbf2a7f830041912083529df989fc1bc20be106eb87b5c17e61fd30b8591af419a644f9140585ccc19ae0db5063a87a4c2e2e0b630f3d8231c3ff154ffb07f82d6c11b662bf06458362c15b61ebb059d9ba8ac1ff0a7d069e9038c501652bf235f53dfe3cfa1603065b877f43ffa16df0f2f8334c1562737f8644820d411260a330fb8946941a120a0704838341c14f6177b047d82c1c178e09273f8b8585c192e0bc90f2c87cccff1e0cb9053182ed4c3f1667f865585aac1916098b0f5d87d6c1a76527fad2385a4ac4ff46bd060083224106a16b33edf94efc1bc20be106eb87b5c19ae0a330669913e418aa1675063a85ccc162e1717053d879ec152e08c7047987fe416c60be30f4997474166d53bfb3fa8317c9b7e0cdebedfc78dc11be085f26dfc7dc4a34a44f8aadfc300419121e7d0f7482fa42eae1e2f041785f3c19a60ab106528309c144e4ebf853d879ec160e16073d4f51afea97e0c130b499aafe16760d8b046d8c22aa57f43a7315fc59f43eb608db04c58362c2e360b3b2f31552fe2cfa4e9d04fe85a4c58220adab45fc2acc616a0a7d069e9f48cd81e7f3f86458302c48416f3f8b3e82acc15fa16fd04c98364c172617930fd9821cc3d6e1f0f064785ebc117e167f05ff87ffc1afa1f7d04d982ecceb5e0d3935cf9e8fc3f3a5e3f371f87d74d03e1f4eaf1fd38fcdc7f0de5231f538fecc7e1f5d361f87d3acc7f711f231fc7d743e9d7a3fae6f988fc11ca08350b0a970fc9081623fb26f9af7c3e9e5c3fa6a79b0fe100208890f2482f2c3f967cef06458262ce14a16cb065582bac1bd61e3b0f458da042d720ab90b9a9324410aa0b8106e2822843fe16bdf84f8827b4abbe64710f83835ec13ce218124ef87b7ca5be5adeaaefc22241b5a71df3cefc7924179669df864596b7a93bf0a332b275c77eb5be0c8b04459cb7c3dbe44f904af9b1bc132a556f2ed29be1475620d6aad6fc592c2cb61e3b2cf15cb7e9f3e52df86458232c2ed65d5f2c7c5737e11120a8939af9ad7cd1be64df86f282b9494be1f4eac6fc7cf42e39) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd7b047d82c5c13ce0d9755a866d463dce169755a8c8604eba5cb51841a82ad4c8e217070f83879ec1af60d270fe39a61306a346bd5aa87f54610b6ed51052d77546195616ab76a8c322c13160adb0f5d834ec7b91b551c108a6545b8a2a6510fc785d7c13be0dd706cf8334d35c19951860083224106a0d4105a08274417a20ac90b8782a3c10820a410fbb825dc18aa0cd304528309c144e0a7b0f3d87bec2c0e17171aeba360411c1a651864485acdb8a2aa510f8a82254192a43ff06276a94618020c890f3ea71443eea1e37042f8593c19a60ab162708359c9d7e0b66ee28d56fc3d1d9c51841aaea44119e174f0f2b8363c2f1e0cd3062a828cd88a1a45185f1acd8388a30c010644820d43cfafd6166b0b1e442cea0c750b9982c5c2e2e0a7b0f3d831ec160e16e7051382f241752b6913f8b82a941362093d0fa08253c10720a3906bc85c0c1bc60bf8e3c8c3004191208350f3eac6458b220a7b061382c5c2e661f330b5a829d43e163c612b279b48cbe821e9705e49e6a41af6082304bd85c0c2f321f83055282fe413620d79041c87d038b230c89041a82c1c152e0bc91e30837542e661f1706bd82a9d9d21b1918644820d5c6c20b170f8b829ec1af60b07054b82a9c17923c6106eab3a463cea0945262282e3b6d230c010f3e85e64173217030fa0823c414727f16dd48c20d43cfa16b3664887e4c10a60a5304db82ff410060d5f0f0f9fffc18aa0ab10452ab844144e0a7b0f3d8581d3421cc91f248a524419a60b530f2fa978329230cd30f6b7924618020c89041abec441bc20be1065b87e0418821ed7066b82ac418aa0a331597b35854e2208970bbd827ed2e22164d227c820d418ea1ff905b187a4c1a76098b0b55b8f032e231f71047082c234e2308350b99859d489f1fb118519b6c4376230c27045276c46106ac31104f78797c565e7fff4d08b678414f698e1058b829d42e65c3118644820d43cfa16b36b088798c1ac61dfd0ffe8287cfffe0ab1062aab84414f60b074d0882f242c0e0d0706ea825c43cf608fb3f8b8289c192e1e59055285ccc2fd20b99053a832e5ebc20cab0b4f8322c1a7a3272d708c224c140e0a17058ba3f84c669d611841a9fffc565e9a11053d82c5c2e660bb50fb8b6f8334230c010644820d418f60b0704939f4bc17920dd504b887d94866a8de0c108c3004191208350f3e85acc1bba17dd0f9b8343c2d5e17bf0aff85ffc169e165f056f8307c19a60c550558834741ace0b670bb3829ec3cf608fb063d8249c2dce17170f1382a942f320b990b8187d0418660b71051ca6b031fc30c89068487c2412e23b011cd279f863cfa16b30b7382a5c2e061633047976f861802083515979fffc2e12433576f0829ec162e17330b5a829d478c26d230f4b87d941af60da13e827b78618020c7b2bc7a37861b421f40faf0c300418f616c70fa0820e41309a5e1f4f0b6784c8e21f07239a9b8b3b3c345cd28fcb9383d3c30c89041a828cc3ee251a55b7082f241baa6d855f70829ec178e0cc533b16fb86106a0a07050b82c5c866a754f6b7082ed41165b6e1ab279b8b3adc30c01041a9d53c1baa7bf7045987d0414ea0da13e7c66b861912083506f78367c18aa0ab17670829ec140e0c27045282b143f8e0d7b0f8382f24c8e26d34f670c3224160e0bc705e4991c4158a0d71283c82293c9c37acd1a0b914d389c30c010f3e833d410be0ab1058e663861912083515979fffdeec20b170f8b829ec1af60b0705e38249c152e0aa705e48f1841baa09710f3a82d9418aa0cc4fbb0c3224106a1f330b999593c2d6a0bb51e3082f24da461e9704b8835ec1a120b650fe382ac41989b3618b598f184491608f2f1b0c5ccc3e663c6135b188603fac30d470ba3829ec2ef60b1704cb894bb9ac31f470463829ec3cf67914eab0c59f43dc609fd10d0830eb8ac309ed6d308262c3d160acb04e582cac115616ab05b58586c2e360a5b0f6d832ec2d720ab9573087a4c11121e29069e824f4911dae618444859f415660d8304fe9ea3416b21f59064582f2c135616f30f149a853b4c317eb069d836ec2d261e934dd0b49841916cc60e930c59f415660cab3d4685ae41b06ac610f598282c181668e52f066b18642c60ab2e630c2b6c46d98c61844492a1c1565b4618400822242cfa1f690474833a42dd20b57043b828bc125e08af065787abc175e0cb9055585aac2d16098b06b58796c12960d3b0f49ade842d1e0c5d36a782acc2de62d4f059e6de86106a161545d082174165e57ff05e787b9417da0ded061266e8615660ae305ca8f6d418e58ba1aaa187d43e74308010b3eb768411d20ce90617822bc1972fda1b33faab037b4308913fa677686106afb815ad0823942c2a23c14ad0ad5036b438fc104aebe6832b430ab306d985ecc109e0de560607e6877a4289a10f6e82abc127e0bbf0effa6f031343a1a10f0a858bc17be1e3f0f9fa130343430c89041a879f42d66b5410f7282b9579420bdd0bee85abc2f7e15ff0bff8597c15be0a330fb8836743ece08e70673829ec3cf608fb050382c5c3dce17271b12859d4156a17333ba987d9411a662a4de50c30043cfa0893485085d0413d20be90f17826bc3f5e17fd060185f3c105e8521051987dc42eca09270693829ec3cf60a17058b85a5c14c675d2c850c3224106a16b35390b5f04112a0c950bcf85d7ccbfe0a330fb88249c14f60a07058b8d8942cea7c80d390c79f42d6609030fc98214c16e609b704018357c13be85213fff87dc46c4a0907068385dec11f61617064b9ecd37a4323c17290b5485ea42d7c10f9fb1484119df5218b17b14843d1dd5218f0ab1484189de5218f1f82d3d8a430de55aa061486191208350b59a78843dba0bdd0bee87cdc2d5e1e3f0aff85ffd6a820ae5056f828cc3ee20d9d0fb3b008411cd9e218f3e85acd94420d030fc98214c18a60a5305b9826dc3e7e1dff3fffad5043dca0ae506af8277c3ee2b000e510c30043cfae42104f482fa42eae162f0f1782abc135eb5410f7282b942f9e) (ReplayFast.packedGroup 6 0x1677046b825bc11de0c6f0537830041912a9f105b7828cc16ba7f0f15b0b5d4419a64e8f366187ccc162e0a7b0fb3afe035a138d090697ad4231a13a5090b1bad426ba9e09ed04449c32c6b61a509864485acd9c121f15044a8325413ee17df0fef832fc2ebe179f54f8830fc14660b5d0669b0426982e1f33058b829ec18f609270b73922bc1ac9ce09860083224106abc0905a0827441ba20bd10be885b242fee0a8f067b87ddd53e20c0f05ae828cd6ba20d9d0bb282d943ece17d90f9a829ecbd2ebb10de04c2004111208350b3ebefc42c9adff104ba87bf41b7e0a7f044082df411fa1f5f0fcf92e9c19160bcb0b95831ac15b21e5d49189b74cfc5e7c613b5483514b61e171f0be49c2d41509dff1aea7bbfc33fe3b57131047bfc611121ebd0f2482f2df6e20c8b380982a4c2c96165b0fa8827b4aa85fbf1f8f8aa7c4165e16bf047f82dfc18be0cdf5af882224106a0a337af8a37c542620b45040f9105d5be20c8b36a78c5d35be352ab13c6bedc31be3095d110b7d7c612ba513adaf8c5a4cb7fa1e3b069d85cece19685f186458262c2f16088b04e582d2d55e1a9f1c4f896ff493c589f18651b4dc3e3e34e2b055f6c7c62cfa0b5b0fad8236c1916098b06c582f2c11360d9b056d85eec2e361fdb059d85a4c152608836378823f5c6e21ea2e378c59f5b5e20cfd5d78f4dc43d45daf18b3e827f43e86e2f0d578c200411125f15251d87d44f1561e48c978c22f41be5e2f18444bf3c43d7a82f1a6a787923f9e30a6d2d898edcc17999cf1f278bb3c611121e4533a79353c3c920bcb064582d6d11e1e4f18400859f43dfa0d01044087914ce9e0889787892c1c3c9288f193c69c32be1e30b5b26a598fa3a1e30c0104e6837342f1a42a8e078c20042cfa08e906748333c2c8a1f38f7b8c243471c1af718b7182a4b9ee3bb712789aedc415b61edb06458262c2d961fcb561861dc63c8ab270fdb8c7914e195bb71869c8591536e327d146187adc63e9a174d04e0832841701f3718544acdc63c8a4d4ee9b8c7914f05593718f2285a4bc6e308010b3e835d416ea0d4cfeb8c328cc915bd718f83888ac1af609e711106b5c6b7ea7f40e6b8c22242ea21ea9241a6d5c611ba7d30eab8c33b42d46cc30f2b8c21e4915e0c78e2b8c2f2c191616cb0b046e5c68c6656aeecb8c29ec2dce7f40f4b8c300484e2fe711ff0625c6100208890b3e85a0415c216e104fe908b416a18171857182a4bfce31f71048385dec3c8e0879063c82f642fb2f7b10fa06d9c61b160d4b1f6a659c61112164b05ad9fe2b8ce30889056d87b6c1916098b0b25837ac3f964a3b0b9a85aa43c91b271a5839a33ba4e31f6d5138649c619560d1b3c4f689c612d28c30e138c59ec8a120b7afe38c88846b426208ee38c79f58662dab1041f833b5b7621e5905ec85f643db20d1f0622b7ec57f62084f0f34a3cc4188e1e47053d85dec2dce08970b8187c0de2620c8b06f59c60413ca87b105cf6fec6c8e2cfb0efd8c30043cfa0a97169987a5b9f633c61056eb1ec3ef630c010f3e836642c4217031d90824238f632091709861ec678c208d3051982ccbb76308350f3e85acc10f20c4705238591c3c8e0a7b0f3d835ec2ef60c7b05e38249c2dce0a97051382a9c120ebeb104b48791573623c61465887f4c186608f30b81bbd453961b9b185cfaa6c4109e0add3e976a6c614ba09e538c0837ac2fd61feb06458262c1b16088b04e58352cee9dbeb1841a831a4156a647104278791414bafab105cf8331413ca096538c082ec46e6a17eafd58c28cc19a66716ed58e8cc4109e1e690fb6a3cc4188e1e47053d85dec152e08971e308237463220cb3110b82d4dcfc19cb18b2a826643e4a16650f3a632c6106a16b3338b85d4c11e60bd50f3a878941ac984b18600879f43cb20bd90bec87b643e821703068f87c0c1b320b0d78988322c1bd61e3b38c082794173e08d304a182d8c3d264017122b63cc618f2285f043ca84c42fd20d1f0f2c82f642fb20b9f06228ee8413ca718105f7837ac17d60c8b0b45bc4c410d608e30b7c68cc6c8e2f530e198c30043cfa0b070f83829ec1af60c4704bd8279ca11e0c78fa98c79f522620c7b04bd87dec14f60d7b047d8311c162e1e9705f3821e42fb217030b6e8c643e263167d056d8c584464191318b6eb84c6f28a7d2ed098c79f418f208791baa826642fb22da0cf18c2004106a0d4505a28347c17de1f51251d830441b220b80d318c5b9419ca084f05cf87d842dba5b32cd18c20d42cfa0d4505a28347c17de16130471827f32463e0c131048dd549e1e0c47110b829ec3fa60c3377a8a3603586372b30444730c61a728c31844482acde7421f9d6818859243c2a1fd70f7b830bc2c5e1e3f069f87cfc1b6617b34ad0b030411caeb40e818ed184478288d171e8680c6106a1f710519836743ece08e70673829ec3cf608fb0503859ec2f8e17271cd283314cbfe0ab50b8461f463eca16f10fa06ef4673c21626ede8c28cccbfe09270693829ec3cf60b170f7388604116593d18f3d859ebc7a3088942e8995343c9183d18b2e8316c14b6168b04c58796c12960d3b2cf1637462de208390fb26d746124e0d27053d879ec162e9b50e2e8c98cc150d85d18fc899a1c9475b9d193058d82c686e77a511b66a7462d1a0b80e4e8c304c2d2589d18f0985a4be3a308350b0a97743a3a30c010f3e8b6cc9d1e76a90fa09e3342e061f991fed85c5bdda34e8f0f666bb463cfa64c510c08b6cceca60a0704838341cff020a7b0bbd823ec152e0ba7064b8f1843d9a08b30b218f49be5a31eb104526cb4618022701064464b464c660c66f168c34342d621ecd0b8e8247416a61f1d34fb673461566dd51188285ae419160c190f1d9ea342d261e931b4082b8d31a184d186458262c15b61ebb302666346fcaa0a0b37d26a3463fd2dd510b5c6234611120a890be4b158411ca0a3506f287b9415ca8350ffa8c20d4156a0db523de9a48bdea31e7d0b5985b9c152e17030569823cbaea30b070f838221c14f6))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x76a916d9a16a3ced308450622829142e3e1fef3c20b6da612ba7c60cdb4c791526d1eb698fce82974149eb3693a458817b66d30add46b474da7c6d2936984aeb04a3c6d36eaf0527879a414ba095d16d99f184ed5271a90b8f8344d61118d69a31997b33ead30c010f3e9cabd0a521f090b8482c1c2e0e23570bb8829ec3cf615fd0fa08311c108e162118e86c5a62d7a1e13046a97c441bd60c8b0f0d8226c1b3617bb05e696c4ce64dae69855982f2c18560c8b0bc5837ac17765f11046a831cb8cd3088905599fef43d261693513482b8c3c260c730f5d8322c16b60a7d0b1e8d6c3c4d31fe90be2689a63d260ae31097609a6180216e705f3829ec11f60a070fbd87c242e120cb12bdc6d1a63d2608e30f4985a4c15c61e1305099f953f0d3088918d4bf5442cbae06917f96a1a618020c7b0fb38dad43e81b0698f7282b9504219069985085a4bc0d3167d355f834f43d2616931a1b89c83bf5358ef0b5967ea618020a070483829ec2ef60c7b05d38ae6baf53b3a9323899314c58a0a070b038241c14f61e7b0bbd831ec170e1e4705d3a16a53b51b3a9858387c1c44560a7b06bd8361c188e09a704bd8279d3b530c79043c87b34915e090d0686859636b5309f168d483174ba9ee9a8d2d4c5b9c128e85a98600879f410f27d8f063c666a7935216b2f4d4c22250ba279dee4d4c23cc16a6a450f8d4c7a4d86521692e8d4ff2a5da520c3d2209824f5445181a9b7c7834dbfd530b5b3fdcb5623bd531e3b055987a4c2d2616f3455463aa616b6175b0fad8236c1916168b04c58362c3d76086b06b585c6c3fb60d4b059db462395536e05715462aa6e69a0ab30f598302cbfea0a7cf154c7d750a51a2a98b6eae30385531f09740082473f95309ed0444a92a415121629685482d44d57e16930f098eab419160b5b227e692a611120ab3411487acc2de61e93059d85cec50160d8b0bc58236c16967f8ae854c592c1a960b4b06458362c2f161ebb046d85ceca4fd9f2986238791c14f6177b063d82c1c120e90c0eb94c30043cfa0c7b0b738205c3e821703111087e343fb20b22f594c33941189ab29866087d439653167d0fcd830ec3c761e930f7187a0c13061fece194c59f4835a0ab2fe94c2174187a677d7894674a610a23ecaf694c59f415660b5b046d8322c1b160adb0f5d82cec3d2641ad0b49614a6fd5e4eaf0b8487c2418020c8906b885dc45b665744f894c59f414fa0a3d0b1e9c5d462e9a12996d99d94b82531723289d604a6dcaa27d0ff14c7d4c7a8dbe2985ad85d6c1916168b04d5821ac3cf2d888fb14c3004134e0ba7053d85dec18f609070b8487c243f422e10ed14c344c15261e3b06458226c1b363aad05e687af414a2096cf114c2b6d36e1a229931ba08a384530a5d7eb8608a7d8520b3d053e8796c2d16175af614dbcd462e9ac298ff28285414dd8c298f4ca1f43e85308010b3ea9f2416ea177506df8340411020b7d047e85c7c3fde0abf0bca82b8d6ae276a93e3098825bf920c8b06cdabf2468021791043e859b3bf9317db0f1d87a8c3d25afc98be485844b61e1f510faf8352c2dca1755193069f2611125d4f7ce4879243e52e3c94de4c5e4419aaabc98559821f413e6f3c9aa3d928ec17e293c9ad7c8592bc793089f054fad5c49d1e76a936619882418020c89041e878f4193e0a0d77689e3342f1a0b170fa0829edc5a26e28fce4c2f2c3f960c8b04c58592c3d164a3b04289be143dddb1c9864485acd95920ddd0bee836fc17fe0a9f43b8827942cbe86c974a4bf5c416fe1e3d067f8334c141a08dd06598dffc3c3986c9dec482acc1856178b05dd831cc1226b088e564c59f54a920afd06be87df42c3e1e9f379f9a115ab120a7d041e82af5c9920c8b0b2585b2c2fb61ea33ac5a59c4f55eaaf0f264c222c18d68771051a878d413ca16e504af87b7d41921ea30fed820ec13160d8b04a58372d55e1a0c9840082224191216b33ac5858f43c921f290bc882aa414664a3b0f258252c2d16098b0695821ac1396171b040487f443c6217ed05c087c641a9a0aa105428204c192615f90ff0b352414f60c87058b8e54416660bc90ba99944b9a930c89058393134179217531ca8b17441665a549e024a052474661fef74a4af6252c920ab2f4a4c2acd62920bcb0645878eceb69b149855985bcc3d261e3b069da17c42e758149a35e820042cfa0ab3068082df411fa171f78f88593574929a494b24c2f2c18560c8b0bc5878ec1776a048dd24c2b8cd57e1e92cd24f212414fa844904f285b943f3e1f5f4e248322c62ea095d0be49d22ced527c613f1796c3b389308890b25824ac3f564ba70f8ca91242c5263130f0282d43489308894b38879230893088978448322c2c961e3b5dc4a3e243d25c849855982d6c11b60c8b06c587aec1676a049f344831cb8093167d79c482df411fa4e2b4bc487d6c13161fdb0f5163e2619f20b9505a885e443c919789853e87a8d311217dae3c4c2224960e634f0f246ee261112164b06f585cd413521e490b148d5d3e713fd8905e58322c2c960b5b053eac22418da1750fec4ed6257b1308890559b562414faa989063989c0c3d5282f0dac4e6625ab130b5b0fad8236c1916098b06c58222c13960d4b55786662611123a67053e6a626111209bd41786262611120ab3069e9d733a31308010b3e8360411d20ae90b7482d5c175e177d067eb722575e2d688e744c33542f221704fb44c222566e21e48eb44e72258912c688f344c311412261692e344c2acc165e93710f09831cc19e6d8890b6791e3c16ba2db33104bf224b25e165305e7827941b2a1fc4fe44d1e3c16ba62c0ee44c5c8d49119c89841a82acc108a0d4505a285a4c3d2609cf0b6782b8c50e5a489c784b12263c8a4a3b0b49821b42e99d88985229f84b31130c8b1b757a2261002167d06ba82dd41299f089a7fa9f48b61139cf10472824d4146a0de504f285b9563e20a7d041e82af5ee121723184585a4b1e130c6305977dc27ae121fbf5a8475c275a121e6f056785bbc1ade) (ReplayFast.packedGroup 6 0xb2d90559b82e42d2617f30639826ed2173168b33dc782e61276168b0f2da30e41679ff398fb185bd4d959df398400822258c7208d1066885b443da20a570fdb85bdc17ee1e0f05878223c12d29b38dd9cc59f5cab20ab2cd9cc59f41566f9390f4985a4cdb3a17f30661bf4e42ec60ae304fe88685bd51fd398559831ccfcaa1ebb04718322d96529b58c69cc59f41566301306399f9543d76098306458346c3e99f939841a82acc3c76093b069d82cec1916168b04c58362c3d760d6b04e587fac11b6995944ac829f42c2a1ff30639a0f642e6a0825056e85ddc19a67fff307c9e95414edc639c51cb28e43c760b3b06458362c9fea7d231928728e6db3afca8c51cc59f415660a6919d48a3cc3f960c2b0bf98330c1316178b140587b6c177625750f49730e613dac038c61cc78ec19160a3d324c750e618021e7d047a833d43c6e17bf043f879fd54b2164ecc1cc59f415660d1b0b8d8322c13160adb0f5d834ec13fac9d10639700e6100208895a6cacb6411a20cd10b6885e2414ae1fb70b7b82fdc3c1e0b0f044787805a5b2b1d90f49824ec1a760b3b0b458262c1b160d6b04e585aac11b689d941ecbf76412d20a7cc1ecc27cc1565fdd9841a859f41566083d0579831f4104a89590bbb8585415ba0ab1066987d3415ea0b830b8e85ae41ace0a77053d983e4160e6470c4ecc78f523b1f1d9854685d3363b317630671a47662cfa0ab304b4b1b6414fa16f30f49878ec12760c8b0b458226c1b360adb050d82f3413fa0c0d796cbfe638db30b5b0bad8236c1916168b06c582b6c14360b3b42ac85a4be5b31fad04a66cb6612d2dcd8e96cc346d09a2171af16cc59f43c760c8b06cd82b6dff3209fcee6cd3fd4156616f30f4985cec2f160b4b714c6d36611120ab347ac878ec12760b3b064585a2c1b160bcb0f5d85eec3cb608db0639a7d657eb2c0d9053e82cf43d127d22e06cc2004111249e519d46fd6611121689059e67d679eb216357d4c8d2bb9eb3fa99053e63d662d26b35904b49b675b6b20adb0f6d8322c13160deb06dd9b633b6b3236d4dacc22243d760c8b0b2d82cf42d12fca8d9acc200411120ab30b70827843d121e13063987aec13760c8b0b458596c1736b5597fcc9f9536ab326f3059e7556611e609554cd4795662fe60cc33f2a71567d6e20800c2acc59f413fa0c0d05618253332b30ab3053e82bcc3fe60c72c4acc200411120cd10568830241b6de159841e8787342b39f29142f7056615b609db064585e2c17169270cf2cc30043cfa09750fba823d419ea0b03051b82fdc125e087f0f3f8791554b1fa59853d85dec160e09073238b7a6354b308350b0a87d7508b20c69323882c1c15da0a7b04d3af16538b1fc59863187b3378b317230f66ba16338b3e4590b5fb116598b3467d2d6f8322c17960adb15f69581bc8b31ecd0631afa6388b346bd7e94611663edaa8590b91825a5dda2e859bb7985afb50b37dad2aa6b8e648cfadf990f1d85cec1916178b05e582d2cac0dff99850982a343cd9df998f4985a4d68d21e13068987c7cac4a08df0444859f41566083d0b79b0aa555320c735ce887f4415620d830f4187aec3c52085f06458339454e5e399b1a1828f41566d599063987aec17760c8b0bc58592c185608890b1e8fb543c91d599d2cc8322c3c7689d0d2ccc22242cfa0bcb0f0d8226c1b360adb0f5d85eec179ac1990b5e8784ce64e0a6d0b1e87b0c67f9c199842ebc4a4ff7a3dc8df4ce30c41addde999a60832233d3317770f4ab89a35d330ae50f72823dc89f21776db4cc5b2c13960c8b04c582b6c3d760d3b78d47ea662d7a2a36dd4cc338ce7e1da99b343b8a63353308892ec18792355331ee36ab09cd3414760c13483474a663d269a310b4978a6610020889057085b8416a1fc99844482acc2e2a0af7724c7b26611121e491a00830ac1916178b05ad82eecc4f9e499ee38859bb493316e3342071266180220610f3e7e2661112173504ca836543c92317506d47226613ca16e5062f8337c19a637552787952ab41330de567b870266126a0de504b7859bc15de0ccf0fb782dbc19dab5a9067685a8c2cde0aef066787dbd8451c719f374832cb0e3308350f3e829d42f6a9b198459832cc106631cae58cc28cc1ac98b198400859f416ea17750f7e858dc2fbe0dbf063f8340411020b7d047e879755a33c6190fb6b1ba58a32b5198444826a42d520a7d332a82d6b8a339e19548c823941bca09e504b7964bc3f3da9198f5e82acc14fa0b5b046d8336c19160d8b0bc582cec10361e930b9a87bcda8319e19841a85ed56ae2db693b5499d3c106a0de504b79c6a4168aa548e30cc20d43eda94190472828d41bca09e50b7282fc56ae2db693b54825bc3f3e1f5f79f49c6a46eaa0b45053abd0a43f22881934ef8c5d39833755d04868d65c113aeed0ea0cd934415659419841abe0643eaa1f5f0ff2bc063f033f019041a87f943ebe1fb1043e87e45103393c9251d7c0661112b5710fc8928ec2c960d4b06458362c14560d9b055d87aec2f761feb7bf4826a42cd9f7e98b9a820d41566083d043e827cc1b520c730fd887d7c1ba60a330f058204c122647890b8f7cfa6106a0d39050a9d22c3d46db693b5485f6c3fb671a906458262c2e3e0d9b0bf5a57a5ebd33401052887af42cd995e9841a85f24b61e1f5f0b7285d542e6a099505ca87e7ca8ce1feee4f4e2ba413e21e690f2ea9ba43c8a083504f6adba411ca0de504f285b9412de1f9f0fafa48c51dd30b4506a2a95236dd34b076b74c2225f6e21e48f374c2d4dfc51a6e98f22b1ba66fe61f5b04c587f6cce9e0de50f517aba616b60c8b0b1e8d00315d30a4f14c0ba3a365d31e7d0b59a84a55da20a0706839fe04171a0a7b047d85c0c152e0c9706a988cab19d3e9716bd498b142f1a0b8d05038241c89e20a7b0bbd87e1c3c8e0939043c7a3a6106a16dd6474e03a42cea647105838221c14f608fb058b8365dbf5180e98f3e9954c2d65bf69841a859342d46096f050aa6da5ced2d368fbb4f6da412ba)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x66075b6263b161566c4c514396db176ae2b7f9041a879f42d6608930fdebefe4ed5287196878829d4136a0b45058b85c5c3e2e0a7b0f3d835ec152e09170bcb8259c3dda0d8d36c7bf164121a0d0d3aae85c0c3fc6d7290589823cc16a692f0e262c2224177627030bc585e4450f998c58f3e8311c3c8e0a7b0bbd85b9c112e17030fa9a3603c18b26e71ef368317f4f2b94569a2aea641566263705ad8236c19160d8b0f5d82cec18e667e343a265d16152e0897047982d4d1b018745dda287d8566d1bb45841a9cbec5b66fbf906a282d14171e0d8f0489abdc3a68b09f1061ea0d14127a1e3d511460d1616b60c8b05e582b6c3d7617bb0444859f41566f9450639aa624ba9e1e495682827f4110665d0fca2c338c8fb1b94584008222419a20ad10f00a6e15308a0b5d5bfcad5c5448a0a7d041e82af5f7f20835044987ef418ea09b505a29b30ced52d0f1660ca1c64162e17170f8b829ec3cf60d7b0fb3877ec150e09670f7683634db1eeed10f4eb8b44183a16910b9468916106a167d0bad87d6c2d16098b0695821ac13960c090f1a85b9413ca08f70bbba48c4168a1e770b71824442bf216830f8c66117c50a0db6f422ecda41b6da845f5c28283d370a08dd0600879f4141ab7f95ab887b35b6d26cc33b5485e34171a8bf938d4a1c643e821703058b83664107a0a7b0fdcb8b443f0e5b0f049c6ee162e762975251d66e1616ba4906f5c2f4a156b520dad7e5487e74e5f646bd70c2a4614129e0d8f670282835eb0a1ecceec2c311c3c8e0a7b0bbd85b9c112e78ccfac2c30042f1a0b8d1dd08f9cc18f20de306238291c14f61e7b063d87e9c19f60c670ff387d042f9a210704a164617430a8ce8f0c2e74a47465a1858600820d43cfa0c75323882c1c2e0e1f076198acea414f61e7b06bd8311c108e097b04f39c6a410f20c610691824e3b50b46333ea966a16134e17a7053d823ec18f616e704a39c6a3a50b8d050fb0b8a162dbac484d142c59f43c76360b05718f1c4802e1683122b7b216156608516a42bf4143d660ae36d14752162c220d3d05a89f0b44a15c485841ab42157e0a08354674b5ea4c8e20d6905b485e34160e3e97596874217fe0a1e7d4674b5ea4c8e20b8d17d07fc16106abf05863a829d4c98ab2e8f782c222415120b950b08857e43f56086b064585a2c17d6093b463082a4bf60b16a90b9a6ec161002093b0b9d85a2c2f161f4b06b582d2c2ea2c30504c8a7414c8260b80e182c200556520930fe82c982d1809bd05844d82f3465a59d058512baca42c49ad058b6a96c4b9a0b0ce506326341613da8504fa82e3ba41069b50586f58206c1916178b066d8ae338a0bfea913c6614173fe29904fc82c222414fafb711ad8664163cbafa050f1d834ec1676173b06458262c1b16178b05e58296c11b60b4b1845859753c0b08892ea79ee7c3c91ce0584d385e9c14f608fb063da96a32c0b0835053a82d15e712f42949027e816106af7f9063a829d4196a0d4505a2b1014ba9eb1c97a14a3013240b08895e028792417960c8b0b259aa9b780b0ab30bc8833544e060c7304debcf23180b08891b05a45e419161e1305e58c58c5385c4058b3e8253c171e0a0d4002bf164191a0d13042882a4c5386088306458915c2c9617431e0182d43000b0ba70bbd8225d8e31dff9844482d6c19160bcb0f2487e445685f7f9dab8befe36ff309a705d3829ec2ef60a97044b8f1858e31fbf98600879f5b6d276a945fc821e41a1aef70c5fcc30043cfadb693b54831e410f2eed105c6831844265fdf9bdc6822237bf30889055987854122a0d150b8a87f5c15ee0c2f0b178377c1a7e173f0f9f87db52ef2d1f90b918318c107ee9790fce82974109e55912760747e7cdf2083f6f7c87e7414ba2db304278817d66d1def9f4bc8328c8f720adb04ed8322c2f16164b05c5a2de32df31f5d292079be6106a164d7c7c831d414ea0cb506a282d141a3e0bef04b4b9de42e6aa63105af8300416ba2db305199e514c412221704599fc3d42520b170b8b8213c14f61e7b04f28249c3fce0b9f4258a30a43f71f8f985ae8b6ccc412fc9905afa98c572e2084f0f3485cd41bd60beb064585a2c10d6db693b54bdda418f2087938d482fbc2fd21e59068f85be411c6f130cbbcc28541069e77986f582fac3fd60c8b0b458362c15b6086b059db4a6496263160c5bcc25a4f0569e31042787d7488162db37e4c918ccc98af568debcc25a414faad79051ead5e35af3355344b8b55e41a7ab5798b5e9f953aaf30ab3059e85bcc15261ebd0400822243c9217ad0f009742bd2f308895bdc824d41a6a8179062482925b5319179855982cf418e677a50b2d605e61112c2790fc482125b4f20d3b059d85cec13160d8b0bc585c6c11b60b4b0ba6829f43f5a1750fd3cfb4a4691e0a7ced3cc59f415661e930b498c04d24f2097d315f8dbcd1a7192798b3e952fd30725d22e13cfe1e42cfa9c790f1da1ae41a759c798b3e85a4d88f20a7d05ad87d6c1916098b056d85c6cba4609fce23cddd8d1d72167cfc3cd8afc14fa167d703c87a4c2d2609830fa685c6c1316094b0636928ebc0f308010f1d834ec1916098b044585c6dcf719fb98600879f43eea0b030ffb82f7da871b7b9844482acc13ba87b8f3dcc5d343e9a0bf554e861ee61112167d0559b3ae43c2a0915068a82f5c3fae0af70f7b858bc17be1e3f069f87cfd6b720a4504b485cd41bd61feb06458362c15b60b3b17906d6e6106a0bef0f22a46e4109e16150faea26e42cdec15954dc97ab44c41a9b9851f827b4d15989b9841a82d14dc0a6471635c646e63cd2173506f585fac1916098b04458272c2e36160962ac828239d731e45755c63ae615b62740fb5cc311c3c8e0a7b0bbd82c1c120ede98e35cd5645955186b986458262c15b6171b78ec827f3d57308010444859f5987216d36f9c8320415c216e104f087a257172b4b94c1caece42d261e3b064582b6c13fa1ec30ba66d2e62cfa0ab30f59b8b642d260cc304fea42e42db5b8b98b3e825f5fe72) (ReplayFast.packedGroup 6 0x98b0f5d821ac3cb6094b069db622549328ba16c5282a4b9d2b0c5d767863a57fb4208b8fb4afd795e82a09f10f34b6a5417ae0af706ef9c6046f62e228ed4ac2d741002c29504c097055152b16cb04e58322c13160adb0f5d834ec77f1c295840082225d92a1681057085b8458d9ec95e64ab87956b51cc958400859f416ea177506808220416fa08fd788a87e7dc182cf1510c085b9c1bce0a7b0bbd8361c184e0b1704138334dc6c2a0958600820d4be820a330b2a82b143e4a08a50b108d6039e2bcb150bca82e55d62add156ba8aec541916164b0fa8824446c15bb158644b785447ce3400f58ac31759e4ac668e58ac2acdda2acf256e8aad414e02617350f4985a4d6a320a0b0571a3053ba2b674f2e89b5ba3da2b0c893661b5d4419a6c51506458366dbc2a0bc90f949ed338a2b0c010b2587d4412221ebf0506bbb442f1a1f41041e9c23be22b1e950ff4ae85419160bcb04d58366c3d7684a50571b3853bc2b0c8904a485f2528323400e70ae985410d6168b0f25824ec2ea23647054969856fc2615f90f3c85845ebd1ba1584448592c19561fab06f587d442ea21f390b9a858443f2209050f2485f2c1056168b06c587cac2f5616d90f3cb62255cd18c15c772831cbe82b83e57c0a8293d282b16dd720adefd591d20834e20adb8b4c8e25344fc0ae8f9597ca8fe5440a836dc8c26a7e55bf262057802a5de3700a8595d4fca16d6f00accea5c3ca9cd0e00ac7a543fd29fe519d4b879551a19fe584008222415c21ee1057c63f963f56f3e504356df9610020889066885b453d31a7e5ad99b8304430216e704f3829ec1af60a070f839dccb97cb096b06b5bcf961916168b056d87aec12763bf8d1f2c7f2d025231a8c1f2c2f5c15ee0ddf04b4a7796e3020deb064582b6c4fa2d270faf2c34d41bca0ae50f72a879513ca99e548f2be79616be084f515482e7b33cb6e130b2b8275d718216d6c4f2c36dc2eee08f72309ae30323cbcc3170f2c82144fa1a1e5852787e7d45521f5eff72c37ac2fd60c8b04c582b6c4fa2a8a4e772c86844fa18ee5844482eec2f160c2b106a65b9611a6085904a169b96106a0d39050a8318d7eca88e5041abc39418ea0a7504da8351416bab5715bfcac394141a3f550f66830043cfa76a905c685e34f19a17030fa082c5c2e2e1f5306cc829ec3cf61fb90fc382a1c3fce093904a196c3c115a172d10056239616bab6c4f872c2d75eff1b0e58b598311c3c8e22174c62829ec2ef60bd34ba26fd96191216b30f6e8377417ba17dd0fee85cdc3c1e0caf0f1f836fc17fe08c905aea6994169e1e690fb6aad93d6cb1e4556126ad961b5ace6559b2bcd963c8a8264d9b2c20d419fe9e652ea7b7fe44f1a0a0d6dd2bb594153e0d455ab27b5961a26f5651845821f5d909f565c0b8a30136acb0a054d4287b34191aa165064587eac3c768c05057185e541526401704098915c96260a791bd182b7c2dcaa284d0b2c22241796089b06cd87924179a44cccf32c2114188a0a452e23739976b520845062282914153e0c1f3c208291c3cf60b671b53888ec121a3596cd32c27c412d21e4504f682bb5c74a8da50bc682e34191a0d8d7e32a0997c18a2dd6fe32c2224106a167d067f82835554af6a56dd2859d418eadd85063c85fa58932165f501887a5415beb1690672ba1965562dfa50645825ac10b61f3b0b2ebfe9504520c29778295c1c2c49ffa58571834f478e1dfa58559826ac3d761e7906399f84d7c52086b1dd585a2c18b6165cd3d2c59f412fa0b43200b8b0457a09dba58600820d4183e0b455eb8b38147cce1ecd0bd08ba2d3b49e3a5b1a191105f0d20cff060fa74a5c30a6c46ced2c2a7c1a2631dad6d2d3205c18a4440c6d2f969414f6a8690686aaa943d99e5a5841a879f4140e0c4704d387b34121a0d0d48d285c0d3d4ad1c5043c82ac418ea1f08c8d2c30043dce0be70f3d823ec11ce1f7b2bdc826733d4b0c010f3e87f64124633b30fa07da963cfa8269615485c0c1962a8694fd4829ec7fc20c4706b3b27143c861e1cd552c269c1b4e0a7b0f3daa1a416ce0cb1048e78a9615b61edb04ed8322c1316178b0b2587f2c171674acd652c322d0949cca58f1d8322c127a3400da52c22243d2208a90bc2879659a09c4a58bc889fcb094b0ab30f5d8ffcda831d8a58559831cc1416778cd452c7a2cfc3dc8a5853d8321b114b0a7b0f3d82c1c150ebda105e478296107a448ed052c2f2c2ed652d8c052f08a5d2f1ff2586d687bb37e4b0bcb0635b3a25ed11ef25b319bfb135e4b9e590b2773c962e46c9e8c792c7d54a8f5f725844482acc17961ebb0bdd8c5d43c92ad0506397ec9617bebdf8dd92e94955a4a0ced6ee2b37143f3a085d6094825a5fa4a7f4105f3823ec3ef6205f5e927f4972df2bd2586dbb3163ba4b169923f667496106ad5590b596b496101e09690fb69a6bc3c9eb5a90b9182574e875a52584b482bb5678a080f6fe285c8d384ab3690f279753c106a0ab304aeb6da4ed522db338d48227d898ab225053a826d4168af5054b02bd0a50e32081f0f4aa3b1418e60b170b8b8317c17e60a7b0f3d8334c152e17973c0b82d8c2dc6b36104bf6c897eed2e571644c8207c18be87710f4aa4815f3929bc911c067097984a1e4f5612c31758a09cc2584f8ad095db8a4632da12c20d4bbc6da8516d996914c98af569066f83514168a089f040f85d54be220deb0ff58322c1b160adb0f5d85eec1676163d051e8c5d4f425dfc5dad4a5f143c9defc5b238918cc3e0e27a13fa07df16c98a7f4116d9bd5a32f8b0c01064499f8cf0c2b3693fa085b9c13ce0a7b06bd8281c3e0e647127829ccbb678bddc566e287e7410bafdc506dbab5c5d089fdc5bb79b31637b8bad7159b47771614bacdc4cee2c5b8cf995edc58fce9778d9b8be9790f918328c8f720adb0f6d8322c13160c1b068d8596c16b61e3b0fe5af5e3d38b164d0fb6bfb13938b0c0118e887d0527a20846e8e2c20d41b0e0c47043c87ee4168a1658ff62c318c12d2a8450fe6a83143f3a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa7b43b88309c13ca16e5046e85e7c2ebe0cd33247b12641866c108ddfae4fd416ba877175fac27942dca179f0baf8334c1466c108e9fac78f50d9193f5862785b75a35209ed79b282224106a167d0b1f8283595ea17e960fa859d418ea66d36de885e7c2ebe0ce544fa99ccc3d9af585064685fbc3d2ab1697432627d63cfa09a705d3829ec2ef616e7044ba6c6383eb82695b7abf164174e17a77b1485dec11f6089704a3a1c6410f1b6f58600879f42f1a0b8d0b81836643ea61f414fd4831ec2e120a7b0b4e8a2d395eb1e7d627aa09a5a9ea1ecd355f82e342e061f030fa98915c802e0b6304a185f9c3fce0a7b0f3d831ec2c0e3bb4ea7ac5e9dec5208fb04a387ee389eb08350b3a831d418f209471dc6b7613d1eb0c01041a879f43dd209e90bab831dc3c5e16af04d787ebd76eadb75069cb37142e5ee7750f478305418c616dd0fdc8311df4b21e46f3bac20d56b5287710b9182855c6e9bb75cdbab6dd7e8ea0acecdbac34e59b8a172f0fb087a3d6b5287710b9182395c6eb09e50b72823748c6d8375860785dfc11fe0b7f7aba675d62bfe59775fb2823bb9aeb16a374bc635d7a8eabb70fabac200570ea9e7506808220412de16456f3a82afdf4ea81750527ac2241bca674f4c3a822243eb608db75748262c1b1651a76b74605d6106a16150b6e97743bcebbfb50559679d75cea1e4566e26b9d63c8ace75841ab29d5f4ea0b6f504c8793c2c2af3a10b919778d8829fa75841aa20d411ca08150b0a87f955a69ca75c63a82dbdc4eab5a904aebc744131de2758b91bb1d413e25d4f7f54a1dc411ca08dd23037b1d6106a098f2f099b33318eb7d0746187d1d7186227d16a3ac2b6c3db64f1306458262c2c961fcb66b86e1d61a721e45443a661d614fac7892583bb265f6e18875841a8285580ea0c6343da9882416ba2db2e03ac2acd764a0abf5fdaf1ed5d1120d1b0b8d8322c13161ebb0fad834ec14fa1e930b498302c42c5c7b58b91afda30f6b164d53727eed61002167d06c087da411d20ce9057482d5c2f6e08770517824bc195e1eaf05d785df43c8abdb5d65a87e75956a0ccf575aa30c42e46c12978e882224106a168f062e83794ba9ec0f1065582aac2d560c8b0b458262c1796a0a50f2d8252c1a761e490fe787ca43fca0a333e98afc951742b39504e76bad6106adab50b47829741bca0b2f441a87f94ba9e1fcf50528322c1956c0f0ed5ac20d42c2ad5715baa82cbb956b0835069ca8ad4142a8735052eaf7142d1da2b5ce5a85a3c14ba478f05979e184c4119cb5841a83054d35dacb5fd9a8333d116a0835050a87915496994b5855992ddc18e5a4b584449a6bc2d1ef3710b47bb3c413ca0bcf3f17a5cd4165d88b5841a828550e6a1e455b9a85a3dbe6a0c750fae99314fe82b368ef9ac7d75df8ae2a90fae99315ef8a7f4161986dcd613e25d4f4b9ae3aa414fa278d38659732b0e6ba6e505977ecd61a7216450fb6a74d42d1ea335047282b943dca1fcf05e7a8aa5aae20b2ed19ae3a54530216a3059785b75ba6bf1d1441a674d613e20de576786b4d70a6a0d4f04c792104109e0db705278595c2c8a1f6d4a2a614d611120ab34c9a82775a269993585eb82bdc1bbe173f0b3785915fdca7180e89ac22242cfa0ab3791a82bf417261793055b87c3c15de1edf04af859143eda5d4f431a879243eaa51890bb58322cf43d8635840085f2c3f96c5710b458262c2c621f6b0f4598aa3e46b0801611a85a043eae16450fb6a9553846b1e450400859f415dae43506fb8340411020b7d047eb3c94ce9ef0f12dfeadba3c86b08010444a1dc43c021689053ba2565306b8a9559aa85b2d9dcab698c41ac8f0595aa096f066787d5c14ee166f057782d75bfaa1e6941ea77f563edaedd50f22879f41566c3d50fe6a0f5413e2b5a90b91a1dc418ba5d4f3b54adfe4141a1ecd064682e3542ca1703064587c0c3c7624574602a8f562de64016e1eaff75507abe41504c77f7576b521723044987ef551a9edd58600879f411261fbd049ab9054131e5f0f0b72ad6a5c1820a6f0b91828ccfe1e6cc30669adfe5c6c2d0f1486a82c5c2e2e0a7b0f3d87d9c102e1fe74b6a87bb41b1aeed10486834356f0217030fa082db414720b22cb6ac30043cfa0a0d0f6685e34171a1f410b81826c52dca172d0b8e72b562cfa0ab30b22add5415fa0873055b87c3c13661f6d05aea13542dfe0969379f85c8c13da9d555bfc828343e9e1ecd06469753cde6aa164c26ac224c3f7a1fcd47aa9bcfc2e46a8d5dbfcad5c4ed52d0f13661bfc9521ab1e6704b3829ec1af60a970f8b8f1851b0278cd0459828759831cf5586169cc9b1eab1e69720a87d3b6eab1f6d66cab915412d208010444b715504aad55504c085e243c02168905aebf555c82ab355ac8387b2c1396168b04c58292c12967514feaafb5556d325c154eaae19541911ed558b9189f4415b60c8b0b65b1054b829d5558400b15542d02a555a898b8a638aab08010b3ea515416ea17750ff782d758caa1ebf04f6828343cfaae553b54bbb442f1a0b8d68e885c0c78c21f5306f19f11c152dae55855985c8cb5be0c8b06cda12943d6644cd1d566995613e268ace32ac7f3574a98655e20aa8e544301ba55be658338c125aea559c84a129354ab37d304969cddb14ab098b0b948272cfff5d255844487ca415128b18d12ae30c5c54a27d0c12ac2f5c15ee0ddf4ef2771561bca0ae50f72a879533ca89e54a2a8213da0aa0b9eca2acaf1d9861e4558400859f41b020ce905748255c2f6e0c2f04b4a41541bca1ee50b4782f3da0ab16dd53f264156111208356cca827c59862172376789753d81e21f9d062e832ac155616ab064585a2c13162db305e5a82957e4a1e5b04a5834ec3c921fcf04e787ca517420a3359cac275415260813041e96a23472b16e704f3829ec1af60a070f83991c43e125b9f0b84736561002167d05bcbda541b0208e905748255c2f6e0c2f04b4a6655b32b94150b476665613e20de5674ab03c419560aab0b558322c2d16) (ReplayFast.packedGroup 6 0x17755c166e5b61002167d58b6823a419d20ae906d7bc5b62efabdb4d8b6c20d42cfa0ab377d68364c172617930fbe826cc3efe16ff2e8ea56b4e3121edf0ff29f4c54cda0aef3104b0e334cdb7d313661b31b412be0cd35ae887ac524da1f914ee2928ec10aa1e4b0b4585bab24db0c012a3d82d543eaa0cd5041e87b7c3d3e171d0519a37448551cc6d8444bc1b5485a547b064582d543eaa09a9066a820f43c360d9b0f6f87a7c14665a890409b3d541525f06d861a87af43f22a28d440c928edff5a6f050b257feb610020df10bd89dbbc1849efaddad4bba3412fe945557567deb758520834dbd6e6eb41069d7ad841aaaeb5f76ab9ad055f8303c1a6e097f6356a6eb616de0a1541c66aeb6191208350b3e82acc15fa0b930bc987adc191e0bc905838221c14f608fb058b8365c78c2dfa90ff287b7c3f6246254ad6c5dac3ed60c8b0b458592c2f969e04dcd6c3224106afbb56b56a46b42c6e17f70fcf82f24102ad750c8d6c20d56b52b6ad7756b1ab414be160f040ab5d4457e5eeadf746abab6106a176f0b0782855fd89b6adf74682cdbad5b86ad0b1b82cdddd1ab5a8e356c34e544a986ad8400859f5515aa42d63388322c3d76bcad05ba85dd42fee0d01044082df411faad1973c6b90b412ddbcad844482acd6b52bb715c56951ec2daa16a90639928ed965a0b4b0f8185e2c48ae173b51ea6e2b6106a0a150ff2a3c9414dda8ad8644820d42cfa0ab3061a836543d2a932d5ad488b9c19160a2b0b95826ac18d6176b056d87aec62eaf7250b3caedc413fa0c73625287c0c17e6cb2d043a82855a65a16770b699fca3965b0c8911ab82f25dd1a160ee996de4641069932d8644820d42feee78d05e4825bc160e17070f838221c14f61e7b06bd823ec162e1ec704f38365d0e323c616fd4822d43fca1f5f0fd8a28b51c5a0c8b0b2585b2c1956165b0f1d85d4517421ff10f4885e4415260dc50b8f8204c3e721e590bc2638b615660bcb051585dac3d7617bb18babe26418e6179105f985c7c422e16d30f058204d69498a2d8559837ac17d617eb0ff58322c2d16098b06c585dac3d761e5b04e58352c16760c730ff8a2e843d8a0a930bf994623c85bb82d7416690b61112164b06f5bec142ea1b82d8f5e87e44acaa4a3af416c20d42d66c4cd0fcf8205419a6e0c16ba8a4b343d7e0a0d6de6886042dce09e706f397d0414f60d7b0bbd829cc2caa0d87061382c5c172e1e970413b8d8548a2a094ede6c3224106a9f0d3b54b0f341792d6cd41e6adb342faa1751042885c7b879b1eb12c6f60f3618020889055987fbd6d9a17510fa887a4410a216110b8f87924680217cb06158322c2d16178b0ba585b2c1bd61e3b066582eec1a6267eb063982b8c1526083d040985c742f821f4106d0a3b3414f60b173ba9a1c648c758ecd86a385b1c9169b6cda7a68592bad9b0c01041a85accb6ce0c55053d82a5d1b0217170f3d8289c2f2e9d25053985ef45ab61fc12f1464b36127a08890f248d0042f960c8b0b458592c2e9616cb0495832ac1bd60ccb0fa8834c42e6a0911348a9c8eb899b0889646685cd41bd61feb06458362dfc9a3400e466fc3353f1a1ebef866c22243f9ae74d0618ad9343c9234010be58322c2d160c4b0b25832ac3e561f510ba882c443fd21f39048285b63ce9b8b4d069e822256c9a1e491a0085f2c1916168b0b658332cecf18b4d8444bb5343c9234010fe5830ac1916098b0bc5825ac3e761e6b05dd9d91bda9baca52e736b536106a0ab3656a87ed410ea1eb5040a87f943f3e1f5f6e26af934132aa14d0b9a823541a7a0c730f5d8322c2d96096b0f9d8794c89eda14d844487fac1b16fe4d86a596c537c9b0ab35926ad935a4aa1f557e2685c8cbcca75b4db26c22243c92340106458312c2c961fab06f587d442e6a0b110baa823543fd2ae6905718940b649b0d950f4abf13468020c8b06258592cea29fc4de92a85c8c9b49dc4d864482acc2d669f8d0f94b49543f62172310c0824cc3c7a5adf0b738279c19160a7b06bd87aec190e0b970f8387a5c18e60bc905f9820f411e60df305b187a4cd95a0d3b0ff0a29533f1bcca5049e8d0041916164b552a87d436f1be78d0fb6825a5eae9e78d841a87e75571a0a4f052e82afc142a78613104a1ed3571b0835060ab4e34157e1f6143da74e37d6d27f4134d7bbf14c989c38dc472a20d3071b177f5d9282dbb7b1b0c010f3e825d43eea08f5067a878dc17ee1ff70fef85efc10fe1e7f0b20825a5f31baf0d0fcea51541ade918d04f8bc63410bafdc4f8c6f46342d7db18dbb799c30ba31b1f61579264636106a164f5ad4b08a418ba17232ea7828555d1aee8df062932035d1b0ab37e8287acc19e6888d0b298334c10be09e506caa723414f60d675146821f42cfa0ab3041e85bcc123aa7a50fe88915c2d061624d146c25ac1ad6828d864585a2c17961e4b4f026723619120ab30b598301c178e09270fb382a5c198a08f30be987a74173a1fa9068587bc5963216f30f6cb68a43e3d888dd846829eda119b08d86b3b8563a11b0a971e30832cc2e2e1e7b05b3b8563fe1b16b30fa39fa059ac19f0d86b3948ec16cdaf0dc586b9c342c9e8d7566e2bc8343ec216bef386ed6a5014a87717f5485c8c2d7e08e50b72829f411ba0abd300762c37141acdc50b5f8318d3f72877104f28237410be083d0f668334c1b4ea8010f0e6b43618020c8904a0837842fc209c9065b826dc1a6e81a94086827c56b52eb6543b89753dfd5209e50b728237561ca493306eb8a17c15aed3f576b2604363cae16dd68d4bcd94166e1e7d05069b30ced52eed105c69aafc2e061f030fa98915c802e0b63041eb3064135a92d171b06a836106a0b451a85628371aeaf20de6e28235c2dde0d6f0677859dc11dece74c106c32242d660dc90f8a82254192a083704fb87f7c167e0cbf5806a35d43cdde40d93e882b6c3db64f1310428322c1316235b0b2582d6c3f960dbb2d23a6a63601b0835069c828559b8a0c3f0631aefd4c4121f6104b0831ec189e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xfd056ffcaaf25f209b2bdc46e834dd457ae2bdca2a8235b457b0d390631ab4356ff2ecbd7746ad6a507a1ecbd859b828343d9a7b9f06468592c1916a164ca5ec79f42d66e93d04818340c3f2608530529825cc1ae60b730547ac2f5b47ae0bcd85ec7e759b8a08dd047f782f7817a94550b77702f61912083504f6a3175da7a8b3d047f8318ced1e0b170b8b8325c14f61e7b047d82c1c144e0d0705e4b2cf4119e09e506af82955e5a1cb3dbfff88d53167b0c8966e29dbcd631a0a5d235e87bfc119e1e1f3fff98b14140e88a50b037b4f6a9e61723063191af56b5208ff0f0f8233d631a166106b08817cfffe1eff5968ba8f418f5e93d864485acd69babd8d531e87c54112a0c9504fb82cfd041a1f9d6d1ea78f528aa1e6ecf1ee2374187e0c6304f6a3175d7ea1f910b2e928ec860e0a5ad31eee8f43f3a863de6e282d7506e9ba3dcd1eb68f611caa75ccd1eea8f54eb9ea3de452af683547b0c010644b7f7413a20dd105e885f442d92170f0420829041a928c3d0b3baedc41bca1ee51042a6543187b0d397feea40f4176eb5a904f285b942e4676f30fbb833dc181e1e7d5ae89daa4d9860a333d4785d94121a56bcc81ec27c416120d0922e99dbcdfea1ffdd8503b65c4e909dfdd864485acd9bba0ddd0bee857fd3bba08ef53ee82d3d11bafb1cd3eec79f56b5209e50b7285c8cede6165f056f82dfd3aea0cd33104831ec3ef60a7b047d8359c162e0be70f0e87ccc121a4e44ceeeeedc41bca20855834737763cfa16b3656e8598c3cc6096306b187ff42ce6d9dd067795ccd9861d9dd869cac7742e9eb5a90b919dbcde3bbee8d28cb6c7778dba164d063187d85eeba1fcd5f6ea7714143dbedd841a82de4168a86dd0f2f833942dbe0a330fb8a7ca596a23df905ec821e38dbb88dd0bbf61b76106a0c55066982ac419320aa55de88e40395bbc2dd596e834e57649b2dde04ca237525bb0b6f0f27bcfb59861c2dd8b26a73741a72cc317a6eb2b5339bbe9c5441a9eb34131eb5a97a6ec5c8ce20db4dd8600879f43dd209e9063b878bc2d5e09af747a87e754eba08e5786e85cbd11bb76f342e87c37701ba0acf0631a29743d1e09e50b72918db01bb083506f282b943dca1e8f6e28820bc2f9e0b69227c7dd770ba294550b91998cb2ebb0a1573aefa7157649a75d84f6b8d743f3a0add33a78313c2c9e0b4f0b4787d3c119e1e5705db87a3c2e9ef574f1aec79f42d66fe5d05018580c3c0617730fb9832dc2e1e1eaf0fdf87ffc106abb1d06778285532ba674f052ead6a42e46ee8d3319665762e9ec15d0bbf8318c3ec2d15d6f76bbfb3a2bb1f55066a85b7d42b2169ee0aec222520ba0ab2ff2ec3004111208350f3e82acd18ba1f690f74827a417d21757063b878bc1a5e16af0bd7aec74159e0a15492e87a3d14ba905d0b976297619120c630fb095dc43f71925d841aad6a42e46cc5d05aa87d5419aa082f06e7828cc1a8a5416e62ef7bb5a9398c5d864485acd633a0895064a828bc2fbe08bf410682224106a0ab35d8e821f43cde0a1565ce8313d7f3a0c3f482eddbcddfdadeed0b7985aa5770a1e92dfcec318c3ec2efed0444820d4156609f36f76878f5485a1f550b548335419160b1f044d8366c1a8a0bcd24098204c12d9cb9d8444820d41566b5a90b91b527413e6deed0b7982bcd485a8f250b54833541916175f251d82c7c1356166b051987b643c960d450f3c82314a82e168b0bf4821ac1ad61fc50b7c85e7c193217eed8cec30043cfa8e9d04ba87dd411ea0cf50f1b87fdc125e17bf0b3f879fc2c82f98cc74ec32242d66ad1d06ee85f743e6e0d0f0657836fc17fe17ff704e99d3c14bab5a905bf85c8d763a08ef2dc7a75d4c4120c7b0b3d87dec14f61e7b047d8311c1ace0b17069382f9d0e32949d6a4efba356639949d8559827cdbdda1e3d479282d5419aa0cff056f82a7c141a0a330f6cb2c643c3a17b90692b09c3c13b083505a7858541566bb1d7d8e9dbcc8d7a5adf77f68322c13e6deed0b7982bcc1116166b0faa87a4d760a8210fd8efcc7416fdbb1d8559aedc58d5a0adb63388322c13e6360af98ed574d3ae9b31d8400822254c3a360b48bc85d443ea20c8b0b6a822a41322455b14c86b4763cfa16b37df68264c3f26085306298294c136e0a8f05d7829fc10020889041a820f5e83ab5a9611485c8c11fe54f3790ea98742ea21f51045485aa42f22099122ad82e0411160c8b1b05b1ab4122216ef1d1982854482da61d8b3e8592c3c960c8b0b4582b6dee4a1e5b04fe82cf4110653d0f90ec2acc3c7a09f36f7699e3d8ce21f55066a8787576e209df7bd68267c16ce16ef1c5a8a17be83b0889041a82acc119e16153fffbbfb413e60af36f76a90b416aa1f550b548322c13be4a3b0b35997fc3ee21e4b04628249c2d1663a5053d8357c140e3624f7f6cfb542c961e4b04a58352c1916168b04c58362c3cb60a5b046dba7b3f7dbaeed69f687adc191e48410fa79bcfccfeaf3ed8b91b04a4daa1d3ed8559beed47daa164b0f258252c1a960b4b064585a2c13160d8b0bc582f2c3cb6171b052d87fac11b6173b78f6ba7b42de689890f49afbb414f9e9ed98ba82cf414fab18d0b2e7c7b61002167d06ba82dd42c6e17f75bc6bd5d45a3e096edf76ddbcc2cb9deed8559827cda6da1734d776c20042cfa09f133a7829750dda1723379fbeed50adab5a8c376c200411120ab37ab687f3561dab8ed061a85aa41952a42d251d8322c3c96094b05a58786c1136168b04c585e2c3e961e5b04e585cec167a1ff10b79834c4802e0a01068082634179ab82cdc76cfb5415661e4b06a585a2c1b161e5b0ff59b22b61dbdd6d0400822242cfa0ab349b6a90b58ce20c8b0b35b4db42e6a1f550b54928ec3c960b4b0b4585e2c1ad61e5b0b9d82cf4136616f30579beed4118a40170f4987f142d06856d04fe74db76ce21feac9b6c59f41b2afdf948bc8d82c3cb60afd4146775b615661eb3059e8796c2d161e4b1f6a7d5b610020c890b3eb5eb41a920b495cb6a15b616ea) (ReplayFast.packedGroup 5 0xaa0d043c8348ced521702ce81fd40c3f3ae8f55ec6a08350c79f5038f3e85acd04060903068187e4c10a60d7305b982a3c13da94550b77a240de20654f2c481ec40de2071723662c6c40e3e660b170b8b8225c192e0a7b0f3d85dec11f60c7b05b38791c174e0d074b01823fd5b4a86030f7f6580f9b8a0a5d04679fffcc58986038444820d4141afc592c5aa480c18ea0b451dda8787c119e684541786480e18020c79043c85884b81d8203864485acd4dfa0dc90f8a82254192a0a9504fb878bc3fbe0b3f0f39a51543cde09ed5806bf71411121e7d0449830fc18c6fdfd0fb098824189e0c7b0b3d87decba9e0a7b0f3d823ec3c921f470bf38785c162e1ec705f382f2c3f96871906458262c2c961e8b0ba887d443d221fe169fe858fc122217ef0ffc877e4148617e2e9fec79f4df0a08510bf782c7dba4a2c16fefec2225b3fa0c4f5ad49753c3c920bcb0fe58322c1316164b0f4585d443d22f36537c2821453dfa4c46ecfec27c55b4a163f0506b31641b5a9efd50fe85fbd9c0af5857e2c687f6111268450f24858443ea25d8104a567bf6106a0b4506a285fbc163e54bd04288344c94767c2d14e169bf6191216b304f6a53f41bba17dd068785abc2f7e15ff0ba4a515411deada5067fb3164ede60b7f7d8ea9b94141a62090bb0831ec14f61ffb06b3824743c3a0cd306d8653f618021e7d5ebe85d043dd209e9063b826bdd6fa0acf56d282224106a16b34bbe827c56b525d4f0b918792417961fcb06458262c2c961e8b7e829be1419e61ecf05a28a3ac2f71977d8f47b1df5fb8a172ee3bec20d418c61f61452e87ee41ad2f6b8f5bec222576e2c6ad0f6d882143e5e098b0f6787f2d01ba1e492553a99543d1dbd7ddec6a515418020c895f3e827441ba20bd10be885c3c10820a4106a487d242ceeffdd44be827c41a120b0920319dbcc8ba5897d85dbad6a42e4676f30607b05f4d986e0a4e0bec7f34d986470f65966f9f76cfa09f15ad49353c2e4676f35bd6bc77539b9b67dc33eb9d74131efdc5496e9eb35bfa9867d8677b69f5fb8ab7aced3ec593418c6ada57792b316394fb08010b3e825d41aea0b750bba858dc2fee0d2f0bef836fc3f7e0a7f06808220416fa08fd5bc6bd5d412de1f9d64deacef570fa0abf603eb81f4149db87d8b518ea041a36171b06458262c17961ebb04a5834ec969a1750f03ec5934cb62b754e03ec222413e20de5052e82afd5a9ae42d7bde828a43f2aea54fbdec22243c92340106158322c2f160c4b0b25837ac3c760bbb0fa8a7e3416221795067c9b6341525b3bd8444820d411ca1615040a8293c3f3e0a5d055fab535c85a1e9506ca826543c92340106158322c2f160c3b0f1d82eed3f1a94b4fcdec20041112167d0f9482a250adae1bce4dec20d410ba0c5d055f8293c2c2add34f0dec3004191294bd0f20825043d9209c9065b826dd1d7ada3d6b5e63af63f3acdc5046e834dbad7b09ed462e828d5657a88dd069bb8af43ec21e575ad4bba343f22))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x51f5049d834ec1676168b04c58362c14960d2b0b5587fac2d720ab95d21b090c1621ba438b3e82acd51a20911060c8982c13fa1eb327406c90f5d320ae53238823dc93be6e2ce121c24b4e7e18243841a829dc182ae75cee21c20d413e2cc434bae829db988798352c836310ff37aca7d7ec182394106a0a15041a85854102a1fe54c21a5154131d9843f5b282225b706098f0537831bd6b525d4f0f2482f2c3f960c8b04c58312c2c9616cb04b5837ac16b61e8b0fa893204df0a0801058882b0419821ff17e828365491ee5c80edc1c2225aae2bb716356b30c415b61edb72068322c1316085b0fe5879249a9e165cfec1c300419129d030f20825041bc20be10f6482724196e09b704f6a3af539069455046bbc40d0e0608890b2687d8561ca1e575ad49753c3c920bcb0fe58322c13160c4b0b25825ac3d161e6b0ba887d456d5a08010f3e87f35fa0a6f850428833cc19ae0b11056b8e8cc15820cc13b54b4a0c2e06169906f187d4dfe1a25a4e941c59f41a860dd9122b85ee419060c990f6b836553a099c83f15e82004111208350f3e834e5ce0609f15ad49753c2e4676f30f24adfe41a6e0bcb0fe5ac3941916098b0b2587a2ced5217510fa8abc0c166e5c31048882e0419ae0d9105a2aa835f605af038f3e82835f8b26f8505c68335d541a1702f381fc40d6ff29b034381ff7141a6dfb038b81821e41bb20ad6cd81c593561caad0d7981ab694166df303841a879f4141afc5950fe8335c168a) (ReplayFast.packedGroup 3 0xde5346787e7418bafcc3287787923f9871f2971ae6f30e15de0835050ab530c3e9eb4c30fbfa7fc54dc9b4c3852e97e2ba98709f17c61859343ebac1292319942bbf1871f7f0fb0a9b93b18708010b3ea7d0c1b021f690474833a415d20b570bdb821dc185e0a2f0497832bc3d5e0baf78b667d0f26861e150feb82bdc3dee162f06ef82f7c3c7e0d3f0f9fbed0df64a166efda1f55c576e2083f056d8322c1bd6718104728379415ca1ee57cf264d0e1002088946218260411a20a570fdb85bdc17ee1e0f05878223c3c02168905c4b710c1b6e8243069c820d42c2ae9430fce85b759aea080ef4a1ec50de286080f31e8a20d3e287085d66ba6c50fc0fa62f359219dcd43ea25adf064587bac15b6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x98b0bc585cac15b60d2b0f2d85aac2e36173b74e1824dc106aa9c305ae87d5c142aa6e57e389981bd38747b918606a70e606a27d110a06270e106a167d0559b630c15fa16fd04c98364c17261793043987adc3e1e0c8f0bd7822fc2cfe0bff0fff835f43efa09b3379f85c8d79860d390b5187dfd158616150b6ebc74595a98ac3844487d3cba9e) (ReplayFast.packedGroup 1 0x12d21e45057688f041002088944e182a042d020ce106248315c1aae17d7051b85cdc116e0ab70b5b8580416021e89714c8592c3c96094b05a58322c2d16))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 4 ||| neg 8 ||| neg 32 ||| neg 39 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 4 ||| neg 8 ||| neg 32 ||| neg 39 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed34Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 4 ||| neg 8 ||| neg 32 ||| neg 39 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107 ||| neg 124)) (b4 : f 4 = false) (b8 : f 8 = true) (b32 : f 32 = true) (b39 : f 39 = true) (b43 : f 43 = false) (b46 : f 46 = true) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b60 : f 60 = false) (b64 : f 64 = false) (b72 : f 72 = false) (b106 : f 106 = true) (b107 : f 107 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [8, 17, 65, 79, 86, 93, 97, 106, 113, 120, 128, 144, 213, 215, 249] := by
    by_contra hno
    have : (pos 4 ||| neg 8 ||| neg 32 ||| neg 39 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 8 : Nat) ||| 2 ^ 17 ||| 2 ^ 65 ||| 2 ^ 79 ||| 2 ^ 86 ||| 2 ^ 93 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 120 ||| 2 ^ 128 ||| 2 ^ 144 ||| 2 ^ 213 ||| 2 ^ 215 ||| 2 ^ 249).testBit k = false
      have h8 : (2 ^ 8 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h93 : (2 ^ 93 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h144 : (2 ^ 144 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h8, h17, h65, h79, h86, h93, h97, h106, h113, h120, h128, h144, h213, h215, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 8/2=4 by decide, show 8%2=0 by decide] at ek; simp [b4] at ek
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 93/2=46 by decide, show 93%2=1 by decide] at ek; simp [b46] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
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
  have b4 : CertH5.Sinz.extAssign p w 4 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (4 : Nat) = CertH5.slot 3 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, true, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b46 : CertH5.Sinz.extAssign p w 46 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (46 : Nat) = CertH5.slot 45 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (45, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 45 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed34Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b4 b8 b32 b39 b43 b46 b48 b53 b56 b60 b64 b72 b106 b107 b124


namespace Packed34Bank.L2Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed34Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x7ff03ff40ffa1bfc0bfd01fec3bf81bfa05fd057a04fee01fc1e750f7e83bf01bf435fb079a057e804d405f839fbc37a81daa0cfd0eaa06aa87956065404fd047e8215072570d8a007e87df41428082b0d7207be8239401c81ecbe013c077d0dbe8059079941ccb03320d328299408c810cb801907e94374a0ba40b7d01d2c3b481b4a09a503520d52f01be055280a9401483e4a072586c906f7417ba0b240325c3bb83a4a0d2502920492c02483c4a01dd07120312fc3af8144a02250e1202128209600240d7d01e287710371702e204e2807143d881d8a06c586b102b14058a08dc1cc5e0cc408c5006287d101d1401bb0da205a280d143a881a8b8151025143c8a0e440645869100914388a0c440445f04220fc283e140f08370a0f5d80e1076140b0a057c097dc1d080d0a1a85054201428221600841f05038286c102c1786d700c143a0a050409050082c3c0806ba0e0503020502e0c0404050eae8201000161ff80ff90dfc82fe00fe7f06fc02fc807e43df00df2095d82be0057405f21cf804f9c11f001f21f7907bc03bc86de60b780379032e875e035e7815e025e402f20a5c1e79073cc0cf034f202790e2e0e3ce0c780479043c801e07ee60fb81bb905dc826e006e7c3d701d720ab9015c0e5c832e604b808b9005c87ce03ce7019c0e9c834e40a70373a0939878e038e40c72017c0039e1e7c1dd902ec839f019f434fb0e6c026c875641ab00ab380560696414b202580c598116021643f32099c0f99f81e606e64173203981d9906ccc0b3035321c99044c004ce1f180f19038c86c602c6406330e8c070c8186414300433c383018320419040c000c87fa60fe807e901f48127037a702f404f4807a43dd0113b0774037486ba401d03ed3e1b680b6901b4875a025a402d30f340734869a414d03a3b871a031a408d2051c0fa903d4c3750175203a90ed406d4f02d404d486aa4195001520f2986ca02ca406521d280d29c0a501252022906140214c00503f920bc901e4053eff013e0ee4837240b90139201c987b201b2435920ac802c9c3990199208c9060e006487d260f480d4902a48007025278052079243fda0e4806490d24c149004921c490e3e0df6e0bec03ed0ef6801201e261b880b890ec4836201627c3d101d1201ed03440d44831f602881c8902448222002270f84078482bb419d81a120509824201824141200081bf1e0bf003f10ef8837c017c413e30f78077881bc435e015e383db073c419e204f008f1803c07dc40eda07700b6df82dc00dc43ae20d70057104b8c3ce00ce21a710e380638e1fb0047d05d880ec076c41b6302d804d8806c43d601d63c0d603562056d043e0f36812c608b000b10e36811b021b703980d9882cc406603f5b07d60698824c402603c63e06300a31021887f403f4437a305e806e883b440da015a380b40734419a21cac0cad0256c1ea00ea20b5101a802a8f003e079681cb4365802a20e51819406944125a0a500251c38a018a2045104280f16c3f201c5a062d01160dc8fe002c1fcd0ec8836401644132300c807e683a440d200f9b82a400a4439221bcc0bcd01e6c3b981e2207110d880588f0e88068881444122002221e1182730284404221c100c11c1d980822081100080df0c17c03bc20de102f004f0f80b80738419c2074c00e10fb0c1ec00ec21b6105b001b0e1d600d6102b0825800d343a9b06a602a68798412981cc3c029814c20c6102300430801861fa00fa103d086e8019370ed002d087a841d40354301500e26872843f781943f0226025086c84164006421f8d83e30348402421e200e21c0c40144202210ec60e108208600201fc107e086f002f0780f0077041b8205c00ec10d60c158039820cc102600060e1f40074101a0875003506094001410f20839002907c048038820c4102200420801061e8c0b8101c08760036070d4605468160413003d02068186a003ef4091a088c1f0de070c1b0d02408220002043e0307800280804043c001c1b8180028040c1a02001c01830001004141a08000001ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbec8caac14ac1e4e05a7076b813741f56068b02be4515616ce04a28c2ac3e5c1e360f67025145e560ac20b588dcac52640c95139588c282e5a3b2b0fe905d182d8a332b0601077b82fdc1e6e05b702c783adc29c914958295852e4172d10958ea882d8a3e2b0af305d98152a362b0f6302d18186c0c660b7c8c8ac3f343aa2064b0a70812ea342b1d2105b14485626ca1c1585b182e8c30c91815827185b040a2605250da0815ba27cb052b02fd8141c1dae0b2507d58162c1ec91ae5829281894170a16c08a72c73441e8118e587a0817e40a251f6587a6810540c2a0f3e89b2c14ac15ce0be7058d82e6c1dae06570bac46996224a0fb10dd28168c30cb066902958148c164613488dd2c19a41ec60b2307f4812ec15760b1b078d83c5c172e0ba7022583c4c17ba0673076983ef2364b0669059182f741fd2065907de444960cd2052b03458148c16460fab07eb8116c177618448fe2c3d8c1d660bb3030983f9c082e0617058d83c6c0d360ae705cb82e9c17ae1f45034587a123e8b052b0225817cc1f5605a305ee82d8c1e3a0fbc8f22c10040b621a1905a082c4409e11445826e83ef2308b0fb107f4441161ed60faa8fc2c3d8c1e4e05a707f3813740c260ed3033e44616163617688f42c3d8c0a560bb303098185c0d360bd70eec442161f120b428f82c62e40a55170585698186a360b052b025d83eec084e05a7076b877642c0b0401033483d8c0b460b6305be83c7416460ed307f482e3416b2056105f6467e61e4e05a707f38137429311af9820082b9c17ce0b1b05cd8146c1e4e05a707f38176c0cae04dd07b8852641582068b05a0816843c32047c8a3cc10041ec60eb305d98184c1fce0517058d8116c09b60f9b05b883dc4158212b987f082d023973068b0eec452e6163618b9876b877622173040102958156c09b60f7105c8816842872052307ee83eac08fa05d7078d82e9a28730669029582e8c1fd20bbb022d83f5c3bb3052307d5457660cd2052b09ac8168c17460fe9025d82eec1636045b05cb83f5c2eb3044b02f983eaa26b3053d07ee8112c0afa11598cb482e5a3cb30ed705eb82c6c0d3604db024d856241ee110598334814ac1fd20b3102dd82eec1736045b07fd83f5c1e4a0fab02fa82e9239330b8d030d4526620320f628c4cc3b4c0c25109982008146c1e4e05a705a0813740b42047d02d187866174617688b0cc3c8c1fd11a198200819a40b620fb10c784606636820ace880cc19f408960ed307898184a27d304db05ed82c6c08b611e9876b8155c2dd30f6302958192c0a96048b03458792221d30669058c82aa22ed306690295812ec1dae1ad107f4465a6163605a688b4c18040ad2052f059783cdc176e0b37077b82bdc2c820f408bd4c146c09360f9b058d81a6c08b60b9705eb8145c3f211aa982008146c1dae0b410fc882a8434911f2985db82bda2e5306430e6446ca60c86062302118512416c5192987b1814ac156a1331058d82bec1e8e0b9705e2817140a96064b0229810cc17e60ea50309810b40c2e0feb088446b260c861e888964c18741e811cc98334814ac0c460b63021182e8c0b46134987f483eac1776045b07eb4452632c204008f24c184c09e60faa8d24c2dc40aae045b05ed451260cd2052b025d83b5c37620fe88dc4c100417c2051105a0456260802061102f082d023d13066902958146c09360b1b034d82b9c1d760bd7031182d8c2f620fe88e84c2f641fb204188c84c3fac08591109834d82f5c1f55160982118682617d60faa8904c133c156e0b8e8a04c2b9c16360fe7088884dc22fe3069b079d46fc615ce0be7058d82e6c1fce0ed7032b87e422de3060102928189415f20f8507a0463c61fd205d105a047dc60c02065107c883d0226e30f6302f382f9c0d360b9b077d8195c0b8a0bc502a58192c08660453030947ec617a20b408bd8c108c37630fa307d544ec617b610b08ed8c10040cd20fe7030b8145c1636069b022d8136c1d760f9b0858c3dc409e20bd10218858422663040107b18146c1fce0ed70fc88115c0d360efb05e2817141e7204b905a082c140c251bd1857382f9c16360b9b07f383b5c0cae11110fc846b461e460faa8968c18641fd11cd187bc8149229a30b1b026d813c221a3068b07d547d460c260fab030b81a6c17ad1d5183348136415b20fe888a8c12ec1d760bbb058d81a6c08b60b97030b83f5c3f230f6302958152c0c960ef305f9866460c260f0b07d547a460d360edb027846a4616360f468948c2f0c09791c9185d183fa229230669025d817ec1fd20f2502188169416e20607078d82b6a22230f6302d9873822c230fe9075882d0224230ae70a9082f9a2823069b02f34604617ce0b628808c146c1f360b1b022d82e5c0a2e12408af0c3ea415c20f77079b815da2dc3061d057046b860a2e045b07cd473861f6606128a70c2c6c172d18e185c383e1c16360f1b05cb8105c24811d61856482b0c1f511961820883c4416811e618fd082b1415f60efb058d81a6c1fce0457092047e86080216a1092083f9c0a2e0b1b022d82bec1f361f208b50c1004172e0457058d81a6c0a360efb0f90c2d040b8205c48d90c3fcc2b821b008e90c2c6c15cd1521858d82e6c1fce06570920458861df20af90910c144c0c8a0f408a10c3b1c0a960b9b032b47f060cae042d05cd83b1a2783160107b747706172e054a8ae0c4d0408c919c185fb8144c0b6e0f6e8b60c180409c60f79027c83d040a2610c187db811dc09dd174182c78189236830f3702c744d060c0e0f1b07cb455061de614808ca0c15bc1e6e0f768f20c2e140a25164187d481924083112418bc083d8a3883064502894510609c60b7302b98144a3f030b97032545e060c96054b024582bcc0c25158182c28189233030f37059b446060cd205c3029545a061f52046905a4812240831148182458184a310306690295816ac17560fe88d80c13f41fe6054a8e80c2bf408e60b9c8c80c3d0408320eb70b00c16dc17ed1a018200819a40a3604bb05a0819fc1fd1) (ReplayFast.packedGroup 6 0xab505cb8115c1636069b07dd8169c15ae0ed7021b82c9c0ace1dd90200819a40d1605a3030d83f0c16460fe9088982d0416860bcb024883ab41dda1d008a1dc1a2c0c35183b825d84f2c2fb51fdb829187b6a2fb7052b025d82eec1636045b05cb83f5c3dc51edb833484c6c0d1605a3032582e5c1f2e0457032b83f0c16460b1b078d81a6c173604bb05c382b5c086e043b030381a1c0a8e0f5702b383b1c1fd20b4b05c6810b40c36171b02a182f2c0a1204d502ca82e6417ea135907f983e922e370bcb0842813522637052b07d583b5c163604db07ed8121c0c8e0f4705cb82d5c3602054b07e182c8c30ca053d05a586bac17ea05950284810a409e11aeb8334810b408b20b708a75c19a41ec618e108088572c24820b9707cb8115c0cae0b1b078d81a6c173604bb07dd8169c086e0547077d8159c1d8e1f2b03098122c3d560b2307f447aae1ec60ba302918704c171a1113030d814cc3cc11f2b8200819a416460fe905d18148c1f861c13034582e34085a11130c7182d040b7216e305a147f2e0b4619ca8be5c3f9c2fc613cb858d817cc3b8115cb88e58672e0a461c1288e5c10040cd20f63029583cac0d1605a30bf18192c172e0f97022b8195c1f860b23058d83c6c0d360b9b025d83eec1ef605fb05838109c0b4e0ad7021b8196c0af6060703438151c1d4e0b1707ab83cec088e0b2702b383b1c1fd20b8d030d8444c16821a0b057982f740c26063307de4682e0cd20f630d398150c25e60ae302e586c540c660b4b028a815c417320fbd079283f740bba11528979c3d8c0c260bcb05f682eb4166a0f8905be810b40ae21d13078283ee409aa0b1502a9469ce080216b302e083f040c420b3d05a183d8c173a0eed075e8184c17960b5907aa8664a2d67040107b186f4c085a143305718172c362a063305a5814540ae20fbd05a183c940bba0b9d0ed183b040b2a0bf48a19c3d8c0c260bad05a18664c17951bd387b183b3435a6061305d68154c1e96063505e546b4e08020f6305718172c0c660b4b028a83ad41f7a0b4305ca817741d820b9c88a9c100420a605c1021082ca41d9a04b50232811e220a71da309c9818a40a52052089c9c10b417ea040902ca4664e0cd2042d0e8983ee40aa60f15058a85c4c0ae20b990782813522e270b7d0aec812740a411d1387a582fd4177205528889c10040ce2179505be4684e16c605a30e0a4704e0a5617e307d58490429c20ed68bf1c14ac1fce0617058d81a6c172e0bd70f71c43440c9516e3820082f14158a0ea1024882d0231c7114905e2864a41d720bf48db1c14ac3f8a166308888185c0d360bd708214598e368619228d31c138c1eee0af7079b82edc0ade044f028982e140c4913a38342818923b47053107d24568e1ec60613033983f9c16360f168d51c138c0b1e064f079b811dc0ade0f2f028982db40ab91323879b817e40b1e05248c91c3d8c0a5605230fc184b0c242a0fab02b183b5c0bae0fd7086182c6c1e36045b05cb82e9c1776044b078986264364912c382d186994218514c3828f811dc081d10c38b5a82e5c16361b048da1c1a2c0a561f05058d8136c0a460b230c3283eac1f620b710f2c83f44217110438e5c87e0e1fce0417030b82c6c1e36069b05cb811ec0c4e0ba7075d82f5c0896040107b1814ac0be60fab0b0286c941da61d4c8a81c3b74309a170d02ec8480a2c070ba30b0c4680e22220b3e8901c500c1dfe12fc8a01c15a41656057505ba83dd431fa053f08fe854b4170a154c88fec142c09f2052509048159225fb1a7d0a7e473f6083a05128a7ec2cfc31fb11110b2683f9c0c2e0517058d81a6c08b604db075d83e6c2499167d8d7c82dc234fb0601029583e2c0cc604c50c1e8185c0d360bd7097682c2c0d160fab0b16819ac3f6a0b8502c2854b435ca050b02c782e3c1f1e0f37055b816dc166e04af02d782ebc1e820add07fe83cc409da0f3c8c1ec3d8c0a5618ed07bf85e740c260f530a96813e40a4a058f079b82cdc0aee174d0fae453761e6204a10581812f23ebb04010300819a40ad2051b025d87e141f6205b107f482d040c3204c1020c83d040b0a0ec90b7045e76080206010334815a41e9a0f63058983c4c2a5a044b05c282e5c0cae0557031282c6c1736045b02c78146c09760be705ed83cdc286a18d5059b83ec40b621a1907c183fa4168204f1030c813042b12041907a08177c0a3a0bd90bc644bb61ec6052b0dc683f9a31db052b058581a2c0916126d07f38185c1636069b078b82f5c0ce6127507d5449b60cd2056907a683d8c0a5606130589854b4170a06250fda8163c0cd60f3707d582b3c1dae0fd702f282c6c08b6054d0b1a82eec08320fb10968454b609c605130c0a863d40add162d8300814ac0c2e069b05eb83eac0cd61fb505c28161435ca181502c782e3c0a16056d079b82adc166e04af02d783d0415ba0f31094845d361636069705cb87fd23a9b046105f6455360c4a181905724453617660eb303094593622221ae10dc44493629ea0f708e26c3d8c271a052a8c26c463408e20abe8fc6c4b240ab9178d832485782371b0b1b09c6c1a5c172e044b078985fd2231b1c8d05cb82c6c09761d510a1a472360bb21635058d867e417160abe8b86c3d8c17660eb3030983f9c0c2e0517058d81a6c08b604db075d83e6c3aa2100d8f22851e23feb044b0bfac3dac08151bf5827183bdc17ee1995079b816dc0b1e0f6f02928189409f21c408a7ac686409e118f5879b816142e811f7585c58192c172e0b1b02fd8141c084e0f2702d382c9409ba1cd4893ac19ac16261fb502c282e1430291fb587a682cac0c4a058f079b82b3c083e05e505a6811aa2d6b0f6302958112c374a0f1305ee8184c29320ad305d383e9c1e360b9b02eb814dc39320faa8b1ac10040cd20b5b026d85752286b0401033483e5c0aae0f1b022d83d6c17b615d587b882dc415820f19059845b56172e0b1b084c44b5615460aea8e6ac10042eaa0f628c6ac2d8c0b460ba309ca45d56171604e5033e82ccc16c2)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf289cd0c13c47842054a98d0c10040cd230a105cb8115c1636069b031d851241e760b2705b482c641f3a0f2902b0811226143052b032582fac1f560ed71390c2c6c0a4e10d69590c11741f26054a9190c83040c253d21876b845fa5a430fd307ce4d4860a560ed709f2816341f55312187b1814ac6482052302a58192c15e6053d02788d40409b53c218334814ac1e32053d13a04e08617820b409410c2ef416c530218dc4880860a36049b07cd82c6c0d36045b05cb8a4026783052b0b0482d8a7b83066d09df4b706080206690ed888b043f220ed705eb83f5c1636069b022d8136c09360bbb085848b060802066905cb8155c1636045b028d812ec276120c182958152c0c960f0b082249d061ed604a29da0c2c4425712b4187b1814ac0a96064b0f8a817cc7c820f0b07e983eac356e18969f20c3d8c0a560613095f83f9c17d61a149920c10040cd20b9702ab82c6c08b6051b025d82f6c5f0120418579817cc33212f8182788ae041ee12781858d82b9c23f52b818fc3818c42c21238182788f6061fce0b1b026d4d6061fd204eb02ac810b253030f2313804c6061e9a060d024483a8c0d313681825d83aec17760b1b034d8116c172e1d7e9640c19a40cae185505cd83b1c332d3081833482b1c09ce042d024c8128a4e03052b07d5819a40a560feb02168126428a93501858d83f9c1dae19909480c2f5c0a2e16e89080c3d8c15f60b971b00c17140866064a9d00c122c0c952a0182958415c5002040b080383c2c0d2e1ab707d54a0061ec6061309bb83f9c0a960b1b0ddf44ffe1dce179705f3457fe0a560f2b0334814ac1ed604eb02a58195c272a0b9b076382f9c316e042c8dbfc3f9c1dae16e88ebfc185c1fae16e88cbfc16f40d39117f8334814ac1f56144905f58106c09321fc10325441fe0a6a05be8fdfc128c16360b668ddfc1a5c081513bf82fe83d723b7f0f630229813cc178a1077058d82bea357f1f6f07f444afe1ec61f510295452fe09521d1705b1442fe08020f6305cb83e5c08ae065702ab82c6c1e36069b05cd8116c0a36063b025d83dec0bf60b0705a383c9c0b4e0fe7076b83d6c0af6068705e383d9c1eae0f3b077d82c9c0ace0be705ed82f140b8a1181021c841bc38de1a5f0e9786fba34bf04010334814ac179216ef09f78467c1e020f69077483eac3bf6166f09bb4467e0ac60401033483d8c0a560fab099885da41e460b6b02918108c0d1a0f0d022c813740a2a12b70a0f82b8c090a0b61023e4507e1ec606130b2b82ccc173a0b428df7c57bc080113ef82008197c2bdf04f107b883f042aad1eef8fb7819a22ddf066905b1815643bf6176f032f862043edf0f19027845dbe08020669029585da41e020f6909bb83eac2cdf04b9029182cc409e11c6f8200819a41ea204f08837c10040cd2052b055583cac08360feb05c681634091a0b630967874bc309e14af87b183c94285e0613059982c14231e162e8e97c10040cd20af1077882ca41f3d162f833483fa42a1e0b190f8b450be0802066907b182b8c0ca6048505c082d840cc20fe90e808188c16320b2905a144b3e0802066907b182f24229e061302428194c0b020b8105b087404321d114f8200819a41ec60ae3059982c143f1e184f826882b44234d1f8f833483c94231e150f07b4851dc3a1e0fbc88c7c10040cd2044305ce82d2c0c420b41023682bc40be2063d0d9081a5416f11d0f85ee85c5a2a1f06690c87c3fa40c460b428f07c10040cd20f63021c8184c1fce0417030b8145c16460b1b078d81a6c08b60afb032383d1c08f60ebb07cd81714085a0fe909c382d041f42066105ac44dde08020f6305cb8115c1636069b07f383bec0c26043905e2451de0c0604a28c3bc13ac0859107787b1814ac1fce0ed707d58401c3e4e0ac7022981a6c1df60bc48d5bc2c6c1dad12b78200810ec0d0e19568c5bc156416c510b78300815a408d20fa9034481224169204c90c80444de0c02056902b783dbc09de0f3702db811dc1eee0bf707db811a41f520b490264810641e120f408f6bc2ef4089516d7825d83aec1636069b026d8126c2ead10d78325816f41f3917578200813c41ee205b10fd84555e1f420b408cabc12540d2a042102844595e0802062105bc4495e16b20b1b07dd4515e085a1a91028d4415e098e0ec70bcbc3c6c17360597032b8102c0a951997824c810b2232f0b6f07b782adc0b6e0ecf02a7812941dc918978293810f40d391f17822482ca22e2f05d90c1346c5e09920f40898bc45341ec51d178a0883cea2a2f0f29055482cd408911e17820c8530c08d51a17820083d8c0a5610e7025682ab4093e0bbf033f8429c3426052302b18751c0d16186507d58175c1e360ba707d8811f221cf118109b383c7c17be18a689b3c3efc3acf18a70200819a41ec60f51026882b4416020fc302918469c163605c7055382e5c167a054b0e8381a4c1f5911a782958169c1dae0fab03458168c0af914a7858d86802314f11fb0853c148c370d1f2788038444428411b27830083d3409c60415029281894170a05850c724689e1eda0f408913c18040aa2045107a04609e0cd2052b02e18148c17fe174689e3c18041eee0af70d3183cdc176e0b6d059b8113c165e055d0292818740bf20f408ba3c3efc370e057f0b034751e0896115907de4651e39fa055c88a3c2cdc1d6e0f3702db83ddc17ee1d610c23c15a43a120f4c8fc3c3f4409e1178788fd86e1e2b0e052a89c3c3ce415720bf48ac3c2b9c17ce0b1b05cd83b5c0cae18068943c1004172e0557058d8116c0a360bdb05a0816c41ee11d0782a5846043f89190785de82dc2220f121108fd4781e2b021ae48b03c3efc0b3e055f08fd4701e37120f708a03c4fec1685180788688112a200f06690295811d40cea042c89fdc1a6c0acd1dfb8282818141f1919fb830a8117a23f71a130e7d810fc36c51afb87a68105427451cfb820083d8c2f96183b0b3d853ac08720639029c82ce409020ee307f187f6a2cf7052b0266810fc31c210110ae5849040a6a) (ReplayFast.packedGroup 6 0x65705cd82f9c31a9397987b18179c17ce069b05cd82c9c0cae2b20933cc14ac28120b6307918f4844a722c79858d82fac3f01247987f4812ec16363079826d82d9c172e39a097dcc3ec44d6137b9889b851024f7306010b108138a5773065905b14cee67682040091dcc19a44d720fe9025d83aec1636069b026d82cec093604f11c3889ac24d730669125c82d8c297e0be705cc82e6c0bb626b0925cc19a41f32065917d84c2e60cd20b691f9cc186444712f39823182e0a6e7304ff09088cce2767304f907bc84882667311fb027f48ce6217e2c809e9cc1894088a0f850c72494e60a560fab076b82f5c1636069b05cb8185c2222210102a5876fc257d223982958fd24086a04cd055a82cd4096a2629055583bac1e562dd902a18164447b20bb3199848f667c5231a105b14b7666d320ab3077f83dfc1ffe047f07a183dfc167e060102b483d3409c60b2b02b982dcc087e063f05bf817fc16be0b9f02df83afc0a26056f05b783dbc09de0f37055b816dc08ee058f02e783ebc16ee062f05fb8187c1f6e041902358489c089a05c905658103463320fd502ea82c8c09fe066d055183c0c0d06058305c4811541e820425057081854156204bf0bf1810c427d20b7098ccc18041f8a0f85145482d526d33047f07ff8eca41f060529059183bfc09c60b2b021f818fc16fe05ff05af82e7c1efe0b3f02df83afc09fe066d130c82b2c1d96046b020f8187c1e6e05b7029783adc1ede12270ca3498661e9a2c690913893a45fd20f3702c785bc435f60615055f812fc0b1605a310544bfa60c02056907a68138c16560ef70217815bc083e04190235811340b92040d07ea811141f0a051307a08182c1df20b8905a982d5417de0bb707e7493a61e9a04e30595818ac5cd20f3702b78107c0a26046b030583be4081a0b530777817bc156e05b705c782c7c2de20b2d18544b9a60c02052f07d7815740c3a058307a082e2409052c6982b483d3409c60b2b059b812dc1d6e0fb7079b82adc0b6e047707d782bbc0c5e0bf7030f813bc0832046b022681724154606831954818ac0a26060b077c82d4a655304e305ea83f5408aa044502898182c16a528a985c483d026153060b096a482a645822dc102388112c3cb224e09d94c10fc4b923d489994c15a41dee050f07ac810626a53056907a683bdc085e0419022683f527c53040112e483e0460a1262987b18db240bc60fe31014488a627d2128702e8813c268530bf311608112a70530f6302258134c0a9520298334814ac1e320f230bb483eac16360bd7026d81a6c09e2049b0ac44972615ce0be7058d82e6c0a3605db0ac487bba6d930bff18648bd241ec634c909ca8dd247f62064a9a64c19a40a520f190a6885da26193043f079184afa7e93043f16a44bd26230a0ae69ba4c19a416c60f190bb482c6c09b619069ea4c168c16c52d4985ff895226a9304711358495261ec627090ac481a440c22051b024d8166c1f361ac9058d81a6c1736045b026d819ec080e048707a382e5c16ae0bfb05eb83c1c0a2e16e910448112c1e263589059188a226b13052b05f8813d4085a368902b582fcc0cf20f949b44c14ac1f560b4b0246814540d29228982bc8713408620ef5153082dc4085a0b65079248226164629809f84c14ac16c60f230d0449c260cd2062317788a3c47ee22cf1026d82b6c0bb60bdb058d83c6c1736045b031d82c1c1fce057b03438165c1eae0ec702ab844440802066907b1814ac16320499079182c8c2ed20b2919b8810b45162048d02c683fac0892044b028083c4c0af2149111304bbc640423f7116788ebc609b60bdb058d8116c1fce11e89678c19a409e23671028c82ca251e3051b058d8136c3edd3f71859d83cec1636069b025d83b6c48e1337187b1814ac09ea042d079185da4091a0feb028a8112c0d2a0f1305a54d9c6080204f113588174417420b409138c19a421d20f190f4883cea48e314f513584e1c6080204a9055482e8470413fb187898112a5f6326b1025485fc41db53bb18200819a4085a0f47076382c6c1736051b02ed89ac409e20b9907588eac4168136b182ec8c0424d630efd07b84eac60802052b05e083f4416520f3b034d82b1c30ee30809458c10041652042d05d0812340891373187b5851224e630b9907588e0841e5133319ac888d445ba20ae707738179c17ce0b1b078d81a6c1736051b07f3810ec1e7605db07b8813c477a2243105ef84c5a48630401033483fa450220b990a5f83ca4096a0bc105844ef460802066905748f9441f0233a096e8c10040cd20b631f6882ba47ca20f8118f04fb460a5638d105ef812ac262e0fe7058d8136c16ce04f102518f0842e2d38d1833483fa40cb20f71026d82b6c1db60b1b078d81a6c0c76391091a8c12ec163604db05b382b9c172e0f7102788844416c53e51833482da460a20b63078c813c409b60adb076d82c6c1e36069b031d812ec72213051833482b9c0bce0be7058d81a6c1736063b079d8176c09e205190a8b4d64608020669104882f7c1f02172905738179c17ce0b1b034d82e6c0c7604bb079d8176c1ee2309105b483fc42a2d30918c22819a2412313170a3c83f9c0a2e0b1b022d8136c15ce0f9b05b183f0c2eae0bbd0e264e446178e0f3b05938f84242233c210f6b4f84608020669140882da416460b19087483ca4166a044902808158408da059c9408c72440cd1301185ff810040cd20efd1ef0819040a820f51034f88e04262d3de182af810fc23020fbf07bf815fc63c3131707f38185c0a2e0b1b034d8116c09b60ebb07cd8403279c305fd07f6819b40cb924e187b1814ac17e60ef307d58568c1da62e61031b814dc1e360b9b025383e9c28892d6185c5815c43729256187f38185c1636069b057383aec21292e6187b18134c2e09266183448122422d12a61877a810c40b49226187b18184c081604d30225491863c8205e49c30c14ac1e5605f30a4a8152a7f4304c3056f4be86172e0657058d82e6c17ce1b2899d0c10040cd205d1028c82d041742))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3b3902924c7b64042158890f6c19a4646a24789776c146c09360b1b034d83d1c1d7632ac9176ce3b47b5a0fc31c3082c8c565938ed99668a3b60c0606691ab682da41e32246d05b88b5e40c96068b0bb482c6c15ce28209ab6c19a40a563a2d079583dac0a960f97032b8155c272a0f1b05cd8116c1eb60be705ed8aee47759246d826d8176c17b60b1b05cd8116c1dae0be702ab8f5e2775b040105b88aed41ee123ad823887dd27b5b0f63029582b9c17ce0b1b05cd83f9c1dae065702a5881040c9526ad859787ca44cc204689956c19a41fd20f0d021682bd428a924ad85c58112c172e0b1b07938169c2ed204dd05d1815c40af92b2d8d098e8b2665b0f63029582b9c17ce0b1b05cd83f9c1dae3521032b83eac0ba6058b1fd88184a745b2c2d025182d8c1ece0f1b07734b0b63f7e14489a16c15fc0cd230b91ce683fa4157e3fcd85d881a346f9b052b02b1813ac6b9a33cd9dd889ac41f921257026d4d7362b1205290a2b4e73609760ebb058d81a6c09b6049b0ac489ac408e21757079f4cb365b8211510ac48d5340a360bf3058d87702519b2d4d025d83aec1636069b026d82b9c09360b630ac489a34177a0f7096a6cd9346a9b066902958993416c6204d07d5879640cb239f49b26ca1344c9b0ae702f382f9c1636069b05cd8146c1e7605db0ac489fd2509b06690b0182d8a409b218d03344fe360cd2052b1cba856240a36049b058d81a6c1e8e0ae7075d82f5c16c63e8d07d5886361f4639f49f46c19a40a560f231ac049a367dea05cd026682ad4461a0b6302bf8c2e40cd20ba307f4812ec52ea0b1b17d08112c09b60b6702788180c7841230d87b182b9c0bce0be7058d81a6c173604bb07938169c1fce043705938125c0cae064b022583c4c701a0be310ba819ca701b0f631ffa83f8c62ea06729ffac3d8c0c260ed316fa49fd6080206690f7789ac409e2273107f44b7d60cd229f505d18e7d67e720fe894fac3ef45cc21215026e4fbd659ea066907f289ae47e720fe9025d82c6c15ce3b74967ac10041ec604130340811041fca26b903348add444e20fe91dbac5ca446a12b7585738c144294d2375830082d741eba061d0d13495d61fe6044a9cbac3f944569297587f288d4262eb0fe51998485d608020f630796812b40b39267587b18138c0c260b1305d1811f40a260aed07e5812ca70eb06690e0386e240cb21abe9fdaccee44d612fb599dc891c26f6b060108a38c6d43ac12bb5856082cc2676b0401033483d8c0a820f5102688184c7b020b7098dac2b2415ee0bb70227818940a4a0f850222892d41e8122b5913888ee2796b3a0103094b2d6288210c10913492d60c0204e302fc83c840a26194107544bcd60c0204e3077b82fdc1e6e05b702c783adc1ede3d390292494d61d860f7e9c9ac2b0c7f412935979283e0c1f7e043f08c08e0d40cd232351b4083fa2646b0fb11d7889ac2786b05ed05a04b0d60c02190102b4490d60c8605de9c1ac19a416d2061913b2810d4156a0f3516e083bfc16be107f031f811fc16fe05df07ff83d34472a0b9f075f812fc0bfe0acb07fa8de541d96058902b48138c16560ac91daa816a41eee0f37077b819bc0ade041f1d728d39276ab060107a68138c0a5a1847077b817dc17ee0ff7079b82adc0b6e0bb707bb83d3c0c5e0eb707b782d3c17520513031582f541faa065507b0815141e820aa50590819926f2b056907a682cac089a064d0f0b48e56173e056907a68138c5d2a0ebf025f817fc1fea0589114a4ba561d7e05ff07a6812fc1fea05891c8a48a566e2a04190c238152441ca05a9079b813dc0ade0ab705e78b4526e2b04e3077b82fdc1e6e05b702e783dbc5a2b0b5507fc818ac0a253915830083d3409c627e503168611c1dee05f705fb83cdc156e05b702e7818bc1d6e0f6f05aa83fe417f2051307a083d24168a0fd493f2c2b240c0204e302d483ddc09ee0f37055b82cdc0ade352905e782d541ff20bf9028982d141e813ae5827182cac0ade041f0289810ac08d534e59a94810640a26046b07998bce241cb0f7702e7816a41daa055493b2c180c474a069b024d814ec1e760b7b027d83bec0b0e0fc705938159c0c2e04d705e28171468ca054b0334812641e460b23119c4d1960cd20f6302958114c0c262101030281414163604bb02fd83dac093214ae91d2c2b1c08ae0bd703258152c714a21a5058d89292434b0f63029582bec42020bc502298d2941e560feb05f58783c540134a58822814aa494b0fe70b744e2960a560bf3077a864241f553f259e10813c25e4b040107b18d4940872063905ef83f7c1d8a2f791e424d496630a0bc908c083efc0cd236850261810d41e6a0b5f083f83afc0c7e0b7f02ff83ffc173e0eff023f897140c46042307e18a01416c61449058d82e5c0c9633c107eb8116c17761c9092e2c16247b0a0f7f05648dd14308e05a9027b82adc0c1e2f450334815a45b822351025f83fa40b3204191fa28c48409fd3f4582588c6025e8b061916a24dd161dee0bf7079b816dc1eee0eb70fb882ea25a8b056907a682cac0b520f77027b83cdc156e0ef7020f811bc0832044d18228cca408c6046b1b9c82b2c1546066d03414c11615622d79032589ac409b605db058d82e6c1dae0be71f844f616730a0b1b07f38b5e45e093985857382e5c6e09318588c089a146d0a0ab502ef4da164cf236049342c14ac09560eab026f82ad456093c85829582bec1df60b1b034d8179c08ae0b631b988152a5e0b27051b82cc81416c52705857386adc74092b0587b18401c1e8e0ac7076382c6c0d360b9b07f3841dc1df606571b008184a6c0b1409160282d8a740b0f631cbc88c82640b052b02a583dac61412c058295857fc4a722c790a244a01608020f63029582b9c1dce05e705f38502437a20b1b078d81a6c17360f35029a84ffc1ef60467076b810ec0cce0efb032b82b8c08060fab03258152c0b160b93022983e4c1d8a05030242814040c112f79857d83bec1636069b076b8179c08ae3d799f848192a5af3) (ReplayFast.packedGroup 6 0x280b07a683e2c0cc615a307a98157c097e061516318d02c0b1e0f8f0d5183cdc0b6e0fed059b82ebc17fa23749a05c781c157e332d08fd4a02e40160f9f08834802e0abe3bec9ff9c2f2416a206030c1383fcc7be611fb0a038179a7be70f4d1219867ec6cb925f398c18157c76e6235d02958684c15ce0be7058d82e6c1dae065707d58bb4c1e9a05df05a8890cc216e365d156981854157e04bf02c5895d276e70fc31eb982c8c0a462b2c9eb9c2b9c163604bb07f383b5c086e066907b1814ac58e60fab10268c2e41fd22993030983c4c370d2c7382f98685a68e7055f1b698efb4157a20211f6983e0c57660ee105a8890d442852bb39b998bccc7e660edf07af8b18c0cda055d030081874083a16c10c0a814940a16058f05c783cdc156e0b370257819dc0b5e0eef07a082b7429ba0b529f99c90cc6cb92f3391d687d926e6704010334845447b3a2dc105cb83e5c0aae0b1b078d8116c0bf60fe7030382f6c58660bd102e082dc408e20fb107928a9841fd12c338d54868642da92433830083d3409c6052d0c2383bdc0bee0bf7179a8e8741e6e0ab702db8163c0d1e0eb707b786c9c0c4a04e1079983d127da7250314764bb4e4a6a05de9b69c864c16a225351c694ab4e1eee0af7079b82edc166e056f022786c9a71a70f4d07b18a14c162615a302698e94c0a5a0415055f82db4216e0471027b88a743f0a0ab70344817e41636067702508136c1da20b709d29c3d346cba2b1d0c2382f641fb2061d077b84c8c5869285393c98138c6cba2b1d0c23810743381279387a68138c0a5a11370289813fc083a066d135681572732718551c614a64e171a2e6098c9c18d415a9219383018fd8c1dc21227059b812dc1d6e0fb7079b82adc0b6e0477029783abc1d9e0fef05578187c09de05df07a1819a41e9a0b2b027f8c2e40cda3ce1056e8af8c1fd204bb0b6b82c6c097e04db05cb818544d6204f11c6182ac408e20ed1033582afc08d60b4d027182f0c389a04bd05858142c48c12be3829582cac17460fb107b88136c17b60b1b022d83eec1e4e05a707f3865540aae315d026e819ac1ed62d610a4c816fc08d63829055f82c2c0d0a26749fb1c3d0c54c60b97022b8195c0aae0b1b034d82e6c08b6051b025d8159c17ce0bdb0c6a82d0c0cd230b90ac48bee41fd12a6398318177c617223bd1c614b18e0a5e0f2f079b811dc166e3dec9831c177c09fe066d07a6814ac617236231ee0815744e8638c307958107443460415030a8d0b4519921a383348c28c1fd204bb075d82c6c0d3604db024d856242eae26b1025f82ac437ea15029851c138c0a560fb105d182d8c1ed637cd1c148112c495a050d07868568c16160abf02df82c4c0d0a152d08cb8144a6c470669029783cbc1e6e0477059b815bc0c9e1b27055f88f0c0a4a06251af689ee41d7e04b51fc68970c739a3fcd07f448f0e1e9a061514668d0b44b870669156183fa409760ebb058d81a6c09b6049b0ac48d5225587052b05d881a343cb235cd07d583e8c679938c38334851545b060b1b0345812ec308a19f893a1c19a415ce0be7058d82e6c097605db07f483ec42cf9394385598b2d444863a4290a1c87b460f20b1b07f3888a436fd3a4382ef8157c1db23bec9121c2f24726a22dc9621c176416c633b5102183c8c0b4612be9021c2e8c0cd2055f07f44de0e0cd22efd02e682f34530605e905f48f5725b07052b025183eac356e0b6694c1c157c7d0531839ed687f2c16c53e8394818d20c1ec633b9028d83e6c1636045b05cb8145c7969348387b18c20c172e34fd022b4c20e1ec6064b168182d8c15ce05e7058d81a6c1fce0b2716908184a5a072721167e83d8a4a0711510df88867252073bfd1cbc82d8c1ec6280302a58192c1f26045d029382c9c1636069b028d83b6c177a3fb49401c1004172e0457058d81a6c0a360b271d7e4eff67bfa0b97058d8146c67713dfd87b18152c0c960f9319dc8146c163605270573881725dfb066902958170c45f93afd87ce811740b5a3c34917ec3efc1fca3f7c967ec3f9c290134fd858d81a6c1fce0b271ede8184a41fb19811fce4fdf6777a059f02af8a9f44afa0b97032b82c6c173615ff1e90860424afb0f6302a58192c56820bd3147686fc41de60bf3104e82d8a54fb0f630295813643aa21915075d82eec0bd60bd3034d8116c272a061707eb879240a953bbd83018baf40abe2dbc91dec13ac0a553dbd877683e725b7b05d90aff814ac1ed6054b02ab8116c17b6355c975ec19a40a56213d05cb83e5c0cae0b1b078d82e6c09760ed7021b83d9c17ce0fab129e8b4f4667a0b630251813a47a41333d8200819a4309e1d50969ec19a41ed204a2929ecc4f4159a335d0a1d4c4f666ba0b62909ec192c67ba05d915a08d0f41fce0617058d81a6c1e8e0bd713804d0f62dd20669076b83f5c1636045b05b382b9c177604a307b48867451d933dd8200819a40a5604d10568813a40d160fab076b8175c16360f1b05b382e9c65ba275d095f4cb763e2a04a2916ecc274288213c10c234d376404233b9183c82c6c09760fe709f48bed25ebb2dc10bd48cee24ebb048b0776819f256bb168102b44cd760b461c1291aec17cc304d3d5d9d788d5725abb3021149a4d5760802066907a88134416e1315d878683e2416b13e5d87be85ba25cbb0f7d1df64d9766f6a2b1d085b81874083a0f77057b84f1c1e6e0bb702478113c1e8a0624902ec65fc16c53f9d83008d7b4089e0bb7057b811a41f5206890d8b4f6760a960ef302a58192c17e6068b024584afa433b06690eca83d8c5af20f2302a58192c2fc61540914ec18041eee0af7079b82edc166e0b2f0fc64c276763a0f4c904ec3d8c0a560613095f8b1e41fcd3b1d87da8dee2563b3a1d0c23844dc216e0f77027b82bdc1e6e0ab705db82cdc1e1e044f05978d7b460393a1d877b82fdc37ea0f3702db82c3c0b1e052f075b83dbc603b05250312815744f720b6d07b68101277db22ed03218c2e463da21ec9ef6c15bc0c9e35ed83008138c0c4a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xfff1f25810d41f6a0bb502da8177c1d7e05bf076c8fdac41d70f7d1fc64fdae0c862e5d07b1814ac5e560f2b057a8f6ac2b4604d305698174c42d604fd02f985c5a42d70669077e8c2e45dda15891a148e1ac163604bb05c383fa41e1a0f8918c94e1ae0802052b05ad8136c090e0b9702788e0a41662056b05e083f041f293dab833483d8c09260f1302c98148c1dfa30b91776856247e560fe9025d82c6c16b604db02038121c1e8e04f107ca810b408120b0d082c4fcae1e1a3bb09795cf4ac09fa30b911958568c15e617869195c9e046a553d2b877e8c2e47325352b8334814ac09760ed7021b851241fd2299307d54d8ae17fe059f057f83efc6856043f1e15c3dfc15fa3bca9a15c15fc1e9a043f07bf82dfc0bfe0fff1f658150c1f6a05de9de5c15fc66960f7e99e5c150c0bbd23cb9f6583b841efe0afd19a58110c6d62055f02ec8d3727d9705d9077e83dfc5696334b07c18110c0abe05df12658c7845eb924cb87a6812fc0c2a3f4b05598d3727e971bf50c238ad74226e20fd07bb4ad2e0a86334b9bc183acc1766131707f38185c1636069b057383aec58853e4b858e83df46c97394302ec8d1cc1dba25f307c18ffcc5e160ee1091381144166e0eb707db83cdc0b6e047705778187c09de055f02ef8138c0a560b2b03218efb43ace0f7307f982bcc0be604bf0ad183d4c0a2616c105b682d4c0996046b077583eac1dae0b1b026d82d9c7e492f0b93858157c3acd270b87f982bcc0be6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4c507da82ed40b6a2b9b11f582c740bbe0ebf1fb5816fa58b737eb059f4d16e173e0fff023f83bfc0c7e0b7f1bf582d7c0bfe0b3f1f2588f2a5737047f16cd82e7c1dfe219a96cdc2e7c1ffe0b5f02ff83bfc16fe209a90cdc3f945a360b3f07708a4d422220fe7030b8145c4ac20b1b034d8116c09b60ebb07cd8e1d2413704c507f28b46c0afe334b1e158d92c16a2043515f58177a5a370669029589fac0b860fbf021f815fc17fe055f02cf82cfc17ca2feb0ea8812ec1d760bbb058d81a6c08b60b97030b83f5c34063e5c97f5c3df46fd718fd16ae49fae098a0b5f19f54afae1fca20ea99f5c3f947bd523eb99e583dfa7bd7362b058e82ffc1e9a043f02bf83efc0abe0aff02cf82dfc0bfe) (ReplayFast.packedGroup 0 0x7f283bf40bb2118102cf82ffc087e0fbf02af815fc68b60435031f83d3458b6)))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 32 ||| neg 39 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107 ||| pos 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 32 ||| neg 39 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107 ||| pos 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed34Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 32 ||| neg 39 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107 ||| pos 124)) (b8 : f 8 = true) (b32 : f 32 = true) (b39 : f 39 = true) (b43 : f 43 = false) (b46 : f 46 = true) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b60 : f 60 = false) (b64 : f 64 = false) (b72 : f 72 = false) (b106 : f 106 = true) (b107 : f 107 = true) (b124 : f 124 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 65, 79, 86, 93, 97, 106, 113, 120, 128, 144, 213, 215, 248] := by
    by_contra hno
    have : (neg 8 ||| neg 32 ||| neg 39 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107 ||| pos 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 65 ||| 2 ^ 79 ||| 2 ^ 86 ||| 2 ^ 93 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 120 ||| 2 ^ 128 ||| 2 ^ 144 ||| 2 ^ 213 ||| 2 ^ 215 ||| 2 ^ 248).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h93 : (2 ^ 93 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h144 : (2 ^ 144 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h248 : (2 ^ 248 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h65, h79, h86, h93, h97, h106, h113, h120, h128, h144, h213, h215, h248]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 93/2=46 by decide, show 93%2=1 by decide] at ek; simp [b46] at ek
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
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b46 : CertH5.Sinz.extAssign p w 46 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (46 : Nat) = CertH5.slot 45 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (45, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 45 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 :=
  (Packed34Bank.R0.main (Packed34Bank.R1.main Packed34Bank.L0Proof Packed34Bank.L1Proof) Packed34Bank.L2Proof)
