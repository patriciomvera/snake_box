import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
  (∀ z ∈ ([(31,false,true),(51,false,false),(59,false,true),(59,true,false),(37,true,false),(55,true,true),(15,true,false),(7,true,true),(38,true,true),(44,true,false),(21,true,true),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(31,false,false),(51,false,false),(59,false,true),(59,true,false),(37,true,false),(55,true,true),(15,true,false),(7,true,true),(38,true,true),(44,true,false),(21,true,true),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  (∀ z ∈ ([(3,true,true),(31,false,true),(51,false,false),(59,false,true),(59,true,false),(37,true,false),(55,true,true),(15,true,false),(7,true,true),(38,true,true),(44,true,false),(21,true,true),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(3,true,false),(31,false,true),(51,false,false),(59,false,true),(59,true,false),(37,true,false),(55,true,true),(15,true,false),(7,true,true),(38,true,true),(44,true,false),(21,true,true),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed33Bank.R0.H1 := by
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

end Packed33Bank.R1

namespace Packed33Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 1275109379) (.fork (leaf 2348851203) (leaf 1275125763)))) (.fork (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891))) (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139))))) (.fork (.fork (.fork (leaf 9060786307) (leaf 9329221763)) (.fork (leaf 10939834499) (.fork (leaf 9329238147) (leaf 9866109059)))) (.fork (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 9866141827))) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187)))))) (.fork (.fork (.fork (.fork (leaf 13087432835) (leaf 955748349207967563039883952259)) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 20341569134595)))) (.fork (.fork (leaf 37934023614467) (.fork (leaf 81922811273347) (leaf 90718904295555))) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))))) (.fork (.fork (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163))) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 12644987756547)))) (.fork (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 21441483431939))) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 83022725570691))))))) (.fork (.fork (.fork (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051)))) (.fork (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 13745036271623))) (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 22541666164743))))) (.fork (.fork (.fork (leaf 40133852209159) (.fork (leaf 13745036271621) (leaf 22541129293829))) (.fork (leaf 40133315338245) (.fork (leaf 22541666164741) (leaf 40133852209157)))) (.fork (.fork (leaf 22541666230281) (.fork (leaf 40133852274697) (leaf 40134926016521))) (.fork (leaf 79791760605869319544422404) (.fork (leaf 92919001325703) (leaf 110511187370119)))))) (.fork (.fork (.fork (.fork (leaf 110512261111943) (leaf 92919001325701)) (.fork (leaf 110511187370117) (.fork (leaf 110512261111941) (leaf 110512261177481)))) (.fork (.fork (leaf 110512261243017) (.fork (leaf 118482109704489460334379140) (leaf 1138699))) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 41233498071043))))) (.fork (.fork (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587))) (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 24740152582149)))) (.fork (.fork (leaf 24740957921293) (.fork (leaf 86321394720901) (leaf 112710479093893))) (.fork (leaf 119690002524450360552145028) (.fork (leaf 1171471) (leaf 17043571204103)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863553039)))) (.fork (.fork (leaf 96217938911367) (.fork (leaf 120295719821861886777966726) (leaf 1187857))) (.fork (leaf 9346855575561) (.fork (leaf 44531361898505) (leaf 44531361882121))))) (.fork (.fork (.fork (leaf 82209907429036952849072140) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528))) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499)))) (.fork (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731))) (.fork (leaf 85222285795459) (.fork (leaf 1220629) (leaf 46731190542357)))))) (.fork (.fork (.fork (.fork (leaf 46732801155093) (leaf 46731190509573)) (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 83417800140907063963435012)))) (.fork (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317))) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053))))) (.fork (.fork (.fork (leaf 99516339626117) (.fork (leaf 117108525670533) (leaf 122109329903209914249134212))) (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 30238650343447)))) (.fork (.fork (leaf 47830836387863) (.fork (leaf 47832447000599) (leaf 47832447049751))) (.fork (leaf 47832446984199) (.fork (leaf 87421443301511) (leaf 100615985504407))))))) (.fork (.fork (.fork (.fork (.fork (leaf 118208171548823) (leaf 100615582834823)) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 122713866609000723063652486)))) (.fork (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 31337759301641))) (.fork (leaf 84628054252200188107210772) (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548))))) (.fork (.fork (.fork (leaf 123318403422878472489566344) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))) (.fork (leaf 26) (.fork (leaf 154) (leaf 1946378259)))) (.fork (.fork (leaf 2080595987) (.fork (leaf 1812094987) (leaf 3959644179))) (.fork (leaf 3959644171) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)))))) (.fork (.fork (.fork (.fork (leaf 10537361547) (leaf 12550643867)) (.fork (leaf 10671579283) (.fork (leaf 10671579275) (leaf 12550660251)))) (.fork (.fork (leaf 10403078283) (.fork (leaf 12550627475) (leaf 14698111123))) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 14698373275))))) (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125))) (.fork (leaf 51129237069837) (.fork (leaf 85837127663781805736230924) (leaf 88521223397525)))) (.fork (.fork (leaf 121506840682651) (.fork (leaf 86322065875085) (leaf 103914386186389))) (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 121506572230797))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)) (.fork (leaf 1302559) (.fork (leaf 86441664369572614550765582) (leaf 88521357615255)))) (.fork (.fork (leaf 122606352326811) (.fork (leaf 87421577519247) (leaf 105014032031895))) (.fork (leaf 122606218076311) (.fork (leaf 122606218076303) (leaf 122608365592731))))) (.fork (.fork (.fork (leaf 125132013540254747425161358) (leaf 106113677910169)) (.fork (leaf 106113677910161) (.fork (leaf 123708011454623) (leaf 106113677893785)))) (.fork (.fork (leaf 106113677893777) (.fork (leaf 123708011454621) (leaf 123708011454617))) (.fork (leaf 123708011454609) (.fork (leaf 125736550106432867944038544) (leaf 1335331)))))) (.fork (.fork (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563)))) (.fork (.fork (leaf 124805778268291) (.fork (leaf 124806583574659) (leaf 1351717))) (.fork (leaf 55528894308389) (.fork (leaf 29140078338053) (leaf 55528894341157))))) (.fork (.fork (.fork (leaf 55528894275589) (.fork (leaf 99517413531813) (leaf 99517145063557))) (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 125905692565637)))) (.fork (.fork (leaf 125906229436549) (.fork (leaf 126945623585576176900653188) (leaf 1368103))) (.fork (leaf 30239724199943) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134))))))) (.fork (.fork (.fork (.fork (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719)))) (.fork (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 127005875364007))) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 89464347826477860678582308))))) (.fork (.fork (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896))) (.fork (leaf 128154696997156145060937864) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)))) (.fork (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786))) (.fork (leaf 1417261) (.fork (leaf 59926403964965) (leaf 33538124898317)))))) (.fork (.fork (.fork (.fork (leaf 59927477723179) (leaf 59926403964941)) (.fork (leaf 59927477723149) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)))) (.fork (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 103915460059301))) (.fork (leaf 95119232770189) (.fork (leaf 129363770354696766184784012) (leaf 1433647))))) (.fork (.fork (.fork (leaf 34637770743823) (.fork (leaf 61027123585067) (leaf 61026049810447))) (.fork (leaf 61027123585039) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)))) (.fork (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)) (.fork (leaf 129968307114531869905174670) (.fork (leaf 1450033) (leaf 62126769446959)))) (.fork (.fork (leaf 62126769446957) (.fork (leaf 62126769446953) (leaf 62126769446929))) (.fork (leaf 106114751783081) (.fork (leaf 106114751766697) (leaf 106114751733905))))) (.fork (.fork (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242))) (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 93089501971846011145191444)))) (.fork (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420))) (.fork (leaf 93091568025198314593222676) (.fork (leaf 103915996995749) (leaf 134702859460787)))))) (.fork (.fork (.fork (.fork (leaf 99517816152213) (leaf 134702322573477)) (.fork (leaf 134702859460773) (.fork (leaf 134702859460757) (leaf 134702322458773)))) (.fork (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140))) (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195880447467618452) (leaf 1499191))))) (.fork (.fork (.fork (leaf 65425170161715) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855638))) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)))) (.fork (.fork (leaf 135802505322675) (.fork (leaf 135801968418983) (leaf 135802505322663))) (.fork (leaf 135802505322647) (.fork (leaf 135801968320663) (leaf 132384387839312852956790934))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132386453901671256282251430) (leaf 132386453874649108426571926)) (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558581)))) (.fork (.fork (leaf 35737953558553) (.fork (leaf 35737953542169) (leaf 35737953443865))) (.fork (leaf 106115288719513) (.fork (leaf 106115288703129) (leaf 106115288604825))))) (.fork (.fork (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963))) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019)))) (.fork (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971))) (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645)))))) (.fork (.fork (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901)))) (.fork (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885))) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861))))) (.fork (.fork (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759))) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207)))) (.fork (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 106115691372719))) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 134804600693310393056346270) (.fork (leaf 64) (leaf 4362592317)))) (.fork (.fork (leaf 4362592313) (.fork (leaf 8657575999) (leaf 4362575929))) (.fork (leaf 8657575997) (.fork (leaf 8657575993) (leaf 8657575985))))) (.fork (.fork (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)) (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953575585)))) (.fork (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 12953559201))) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289)))))) (.fork (.fork (.fork (.fork (leaf 12953460897) (leaf 17248559281)) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)))) (.fork (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083))))) (.fork (.fork (.fork (leaf 124808194449539) (.fork (leaf 1613893) (leaf 55531042054213))) (.fork (leaf 97926681079912863791333380) (.fork (leaf 97926681115943859833552900) (leaf 117111747322053)))) (.fork (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125907571875973))) (.fork (leaf 125908377247941) (.fork (leaf 117111747289221) (leaf 136617030286623793684693124))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136617030286625992707948676) (leaf 1630279)) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863)))) (.fork (.fork (leaf 56630687899719) (.fork (leaf 56630687948871) (leaf 47834057990151))) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 127008023044231))))) (.fork (.fork (.fork (leaf 137221566992417901034094726) (.fork (leaf 1646665) (leaf 40136939708425))) (.fork (leaf 57729259986953) (.fork (leaf 57729259970569) (leaf 57730333745161)))) (.fork (.fork (leaf 99135754527527676485877828) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672))) (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)))))) (.fork (.fork (.fork (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722)) (.fork (leaf 138430640403999518663131274) (.fork (leaf 121510062301381) (leaf 130306155323589)))) (.fork (.fork (leaf 114912724033677) (.fork (leaf 130306960662733) (leaf 121510062301325))) (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500))))) (.fork (.fork (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109791426989293708) (leaf 100949364644900102929465414))) (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590)))) (.fork (.fork (leaf 1712209) (.fork (leaf 62127843434569) (leaf 62127843434513))) (.fork (leaf 62127843385361) (.fork (leaf 123709085556937) (leaf 123709085556881)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 140244250453817950360633488)) (.fork (leaf 102158438020456222074355730) (.fork (leaf 140848787191137255437123730) (leaf 140848787191138354948751506)))) (.fork (.fork (leaf 1744981) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356))) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908))))) (.fork (.fork (.fork (leaf 102762974726248130400518164) (.fork (leaf 134705007206597) (leaf 121510330671253))) (.fork (leaf 134705007206549) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)))) (.fork (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940))) (.fork (leaf 1761367) (.fork (leaf 103366625961301253300994070) (leaf 103367511405016791359471638)))))) (.fork (.fork (.fork (.fork (leaf 103367511432038939215052822) (leaf 122609976631495)) (.fork (leaf 135804653068499) (.fork (leaf 135804653068487) (leaf 122609976533143)))) (.fork (.fork (leaf 135804653068439) (.fork (leaf 135804116066455) (leaf 142057860602721072089546950))) (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414))))) (.fork (.fork (.fork (leaf 1777753) (.fork (leaf 48934106603593) (leaf 48934106603545))) (.fork (leaf 48934106505241) (.fork (leaf 48933972287513) (leaf 136904298930391)))) (.fork (.fork (leaf 136903762043081) (.fork (leaf 136904298930389) (leaf 123709622493337))) (.fork (leaf 136903762026697) (.fork (leaf 136904298930377) (leaf 123709622395033))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136904298930329) (leaf 136903761928345)) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 1810525)))) (.fork (.fork (leaf 68725718556701) (.fork (leaf 105180088500219139439820828) (leaf 105181121531399715726917660))) (.fork (leaf 123709890928845) (.fork (leaf 139103322218709) (leaf 123709890928797))))) (.fork (.fork (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653))) (.fork (leaf 121510330736797) (.fork (leaf 143871470688569400049107100) (leaf 1826911)))) (.fork (.fork (leaf 52232641437727) (.fork (leaf 69825364418591) (leaf 69825364353055))) (.fork (leaf 105785658228184424664186910) (.fork (leaf 140202833862871) (leaf 123710025162911)))))) (.fork (.fork (.fork (.fork (leaf 140202833862815) (leaf 144476007394360208863641758)) (.fork (leaf 123710025212113) (.fork (leaf 123710025179345) (leaf 123709890961569)))) (.fork (.fork (leaf 123709622460577) (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512))) (.fork (leaf 145080544100153216969932960) (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968))))) (.fork (.fork (.fork (leaf 145080544100152117189804192) (.fork (leaf 98) (leaf 226))) (.fork (leaf 6913040483) (.fork (leaf 7718346851) (leaf 6778806307)))) (.fork (.fork (leaf 7718363235) (.fork (leaf 7181459523) (leaf 7181459491))) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 876496006111077417330701516834))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15504023779) (leaf 15772459235)) (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 15772475619)))) (.fork (.fork (leaf 16309379299) (.fork (leaf 15772442819) (leaf 15772442787))) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954))))) (.fork (.fork (.fork (leaf 1876069) (leaf 59930430972003)) (.fork (leaf 64328477483107) (.fork (leaf 57731139264549) (leaf 64328745918563)))) (.fork (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031237))) (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 134706081079523)))))) (.fork (.fork (.fork (.fork (leaf 130307497681093) (leaf 134705544192197)) (.fork (leaf 134705544192165) (.fork (leaf 125909316706469) (leaf 146289027247455171178430628)))) (.fork (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 57731273482311))) (.fork (leaf 57731273482279) (.fork (leaf 61029808365607) (leaf 65427854876743))))) (.fork (.fork (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510))) (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 131407143526567)))) (.fork (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631))) (.fork (leaf 146893563953245979992965286) (.fork (leaf 62129454243913) (leaf 62129454243881))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129454227529) (leaf 62129454227497)) (.fork (leaf 62129453998121) (.fork (leaf 108807751456828358694338600) (leaf 1925227)))) (.fork (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567755))) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715))))) (.fork (.fork (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68727060930661))) (.fork (leaf 62129722662957) (.fork (leaf 68727060930605) (leaf 139104127590605)))) (.fork (.fork (leaf 139104127590573) (.fork (leaf 139104127393965) (leaf 148707174052606756505026732))) (.fork (leaf 1957999) (.fork (leaf 69826572574823) (leaf 62129856897103)))))) (.fork (.fork (.fork (.fork (leaf 62129856897071) (leaf 69826572574799)) (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 140203773452463)))) (.fork (.fork (leaf 149311710749391465442230478) (.fork (leaf 149311194236051052899713198) (leaf 149311710749391465442033838))) (.fork (leaf 1974385) (.fork (leaf 62129856946281) (leaf 70926084202605))))) (.fork (.fork (.fork (leaf 62129856913489) (.fork (leaf 70926084186217) (leaf 111225344864161882050265136))) (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)))) (.fork (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138005287166179) (leaf 138005018599635)) (.fork (leaf 2007157) (.fork (leaf 68727329300565) (leaf 68727329300533)))) (.fork (.fork (leaf 68727329169461) (.fork (leaf 64328208916533) (leaf 112434676557187077582389332))) (.fork (leaf 112434676557187077582389300) (.fork (leaf 139104933028069) (leaf 139104933028053))))) (.fork (.fork (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641205941))) (.fork (leaf 136905641074869) (.fork (leaf 139104664330421) (leaf 151125025714356761367576756)))) (.fork (.fork (leaf 2023543) (.fork (leaf 69826975162455) (leaf 69826975162423))) (.fork (leaf 69826975031351) (.fork (leaf 65427854778423) (leaf 113039213253971786519593046)))))) (.fork (.fork (.fork (.fork (leaf 140204444672231) (leaf 140204444672215)) (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055)))) (.fork (.fork (leaf 136905775308983) (.fork (leaf 140204310323415) (leaf 151729562420147570182111414))) (.fork (leaf 136905775554777) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992))))) (.fork (.fork (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122))) (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615731)))) (.fork (.fork (leaf 8255332459) (.fork (leaf 8255332411) (leaf 8255266875))) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599019))))))) (.fork (.fork (.fork (.fork (.fork (leaf 17114816755) (leaf 17114816747)) (.fork (leaf 17114816699) (.fork (leaf 16846315755) (leaf 16846315739)))) (.fork (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171))) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845))))) (.fork (.fork (.fork (leaf 68727732019293) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805))) (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067049149)))) (.fork (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007))) (.fork (leaf 69827243728991) (.fork (leaf 69827243663455) (leaf 69827243532351)))))) (.fork (.fork (.fork (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)) (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824415)))) (.fork (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473))) (.fork (leaf 70927023743041) (.fork (leaf 70926889525313) (leaf 141304358969537))))) (.fork (.fork (.fork (leaf 141304358772929) (.fork (leaf 141304224751809) (leaf 141304224555201))) (.fork (leaf 141303956119745) (.fork (leaf 4210947) (leaf 4235779)))) (.fork (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483))) (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4227337) (.fork (leaf 4276489) (leaf 4227345)))) (.fork (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265))) (.fork (leaf 4342033) (.fork (leaf 4227349) (leaf 4227353))))) (.fork (.fork (.fork (leaf 4260121) (leaf 4276505)) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891)))) (.fork (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4227357))) (.fork (leaf 4243741) (.fork (leaf 4325661) (leaf 4210975)))))) (.fork (.fork (.fork (.fork (leaf 4260127) (leaf 4325663)) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4276519)))) (.fork (.fork (leaf 4260137) (.fork (leaf 4210987) (leaf 4292907))) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4309293))))) (.fork (.fork (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4309295))) (.fork (leaf 4358447) (.fork (leaf 4276531) (leaf 4325683)))) (.fork (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4276533))) (.fork (leaf 4358453) (.fork (leaf 4210999) (leaf 4260151))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276535) (leaf 4358455)) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929)))) (.fork (.fork (leaf 4325697) (.fork (leaf 4227397) (leaf 4243781))) (.fork (leaf 4227401) (.fork (leaf 4276553) (leaf 4211019))))) (.fork (.fork (.fork (leaf 4243787) (.fork (leaf 4292939) (leaf 4309323))) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4342095)))) (.fork (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797))) (.fork (leaf 4342101) (.fork (leaf 4211031) (leaf 4260183)))))) (.fork (.fork (.fork (.fork (leaf 4342103) (leaf 4227421)) (.fork (leaf 4243805) (.fork (leaf 4292957) (leaf 4211039)))) (.fork (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4211047))))) (.fork (.fork (.fork (leaf 4260199) (.fork (leaf 4227433) (leaf 4276585))) (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977)))) (.fork (.fork (leaf 4358513) (.fork (leaf 4227445) (leaf 4243829))) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4211067)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243835) (leaf 4292987)) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453)))) (.fork (.fork (leaf 4243837) (.fork (leaf 4211071) (leaf 4260223))) (.fork (leaf 4292991) (.fork (leaf 4407683) (leaf 4432411))))) (.fork (.fork (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219))) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727)))) (.fork (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4440453))) (.fork (leaf 4407687) (.fork (leaf 4473225) (leaf 4424077)))))) (.fork (.fork (.fork (.fork (leaf 4456847) (leaf 4489615)) (.fork (leaf 4424081) (.fork (leaf 4489617) (leaf 4506001)))) (.fork (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4473237))) (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4473239))))) (.fork (.fork (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707)))) (.fork (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))) (.fork (leaf 4538779) (.fork (leaf 4440477) (leaf 4489629))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456863) (leaf 4489631)) (.fork (leaf 4489633) (.fork (leaf 4424101) (leaf 4440485)))) (.fork (.fork (leaf 4473253) (.fork (leaf 4407719) (leaf 4456871))) (.fork (leaf 4473255) (.fork (leaf 4424105) (leaf 4456873))))) (.fork (.fork (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177))) (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027)))) (.fork (.fork (leaf 4489645) (.fork (leaf 4407727) (leaf 4456879))) (.fork (leaf 4489647) (.fork (leaf 4407731) (leaf 4473267)))))) (.fork (.fork (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271)))) (.fork (.fork (leaf 4424125) (.fork (leaf 4440509) (leaf 4489661))) (.fork (leaf 4555197) (.fork (leaf 4407743) (leaf 4456895))))) (.fork (.fork (.fork (leaf 4489663) (.fork (leaf 4424129) (leaf 4456897))) (.fork (leaf 4489665) (.fork (leaf 4555201) (leaf 4424133)))) (.fork (.fork (leaf 4440517) (.fork (leaf 4473285) (leaf 4407751))) (.fork (leaf 4456903) (.fork (leaf 4473287) (leaf 4424137))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456905) (leaf 4473289)) (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4489675)))) (.fork (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677))) (.fork (leaf 4424145) (.fork (leaf 4489681) (leaf 4407763))))) (.fork (.fork (.fork (leaf 4473299) (leaf 4440533)) (.fork (leaf 4473301) (.fork (leaf 4407767) (leaf 4456919)))) (.fork (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4489693))) (.fork (leaf 4538845) (.fork (leaf 4407775) (leaf 4456927)))))) (.fork (.fork (.fork (.fork (leaf 4489695) (leaf 4522463)) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697)))) (.fork (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4407779))) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235))))) (.fork (.fork (.fork (leaf 4440549) (.fork (leaf 4407783) (leaf 4424173))) (.fork (leaf 4440557) (.fork (leaf 4407791) (leaf 4456943)))) (.fork (.fork (leaf 4489711) (.fork (leaf 4424181) (leaf 4440565))) (.fork (leaf 4473333) (.fork (leaf 4407799) (leaf 4456951))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473335) (leaf 4424185)) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489)))) (.fork (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571))) (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259))))) (.fork (.fork (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4489725))) (.fork (leaf 4407807) (.fork (leaf 4489727) (leaf 1204235)))) (.fork (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040))) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723)))))) (.fork (.fork (.fork (.fork (leaf 1335435) (leaf 11677319179)) (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12214951990)))) (.fork (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747))) (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451))))) (.fork (.fork (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635))) (.fork (leaf 13422911560) (.fork (leaf 13690830859) (leaf 13691347020)))) (.fork (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 14362001419))) (.fork (leaf 14362435670) (.fork (leaf 1794059) (leaf 1794187)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795)))) (.fork (.fork (leaf 1925259) (.fork (leaf 942091) (leaf 1990667))) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 10200743955))))) (.fork (.fork (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315))) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11677319187)))) (.fork (.fork (leaf 11678146606) (.fork (leaf 12080021523) (leaf 12080799796))) (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 483347)))))) (.fork (.fork (.fork (.fork (leaf 1531923) (leaf 1204283)) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459)))) (.fork (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643))) (.fork (leaf 13422977096) (.fork (leaf 13690830867) (leaf 13691412556))))) (.fork (.fork (.fork (leaf 14227767315) (.fork (leaf 14228283476) (leaf 14362001427))) (.fork (leaf 14362501206) (.fork (leaf 1794067) (leaf 1794195)))) (.fork (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563))) (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267))))))) (.fork (.fork (.fork (.fork (.fork (leaf 942099) (leaf 1990675)) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 10200834072)))) (.fork (.fork (leaf 10939990040) (.fork (leaf 95667712540696) (leaf 10201030680))) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688))))) (.fork (.fork (.fork (leaf 109961363914776) (.fork (leaf 112160387203096) (leaf 14698086424))) (.fork (leaf 123155503644696) (.fork (leaf 10201423896) (leaf 15771828248)))) (.fork (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 11677319203))) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868)))))) (.fork (.fork (.fork (.fork (leaf 12214255651) (leaf 483363)) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067)))) (.fork (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659))) (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 13691543628))))) (.fork (.fork (.fork (leaf 14227767331) (.fork (leaf 14362001443) (leaf 14362632278))) (.fork (leaf 1794083) (.fork (leaf 1794211) (leaf 15033172003)))) (.fork (.fork (leaf 15033720928) (.fork (leaf 876579) (leaf 1925155))) (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 942115)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1990691) (leaf 1335411)) (.fork (leaf 1990819) (.fork (leaf 11677425710) (leaf 12550783022)))) (.fork (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806))) (.fork (leaf 112161863598126) (.fork (leaf 116559910174766) (leaf 117659421818926))))) (.fork (.fork (.fork (leaf 14698266670) (leaf 123156980039726)) (.fork (leaf 11677818926) (.fork (leaf 15772008494) (leaf 11677884462)))) (.fork (.fork (leaf 16308879406) (.fork (leaf 100067638165556) (leaf 12080078900))) (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 109963242962996)))))) (.fork (.fork (.fork (.fork (leaf 112162266251316) (leaf 116560312827956)) (.fork (leaf 117659824472116) (.fork (leaf 123157382692916) (leaf 12080537652)))) (.fork (.fork (leaf 12214296630) (.fork (leaf 12214362166) (leaf 13087719478))) (.fork (leaf 109963377180726) (.fork (leaf 112162400469046) (leaf 123157516910646))))) (.fork (.fork (.fork (leaf 12214755382) (.fork (leaf 548923) (leaf 1597499))) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683)))) (.fork (.fork (leaf 13423304776) (.fork (leaf 13690830907) (leaf 13691740236))) (.fork (leaf 14227767355) (.fork (leaf 14228611156) (leaf 14362001467))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794107) (leaf 15033172027)) (.fork (leaf 15033917536) (.fork (leaf 876603) (leaf 1925179)))) (.fork (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 942139))) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843))))) (.fork (.fork (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915))) (.fork (leaf 13691805772) (.fork (leaf 14227767363) (leaf 14362001475)))) (.fork (.fork (leaf 1794115) (.fork (leaf 1794243) (leaf 15033172035))) (.fork (leaf 15033983072) (.fork (leaf 876611) (leaf 1925187)))))) (.fork (.fork (.fork (.fork (leaf 1597547) (leaf 1925315)) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555)))) (.fork (.fork (leaf 1990851) (.fork (leaf 112163608428616) (leaf 116561655005256))) (.fork (leaf 117661166649416) (.fork (leaf 14698479688) (leaf 123158724870216))))) (.fork (.fork (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 13422714952))) (.fork (leaf 16309092424) (.fork (leaf 14698512460) (leaf 123158993305676)))) (.fork (.fork (leaf 13691084876) (.fork (leaf 15772254284) (leaf 13691150412))) (.fork (leaf 16309125196) (.fork (leaf 14698578004) (leaf 123159530176596)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14227955796) (leaf 14228021332)) (.fork (leaf 123159664394326) (.fork (leaf 14362173526) (leaf 14362239062)))) (.fork (.fork (leaf 15034179680) (.fork (leaf 1794155) (leaf 1925339))) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 15033262176))))) (.fork (.fork (.fork (leaf 15772418144) (.fork (leaf 15033327712) (leaf 16309289056))) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 97)))) (.fork (.fork (leaf 469803011) (.fork (leaf 4496334851) (leaf 11545744547843))) (.fork (leaf 20341837570051) (.fork (leaf 20342374440963) (leaf 37934560485379)))))) (.fork (.fork (.fork (.fork (leaf 37935634227203) (leaf 78582687194285503361908741)) (.fork (leaf 77524764762243) (.fork (leaf 108311090339971) (leaf 12645390409731)))) (.fork (.fork (leaf 39033669476355) (.fork (leaf 39034206347267) (leaf 39035280089091))) (.fork (leaf 79187223900077411688054791) (.fork (leaf 78624276406403) (leaf 109410601984131))))) (.fork (.fork (.fork (leaf 92918464454791) (.fork (leaf 92918464454789) (leaf 92919001391241))) (.fork (leaf 15944059559941) (.fork (leaf 24740957888517) (leaf 112711552835717)))) (.fork (.fork (leaf 119691183188135269071143044) (.fork (leaf 25840603750407) (leaf 120295719893919480815894662))) (.fork (leaf 82209907429028706310520840) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752))))))) (.fork (.fork (.fork (.fork (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680)) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 15944596496389)))) (.fork (.fork (leaf 29139004497941) (.fork (leaf 29138736029701) (leaf 46730922074117))) (.fork (leaf 83418980840616371454885892) (.fork (leaf 117110136348821) (leaf 117110136283269))))) (.fork (.fork (.fork (leaf 17044108140551) (.fork (leaf 30238247673863) (leaf 47830433718279))) (.fork (leaf 100615985488007) (.fork (leaf 122712686017380005652349062) (leaf 31337759301653)))) (.fork (.fork (leaf 48929945346069) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664))) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 2080612379)))))) (.fork (.fork (.fork (.fork (leaf 3959660571) (leaf 10537361555)) (.fork (leaf 33537051025421) (.fork (leaf 17044242358287) (leaf 34636696870935)))) (.fork (.fork (leaf 52228882915351) (.fork (leaf 34636696870927) (leaf 52228882915343))) (.fork (leaf 105014032031887) (.fork (leaf 124806046703747) (leaf 29140078370853))))) (.fork (.fork (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597))) (.fork (leaf 55528088969221) (.fork (leaf 95119098552453) (leaf 125905692598437)))) (.fork (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983))) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 88859811120685952419553314) (leaf 89462576903014139050622984)) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 92919941079177)))) (.fork (.fork (leaf 97318121824393) (.fork (leaf 59926403915789) (leaf 129361999467265690067828876))) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220))))) (.fork (.fork (.fork (leaf 29140480991253) (leaf 93091568025198314593337380)) (.fork (leaf 34638307581975) (.fork (leaf 93696104730989123407855654) (leaf 132386453901671256282251414)))) (.fork (.fork (leaf 35737953558569) (.fork (leaf 35737953542185) (leaf 94300641405253634983526424))) (.fork (leaf 136902151184567) (.fork (leaf 136902151184565) (leaf 138001260109979)))))) (.fork (.fork (.fork (.fork (leaf 96114251522628260181950494) (leaf 4362543153)) (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 125908377215173)))) (.fork (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 127008023060679))) (.fork (leaf 137221566956385805480247430) (.fork (leaf 57729259987013) (leaf 57730333745223))))) (.fork (.fork (.fork (leaf 57730333810761) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608))) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 114912455614661)))) (.fork (.fork (leaf 130306155323533) (.fork (leaf 139035177109789777520525452) (leaf 61028197523471))) (.fork (leaf 100948774286038799349235726) (.fork (leaf 46734814781461) (leaf 65427317923927))))))) (.fork (.fork (.fork (.fork (.fork (leaf 48934106488855) (leaf 47834326425623)) (.fork (leaf 103367511432038939215151174) (.fork (leaf 122609976631447) (leaf 103972048137830297584173128)))) (.fork (.fork (leaf 103972048137830297584173080) (.fork (leaf 123709622493385) (leaf 105181121531399715726983244))) (.fork (leaf 139103053717709) (.fork (leaf 69825364418639) (leaf 123710025212065))))) (.fork (.fork (.fork (leaf 7181475939) (.fork (leaf 7181492323) (leaf 6913024035))) (.fork (leaf 7718396003) (.fork (leaf 57731139264581) (leaf 65427989127267)))) (.fork (.fork (leaf 61029808365639) (.fork (leaf 67627146567723) (leaf 62129856946257))) (.fork (leaf 62129722695761) (.fork (leaf 70926084153425) (leaf 111225898279995991999184944)))))) (.fork (.fork (.fork (.fork (leaf 138005018599603) (leaf 139104664461493)) (.fork (leaf 152334099125940578825339096) (.fork (leaf 152333840858011647692439736) (leaf 8389615675)))) (.fork (.fork (leaf 8523833459) (.fork (leaf 8523833451) (leaf 16980598971))) (.fork (leaf 68727732084797) (.fork (leaf 68727732019261) (leaf 69827243663423))))) (.fork (.fork (.fork (leaf 140204578824383) (.fork (leaf 4227333) (leaf 4243717))) (.fork (leaf 4260103) (.fork (leaf 4325657) (leaf 4342047)))) (.fork (.fork (leaf 4227369) (.fork (leaf 4276521) (leaf 4309289))) (.fork (leaf 4309291) (.fork (leaf 4210995) (leaf 4243763)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276537) (leaf 4211007)) (.fork (leaf 4260169) (.fork (leaf 4309321) (leaf 4276563)))) (.fork (.fork (leaf 4227417) (.fork (leaf 4276569) (leaf 4309361))) (.fork (leaf 4358527) (.fork (leaf 4505993) (leaf 4440461))))) (.fork (.fork (.fork (leaf 4489613) (.fork (leaf 4407695) (leaf 4407711))) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4522419)))) (.fork (.fork (leaf 4522431) (.fork (leaf 4522433) (leaf 4506059))) (.fork (leaf 4522451) (.fork (leaf 4424149) (leaf 4506083)))))) (.fork (.fork (.fork (.fork (leaf 12080734260) (leaf 12214255627)) (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 116558433779736)))) (.fork (.fork (leaf 117657945423896) (.fork (leaf 12215148598) (leaf 14228414548))) (.fork (leaf 12550832180) (.fork (leaf 12080472116) (leaf 16308928564))))) (.fork (.fork (.fork (leaf 12550848566) (.fork (leaf 12214689846) (leaf 15772074038))) (.fork (leaf 16308944950) (.fork (leaf 14362828886) (leaf 116561923440716)))) (.fork (.fork (leaf 117661435084876) (.fork (leaf 117661971955796) (leaf 15772319828))) (.fork (leaf 16309190740) (.fork (leaf 15772336214) (leaf 16309207126))))))) (.fork (.fork (.fork (.fork (.fork (leaf 37716295688) (leaf 37850546188)) (.fork (leaf 37984780302) (.fork (leaf 38521847846) (leaf 38656098346)))) (.fork (.fork (leaf 38790381618) (.fork (leaf 39193231434) (leaf 39327498320))) (.fork (leaf 40133034092) (.fork (leaf 40267268206) (leaf 4964915))))) (.fork (.fork (.fork (leaf 41478251061) (.fork (leaf 5145195) (leaf 42283655735))) (.fork (leaf 5227125) (.fork (leaf 5243511) (leaf 5309055)))) (.fork (.fork (leaf 5325441) (.fork (leaf 5390985) (leaf 5407371))) (.fork (leaf 5472915) (.fork (leaf 44968337983) (leaf 5489301)))))) (.fork (.fork (.fork (.fork (leaf 5554845) (leaf 45639508545)) (.fork (leaf 45773742657) (.fork (leaf 46310679107) (leaf 46444913219)))) (.fork (.fork (leaf 5669547) (.fork (leaf 5735091) (leaf 5751477))) (.fork (leaf 5817021) (.fork (leaf 5833407) (leaf 48458424905))))) (.fork (.fork (.fork (leaf 48592659017) (.fork (leaf 49263829579) (leaf 5939787))) (.fork (leaf 6095583) (.fork (leaf 6177513) (leaf 6259443)))) (.fork (.fork (leaf 6341373) (.fork (leaf 6423303) (leaf 6505233))) (.fork (leaf 6431319) (.fork (leaf 6513241) (leaf 192))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 7 0 [5, 3, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 3, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 39] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 43, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 63] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 3 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 4 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 50 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 15 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 29 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 47 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), extraU1⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 23, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 43, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 46, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [43, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 14 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 27 0 2 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 3 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.holeEC 0 (by decide)), (sz.holeEC 1 (by decide))⟩, ⟨(sz.holeEC 2 (by decide)), ⟨(sz.holeEC 6 (by decide)), (sz.holeEC 7 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 8 (by decide)), ⟨(sz.holeEC 11 (by decide)), (sz.holeEC 12 (by decide))⟩⟩, ⟨(sz.holeEC 18 (by decide)), ⟨(sz.holeEC 19 (by decide)), (sz.scInitC)⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 1 1 (by decide)), ⟨(sz.scPropC 2 1 (by decide)), (sz.scIncC 2 2 (by decide))⟩⟩, ⟨(sz.scPropC 3 1 (by decide)), ⟨(sz.scPropC 3 2 (by decide)), (sz.scPropC 4 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 4 2 (by decide)), ⟨(sz.scPropC 5 1 (by decide)), (sz.scPropC 5 2 (by decide))⟩⟩, ⟨(sz.scPropC 6 1 (by decide)), ⟨(sz.scIncC 6 2 (by decide)), (sz.scPropC 6 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 7 1 (by decide)), (sz.scIncC 7 2 (by decide))⟩, ⟨(sz.scIncC 7 3 (by decide)), ⟨(sz.scIncC 8 2 (by decide)), (sz.scIncC 8 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 8 3 (by decide)), ⟨(sz.scPropC 9 2 (by decide)), (sz.scPropC 9 3 (by decide))⟩⟩, ⟨(sz.scPropC 10 2 (by decide)), ⟨(sz.scPropC 10 3 (by decide)), (sz.scIncC 11 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 11 4 (by decide)), ⟨(sz.scIncC 12 4 (by decide)), (sz.scCapC 12 (by decide))⟩⟩, ⟨(sz.scPropC 13 4 (by decide)), ⟨(sz.scPropC 14 4 (by decide)), (sz.scPropC 15 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 16 4 (by decide)), ⟨(sz.scPropC 17 4 (by decide)), (sz.scPropC 18 4 (by decide))⟩⟩, ⟨(sz.scCapC 18 (by decide)), ⟨(sz.scCapC 19 (by decide)), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed33Bank.Shared0


namespace Packed33Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x1d2c0d2d0296864b024b6012c1e2d0716818b068b705160116870b41858085b0416001687f303f3781f306f34179a03cc1dcd837301734339a09cc01cdc3d981d9a06cd0d660566c0598399a0ccc04cdf0466006687d341e980e9b0da605a680d343a981a9b815306534129a014c1e4d8393019343498149bc0498389a0c4d02260426c00983f1a0f8d03c60dc6e0b8c038d0ec6836301636198c098d00c60f46fc1d180d1a1a8d05460146c3918191a048d04460046e1f0c0f0d038686c302c36030c1d0d06860286f04860086878341c180c1b0d060506808343818181b810302034001a1ff40ff581fd06fd417e807ebe1df40df502fa867d027d601f41ef5077a81bd06bd7057a017a873d419e809eb047a007a87dd03dd781dd06dd416ea03741d75835d015d432e812eb805d079d41cea06741a75829d009d438e818ebf811d021d400ea1fb40fb581ed06ed4176a03b41db5c1b680b6a19b504da00dac3d681d6a06b41ab5e0ab402b50e5a832d012d608b400b50f9a83cd01cd70d9a059a80cd43a681a6b029a0c9a824d004d7c3c681c6a06350d1a051ac0468386a0c35021a041ae00341fd507ea81f506f560bd403d50eea06eaf02ea0cea8275403a83dab076a036a86b5415a805ab87350335409aa08d400d587d503d540ea836abf05aa01aa875541aa80aab0caa04aa805543ca81cab81950695414aa02541c5583150115410a800abc3f281f2a07950dca05cac07283b2a0d9502ca0ccae099401950f4a83a501a561a940a95014a0e4af832501254112a00941f1583c501c54362a0b140315c3a281a2a0515048a008ac3c281c2a06141a15e0a1402150e0a830501056081400150ff207f2e07e41be505f280f9077960de405e50cf204f2ff00f20f7283b940dc835cb057201728739419c809cb8239003943eca0f64076586d902d9406c83acbc1ac80aca196504b200b2c3cc81cca06650d320532e02641c65063281190219600641fa507d203d2f86e902e94074a1da40da5816906694134a01a41ea5c1d480d4a1aa505520152c3948194a04a408a5e00a41f25079281c906c960b2403250e928349014970c920492804943c481c4b03120d12828900897e1c240c2502128209000961fc40fc503e286f102f1701e20ee2837140b88338b04e200e287b103b1781b106b14158a02c41cc5833101314118a00c41f45c1e880e8a1b4505a201a2c3a881a8a05441945f04a200a2879141c880c8b0d220522809143888188b811102114008a1f840f8581e106e141708070bc3b081b0a05850cc204c2c03083d0a0e840685c3508150a02850e420642c0908110a00841f05fc1e080e0a1b0505820182c3a081a0a050504820082e1e040e05030286810281602041c0506020202f0402000287fe41ff00ff30dfc05fc80fe43bf01bf3817e067e413f201f81ef983be01be435f015f3e02f81cf9067c813e023e600f81f7907bc81de06de705bc01bc875e41af00af30cbc04bc805e079e7839e019e434f20a780279871e031e408f010f3801e07ee41f7207b81bb982ee00ee43b701b73f02dc0cdc826e403703d73075c035c86ae415700573872e032e4097208b800b987ce03ce40e703673c167006721d39069c029cc3270127201390f1c071ce06381a39051c808e070e60c380439041c001cf87f603f640fb21bd80bd980f6077641bb205d819d9c13b003b21ed9076c036cc35b015b202d81cd9e0cd804d9046c803607d660f5807590dac05ace03581d5906ac815606566095801590f2c072cff81960696414b202581c5983160116410b200581f99c1f300f321b9905cc01ccc3b301b3205981999e099801990f4c83a601a661a980a99014c872603267024c044c802643e301e33038c0d8c82c600c67c3a301a320519048c008cc3c301c3206190d0c050ce02181c19060c81060206600181fe907f403f4f0df405f480fa43bd01bd302f40cf4827a403d03dd383ba01ba435d20ae802e9873a033a409d011d3f00740fb483da40ed036d305b401b4875a41ad00ad3865a025a402d21e680e69819a069a414d004d3c38d018d2046904340034c3f501f5207a90dd405d4e03a81da906d4816a066a609a801a90f540754f81aa06aa4155202a81ca9832a012a4115200a81f29c1e500e521b2905940194c3a501a5205281929e092801290f14838a018a61a280a2901140e14e0c2804290414800a07f260fc807c90de405e4fe03c81dc906e481720672609c801c90f6483b201b270d64056480b243990199302640464803207d2783d201d2436920b4803498752035240a9219480949c02903c920e4903240d24c149004921c480c49f02240424801243f101f1303c40dc482e2407103b1383620162433120988018987a203a240d103513c151005121c8906440244c111001121f0907840384e1b080b0901848742034260508090900840f04fc1c100c121a0905040104c38101812040904040004e1ff00ff103f886fc02fc603f01df106f802f8f0cf804f8807c43de01de303780d7882bc405e039e3833c013c411e200f01f7183dc01dc436e016e3e03701d7106b8815c065c6097001710f38839c019c70d380538809c438e018e302380438801c07ec783ec01ec437620bb003b1876c036c40b603363826c006c43d620eb006b186ac02ac405603963fc1960096208b100580f98c1e600e621b3105980198e1d300d310298864c024c601301e3107180318f0d180518808c43860186302180418800c43fa01fa381f406f4417a203d01dd183740174433a013a3e01d01ed1076881b406b460ad002d10e688334013470468006887d441ea00ea30da805a880d40754783540154432a2095001518794039440ca21a500a51c04a038a20c5102280428c00a03f220f900791f86e402e4407221d900d91816406644132201901e91c1d200d221a9105480148c3920192204900891e00901f11078881c406c460b1003110e8883440144704880088878441c200c230d080508808407047c18200822081100080ff0c1fc00fc21be105f001f0e1de00de102f086780278601e01ee107700370f0d70057080b8439c019c302700470803807d8707b003b086d8416c006c30eb006b0815806587f04b000b0879841cc00cc30d3005308098438c018c381180218400c21fa00fa181e806e8417400743c3b401b4205a10cd004d0c03403d420ea103500d50e0aa002a10e5083280128608a000a10f900790f81c806c84164203201d21834801484324209200121c3c401c4206210d100510c044038420c200421e082000210fe083f001f061bc00bc101e00ee0e0dc005c10ce08270007061ec00ec103600d60fc158005821cc106600260c118001821f4107a003a0e1b400b4101a08750035060540194104a000a0f0f200720819043480148301200e208310408801083801007e041f0207801b8182e000e043b001b03e0580198104c0806007a060e8006810d4082a000a070e40064081204110001030f80078081c006c0782c000c043a020d0005018240004043c001c03818006804140202001c0183000100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x24299f388a44270530afd052e4a0a640522bc89814c5db43ebd2029863c82ba41b2a0a07044d8ef261376085895e4c7d7c2eda2911064e8226c3f8e0e670b8d8edc415460be290e4c300414122c4905b1889242d923f490f518278c53820a67068d85c6c12361f7b06a08832617d20d049fa4c822411360827044e82fb45c92254911a4c20247a9309db0f4d8359c1bc525498f8c8378c18ce0d1b0bad823ec7e112e498b4e8d9263dba0e271d24c346c18ce0de29924cf3c42d85224994888f126113620889624cf6244312169d0ff187db42f260b670fb38346c1136177b06338349c3dba1ea310844f6263fc61f6310c487db42f26208918c4c226c3ecd21898ff18a444193a089b0be38e8441a360aa305b385e4a79130a0f0f988202477e221a1056d4a226135a16ad0f87482261cce0de29f84c33c41c892f098b4e87f8c2eb608fb05b38279c19e20e450bc9839f41065250985b185e4a72130e8b0f758b8041a2521098600828243fc61f6d0b648341417d20d410f7187c6c16c6089b1204c7d9c2f25380997f88346c2ef617c71c208efc25fe3175b047d833c410893bf1860085a741cd20d6906024f7c618020a090b4e839a412d20d6906e78238c188a08fb057d8346c1136177b148885b2418093cf18b7285f8c146628a09278c5bb43f9138f18fcc8346c2d7530f1852185e4c16c6083297b8c2ee42dc93771848c87ce24ee317d3040e4edc612861f8706538aec246e30c090f7585fac19661fb305f9837cc3e120c310ba44f9c611360e869738c2fb42f253671840487fc43e623db09538c29d413e93271840687f5460e20ac29638c7f8c17c60de304a98a1c61ba617929838c35ac19660bcb06158a6826f63080910a889e0277631ee90f6e4aec6190608f499d8c7a6c164d23b18fb685e4a7b630d7107244b6c62d7608589ad8c7cc462a125b1868d823ea736331c10ff84a6c61ada0e4898d8c2a6c184d21b18bf6839227d6317e31758c7bac6ba136b19d208322a4d6316c31ee882daa5563177b0fbd8346c2e360ddb05b38301c7b8223d09458c5d4c2f2530b18b7285f8c46620d13073285e0c182a093918e887d2a46630c090b7287bac2fd60cb30fd987d2c1be61f090532830525c6316c314608d7424c63091b0f8d8346c113617c70fb38eb02586339d106894d0c666820a729218c5f8c2f0630a113708344a40630cb306b54ff461636171b0fad4df4619661f7293e8c7ffc165616ab053683a3247a32c0106ca4f7462d660c8b056c4d74616060d1292e8c32cc116539d1865987baa53a316b304f54c74619660e8a90e8c7e0c101a0ac29768c200410c20d6106404eb462d3a0b3d16684cb4610020da106308320259a3173d0ba94d34613321f3904ec8296251a31fb90b724c34617d20de905d24fd4610da174897a8c32641c893751850689d4646422b209da8c29cc16e60cb30fd9836ac3dd61f6b14b0495461966094a9ca8c309c19392951844d8c5462fb60e4890a8c226c2db53e518ff18376c10760d1b0f4d8201c2f8e0ce706ca83274113a0b6d1b884e14614120b2913888365416da0e07064e87a6c144d3b9195208392257230a090ff185f6c140e08270fb38a4441c92089d059487fb41b2a0b530bc94da4641220d949348c28243fc60c5b072d8346c15360ddb05b38309c1c9217930ff682272412308e50bc94fc46193a3fe1067a4dc463fa617929388c28243fc61fed059485e4c1b2a0b67068d8201a4a23089b04134e4463fda17929488c209c3ece2c01064e4f8463e660c9d04138984611363a11873382f8a542316e50fd282d1411093c118689828cc68230e650bc187b4a702316e50bf18a304514216c29ff0cc6843f0d2fe1854e8340c16060a5d06d585eac196609b306b5837ac518222c09cf0c5b94518216c30461838cc614222c11370c5eac13660dea9570c346c2f8d32e1853388b862e360d469e70c30042f8e2341068d833843dc23ea09870c2a742fc608b319b088c826ec30a9d0bf182bcc4c4233618659837f417fa248096b0c5a741a7a0be292b0c39941271396184f58a58651822ea098b0c2dc419ca17289f30c200468020c089b30c2a742fc60a7305b9832cc3f6608b305e5830ac1b561eeb0fb58a3046b422da1062e8284c17ee0801132085e443f060c3514d04b6863f0622a09ad0c20041a0209d717504a68614ea0df498d0c5c6c3f8d21a18b8d87dea7d43091b06a04ba86153a17e3115082ff4614234c1068948a862dca0a9d0bf18230c15860dfd1450c38cc1a2530a1854e85f8c17fa3bc09790c2004153a08690634838e25643080107308cb02464316e5054e85f8c11661eb30bd9832cc13661fb306b5837ac10d620209310c5b94153a17e3057987bcc1be60cb304d987ecc1ad617ab0bf58808651820d1307198d30415863bc186c18297257830c090fff8267c3e113dc18504832a43d520e4892e0c376c1a3629c1863382f8a63830cdb0b6d8346c11360b6704138eb065802089c9560c5a8c3db932c18bd08320245830c090bf182c241a2534c18b72838cc120616c29460c5b941466178305614fd063f060a5105fa4dd063fe208090fb88ad0615620d4099a0c32cc185523418b4e85f1c104e0d1b044d8246c1c4e16db04dd87b7410123c410fcc499061cc20c809d20c5acc16d52a41868d8376a6483086b0fd985eca78830c01044c8350448830dc1042c4e1062d920c9c9420c346c1136091b0b6d8be061a821f710ff849e063ece2c011f404ae06180216db04dd8960410120dc104cc4960618021f1b0b6d835042ee21ff09f40c296c2fb608270568833441412089d064e834a413920e489a40c346c1235248186b58230a710316e505928351418292081860087c6c2db61ff1040485dc456030cb106a04cc06141216bb06dd8346c15360ddb0f6d839241ae21ff09080c5b941b720e389700c5b941cca17830b9c4e8062dca0b030f9287b62440316e505dc83362580330010ff14d00619021f090f59826cc3de53001869985ccc2f25) (ReplayFast.packedGroup 6 0xc630666481566b2a3b649fcac28246f621ff10564899943fc60e5b134882a6c16a639509acacd36413692595844c83502732b0a59053d82a9c47c921958b8d82c6a7d2b089b04dd88f626d2b1fe306b282d8c5fc92a95863882a12652b21150feb48a5610e237e49e4ac31c413e12c95846a839b411e924958be383272712b0da51c0a4a25617060d12984ac5b942fc60e8b0f758344c2f060e65059c4ac5610020c090f688374411f12d158b648e69415a125159c8485f8a722b0c090bf185f1412f121158400830243da209d104f849856113a0c9d0bf68dde2642b0801060487b441ba21f789a0ac5b942f721e989c0ac7db42ea5281586598af92602b1fe3050387d9c5fcb3ae506ca4df961a4a1f0893f2c5e4c19ca0d9495f2c222c408933e59dc88201a47cb0ab90f9c839f4188535e586f987c224bcb0a091f28839243eca38511c124fb962fc60e8b0f758fe924dcb3c650f754eb96134a17929572c30043dc20ce106a04f3962dca0a6513d24d3963ece24e591d88a44271cb0dc906ca4a39614121fe306e4836945ecb2e710b8e4dd9612b20ba493b2c5cc41a813b658bf187f54136a09cb06e5832cc13661eeb0bb58a5961a260b830561485962d660c4a9f32c3004194217210b5c4999618020cd1056885c842d820d409e32c32cc10952c658bf185bcc1be616b30fd98262c2fd63fa5868985b942f06256093d2c5f8c10a20e3907458262c196616b306b5827ac5c6139a5872d8c6c4193931a5860087fc41012097115804da961c4a27249352c5e4c12da171c9552c30242dca17e305818344c3dd617eb065987ecc11160df30f84832442e4a0cd89392c30241ad60b6b065985acc15e60c8b0f84832444401392586f5826cc3d662b209092c35ac7c4b0cb304598ac826c4b0971072885ca2744b0ba31d084a89614122b91044d85b6c3fe2092907148e096113a0d951812c289c3d360e069fe2c282419b617c706f8824a411392bc585048246c3e360d1b044d8336c2f8e17db04048cbe4193921c584048854452212ec585068c2e26d8b171b0f5d49b1610020ba1053083202658b0cdb0b6d8276c1a36089b0f4d82d9c104e0d6717dc4831678720c809fa2ca8e44ea12f45864383a1c130e0d1b044d82a6c16ce082704b38bee26a8b16e50fd8821943e09294585068357a628b0c01050485a741c920ddb0bed8346c1136095b0bbd87c6c1a820e6906b48efc4140a09a306d84811616060ad89fc2c2a74600a09bd13fc49e163d663c8504d9837ac79e12385860085a741cd20969066785e642d5a31858b5d826ec1b760d1b044d82a6c16ce082714888259c4f713c858b72822cc15661eb306d9832cc2d6609b305d987d2c18160d4b0f79837ac3f160c15073c8d4125a0b1f8306614d416181216e50bf185c943e4a1f09068987ec410a20885066987f22540b0a9d04de83062440b0a7306b9832cc17661eeb05658a01679e20c149802c200419020c1917fcc2acc2d66090a93fcc2004153a0c81045982acc3d660cb30b59826cc1ad6090b06f58306479e20dbd05614dbe613060a5c937cc234c11093af98459832cc10e532f98b648392245f3091b0f8d898c41a36089b063387d9c58e22910907cc376c1a360c8697bcc39e43e093779872482fb447613b79840085b94190208b3055987acc1b660cb30b59826cc17661f4b06a5837ac3f163cf1073c830543e0a17250fd88f98258f317b306404d1e63fc61793067682d8c134608ad04f14fee63ec62f5097dcc5ab46f730c9d13dccb1c411393bb98f5187b72577309ad06588202247730aa312844f6e61a060a5c96dcc2a7411fa382892dccbb4464822a3894dcc5f8c1b5617ab0659826cc1ad60deb14608d744702132b9854e85f8c1bfa0bfd06614d2e610f21eae925cc29b42f1938b98fee85b0a517330e115904c2e63fce1fd71f9cc9d445e732259151c4dce62dca1761058f85e5c1abe08cf043b82cfc3d5e32d106d08318415663e610b59821c414ca08510605893c254730a9d067e87df414b93c3985c887c225873086b0fd985ecc5da138398fc1822ba50730a7305b9832cc3f661eeb0fb58c9224fb30aa30ba94ef664a521ff517b88976247b30c010b4e839a412d2099892ecc30042d3a349905ca829541caa099705db85d3c1c3e17df051f8d1641b2a38d915ac4d36679e239d104e54e36614f23e5905af87ed47d32098705b182a6c12ce0de295accd56416c608e31f2c8d66416bd355986f18259c153609870fda82d7c7cb30a9d043c85abc4ea20cfd0fbe8c96614ba2259843587ecc2f662b209a2cc201c140e0e07068d8226c3d361ec707338289c6052171d06f182d8c11c6081c9eccc5e4c5b331f6d11d44d6663f6a0c8707438346c11361ec719d44fa663fc609430bb687db42f260b67068d8321c188e1fb505864d26614121fe31ed48a0643eda16c9060e8a86478d22089044d87d9c1bce1793041988d242d3a36490b4e829f41bc60c67068d8391c2e8e3f2917844e8663d36169a950cc30042d3a096906b48f22477e216f11c5485dea50330c010b4e87f8c5dd20e6904b4835a4791216f119948226c3ece28a9068d85dec18ce0a05055185e4c16c60de29774c30042d3a1fe31f348319c14ce0e6706b38346c2e36089b0f4d8246c1c4e0b67061d87dec104e09db06a087b742e3a1eb10fb18202417921ec1068282a8c2f260bed12a44f9a67f520aa31e348378a4cd3203105794e9a611a20cb305394c9a617920a9113944f1a62d3a1fe305b187d8c2f261edd0fb38226c1a4d3fa99d088278c11360b6304718371c6753082711d4c20742e393da98b4e82d743d460be306008319c14ce0d1b0b8d8246c3ef60d410f588832255531fe3048d87c6c1a36089b057387d9c516138a9868d8a2a611f62ff10471831127e530d6d060e87c342f99272984a182f241d220b0c9994c236c15f6084506228238c19e125298600828242d3a2a2904b4835a47be23c890ba685bc470112a29860085a7443920a5504aa835745051)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3e83847682d325d070a6d04c64da0e544a3e029341c7f8c104e1f671c8885c7245070af10ff84f20e180217710650832e415c938838ff18336c2db631c1068d8226c3fa60b6712724ec0e14120a0707038226c3d3616db0513895524a0729031e248ae4252070a0905648372443893e03850487f8c1c922b9114ea8376c7ca2089b04f18346c2db608c70be382024193a09530626833b25ffb1f090628823424ffb0a091cfe8226c2db61ff10714824a41b2a30250b8e4e7f614120a070413836541652171c977ec28244e222f7d044d85b6c6daa1ff1071483654180e0e070b8d87a6c198e0a27067685c725efb1fe3050387d9c4fc93b7d8504882247a92089b040485b2457b9357d8ff185e4c16ce34bd0bb34c5f614120c6707338359c1a36089b0f4d8246c1bb61ec704138276c10121ff10b648a1f665ba23a8983ec27b43da5207d86008328415e12fbd848d8376c634a0e489ddec300414120b710fb8839241bb617db068d8226c19b61f1b15dc835027d7b0a090ff88336c1a360ddb072385d1c1c921f0d0bf6820b2697b0d1b0b8d85f1c138e23a8985ec20246e7a1ff09f9ecc6943e620e489b9ec282455ba25809d9ec7f8c16262d98999ecab841139233d86b885dc459b92d3d865282ba41809253d84f483502727b1fe30bed8281c3ece323d0bc94b8f618020a0906e085cc452a23bc8991ec28241ae21765072482b241b29243d86008282419420971072485b2415922bdd044d826ec3f312bdd8ff18281c104e1f6706ca8dc442e3925dd92ce8378a73bb0809196e87fc263bb0c0105048392415e217310fad886541a812add86b88d67265bb0c01050487dc47b392cdd9ace8350269bb0c01050487f8c54ba0e0d16ae8350412e21f7107248ed762d920ac90b8e836547abb1fd3040e4b57614121fe3040487fc4156217310724838a412520d950b8e8e97616a60cec952ec2824658a2c6c912ece92412353c5d868689e0258bb16e50fd285ce248bb0c01050482d9c3ece0ce7068d8226c3d360cdb0f8d820ec10121ff11ecec350416e2359d8b98839224b3b0c0106338259c1ace0d1b054d87a6c12360dbb04ed8350410b20dc104044f276181216e505928e2041a4617050432823e412621f08978ec7e441be9371d85048246c3e360d1b044d8336c2fb608090ff8822c416e20e48948ec200418121fff0f68827441ba20bd10684828dc3eee0cf70f7b85fdc14020e0904848873410ee16ad0b6287ccc153a3c2d0561835ac2ed60cb304d9830ac3e5609ab06d587bac19e60a5d055e8e1b461da1fd719768fdb416ed32ed994a85b942d3a0b450ba2822dc2e6e08e31b964c3b6675a2f6c9076c9e342dc93f6d871a823325edb22f915b6823347cda0b7695b6c5f541c6a0b7706008bd14658a0bb50ff8820241782216d8fb8835027cdb2f4519628a9b43fe20bcd043a4a9b61412208919628226c58db0809148885b245721386d854e85f8c2f460bbd1c568ceb4425a252d068987e4c475933ad8706829da475b1fff05bb837b42fea0d910528834dc78920a090ff185f6c12760a07041387d9c2f2608e505f68c5841b2a28e507244e2b62dca169d0feb8ca542e8a17371b96c378c18ce0967068d82a6c1c4e0dbb0f6e87ba410b1252d8fa682bb441122511044e484b63fc61f5310448226c3ece291111d88ae42645b1edd068d8389a785b35cd0b618c0b4153a36f91eda85f8a605b0a9d053b8383413060a5d06d5832cc1a5634cd04bb823545e8a0c749ae6c2a741ad60cb306d58dbe2639b0aa106a048736153a1f331da6829741b5617ab0659826cc1ad60deb183a85b0a699b17e306298214c131928cd8b4e826ec1a4e0e671e868dd363dba1f6306f14ed36157a16c51c8685b0c1ad60b6b0bb5832cc2d6609b304a582f2c18561f2b04d587b2c165616ab06758372c13063bf504d68ce32489b2cf51c26c2214116d284d84d185ac413c6080906b387a6c13b5278d87428279419092b8d868d8336a671b0a75041a826d42dca17e30fff827d41bea0a5106c8834dc711a08b71246837b4102608630b698bbd4110a0d450f914923614c608cc9c46c359412322b81044d87eec12f60a070f9c8365414b21ea519808d3427a1b169d042c87cf417c5250d928885c72721b17e314ba8260c736a0ac306b582dac196616b304a582f2c18561f2b063587bac3d960b2b0b55833ac1a2626f505bb85cb457ea3bf58bb087f5a57eb16e5054e8abd4116e0c65043183a14110a1fbd06a2826d43e462ef58fff829b458e926f5851a87e8c11992af58bf1820d459ea0cd315384b3d62d3a087d046687fa416ee08e3047887fc419b609db068d87a6c1af608fb07138359c148a1edd04f187a8c1af129758bf18314c10a609831cda82b0c16d616b30f6582cac131a1f551a3a4b1d6131a1f549a3ac20d4136924758528837d270eb096d0ba94a1d674d20daa983ac2b0c2fc60b03144a4bed611663bb50f5949ed6106a0a5c9ddac32cc13660d6b06f58dad27b6b17ab16dac26cc1bd6289492dac32cc5d6139b584e58372c196609b30f7585dac6d6b3cf1056149ad67d0221510ff84aad63f921f08995ac30042d3a0809066d82b6c2db60d1b0b8d8226c12360e2704cd87bec140e0d410f6e8365461a21fc09e9ac306415092d35850485a7412861fed06948c05414b223e49f1ac2ae411721f2104a8498d61802095b0b5d8d552646b0ac3111ac2a742fc60b8304c18344c69820a5c941ac28246daa0e4906ed820ec1a361e9b0be38339c193a089d1caa87f8a5bab0e6d04ea839324bab169d1e6a87f8a53ab0a0906338d35477213ed58f8c87b725dab0dd305714db5618021f1b0b6d87fc41012097115a04f3563f86082304f14d35614120e6706b38226c3d36082704ed8227412521ff093aac30045722089b05ad85b6c137608091aaac9104176125559c208202272ab096d062685e4c1ba609e29f2ac7f5440a92e558504833245a292655860485f8c136a09cb065982bcc3e561eeb0f848344c14e2) (ReplayFast.packedGroup 6 0xcdb056d85b6c13b60d1b0b8d8226c3d36091b061d85b9c148e082706b38a3941b2a359b0fb68f30c2f25359b860087f8c2e3a2bdd0fe98b3cc7896216d1d854da6e153a17e30bce87e741bfa0bfd066b85bdc117e249b90928230a71370809056d85b6c2e36089b061d8209c51ca0bc89d8dc5cc4159231d315c587b742ec60de29a8dc5bb43faa09f49c8dc28243fc60e2704938fa2c1a36171b066d8201c2f8e09c71dae8202278370801054e85e543f2a0a1f16058337c75660dee9ff5c5bdc2e6e2b15137288b0277d73e2504254afae1c1a3ceb07138249c1a4e0b27068d85c6c11361e9b066d8201c118e17c704e385f6c2d3608091a6e87fc279d7286b066d82b6c2db61edb04ed8f5241a36171b044d82a6c3d361ec705b3830ec1a0e0a0704138261c1ace3e6b06ca8832c2e622a6a9f35c28243fc60dc906d28a1c42e392a6b850487f8c2d920ac90b8e8af741ba6398b1d9e4a1ae1412169d040487fc42e6216c9045882b2463a61edd18d58346c120e0c87063382f5447060de298d5c30043fc6091b06ed87b1c65ba0d41065082a847156171d040e85f4c1ba62dc29c55c7f1c104e171b044d8341c1d0e0bd50fda49cae52063a529d95c28243ffe16ff04ff87d5c19ee1fcf04cf87b7c79e209eb06f585acc1366090b06a587acc6486173105648b64c1b2a22cb173185ec44d8a0c010ff187ffc72160821065087dc42ee21f99040f85aec1b760d1b054d82fec2f4e096706f185e8c17a60a85057282b8c2fb20abd060c48b2e18020e2705938346c3d360cdb0b5d85a6c711520cb860085a743fc60a1505e985e4c67061edd05f1825f4194609530fda8ae0c1791294b855185e4a62970a09100582b2464852e4b870685efa6c973e3506004992e140e2f8b044d85cc42db608089e25ce20c3eda32689a25c2d9c48ba0d1b0fb88c12e19b61ff09025c38343e3d3f8b858c87e625f170c0104038a104140d3b8b86b18378a57170c0106338359c1a361e9b048d8276c5f01398b8b4e85d8c7146348b0f6e4fa2e1c4e0d2705938346c11361e9b066d85f6c2d3639dc9645ce3c41c4d348b84518cb4c13c5388b86a087fc461170ca10fcc4822e4216260b11058f42c6ea22e0a9d85c5a743fe234b31185cc8b419b53d0b852b838b412ad350b8577838b419dd390b8600835044b3a21929085c39fc1c5a0b7e9705c2ebc1c5a0dae9305c327c1c5a169e9505c246c697a0b1a9105c35fc1c5a0a7e9605c357c11be0e2d066f4e02e10ee0977071682dda40172ff318294ffce12c60de297f9ca3cc2e620809066d82b6c2db609db068d85c6c11361e9b0f638389c16ce16e704138359c56a6169d0ff185e4c3eda2cf3127987b7259e708a316b085d4a49e73b3d0bb18f52251e731d315a98d0cc4ee634b297b9c5d2c3f660caa93b9c7f8c4ae6258104788226c1b8e08270fb38f6624ae727b3143987db454e61f711e708a8cc2e3a0a9b05e38207254e70c0106a0889ce1236169b068d87a6c2d760c671d494a1ce3fc629c30bc9822c416ce2b8d040449ece3fc61f3104048336c15b60d1b0b8d835ec16ce1f7b05bc85e4c15460e049f59c30041a823fd1057849ace19660d2a9d59c5f8c136a265504e58e6d415a62c309a59c30043fc61ff1066d85b6c13b60d1b044d87a6c12360e470ba387b1c16ce082706b3835042f261f6d0b8e820742ec6263304f18328c3e1926338bb185cd418592a3386008326c1b760d41044c87e626867169d0f6e8930c1c4e0927069382c9c3eda0d1b0b8d8226c3d360cdb0be38271c2fb6169b04048a1f43fe129d392a88212a63a7169d072e8ad4c498608a30fb68cb4c62fa09e29969ce28c5ac21753155482b9c2dce1ee7068d85c6c11360ddb0bd382b6c617a34a304044ad4e14121fe305898edf417a60dd306ca8281c1c0e089b0f4d85b6c144e08090b6485c7274a70a091d8183654710608090b648a4441136385384dd8349c4f4530538fff85bfc13fe1f57067b87f3c133e1edf17b88c64c7b270d9516c9c201c140e0d1b044d8389c6f4531938bd28aa4a4327091b0b4d8346c3d3616bb1d49c2c9c7f052a938600828242dca1fff192185cc43e6216c9045885bbc7fc60e2704938349c164e0d1b0b8d8226c3d360cdb063385fec3f4e17db0b4d87fc41a8232dd041085dc4103e0d45060687f8c1bc617a305e982b8c53860ae5055e87e4c2fb232629ff1c7f8c181a3823058987e4c7b460abd1a71830041bc60c6704b38359c1a360a9b0f4d8246c2eb60ddb06dd8276c1a821ff10bb88cb7440fa1f989a71c30042dca1fff0bd187d8c2ec6081f06a28d58c1a82091b058d8346c2e360cdb0fad88a0a6ac708211bd18226c3ff60ae50bec8c98c5cc71ff11b31c7b6c13b60a9b0f4d8c10a64c717b10bf18ee8c50c609b30bb5837ac52c92863868582d2c7a6920638604825cc3de62ffc9bd1c26ec4f470e671fc14ee8e2fc626c50f598b6d45f693da38b4e87b7411463d231c518b5842ea62aa9057385b9c3dce0d1b0b8d8226c1bb617a7056d8960469471ff1196e82b8a71470c0106338359c1a361e9b048d85e9c13b60d410ff887dc42ee20ae29e91c30043ffe20891ea48897413c6089b0ff88350412ce1ee7055082a6c75a2175304c38380c3f6a16c3109287cfa70470c010ff18a70c17a63cc30ff8889741a820ca106f18259c47870a9b06dd87e625b870de30bbe8319c1a361f2694e1c5a743fc61793126182d9c3ece0e5d068d8226c134e3a249161c9d443f5d3cc384ed8b60c3d360d669261c30043fc6179305b385d9c3ece0d1b0b8d8226c19b61fa70f8d8960441121ff110b682b8a4a870c011ea48378c44ba1ff104b38350415420a9b04c3821d254870a9b04c34c90e10122243866d87b6c13b60d1b054d87a6c1c4e304386dd8359c7f07169d1e868378c3f323b8386be87b72570709c105ea4ce0e11460be291c1c25f43f693d838f8185d4a5b0739830ff14d60e154617931cc1c2f4c1bc52983845f8c60e1c1a0dbe90c1c2b541a81))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x27b504da4ab3e153a0879069b8a6e414ba30a11cda8d1d2719f08771467cceb455ad30cf84ee83034616e337704d08e53c78ed3b4f86008ee9c57720d1b1c8585aec6115354f8fc1829442e71394f8b7282a743fc61fff1e4782f94651e0d5505aa824f4107a0a3d04bb85b0c14ee0d6b05b5839b4196616b30f758312c2d56081b057c831b414a617610b9b88b043fae16b10fa98202419b60adb068d85c6c16ce0d470bc98368c1699328f8bb08d23c3fad3c8f9dfa8dbdc691f0a771687825dc4e1e0b6b0b5982cac4fa20e2306c649c3e153a17e31a6082b0c2d860b83126b4b43e2d3a0e6d1e078226c3e3616db06938399c742236d516b387b7419460de304b18d5f2781f0a090bed8209c2e3a0aed1bfb8d30443a23e5510fb834da6fef0a0906b585dac196609b305e5830ac1b960a751fa0826d41a6e1fd510fbc21e416ee248710d84dbde153a0d5505aa824f4107a0a3d04bb85b0c14ee0e6d05b585acc18960cf90b9b8268c2d62080905a688b8415b533778b72828cc1c660de50bf287f9479e232970f75827ac196616b304e5834ac15560d4b04d08b1dc78ef33ad043b4b1de656e09b51bdb8226c74220a231ff583634134609769bdbc5f6c104e1f67050487f8c3ffe0a77053683a3412ee1fd5073682ddc2e3a0bed0bf685e4c1c920ca318be82f8a656f0a9d05aa828f412ee3feb14268cb5c2f46384c985bc5b942d3a09a1101b8226c2db60d2707338ef5c3dba0877131b837943fca3cf104f58378c2d6617a30fb18352c709926378bb08340c3fae16c305b585acc16563a11142b8288c12ee0b5506c6480de2fb608270fb38a4445dae089c9debc30042d3a1f1b04dd83a1c1a4e1edd063a821d4166a0b7d06a085f042f312ed7936b829da6daf1fe5194b49b5e141225170ff14ab5e2fc22d96996bc5a742d62284d040487d8c461524d78fee8344c1b1a26b30f754835e18020a091ea48822444ba29569dabc5b9416d616b30625824943ef12d57854e8212c1ad638b9067c4a55e11361ff1040485f6c11620ab1132bc392412e20d40952bc2a743f7a17bd12264f15e166a0d40962bcb25c10121ff104588b19a50af080904588a0d240af0a090ff185f6c104e1f6714888227412da0d6d148b4f65e592e2d9785048cb145e8a3097040487fc4113617db04138a444113a16c9049483922652f3cf10f758df4465292c979c4b83002692f089d0bb6886c2712f0ae104f083502612f0d2707338f85a7e2f0a090ff18389c1a4e0d1b044d85f1c2fb61f671488822744a2f176d05b68a45e72220e48988bc2c0c2db121178531829727c2f169d104482f8c10ea0c7504be85cf43db92217853287f22782f0801043587ecc3f420961163c4a05e2d3a1fe30fb182d8c5fcf1edd045185e4a4fcf1f6f0bf7828c4792933e7860085a743e3217191af3c94f43db925e78b4e85ba43dd2348698f3c282453aa2b91044d87c6c2db608090ff88a0d446ce250312738c6944ea924e7850487f8c1c920ddb05ed8346c2e3617c704e3822741b9a0dd3040e48d9e1b2a2a2519f24b59e6e820c009ab3cc61c1b2925678610828841509296785048343478ba37b1135a8226c3e3616db13328fe5418b62a251dc84b19e18020a0905588db541a820e4905508376c176a0d1b042689252774f2fbd05044ae9e18020a0907248376c17b60d1b0b8d8256c3eb60bb1054082bc27d4f0a090ff189c9c628e3a8707248376c17b6083b068d85c6c3d3608070be38271c19ce0d9504728c61c4d492727850485a743fc6094311e3824a41c520a2918138d51c2e3a17c70fe38346c2e36091b0bdd829ec154e1efb18d2829643e720ba5055c839f416260c429813c5a743fc6094306ca8bbf4100e0b13068d85eec732923c786008282412860e4906ed82f6c3fb60d1b0b8d82a6c2d760807046385f1c3f361f5b073d85fec138e16a7043d82964568e0d9506b28239415e217211e418fe2c18852b478ff182854650e364b13b885c726a8f238719438c694690208c698a3c7f8c2d6232471b6a8811c11360b5304fd82e92648f0a0907248376c17b60d1b0b8d85bec2f8e09c71bc34811e1412092912868db526f0f1fe30b5882e941626096d11d448e1e3fc60b53194382e942d8e1e9b06fd4a61e124a08ee98c3cf5743fc5218785ec82e927d0f1f65169a83654650e171c9d43cbbf412da27fc9943ce9743fc522878b4e839743e6a1fb49a43ca8cc3db92487850485b941112094918a5828cc1c660de50bf287f94102a0c0d1c838ecaa7a0f0a090564837243d92389a9c83c9cac57d6391b1b4d8deec64f62c0711038901c13ae3abb055f4881e182e3abb04674b01e3d2e3abb06af4901e14120a9d0b4e85f8c52f61f6f058f85e5c1a261eeb06f5832cc1366084b0f5985e2c2f5632fb05118baec10121731045882b241a7e31d30591895ea65f7235b167d820c465752cfb8400823e42df2097905b482c1410b216bb06dd8346c15360ddb0f6d820243fe231dd041087da41901257b8f6e82af414b9297b8400830242fc63abb0608828442e120d131d3487baa64f708010b8087c0417ee22c10b9b87bac1bd60cb304d98212c2f5627ba9bddc7cc4657527bb850482a742d3a3215158a8288c1c7a0a5d055e87b745d7608090b9882b2463a52ebb84ed87a6c1ace0be29d5dc8d6c457632bb9b318202245770c09050482a742d3a17e3041885cc43e6216c9045882b2463a61edd055e88b6c427617c507278287c1ade0c9f189d82c8c64b1313b9df5823e2427717e30ff188b6c1a261eeb06f5832cc1366084b0f5985e2c2f5627db12ed8288c74220be3044d8af741626317c93edc2a74109e0b6f0577833bc6a160a5d05aa8f9524bb70801054e85be411f21fa91c8a82c1478360a5d0674832041042390a916dc2a742fc61fff04e182f0c2f861eef073f8842c11f20a4b0725826cc3f661eab0b958ba0a46b70a090b4e8d12c4c963b1b152d4e56e181217e30689827ac2fd616b30fd98302c1be62ab4952dc7f8c1012) (ReplayFast.packedGroup 6 0xc0905a4835241d197f21850485f6c9c816f218fb18eee29e4317db041387d9c80822910a390c30acf4417b2186869d40452cd6b218604827ac2fd616b30fd9828ac1be6351b0f845b4863fc608270fb389a92aa43089b3290c3a1c8a4352411de45e48612c61edcac90c5b841bc20d40a490c32cc1cd57121ada08ab92a2430ae906529108282434d0115c85f88613525e21917c8f65adc4317c704138346c11360ddb2310c5b6c9b817a21852887e0c1be96a21848d87c6c2d360d1b044d87a6c18ce1f6705938897417c65d8125c093b028843091906b283654140e089b04dd83662a0430ddb0bed820ec1a36089b0f4d8319c1a4e0ce7372059f064ba20d6aa3e0c336c10764dc0ade0c388c14a56bc19b6287dea97830ac73ce05cf0618025d010b4e58f061a320d40a1e0c250c3e720ab9058c8310a9b830cad28205d70614121fe30412830941b2979c18600828243fe2080916ae9ae02a383091912ff5870612da0ca305a65fb06870222733e0094d029d830a090bed87eec12f60a0705638371c104e1ea726609f304c5830e490fb28b4d2f9830a09044487a946acd4cc18ff1998042e3a0b1304729aa0419d958c18604828242fc61fe30fe6830b42fda0bed0bd1839242f2609490fc987c248e830d1305c18c1f2b6831f1b18c49e50296830a4705868815aa6832d93044d82b1c104e0c0105048ab94bc8224870ff88b5744cad7941848d85a6c1a361e9b063382c9cdc8161419c928f3c282830c67059399e02bc8309ad11215b906115a7b80a720c9a0c1c9176418400830242dca0d010580830441422170905dc9d102a483169d1deb822f418e97c41844d8ae441112418126805d10611a20a7305b9832cc3f660dab0f7587dac79e23234a820dc004101160418f628b65a808326d7044e5fe0613460e6d1f085be062d860ac306818c282af034d01072459e061bc64781a5c082f8af7030de32ec082f8ad70308b1132b52e062d3a1fe306b185d8c5fcd43818f8d8ab9470a55d818b4e87f8c2d460ca32ac0c7b7412c61792a2c0c5a741a4e0e6706f182f8c2ec62ac0a8c0c28c41cf1618186b58e58283030a0917a28c25c11360a0706e38209c5222089d06e482fb46acd6a818f52836529503364b0f5282962a5030a21150258a0618ce0967068d82a6c1c4e6880a640c7f8c5b260d9506d285e4c16ce6c010fb35a2061b764881bf809c20610b233e70fcc5820613766800a040c28c41b197f01860085a743fc60c6704b38346c15360bfb071382d9c1b7617930fcc821641b4a0d950572974061a320b191af35340669ca1fe2ba80cb9546f61550185048250c2fb6097b0f538392418861f65045c5440618ce0d67068d87a6c12360ddb04ed8e772ec03169b19d887b72cc0331ff0fb28c052f4030929040e568063fc617db041d8226c3d363a1106738a52af8030ddb0bed9b0061a36089b3c005d0061c1a2d96aa00ca30440622bfea200d2004101178018b5d8319cd0030d271fc1520067e7a0a08b800c28246daa08b10724500063dda08510fe44bffe40ae089b0b6d8399c50ad2bff840082a7410d20c691f724b7fe44862c1f0ff8497fe1aca08449cffc5b6c1d0e2c5698ffc28243fc617db041387d9c1c9223b10b8e4abfe19b60adb068d85c6c1c8e0d4704468353271ff0a091cd88a4442fda1f6d07244bdfe2dca0a9d0f4e8277449be17b90bf1888fc5b7e17370bb48b55c19660e0b04a587bac6f7e22c1123f833e4189616b305b58c1fc158623bf137c491fe153a1fdd1dab85b0a60ff0b0b05b58d05451820e189bdfc5b9469820b2505b588594443d23bf8b728a07c2fc52dbf8b4e87f8c647e3d3f105f8c2fc497e0809066d8276c1a361e9b071382d9c1ace1edd04b18a52c17c524bf8b588e02c675a2d96985fcab7c141120bf8b4e8d12c7d163bbd1e8387b743e6227b3067188d227a7f169d0ff187fc419b609db068d87a6c1c4e0b6706b387b7417c60aa31ff985e4a647f23df0b4e488fe2dca169d06f285f9479e21eeb04f5832cc2d66084b06a58887c2e6e26df0442822dc47bf2081044d85f6c73be299f0ff84e77e14120d710bb883924490e0aa5048a8ef624dbf0a090bd18ab7e41123d49112e8226c101231a51ad84937e2dca2f711d2f828cc1bca17e51e7887bac13d60cb30b59821cc10960d4b0b758887c2e6e239f045b822142f460e631426825dc1c5a08e09d2fcac7c2e2a0879069b8340c2d860d6b05b5832cc2d66094b05758312c763e17370b7288e7c116e1fa5134f48e7e14122081044d85f6c6ce2169d14cfc336c13b60d1b0f4d8389c1ace374c934fc22dc110a17a314268a27c3ea60c631f8f89ecc7d7a0b76944fc398c2e9a28cf1c054fc7e3ea60c6313d98eef416ed3b1f990f85b92563f16e512438890c10121ff11ef7832cc2e160dab0f758ed3c2e6e381f14b082dac2d660c4b190fc2494443f0a9d167787de2583f0a0906b88a5445199381f862c8efba503f1ee506328344c6982092305b58859411f13bef8b728340c11d2092513584f7be153a1fff069582aac1ad634c10b61830f43fba083d05368b55c171a17370b58825da45df16e505dc8d3ba59df0e3d047c4d3be74de1fd7107787ccc61df30cf1fb7483be6dae16e49fb7c2a74523a356f052e836ac19660d6b0b61821e45fc20d369ab7c2af42d3a1761043b829dc1c1a3f1717a287b7419aa0c749d37c7ccc619e38cf12378a73c79e22acf148e491be2dca0a9d1ed787f94523a0879069b8a6e414ba30a10561835ac19662dce9ed7c28242dca0a9d11978a474490e224307198f3c43fe21eeb04f5837ac196616b304d985b2c1a560aab045585eac5dea0a5d0511820d44b820e4906b882dc4116e248d05bb48cbe2dca0a9d043c834dc53720a5d185082af45b9e0cb3042585b2c1a560aab06b5823ac518222a105618e78413d60e3306f285f942d662ef504c58352c11560a6b0f918a95c642a0d59049c4b73e17960c2b041a829d448e929cf854e87bac1bd60cb304d98272c2f56)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7ca0a224c28243fc61f3321289a9c4138a082506128325c2d2e09b705a78247c1a3e1f9f042f8397c12be089f06878383413521ec528b885f849422536131b0832bc11360a9f041383274113a1fad057682004181216e52384829cc1ce60b731da8832cc2d661fb305798202c1b561eeb060d85fcc19161f6b3ab88f3c4e912089106489b5c4b3a17489840082a74c11259d105108945416063a01066185f7461416089840085b942fc60b410fa08950c740217a31a088344a8e134cf10400830242dca17e321f8832cc17e6088b06b587faca01208d1044883244b3a20c2105109c8243e120a650fe48302c141616b305d982eac13d60d8b1e788b80442021739068982d643eb25bc118505c8262dca0a9d0bf185bcc3de60df30b59826cc3f66098b0bd585fac5c023cf1068982c0c3e4a7710a804c20042dca17e305a885e44eae259d10b79837cc16821f410b5987ecc4a863a01050d85fac2f463c10a1f8c2004181216e5045982bcc10161eeb060d8f3c4e5e20b51042885e44eae21f092ce887fcc2e4a0b410fa082ecc4a860a8b0bd1833643db21fd9061c87b4c7d6172f18400830242dca08d1044883244dae20c80a678c2004181216e514dc8dd849ee20cb3040587bac52c20b6b0bb585acc136617f3063994dc29ee30801060485b9410e60bf306b58a58413d616b3060594dc6eae208d104488324411c26d718f8483084442d7571860485b9416a208510bc887c24b3a21725071885d22a2e326c5045987acc2f660cb304d987ecc1ad60deb04358f3c45b725a71a66885b0ad4e3169d3a3882b742dba17d7040787efc171e0e0d04d496242e8e36731070685efc2ebe088f073b85b3c18ae1f5f05df836fc10ae1f1f04d487b142fc27bb0bbd8c35ac13160cc30fac82ce2f7637ad10400830242dca5211043c826bc14a21f833a589cf44b3a20e2105109fac46a9e0d3906f28299411a20c910fac87c244cd20cc2bf58c262c171616b30fd985f2c1c560a75178e51ac6181216e51bb08a6e411a20c910f84829946a9e0e8b04c5832cc2d666180ba58c2a7414e6097305b98ed44196609b30fd982f2c18561eeb04b587dac14ea7a211e788330c3d7a5fd0b398c2004153a169d0bf187f8ce1a208dd066e827f415ae1ed706fb85e7c17be17ff04ae85d742e260bbf04c7826a43d8a09a137e8829cc1ce6097305b9832cc2d6609b30fd9822cc15e60dab0f758322c12d61f6b13628f3c4c6c25011328894f44e3a208213d889ad4418de59d1052887d0474020d13128a85e0c137a0cc32fe8c340c3df96fd1bd6898d84a022651138e8831bc14a253d1041092f46b3a273d1844882342a7a30c0106a08246c16361f1b068d85c6c11360c870f8396d843e6a0874ace8c200419023af904705c746180208793a68835041a321f990b5d836ec1a360a9b06ed87b6c85417ad19362822cc3d6617b30659826cc3f660d6b06f5821ac5b726e50a668dd5442fc574d1848d8af141a3634d51fe285aec17c60805042c5c3461802169d25a8829541caa0b970fdb87d7c2e1e09a927908226c1d0e17e105da5ad46da224e50a5a8db5441352083705078223c102e7f911ee05b5468f22781122a85d546da2235d0aaa8c32e4122a1eb8a2a8c30041412169d0ff19f84418ae0e8106c08322413124d91040b5b946446a2fb4a728c5f8c14e625b5141c599462d3a2c7106338346c2e0e0e270f9a87b7419aa0db4a128c28243fc60bad0bd685d5c11ee17cf0b6f823fc15fe1ebf0647838343d8a0d1d0be391844104d7f9186ed85f6c1a36089b064387c6ccf230d273e5051e4618020a090be887f442f120df70407839dc106e0e0d0f628cb1417e14d918f628bd14658a17e129b087fc410126361043a8226c1b8e08270fb38a444113a0b6d1638827342f260c6705338259c630e0dd3068d85c6c1536175b047d85c1c1ab60dbb057887cd417620b7d0bcc837e4188958918f628975418ce0e67068d8226c12360827164b832742eda29d4bb88c294c19860bdd185051c462eb20cc2bd88c200418020c090648822443e120c810be482084578a0d40b688c2a74158616c307418f6e2ca230ad515dc831d454861edab488c37ac2fd609b30fd987acc1be64e10bf08dcf84111e1ec5156b5384610020c0906488224441894611868d8226c12362c9729b0528462fc208791ec95484687022d933e009790444e6089b0ff882024158e0dc704138d372f02316cf0507838343d8a17e111c2540468ec20a090bed8209c193a089d0bb68392453aa092905f187fc417460adb0b8d8369ae7c356a138b054f86b1427160b1f0c28243fc60b1305b69e8042e394de1860085a742db60abb04dd8349c1cce6081104487fc43dba0be3043c87cf42f320ca10fc282a62edc30a090ff18ab943dc2091b0f8d85a6cb6820d1b044d87a6c12b60cdb0be38319c3ece0b2705f18378c2f264b8105b685c7454160889049482ec417e140e1854a9fd863d2a2c0105b387d9ceec30d1b044d8321c8a414761844d9ed86174e3a24adb0c28242fb608271a4b83272a6c30e87184b58d861cda08d5064e831d47ce20826a6b0c28245e8a3097044d85f6c104e089d05f685fb4af017161870695982a2c31fff04a787f3c145e0b2f0567838343e6656619f8b93c84cd42089b074397282d4c31fe305f18378c19462870b130c28243fc60bed0bf685e4c1c920ca31c4a551862d3a1fe32bd082f8c1bc616a3065187b7478d20e2704938346c2e3617c70fd38bb542e3957a18b4e8319c14ce0d1b0b8d8391c1c4e0d47044687b742d461ed505265768612361f1b0b4d889741a36089b0f4d8319c3ece0b2723c0526862f267ea119c187b72c3430e6d046a82932fd431fe30599824cc2f254ea18596824b4167d56a1bc5099a863e362631044d85f6c3ece26d714885ca8619820db0a950c235418e962a184628c2f285430cc522005f286f1425ca1860085a7418ea0875066a82b5489433c570f6e5e286b2420c00ac50cb25c1c1a1f1b044d93c82a143) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2dff072490a8410121ff104f7835bc106217b105b883514443e0885108b85a7ac1733cf12d38502e618120b090562954e2de7328d1339c82b14ae7322f9157259ce6158a7939359c948e43e3d6b39a29c94ce2967331e7050a89792a67352393020824fa867308093e9cc378cbfb24de104b196804854155398400998e418114539b09c938e2f2730a09048d8af144c620d1b04948c12ac2730a9d0bf1837f417fa16f7124d538e610020c09351c998e63da209d106e882f44f0b16a3993a8948e491d27ec0a91cd4324113616db0f9d826ec1cce08092fec90a841bb6083b068d87a6c2f8e0ce71bdc5c0e62dca08a51fa8580e62dca09650f7687f22bfb30c010b4e9820418f24de106f1839741afa179906e085fa297b316e5054e85f8c13860dc305e185f0c14260e1305fb85cbc147e099d05ce8304c3f7209a105629f9649db24449055f5fb662dca1f83053282ce29db31f61159085e841cc208b3055987acc158a0cb30b59826cc14e616cb04e5834ac1556090b06a5828ac3f9617bf053a9d56411a21f110648828243ffe3e61053685f24a6b209b5054687f541cfe0b7f2810839b468960e4904588e26aa6b30cb5177a9e88410620a6f0404821e4bc81755985a88294440c60a6f060c8252410f2224316ff87fc4183e17b110765f9663fea0a0d2f1082afa9cb316c52d2c5d9662fc63c9d06318344a8cb34ec90fa55e9661c1a5b48ad2cc200418125d190ffa82684d0b21ed104e88374417a20b09051b82edc2dee0bf73c2cc28041c1222eeb42cd4e64df32090f0bb09816640960b1ea02cc22bc70720a51059c5be66ab320d8f0bb093a62af3308791c298b64cbe32089b365487eec3ece7198a9ccc5b94153a17e306fe82ff41d1e1fb930d48cb42ab3316e50fdc9a66489322b212a4c5a666893232d0a4ccc959c10017199848c835946d2a0b630fb18296499025500a74ccb92c157d76998b4e87f8c12860a150b5282a94fe421793060e8d1e416c6083304b38290c1cfa23c2a64cc333ce9330e0d0b67552663e1e0e0d04475126611661eb30bd98bed4196609b30fd9835ac1bd6086b111a57c6618ce0967068d82a6c1c4e0dbb205451c663fc60e6d065189a0c2e3a2bdd3f9085e4c2fa60a15254057466e1d27119070f8243c8a321761058f5146645f278a12da487c7ad2330c0106609e1a2e2330801060485b94dfd21ed104e88374417a20bb70b7b82fdc1c121fd7107787ee42ec20877117c9e284181a30eebe0cd3064b833089b0f8d98fa298330a0704138a444113a4419850487f8c82422b910fe98e392e033089b073382f8c1bc61ea32ff4c2a8c78d16fe9a5f4828fccfd20d8eabf4c2bb4113967e9917c85d84157e78a12da485efa97d34de90bef90fa41d1d63e9bc509948287d309a10bb0822fcb6920dbea6f4c5b94fdd2170f0fdc8268483d2089b29b08e14c3e1e08791ba88383a83d350c904475fba62dca1fb91968822cc3d6617b30659826cc3f660d6b06f5821ac79e20c0d2d3858ba618021f1b04dd83a1ca4820d41265485e62a9d30a093c509f104ca4178e98f51963a615465580b474c21e42d5d48e9843c826bae1d316e5051b8353c1c5e172f0fdc826848ed22385043c8dd443f1d476991ec826ecc99216ceb5b4cc6141b314b69863a821d4fad217c1045e91282fad30c013ab482e642d420d40bab4c5a7418ea087505cc85b54b2d30b7d0f6e5a5a640ae089b0f8d8e7faa2d3091b0f8d85a6c1a36089b0f4d8319c3ece0b2705f18a05c1bc57a69860085a743dd216e93da45c9a614121ff112439e2a284d308990f6e5f1a62d3a1fe306f182f8c1aa628170bc9961a4f2417869856083412b0d3169d072e87cf415320d98a834dfa841b296069850485aa411520e48afd4c7c6cdf5309bb06939c202ef530d651bb855ea618020d21059083912f7530a45042285b8c142a0d9935e082812c7530d2106a050ea6170a0d94bed4c7b1417e15da985b68220c2de94da9860087fc4617a65a9865082a628b5309ad0feb5e6a619061ef4acd4c7e0c1a72327104c58a74479e161a9b3e08230a83532ed1045987acc2f660cb304d987ecc1ad60deb043582034dca16aa986b28311295530d1b0b835caa62f260aa30f7158aa62f760a7b2b945f2a63dd21ea304825b2a62d8a0de2a654c5a8410e974a9871387b72a95316ad043a592a6b1522c94a254c5b147b2578a9871483922b1531f873454cc684193948a9874394a82e1531f1b2854c26ec1a4e40a9842c9cf043f315f29850487f8c2e5a2614bb94c2f842e3d5729852c87ce2ce530a0d049f51ca62fc20816bd94c28243fc617db04138f704175a17ad068e50ca63fc61ff11cd88336c2db60bed068d8226c2f260ddb1c7f564a6a542087eb494cbdc4b45216950f4a8225410f26e4938a4831bc15ae1ef7051785e7c17be17ff3c14568a6ad92179f0bff9a0a42d2a1e95044a821e4dc927149063782b5c3dee0a2f05ef9e0a661c232d122245a0a62d3a1fe32b648200c14060d93056b87bdc145e0bdf2de4832547b8217db3de4c226c93915bc98b629112414121f3324e48226c2fb6097b041383274113a176d0724834a416520ab906379a72661c232d0a4e4c30043e3609bb074387e6410ea0c750b508860a9d930cb33b64c22cc65a156c9850487f8cb9920bad0bd698b24dc920b1d054a9e322c5930995064a9e3241a395cc9ada483254b2923dc0ba64c26a4158a1ff0b264c226ca19144c9870696322f1935521041356326cd4250c9044d83a1ccf2150c98fb39e522c1930c0106438261c1b0e0d1b054d87a6c12361edb05dd8e22af693760106a056d26e2c266a1160082d9c3ece0d1b044d8321cba930d272e505b526176a0c8707438346c11360b673ca4cb0049e41594986ed9dd842fb54949851585fd2e29366a13624545262d421f98b0a4c2004f4420a51071092f42dc930a090ff182eb42f5a17cf047f82bfc3d7e171d070685f1c104e0d1b044d8246c1c4e6448b624dfd849e423f17044d991261d0e) (ReplayFast.packedGroup 6 0x1fd5159082acc3d6617b30b59826cc3f660a2b0fe5821acb52a7a210437829bc54715a95854e85f8c2ffa0a74b94acd12c7d16510133c050a5616ee0d370fea9e882d92b080106048340418220a11066b8275c50ea2a38b44ac3234c12a0c97056b95c52c12b771504e285adc129e1f9f072f95f92ee2b40152b8ade054f1f24914a38adb88486297b15866d8276c1a361e9b071382d9c1ace7b80a18ad6d04a0424621044d8281c158e1f67390a8b59cefca79c1053c9a852922b46150f628bffcdc42090d2da09408414f2462116c99790411364bc0a30ad7054efca1ec5350ad4084a02a4620b90ac336c13b60d1b0f4d8389c88295c158f628d12c7d167d0504ed87a6c882b0d6737205e056158a1f3338905a056141217db041390c12a02b089b300ac250c9681401584fe87bdc145e179f0bff95f92efcb0e6d33f255f965e724378b3f2c28242d3a1fe32b529079415ba16dd074985f5c3e2616c512ea8319c1cce0d67068d8226c3d36091b0f638209c13b62ae50b8e9e8043fe141e586008282495ca0811048885c442fce0e1706cb85b5c17ae2f39359252b9699ca09fd056b87bdc145e0bdf0bff8bce4c7894ce5860085a74eeca0b95052a83954132e0bb70ba78347c2dbe17df051f9bd945e720b5eb7b2c383448520db4bbb2d0d94e6ca7b65372485cfaf6cb79250b8f82b14f4c94b65b16085c72e6cb0ccf264c85f84c6c143658b62915942f520a17051b87d3c1c5e172f179c51596db4a7a65064b8253c123e1f9f072f8a8e4175617ab043585acc13661fb3051587f2c2f667064bd32d4084e2424621044d8209c3ece171d35308319c14ce0d67068d85c6c3d360e4706a38276c111a7b053ed29d322e0cb60650b5b8ac82c0cb169d053a8ac8416ee1fd53d1095184b6820d37072e8ab9410f23ce1285497c642e3a089b0fb39a982fb4b080904589d012db4b0a090ff185eb42e3a17c70fe38209c1a36171b044d8246c2e7616db04dd8399c55ca3a1104048268cbfb156a5850487f8cce0a60a50bd685d5c3eee0bcf0be787a7c15be16df0fbf833fc2e3a17c704138346c1136091b07439c29486f2173eb852c3834592e5928b052c300414125325048885c442fce0e17054b8365c2dae0bd721bc9ac963f2e08d507068fc42a64b5e2504e285adc129e0b4f048f8347c3f3e0e5f3c9290de42e3d79258706832742f8e0827068d8226c12360e87164b94a82bc4b0c010b4e9d714c78a5a253e12829541caa7178ad12c5a743fc61fc3061185afcc3420e0d2e825f096f04a7425071785cbcd0497425a2129a094a7c208bea212d4f84157d78258bd498094119d6825b812828dcfaf17025b7e28357cc04b0e0d2c508a444113648a8b7e2d9f14163e0e0d2c5090be2cf8b0ac529e2821dc893209a11362989e4b60953c587069a5a2c78b169d0ff187ff418060cbf0706992a2eb8b49c504fe87bdc145e179f05ef85ffc86f149c5840082a74e58a08810bd4821a418d20e4f0ba7830bc1a5e0b2f04e782b14958a69850bc752b1614a259a8b962c2004153a774505ca87e5410aa1f4f050f8377c107e0c3f0f6282684b60a0879055787e0cf4420c2b0515832cc2d660d6b04f58dad2ee8b4d453fbc9ad14e68a172f051f91512d68b0e2f0bef91512e68b5d453ea291514146e4378bea2c2edc86f15d4586a78387cf2894d458f6185fdc14be0bff21bc51516fef279458bf187b14f88a0e1305fb82dfcb6822ae50fea96c1410f20a6f0fc1829446cc208d10bd08ac841cc20c9105598f9842d6616ed24a45f1162fc65845048985bdc51725b411572821bc10f25b04ac22d6a1410020c090b72946143da209d106e882f4416120a0104808382416ee17372da08ab94b60a0879069b87e0c14a209251938828cc1c661fe51e788ffac5efe1eeb0b91832cc11d56985843c96d0455ca5b04a8c2c30242fc609a1159082acc2d66098b2d82821e489320bc50fe290162b50b1fe30b589fe0413464f05044d828ec1b8e08270fb387b9c2e3a60853f9085e4c154a0bc906e982dd413c632e11f41582162d4a63e11c3a9f6a41aea2afea782c251c168e088d04a659c1619ae09d73b205ec1615622dd4ad82c2824490e5e41281087fc4408e0e48a182ca6c42e397d059b8e8b59aba0b68a906a35b416113a0d35040e5d41618ea08750fcc821642d4217c106a05a41614120e6706b38a75411361e9b04138276c4aa96e058b4e8246c2d36225d068d87a6c190e0b27063a821d419aa097d0f6e5881619b61edb3e02c346c15360e2704c397282e80b0c0105048246c1bb62656bc02c310c2d715805843c85ebad00b29b937c052016141217db0fdd825ec140e0ac7041387a9c7d0e0e48bbfcc22d4f7f21f3338b085efaf7f35ef90f999afe6e2c21f1ea5fcc30042d3a1f1b0b6d82c1c110e0e871d088822410121ff124fc8350415421fb50b9e82f5293f30c010b4e82a0417821fb504be87cd2bdf31f333d2c85b9414ee16c5357c9f0643f721ff53e7c5abe61372087904d783034d3926a70a17cda4a43e3d7cf986df829dc3e3e449919688223c158a7ec0a27cd7de4101178f9854a8b00416ce1f6706738346c11361e9b23e05fde63e666f78afbccf1049b516f798b72939642de24bd90606975e4fcf20a3706a7838bc3f726378a9bccfa5498316379bebc90de689322b20bebcd1124199d5d79860085b942d3a0a55072a82edc1c3e17df0fdc912645642717985af87d7c2fc2417987069b522fcf316e5379c959e43f72613914c1559e62dca0bb925dc96ee413421699302c82b14c8f2627984009112469725c7985288ed448d6273d1051096742c8f324872224824fc8702227311219f004113608090ff890a84e4d232dd04fd8371c104e44a931f08dd92f77361491a5c56ee610ee17e1205c52ee6100209a10bd08398481720c81045982acc3d6617b3065985acc13661fb30425835ac13160d4b06f5821ac158a0c09050485b94153a17e3305c83714178a17c50fe29016410f2227312438890cf802))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9b30f598cb42e1db40ed2876c5ab42ec216bea076dcdb418021f3304f18319c12ce0d1b054d8246c1b7609873a825adb63f7e0e0d39b6d5f942d7d536da7648222ac6db0a090b7285bc417721f3304f19c9b418ce0a6707338359c3fea0d1b0b8d8226c3d36091b06ed8356c198e0a0704138276c101242a1213683834f3822d5d313682ec2e4db1f3334828278ac4db088918be509b62d7e7dd5276a571b61802169d052a839542dbe1fdf0faf905e416bd586d857293202d0db1e95043c98eb415e616f30f79827cc196616b304d982ecc14e60a2b0bd5820ac5472612d0bd787abc135a6a70b1d6dc6b418de68e9058b85ebc1cde65ad04d696ab2cb5b1eaf0f569c584135d59ad86f592ab4825a0c14b8d6daab43dd609eb06f582fac196616b304d982ecc14e60a2b0f59820aca2595aad845a93b52d55b4f2d2556c30242dca17e30f72829941cca1f09068983244160648ad046887f64147216d91b588330a915b0e7305b985acc3f660c8b0fb58c45c10720cc2a796c30242dca17e32a96829cc16e6770d065987ecc3e4a1725074587dac1a261f090bc1821448e220b38aa96c5b94825a0c150fa5832cc11660bcb0615944b65642612dad4a98522825b0c090b7285f8c3e4a1725068987c242f060851046882d6411b2309510188330aa45b0a090f9482aa41c917c2d8fff87b14afca1f3f295a85a64e52a097f20169bed2b05b0a9d06ee85f743db1702d854e85f7417ba16f8a016c28242dca1fff2e7a85f64d01a1715063c9153410120cdb056d8276cf62a3d49068d85c6c3d360c7f0bd18376c1af60e2705b387dec1ace0be305118a05c103e0b790fd29d3341c9217c92b6685bbcae1a7accab66c5a743fc67ca92c745eb362dca092506a29dc34b3a249990bc88352c11a216b3064885bcc578174cd8b7287ffc1292574d0b77824941a8a7b4d040c839c4150a094b06a5832cc2d661f4b04f58a012ae9b169d3e549e4844f657b4d840085b94124a0d453b86967443e820d310ba085be411a2084b0428832cc15e62bc0a2a6c30042dca1fff37c687fc419b60adb0f6d8276cf62a3d49068d85c6c15361e9b048d822ec1c4e0b6706ad836ec1ace0be3140b8207c3f4a544d06a09213410427c8caa26c30042d3a0a8106e085e641afa0a98a426c30042d3a0bb106a0820143d4642690bcc5be3618020a090b4e98434e31a088904b89d0141a820d1b0f8d85a6c44ba095b0b5d8319c11361e9b05f187d9c164e5d8105d8820143d463b830bcc5c63618020a090b7287ffcf61a0d41041085dc4103e1fa53e469d0141c920d1b0bed8336c167616bb06338226cfa717c8d840085b943ffe09490f9885bbc124a0d453b86967442e8208d104288af0415e60df3065987ecc3e9617eb14025dc36440a16e4ab86c7e0c14a274b139e85ec3618020a090b4e8246c3e365169068d8226c7d660b3b0b5d8321c18ce17db05508328417c60e490fda85e643e62173d0bf45843616820ab1065885cc4ac1a2ba728b490832ac1b08010fff835c4103e1f830528967441c420a213f588b172841b0a0907248ae9c1bb617db19808346c11360cdb059d8319cfa71680d8600828242d3a1fe321c08b64c448622733e008226c3fe20809215087eec18f609fb0ffd9c1d41cb26ef512ce8e42cd9520be3055885cc42d820dc105e08b8f44c6a1fb507148346c12fa44a9071387b741aa60d3d10c35bbd618020a090ff1825c42ee20ca1072487e6415920dbb06ca82a6c15ca096705e99b2a2b9eb0c01050485b942d3a17e30ff187ffc3f5e43d5043c8226c5b26224311399f0043ece1ff1040497c64854217b1365482f8c2dde17a3383a95e64103e0d45263a929d41a82082104b882a8419420e490fda87e6412920ac90b9e85aec1b2a0d1b0bd2823941c4e17930f6e87e4c157a286304d987bcc1bd60e1b23a08af0294eb0ab10b98927e495522634a13ac300418ea087505e08c73298eb08010b728379479e209eb0b598242c1a96528105425c1d618020d87306487a6c1b820bbb042c5bed618020a090b4e87f8cb56a43d5043c8226c490e224311399f0043ece0e490ff882024e4d25f192150825c494226ca905f18e42c1aa60ab106e082f042f262635042c8258c1a360bbb0b838389c3d361edd06c388a1ab56b08010fff971e43f5d72b5a24c89b12a56b1e953f5082d9c2ece1f6706738346c2e36089b0f4d8336c2d760cbb0f8d820ec3fe2080931508300487aa1f991e20996a29e6b76350fbf87ccce52a08792f208b64c44e643d53e0087fc4101248012f8c8226c1bc609fb05238371c104e1f67260c830043fc60943058698f842f26243d05e9835041b2a17311bb25d8d6153a17e32bf28270c1b860bc3067f9a2541cfe1f33043c9790444e643d53e0087fc41012089b0bd8820c465ba0a4706e38209c3ece4c19108582dfcbe320de30ff18250c161a63e10fea85e4c119a0dd30f9585c7419661fad06958263287ab087938545f7563ffe0dff060087ccc4baa0c6704b38359c1a360a9b0f4d8246c1b7609db0404821e410b21f9906e098f029dab5ad50f6185fdc187e0bff1f9c839bab5ab0801054e87ffceaaa17950fca8215418aa0db7056f87b7c1bbe083f055787ccce52a0cdf2390832cc14e60d2b06b593554181208df160587e0c14a27a210468828ac1c5650a10b5987eccd64216f305c58f3c43e120cc30fac9fb629aab0c8d238a5d556caaa55558f9992552caab1fff0b7f827fc19ee3f390fd75255610020c090fff991543da209d106e882f443eee0cf70b7b82fdc14020e09344a9495445de72951c05549565472729505d585eac2d6609b3051587f2ca8ab5a95214a591563ffe7b952bca88964a0aa1f7f344a85bfaa0ab1fff2fca8fd14ab2a7794afcac7ffcc72a27513bcada25413fd57958fff87ebc2f5e6894bdcad36543ffe63952eca85bfc13fe22c2b1cac7dfc19fe27510bd757656fef27295104553656ab2a729522ca556563efe0cff179c51656d32a0b7f06bf8bce2d32b) (ReplayFast.packedGroup 6 0xc75043a8346c15aa16bb28a483502be87169d0ff187ffc3ffa080306018280c1b260b93056b87bdc145e0bdf04ae85d742e2608930f7f8bdc4b2860995064a85a54f7927b28aca1d2c0c131e16c528a15c50e181a72b4a8a1d390c11aa2c95063a87e1c2e360a86a721c7ccccc86784332215990e1802091b058d87c6c1a36171b044d8321c3e0e5b610606821d42faa1f35045085a84ae05644386009160c1a817843860082b5418ea0c87054383a1c130e0d87068d85c6c11360a9b0f4d85e9c3ef61f8706d396d8412ce0bbb057a8378c17c61ec10b6082b8c174608590bcc85c541b0a0c04a2c1c282485060c8707438261c1a36089b054d8366c3d8e17a7041396d8412ce089d06f182074181a0ae30694824a42e321ea10bea95c0a85070c01043a85f5415420d35045085a84181a5703044d826ec15f60867073392724f6c2179906f182f8c122a0ae305fc82112ae07097b041395544113a0c6f0576967b2960716f1060691122a6070b1d04ca83472860717c73e81c346c123678a0b681d140ce2065b48ba81c5f841a1d5503848d8389cf9414503ab5082654b2077b293481c226c3e3678a0b881c5a54b991510387368235419e9410386069a662fc077a590baf5780e3ece089b2701c7c6cf1426fa8ab01c3834159d6603ae0185b442d6e4a03043b5a80ed12a1fd6a501d880c11361f6721015880e3e367c02a101da274f807479d1dfa5700ea07a089b0bed828ec3ff60a0705238209c3d4e1f670f73951f418ce0a6704b38346c2e360a9b048d8389c3e4e0d4706dd983f487fa0be70bdb827dc3fee2f39063b50ff62d324dfd04e28325cbef94dfda3ce927f4112e0a1f05cf8317c163e25b90487527f62dca5cfd3e7e9cbf41abe0abf045f87c3c3f724afd0f5782684be3146fd854e829743dfa492106d552bf6134267ecb97ede774c3ba176105878bce2f9fb46bd0bcb573f6137208792c7e9e774acba1761070783a3c5d8958fd8bcb8357c157e08bf20de87c3ac1fb67053bbe82714befb091f072f978f42e3d777d8b7291df41772737ca3bec7adc2f6e09f70ffb9e0f418ed737db2ee97774fef209a123ce83544a732797d32be952f4fcb9657d858f85d84f0b9797d8600828242d3a1fe304a1980541cda6c7d0b8e85fb417da62610724922042f26170306ba821e43dba61c105268390c2ec609b10566896542ef96c7d8ff1839b419462f64aa3ec7f8c2d32463d3f5e85c7c2f2e0d5f055f822fc163e689d33c091e741c4e1f0f068d85aec7716179306a8828242dca1fe30fdc8378c17c608e304a98354c2e3a17ed0724906f41b2a0ae504d0830043f320859068c835041b822728a0dede3b4e4397ebda75e8247cd13a6ddca75edeaf4192e689d23ce91af62ec21fe6bd5ed62f4138a0b9f062f9a2748f3a090f265e8327c165a25b93fbc532f677166a613690552f62dca579d381e512f61412586d0724562f61bc60be306b1902f41cbe689d22ee502f62dca1fe32f1e9a274cf02479d0bc985d84124e0d5304a983a3c2e36171d0fdc8c2e43e8e1ecd06e685b341c1e4379043c8a8e41b2a0bab0bd585e942d6609b3050d87bcc1bd63cf12c60578f62dca1f9f3ae087ee410f23f390657518f618020a090be887f442f120be70f5b85edc13ee1ff7063b99e041c4e0d1b066d9f6a4b07a0836bc1edc0f42dc9583d8b728b0e45472703d8fdc90de2a07b16e50f8d85b6c13760d27073382ee42d3a655d22c08378c17c6176304718288c3dba1ea326ee85edc123e5ddd86af9b7768f3a565ca6eed67743fee0e5f32eec2afc8bbb479d3ceec5d841b1d59dda0ee827dc3f3e08bf23ce987762ec20e8ea0eec300414125add0be887f4417ce0c773ed48a8e458720836ad6ec30242dca17e339ae8a8e41b561fab0435832cc17661fb30425834ac125617b30b869dd74138a0dc50be28327c13de0d6f23ce83514121e0a31047c5dd7613421eb50b5a96d745da24c5cadaec5c5c14ae4081262e5cd762e3e1797058f82684e52a1f0f3aae93576782e2db8baaecfe0cf1da521cb2aed9c1413425e5d0b8f8357c157e08bf058f831dce52a7e5db4cc87c3abcbb665d0bdb8247ce52a565d8bb082c3accbb525d312e87fdc1cbe7f7922c09ca54c0b9525d84fb9fe72c4bb5c5d0f5b906a4d0b95c5d8bb09e17498bb43d506f185d8c9bc230b907075e176138a729504875a17618020a090be882024106d605d873f82cb41b1d7f9d8fcf822fcfef2458123ce95e7614fe0b2d074751e7655ca7294bdcec283486f15b9d860699c12d73b71490baf52e7610f209193bd48e3c414f5439d8f748fb543f315d9db8a487c7adb3b3e71288e536767f16759d868c9e9a2ab3b5da13c50596761bb617db041d8346c11361e9b06338349c19ce6780a0cec30041c4e092706938346c2e36089b064385f1c18ce0e3b0f8387d9cd9520be335309a054da42171d06728258c3f1a1fb50f9a82a8411421728ac4ecc624d13b091b0b4d8346c3d364140b04ec200412422a04bf8ec210c1c8a7a693a8e823eaee3b7019288e55c763dba1ea3348c51c761a4e5fa92d8ec30042d3a0b9b04dd82bec1b320ac10f7487f843dba1f632bd45d4761a3616bb06cc59476e5420c00a28ec28243fc67b293ff693062923b0caf0bd794476f65250c8b08ec2d841bc60c6704b38346c1536091b06dd97fb4943a0879290e9a8761c1a421ca50ed9fb4dfd9721daff6948762dca6c1d1a5c508762dca09af1f9c9b07614a21f833a5882344e7a20da119688324411660ab31f30832cc2d660a653bd85ffb6175a0c9caff6cbce4d3316feda5f697c64135e0e0d0f5759fb67e720a510fc187e643fd253eca5f6c32fc1c1a0bbea9f6c5b94e96208d139e88368465a20c9105598f9842d660a653cf6c262c6a9d59ed852887e0c2fea0a2b0b5982acc65a141ed8b4e87f8c3f86082335b6943b465a20ab30f5985acc13660a2b0fe587ccc4baa70ed073385a5410f2089b07378209c113a5a9505768fd02f1db3cf12c76c37acd1db)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc0116ff85dc44ec96c0b8b729b5ccfee609e50b72826849d661761055a8303c135a72952f2090e04f802227304e7820243fe2089b215091bcc109e088b06a2832cc149e2bff0fc98e4f287e716e50b4a821e42f1e0a0d04d087ad42ec216b5055a8303c135a7295344a8273c3d9e4cf336b99fdcc13ca46f30445832cc1d16354ea379c302419b20ad905a8832441a862f210f8482e2c3f6616ed071585fd299e716e50fff87c942e4a09251f72832cc2ee60d2b0555823ac16621f23125c5fdcedae65b731f72832cc11160cd9056c832443e8630b0adb9c5b941c66204504458322c196616b30f758232c98256d7385798a05458c975738b728bdc484e60de50bf287f9479e21eeb04f5832cc2d66088b04c585b148ce608790bc782b6416860938a339c26849d6617610607826b487027c01044d95eca84e74eb30b6282034e8e609ad3b595d1ce2ec20c090b728303cff660879335985e3c3dca17250f9289e94e5657fb3a1c08226c2fb669b304d095ece141224872f20889cc1c922dff215087fc41012726905278213c2f620971041895d8c4bba0e250bd187de4b36729d310765a6ce2dca09a112439790444e62dff21508293c1a8a084ea759c26a4ed671761060755ace1232471cb359c21e42f1e26b105819500479ca2aa4b959cb1943e1152b3870687afac5670a8315528da9419855cb38fc19d2c2d9673bb90502532ce2d3a0c6704b38346c15360e2706dd90e7410b148b38bf187f8c3ffe74330f7f82bdc105e0d9f04ef85dfc103e16ef0f9f97ea411361f673f509634cb1da5233369985e4c3ea65912b699c5a742fc61fff0fc982a8c1a261ee30bc187d8c19860e0304df938ccf4d21ee90b8c8b22c3db94e338b4e821642d761ebb068d85c6c1c4e17270f6e833541979523386338259c1a360a9b0713836ec4bce0858ba19d254c2e7e0cbf063b8333c16be171f0bf787dbcbf521f33044d85f6c140e08270f5387d9c3dce0de71ee098d4c115a172d069f828242fc61fe329b69034cb1a6680523698365416ca1765072485e4c12921f6d0fc989f643e3a0e0305768330c2f0624310689960b4d2221ef11cad51b4e141217e30ff182854154a16a5072485e4c2f921fed0fa982d8c3e3a08330fd682a0cd1a635d106615634e9d920d6ab469c30242fd623710fd9832446bc940d3850487f8c12866999050e8dce412920c910724960b416ca46fd06ca82af42d4a30f0b1a9c28243fc62273228e9847416c617930b5282a8c1b2a0be305b298a041c91495386008cb4415661eb30b59826cc14561fcb31298390412820df7065b87cdc3e6616ad3e619a87414ea4292b129c5a74a8a608dd066e85ab4d43a7453afa182efaa8a74b9322295914e80021f08a229c7ccc2d5a7f9305a788f641376089b0413932648a397f9396c98e14c113608272dc987c543d520ca9350e9724ab72775c1350e9147297270c010b4e829541caa0d1f0b6f82fbc2ede1f330b5687ed4190e0a8707438261c1b0e0d1b0b8d8226c15361e9b06ed82a9c16ce09e706638281c104e451d04b382eec7b820e0d365487e64ed3243a8a149c21d42faa7a20ae49c5a74a92608dd066e9744aa9270c0126899424cee2617cf04c085e04628a0c4ea849c30042d3a0a55072a85b7c2f6a20f91ee05dc4eb6263dc10f5f85ab4dc0a55c2ad89c376c2fb60d1b044d8321c18ce0d270b568f85aba270bbf0b5697d0a9a2709b705a78347c113e0e0d0b569748ab2270d1305818b41292270ddd052e5c44e14124b9d048c828a43f320e4512d885aea9c270c0d3d095d84ef1c60c6106d0830c47cc17a13ba0985b94ed920cb30fa58cb443d6609b30f79837ac79e24c13a55683052e8271fff0fd790f5411361fbb04bd82a743ffe095929b69e3b414b241e3040f82464973a1f99045c836442d760a83068d8246caf321f2d04bf9db2419660a7306b582344198632d106308368419220ddd05598f9848dfa16b30b7687af4929141e3a76495b8afdc70c6504328344c3e120c91188b55b8e2dca17e30fa5839ac1ad60c15063282194b9c60cc30581963b41a255ce3854e85af43dfa582d0648822441b423e60bc71c5f8c11661eb30659826cc18c20da10fa882fcc1bd63e61381c8344aeec70a0d2bf255d8e2fb60a070fb3948b4a0d15b63a1c0962748f394b638fff9cd8e9ac609bea9b1c21e4815163638b4e831d410ea1f99066a965a29ac77f233f509da8c2d8a0c010b4e87ffcdc0a5361310291c8c113617db2ae19b2a418f2486305f185a5410f20a8f29d190a843fe20809213a8321c150e0d87068d85c6c3d3608bb0b9d82eeca89a0d41065085e643e7a17e8a431c5b943ffe55c33654831e417c609b9043c87ebca746081f0fd296e8c4f0a32d0add1c5b94124a46593c7683052a7470c010ff18238c16c61f63140b85e4c1c4e092705518ce0c1a36171b059d85aec190e1f07043a831d415aa1f350bf485a842f3176a38b7287f8c3ffe0945370294d84c40a4723044d85f6cc9460a8f05a285d14103e16ef365488ee417c564a38600828242dca1fff291690a843fe208090b7783514ce457f2385b387d9c1a36089b064387c6cba916723919e8207a8e470c673e028259ab6470a090414833c296477d2325618325c2d6e091f2e915f48e129e4ac2ae91d808c95860a090ff182924104a0c2505448362419260d0f04d487ccc3d8a6e0529b09881411361ff104048209c193a0e6d06009284483860c8705438261c1b0e0d1b0b8d82a6c3d3608bb07138356c12ce0bbb365482f8c909a544d06e087e142f316023a56187e7c3e6616c5370294d84113608272ae185a5410f2089d248e82bb465a20ab30f5985acc13660a2b0fe5829d4181a3f40aae1d630c190e098706c38346c15361e9b07138259c17763f82a0e1c3004b9420c75043a8389c124e0ad5068d85c6c1a8217c704e39b412958752c30b4a95b22a58742c3372496d2285871e952b645f30e2d3a0c8704c38346c15360e2704b382f8cde420de2ac61c3004aa06) (ReplayFast.packedGroup 6 0x8e31c298226c3ece1fef37f685e4c85360be305518a61ade777c1911398e14c11361f67359d90674dfda6e40b59dc26bc70a62d9311398226c1b8e08270fb39656ada771797043b822fc85b616f105b085b943fc6623b0ff28279417ca0b450ba285fbc3ede723b0f57835941232471d3c458226c2d4a71ab0fb389422e47717d904d0922cac4770a9d04d08e14cf8022d9311398226c10b61fbb04bd8209c3ece795b34cc82cfc127e5ddb0fc18294465a208b3055987acc196616b304d9835ac14561fcb06f5829d479e20df50661838d4c5b55ddb8f5797c641bc60be30bd19c6648e3217ef069f831c49d4232d106308368411660ab306d98fe14196616b305d987dcc1a961f8b13f3883b42ef20e78b96dc26f4198662db86ee91bf285b71f0f2db190e04113617db0fdd831ec13f61ffb050382b1c1b8e0827260c82684feb560db8b4e9e3a43fc57f5b86008282444e622430ff8820248542420b324d839648ab60d4118ee837042e6216c116ae824a41c52171d06ca98f842eea2186a2addfd2c3fc5795bbf6597ca2b2b70a09240297c6411120de31f359fdac1b297e5b845a82034bb366b9b3c3595f942ec21fd72db18e02cfef216fd392ddfe6c87027555044d87fec140e1f670ff18ab9419c2091b058d85a6ca2d20d1b0b8d87a6c2d760c67065d97e6aff3717d93cb557e6e164e0de305f19f1a41b2a0bd3057285e4c12a639fcb5cdc335c2dee09a10bb083a3ceb3617d93dca5766e833646bd0bb09566aeb37729b04375566e1d1e1fd73bb15166e112e0ab706a78387c173e4a9b28cdc2c7c141a7e9aa0cdc5bc48ad57e9b84d085d84cafa2b21048785ecc8ad61fb31305821ac54727f78a54dc2684d7f1729b8b4c995aaa53756033e0c58a6e63067c18a14dc30242dca17e33f718305299370a773a4dc3834f831549bbd2c82b3ac9376f1b0f875126ef4b20dbebc4dc2a74de36179d0fce838bc2fbe0bff2f8d9f3ac117d5f1bbd9096faade37169d0ff183544e6360add0b6e87f0c10460dd705979bdaae637551b0bd48285c146e1f4f3a8d822d499325378ba8ddc46c199d551bb08d82e54132e0bb70ba79446c16be711b85069d5aaa23708b52e365846e14125beb23f597fac84365c1b0ba68d12ccc06432918f382dc4142a0e491b418376c1b9a333ca10dc7fd496726728ae0dd0f54f8022dff1139979049ed6089b215087d943f76097b04fd8209c3d4e44a938658dd92bfd70a0904449ca54b9d643d5044d983aa8fd70801044090baab7d70a093f109d004e52a43eb04448afaa87d70a0923758835cf62a08090ff8907ac12e20e490bed820ec11361e9b06938e84419ce5d80a0f5c300415620d41048d9a8841a360cdb1f5387fc28dd74805044d87c6c2db64bf9040487fc4cb3a32dca175d7b2c119d7ceb8b4c971aab9d70a0905648202419b616db04ed8346c11361e9b05b38209c1ace3e6b06f1583ae1b8e57633fb5c2394630e31feb7b5c7c4cc6d94f6b8600828241c924b6b0bed85e043f02089b21ea52dae14120e4906ed82f6c1a36171b066d87d6c15e274c8bab5c5b943f7257e4b2b5c5b14f2d5456b86569a252f2d716e50fff971ac1a2a1f15353585bfc13fe1f57067b87ee4141a5fed054795d8c11361f1b157290f52d4d73dc10bed8226c134243d4b135c5b94168a174504b7571ae2dca0d5122e587cccb0d61fb905069e1aed92a6704ac35c5b94af5616f70fdc828342ec20e8f04d6826849e696fab8b7287f94b1a632b8abd5c5b94153a17e33e158370c178617c305fb87ee4141a49ab0516956ac1b1e68953ad5d6d8c421555ab8596834b41cfe0b7f22c09700cbb9549ab8bb0922aae3570de306338259c1a360a9b06bd823ec1b766aa906cc87be41af146ab848c83594a242788b2b5982a942d4a089b0bed87eec12f61f670724829642f2677a9045c82d8c1ca20a293f8e522ae1b1e09ad21c096d8c9e6a6895044d82dfc55ca1ee10bed87eec12f608270f5387d9c8616574b048d85a6c1bc60be3060f8346c3d36095b066d85aec164e692b251595d8ad257169d0ff19c32c7cd6179304b187b743e7a1ea30fea8366417621fe905f885ec4119a2f731076528ae3fc608e50bc982a8cedc217bebe15c2004181216e52ae5827441ba209010fdc82834b79617610feb916a4fef22a39218595d2c17560de3045b85acc2f46090b06a58a81441d95bcb85169b72c165a0d2d04bb82ddccc0645812ee5c226c98316dcb8feb9a80cb6c6380aaae5c5b9417727762a2e5c5b943ffe16ff04ff87d5c19ee1fb93bb15872e3ffe7c2d05475fb2e2e9a6602af65c2004153a1fff0bd487ea410d20c6905348305c1c2e0c37071b8253c2e9e0bcf0fe7830bc145e0d2f0597838041b3a1f333ab985b145ee243f327a55c32e14121fe306d282d4c96c97f4b921e825c4162644bca7a5c3544141a674aaba5c3594f615674bac8585e3c9d665e4b04d085d8487aa0c0f044d826b486165e410bed82f8c1bc62273040490a843fe20a230bd1820c4109e17b12105833e4b3660a4eaf25c5b943fca784b2d258303c168a0a4f06b29e22ab49716e50ff1826b48702430b05f18226c3ece576306b282394149e179306a282a8c109d784b850485b942d3a1fe3050a9fa2c2de209ad21c090c2cf616689505f18378c11360a4f06a985f6c127608270fb3930641a8a17931f358213c1ba6096324029fc841c921ea30ffc8d89412ea1f750f6e8cad4164e3a1915725fa2e141216e50ff18303c168a174505278213c12320ca52b5985a94154a089b0bed87eec12f61f670724829642f2617c9045c87d4cc565788b8600836548842080705038346c1136091b06bd823ec87aa56b306bc82b04c75251c0a385c35e4a3817b0b84d690c2ca2d20de3157282d8c99022dfea185c319c1a36091b157297c629a170c012b59824641af2084506908cca2b21717d93605838949d660a0904d085d84181e09ad21c097904f802227322548226c10121ff12105838a43ff60e4915a9912f28417))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc8706da838343ebd4e97ae4b8397c19fe0a6f043c90a5cf1421f1b044d85f6ca52f3dc1314bd13242f7d4297bc4b9e9642f7d5c97ae0b9745ca12e1f7f0437821e489367897864a8f7042fb6089b38545c25ef8026106a84bdfc5c3d7e0e0d30115fc5e5ee25ce7258b832542d2a3dc10bed8226cca420e0d3854826ba962f7a590f9985b14181a57fb043c90872ba2f55170b4a96014899248e8aa8bde28412361f1b068d8226c100e17c70bed87d9ccc2e0e0d17b89385c3d7e3dc0a70bc7afc580256178b6295feacc2f7c17390b898c452222c010b6291062e42f0a090ff182eb42f5a5302be0bc2654f6515c17850487f8c184a0a2506c48324c195e0879240b9dca4d40d4817844f83834c046089eb00bc2004181216e50bf1828c413e21f730479833cc196616b304d982bcc10160e0b04a5836ac3dd617f3062587b2c16560ccb16dc9d9649dce1ee50632821948dce0d130f84821b41a4670390bc6823042ea94ee7860485b94f5ce17e2b373cf21465a146e785189c0b2f5cf0c151c408aa541a4a0d13304e980e43e1142e7860097d9c2d395ce78b72830cc1bca17e50ff28f3c4ee1a09eb06f582fac2d6609b305d9828ac3d66082b3bb357d9e13760e87069392da2eecf169d25b387d74181a78ed3ab59d1c4197d4b678b4e87f8cfcce0add0fe18208c3e2678ed05c7826a43d8a25d506338346c123626c5157283034c6da426d045a9b19afccf78ed30a085a642d8a7a670b4a826a484ce3dc0bd33d17ecc4ce53a705af85c3c2fc25c6cb133c7fd4d8cd42678f8785c3c980e7c00b633d6a54d4e27bb8ba33c30042d3a1fff0734825a4122e093705a785f3c105e092f0f979de9c3e6616c529bd91e9aef4f16ad04d69ce9c199d47a78b6794474113609bb04d085e62e74f1761050754e9e18020a0936138204412220d11058885c442fce0e17054b8365c2dae0d8106449349c1a2a169504d48205c181a76a73ab587e5aed4f08b522c382684a6c2089b04bd8211c3ece0c570b7287f8ce64e460728819b2a42f260e570bd18358c16c609d306ab87c5c1572092d05a2831c4162e32d1045982acc1b660cb30b5982ecc3ee60d4b0fc5827c4a3022a10b993c319c12ce6327868d82a6c1c4e0dbb04c398d8a9a4f711b0fcb8bd14181a6a473398826842d3a1fe3184b831d410ea089b0bea825ec158e08270fb38a444113a09530fc682bb42f260ced0be982fb4cca259ed05be95544162d6c27a0a3917eca04e5dc7055b8393c143e0b9f117c9466cf1425d9ca813c200418120c1105088384445f20879068b9f71c3fce17610bcb8bd14f1420875060685f5411a234313d105f71eae7259c6aee3dd31c998e52c737639f8443e1e5739117c9671ed20a31853f638226c104e1f6720e3c9ee452217ec78b6d87cec86716ec7854e822d4141a46c70bce9d91a8d8f6ac7058782684f20d6ac79f9c821e49c8e0e0ea963c7f5c10f277fb2b9c821dc141a4ed4a663c5d84898d74c7a3f588be4f1425160a263d231c1abe22f93c509ae72918f5d471a5c821dc117e0c0d3c76824fce68e4f4799689dd1e2dca08b30f59832cc13660a730fa587bccb35973478b7285d14168a1f6f3b8e85fbaba8f22f917a29e284e2920879184b821d411360c0d0bea8209c113a0aed053b9d41a828f16951ee082684d00d6e47bfcd8383a9c8f5739276a5d91e2dae0e8f04d495fecae7208792aaa5a91e141263870b6882e2418ee16c51d0882f8c11360c6704b38359c104e0d1b054d87a6c12360e2706dd8261c13b65f8720839781abf0f57870b4a839dc13426362abc3c227415da0e7704d0821d4c6c617d5043c967b4166d6387aac385f9c10ee7f070b629b01ce2920a76aac3de21c3f2e45878b628e84417c6089b06338259c104e0d1b054d8389c1b760987222485a74c50e169504d0831d410ea1f99042c82df4117a1edcb143c227415da0c5704d098d8c10ea08790bea967b4162d4487abf4967b2f10f60870b6282f8c1cce089b288e824fac10f7f07378391122fe0f0c9513089eca2de0f16c51d0888be45e8a0be318c28226c18ce0827288e8346c113a0e27057682684a95217d529b19d41eb3da09aeaa83c5a64c4f165078bf39a41cfef17907843c93b52b20f16d73ab55a41e3fae6a030f629fb2c701561079ee0917ea820f17e1041b9e282bc0f0c01050485f443fa217f1041b5981e1c1a0c56a303c7f8c12a60e530b7a5a81ef14216e1058d85c6c3f360e7b0b539701e12a243c0b603d640ca80d4c079ee09a40c2fb55407917c9e282c80f17e105475101e18020cc1056083012d00f083b3e0087a6c19ce7ea0b003c7ffcf73a1f3ebffdc5a743fc60e2705b392682eff71ec53f1055fee153a45fb042e8317413ae43fb055f85efc1c1a66a12a7450fee116a0a0d0bb08363c8336725b0b7e9d6acfef145fb8b7291bec95f60b950f4b87d3c143e0bb90baf9d26c1abe294504d085d84161e637b2d6a51bee2f520e4f0ba794a6c8fd54afb97b89cbee1802169d22cd9ddec14aa0e5504cb82edc2fbe70fb0ffa9306411360e870406836d416bd70fbafbd9306411360e8706da93deabef71f5f070693deeead60b5ebbbdc30042d3a4d7b0734825a4142e0a3707179ada4a6f71ff521bd58dee2fb2789aa1bddd264ead60cceaebdc2d8c2eca0c44a6bddf96c181a0d51369d9a5ecf8320e0d042b5a5ee993616e5263d87f9413ca0be5373d5f9ee2dca16f12e3d5b9ee2dca444905a29beaca4f67c19070687fbc135e516921dd95e62a4f716e5222485bc43e8a5c7b85a285d14e4754c7ba9dd9d1c4c5366999054e8cb4411660ab30f5985ecc196616b304d987ecc3f060a5106b5828ac3f960deb0435829d479e20df5066187af4922553bbb14d93aece8e143bb850487f8cf142559d048d82c6c3e365b41112e8346c2e36089b24028201c2f8e09c70fb3822247cd63b3d1b4853aee2dca1fe304d08cb44e2c208b30f59832cc1366088b0fa587bcc3e160deb062c8f3c4de765da126b0984741ac6) (ReplayFast.packedGroup 6 0x1f632d9187b8c7cca0aa3042185e4a875f1f6723fb8239abb5f16e534d782d7c197e173f066785e5c177259afb0d7934dad35f16e50fdc82834ce0a4378b0d7d040c511141af8b7285f8c2e8a0a31232c8305413e20b25069287dcc19661eeb06898302415e6080b322950abe18021f1b069397ea41a8217192d8e552be2ec245a8b257c300414121fff062082904102208490bf382a5c11ae0bd70beb91cbcce5e09ad0bb08205ace5f16ad0fcb51cbe2dca0bb906068315cb20e1f9707069d55ac65f16ad379b50cbe191e1ead379b574be116a0dad2697c2684925d752fb79b924bc2d7d652f8fff87bfc1bfe177f221787cfa925f16e50b4e87f8c3ffe442f0f6187f0c1046099306eb85f5c2fee080f05978297c187e0bff06ff87ee4f85e0e0d0fdf5f0be985e0c9504d4950ba985f16c53936950be171e0c0d20f6510be3ffe680f301782a5c3d6e099f259187c7ac05f1fff27e782f5c3fee579704ff53f3e3ffe5bcf0b6b827dc2dfe4b2306df56f3e2dca1fff3167830cc102a4dcf064b85a5c136e428f06cf5373ef59e61cf22e79973e2d8a53a6a2e7c5b4417ce0e370bdb9263c135278ed041b5873e2d2a0895236793b3c1c6e53a6a767d4e9c2da20be73c769503a8d9f17b729d35eb3e3ffe1f57046b833dc15ee1fcf306758b3ef11e2f710600828243ffe44cf042082124eaae08d6a267c7ffcd91e7f4f067b82bdc3f9e0d9f3067c7b7c96c540cf8fff826fafe9f0c01050498a3c2da21789071b85edc17020e89073b90d3c192a0a95070a82c548951434fbaa79153cbc0e0cdb319387b6aea9f2c010fb38226cec9d454f8b7287f8c8c9e174505a287cdc196e536139938226cd9520be30fb388ee2ec9f09bb07438349cc6c5464fa9b08226c10b61fbb04bd82e1c108e08270f5387d9c2d32732736549613c1aee41c7068a836a4909d584f87369a984a605484fa0818303412a20e752fc793d1c166d5f8f8b7285f64d31e0cb731c785ddccf6e0da1063094db47f0a41e30f728ede2c71f0d632ec782964b80d5d8f8ff18358c2ec617932e039ffecbb520d1b06ec8b6c2d31f094320075263e2d8a169d29b08bd14113608270fb38a444113a2c71043a831d4630a0c670fcc821641a360b7d045e9d2a2c51f75572147c5adc129e091f379b5b23e3ffe0be7064b87d5cf0ae40e12b0b5e23e137216950f4a822543ffe08792b879ac3c2da217e70b5b833dcf4b20a76ab87c7ffc10220be7064b9409c3ead6b0f8fff9f43c1c2e0e3704a79526c3f9d7d0f8fff9943c1b2e17b7048f9f80c3dbd650f850487ffcec1e1789057b82cdca81e536117a28226c10ea0827060685f54890d760f85049183c10926a0ea307c7ffcde6e0d9f25b15a83e3ffe520f379b9cd8aa41f0c01050487ffc1a220b11046b8360419124d26aa07c28243ffe1789057b8cb14d0b9680f8fff87fd497ee0af70706839da801f091905b187d8cf0096ff78b4e821647f163bb0abfbc5f6c3fb647f7844d82a6c1a4e25e71de452fde3ffe63f733038235ac7ef0a090b7287f8c3ffe51f704e282094184a0c970b5b8253c123e0d9f072f87ee4a26d51f7be7b87ccc1c1a16c5357b826e43e3e0acf042b85d7c1b7e17bf053b9bcdad5ef16e505dc98bdc18be7096b17bd5fecd00e3dc0be7bc5b943ffe16ff04ff87d5c19ee1fcf04cf87b7c2d8a1fb93ddb826542d2a6f773c7682a3cd00e522cb7bbdeddce2862db9043587ecc2f6626c4bdbbc7ffcd00e22731c29948b411360a8f0fb3989dcd3324f470b7287ffc3f5e5f1905f18378cecee16ef203b8389c1a3616bb0fcc82464103e536d04929078aecef1fe3306d82a8c1c4e1793068d8258c2d7608593ace87e62c4ef16e50fff8279417ca0b450ba29f9ec103e16ef0fd7824649966465705f18378c1a360e27140b501de3ffe281733c097604103e097f063f99ede18e2092d300b5eedec3966cb73c7685b943ffe0b613cdb9fa8444e676b704f282f94168a7e7b040f95e643f5d79b78fff82d9c3ece0d1b044d85aece1521f990fd787fa43f060a5129f65dade3ffe2d931c298226c3ece40b706ca85e94b96e16ef0b72824948cb20c14ae5bd42dc3fc56cb7b4cc9e3b4153a1fff05b0821e43f5e1f8305289634ce5b653eca85bd48cc6b060be2a05bc3894142a4e1334cc5bcde9a6e173f369b94acce42e17c704138346c1136091b074390b9c18ea0895317485b5477ad6d37a9599b15a9a6f0a090ff1968dc104a0c250b8f944dc3fea089f04d09748aa26f16990f999b8dc2fb24c5722245b8de195e0879231b826a4872e0d0ea31bd12a4872e7502ad1bc5b94b9ce75570ffa9275c1c1a6437261b87d143e666a70a61bc7cccb06e16f13538590ded06e09a90b4c960decaae088eb41bdbf5c2d326557044782b142fc257fb34369dfe2dfaf0a950f4a8b00416ce17670fb38339c1a36171b044d87a6c19b616bb065d87c6c1a4e083b22eb85a64f14250a9332b5175ef14253630fcc913e4111d49d78b4c9cb5cadae1f330b6292bece43a1f0f2a8382684d0d956d784ca832542d2a3dc10bed8226c13423852b96bc5b94128a09e505f283544aeae0995068a85a5413520ca91ee087c3c17b617db0ba282d142e36089b391d85fbc19f60b7b1c299342c3d5d57578f9995fec6972721d3f6582cfc10021f830528972cce7a259d1049a82884fd621738baabc5b14acad55578b4c9955e872e17d9332b5e55e1802169d0fff829541caa0d1f0b6f8277c16be1f5f070687cccdb3a0db4ab2bc7ccca74d6657abcb9895a8caf169d0b5d8319c2f320be3365487cf4bfd16257a62b87afc1c1a6023362bd0c0ce42d4c57a02b97e5c90ae0dbf222bc3834da057857864a85a54b8327c16a42bc7ccc2d8a6c270ffa9a87280af0c3337cb97e5e13424d12b7cbd739c2d8a318329d355e5e1cbe0cff2dcb85a54c52d5b97a94b85f6c11361f1b3c508b92c85cd4397860085b942d3a4e97052a839541a3e16df051f9a3a43f7251970b6287ccce5f551979ee08376c1a36)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x179d0b7b87e7c2fbe87010747826a58e0208b50f99826b43d8a72fb0406821e413426454e380d307c117d87018bb0822fc2d5a5556ed80fcc042d6e091f068f9c46cb43e171ef980f8404116acd010bb09dd8c172a0b0f04d485b143e6609ad2bfd82684528a7906e680c20043e020bb734df8a8e43e660bab0bd585acc136616c5051587f2c2ec21fd722d4826a4acae57fb0ffa9280c10f25454f080f0404176e5eeee080ef804172a506f05af6f806f37e65bf06af934dc145a28890b7885b142dca169929ff826541a2a1f150b4a836a4123a3dc10f54832a41c3a2ab106ed82f6c2fb6083b3c768346c2e36089b0f4d85e6c12b609070633833ec16f60d2706739b9042e5a0d3f059fb600413caf8010fd298c7bf0031eaf04d09c2a3b00316e533ff85fbc16f20b45063894c7c3d5e6017385487dbcca3a0e0522039f2a45a7a0aa304c883754803e093eb3ffc5b94bf526dbf268587dbc3d5e1745293f54ffef1da1f330b96822b4167e0d3f2a3f9a3fc2fde0c712f7f517fe65a20da10559836cc2d660bb304858352c3f162a0517bc57bfe9dfe45df0fb753bfe2ef20c090b7298dbc65a20da1045982acc1b660cb30b5982ecc3ee6090b06a587e2c13e20e79061887c2410ca354533738a812d1ff169d0ff182c14ccfe09a13abf915fcbf525233044d8281c3ece0d950b5285e4c16c61ee30f51827e42ff208590b5d8346c11f60e271f6a975eaeaff1f6f05189e5fc8aff631f1a5c5e5fec63e32d10f57822cc12320cb30fcc87dcc2d7609f1068d85ec41af608fb2385599fe2f4a091506b285d943d5e427f0fb7949fec6de46593337509fe3fc609a1243f97ea411360aa31204551fe2dca09e50ba282d143ede7bbf0bf7521fe2d3a52330f7182e143ec609850bc287e642d760d1b047d8389c77627ba8bddfc28243fc60d5131df87abc697246aab1dfccb44863e0ab30b599e7b2db7f169d238e90abc3e32571cb2dfd8cbc2d5a649ebcdfda6fc943e0d5eb4dfc28243ffe5c3f3d5f85b443f120be7071b82bdcad7e76bfb88d831daad7f16ad0f999040cebdd7abf8fff9f2fc2e9e0bcf0fe7828bcc57f601f350f8233af97f169d0ff187ffca17e1f5d06c982e4c15ae1ef70f7f9c2fce2360cbeb85fc22d4a1dd50bf8fff9acfc3eae0cf704ef85dfcce7e6007045a934bace7f60070fff836b482060a8eb59fd74fc16ae1f770b6f82bfcbb5e08b5321f574fe1812763f068485adc176e17f70f99924fc2d5a54af043b524fec27e087719d69d55ac27f08b505069973c2ec21fd704d49941aec7f723f2dce9c46cc0de406f20819efbc3d8a0b8eb91fd08fc1bae16ad2ed7508fef73a16ad2037570fe18020a090420831241c2e67aeb21fdedbc2e7d443fab4f9a67af07f1fff2497828b4ffbe09c5064b85adcb43e0d9ebfefc7ffc9fbe16ad067b53f7e3ffe67df0b568267acfbf16e50fff85ab43eae1edf05479e3b4a6be081f05a29e77c2dde1fff0f96911bc9bde097f22efd69bccf6d79dfabfb90ebc89de479f29199c2a411361fbb04bd8379cf5be0e27068d85aec10b24d9d0fcc5eb7e2d3a1fe337fb85aec3d760d1b0b8d8246c1af61f7b05bc9ad7ce1be0ae90f74829643dba08b90421831f4e55170df850485a743fc60c05050287d24ecee0aa30f51839242f261edd06148210c10656b5f8b4e82c64e7826cb2a9afc5b943ffe0b0527018226c2fb60d3b04bd87d9c3dce6069272f8279417ca17450b7787cb4bcbe1faf06069c8eabcbf091936b79033a9cbf1fff352f9040c3e5a479f048c9b5bc137d6a5f8600828242d3a1fe3208187cb48f3e09190fcc85aec1a36175b06bd823ec1c4e0d790622975ec108a1f63140b85e4cb64608290f6e85c84175262a904648f60a8f3f1fff224f87ebab73f1fff39cf9367cab3d739f8ff187ffc15260dd70bfb8297cd33e0dfea6cfc7bfc3d5a721eaacfd667c16ae1f770f4f9087ab33f0dad24975a67efd3e1ead364f94a7c925e0adf2a4f5fa7e171e170f05878205c106e632eab4fd1ca4dbde5c9f394f92a7ca0de6c1ea54fc5f84161d729f8bf08263aa53f0a0906248205c3d5a492eae4fc5f84171d6c9f85cb87edc1c7e521eaa4fc2bfc843d649fa22b85d7a893f1fff384f82e5c3f6e65ef04ef5c27e2dca1fff2e8f837fc11ae0af70f6f85dfcf1da446f2697828b43e5a097f26ae98c7c3f4a531fad3799b9ac63f5e1f218fc2a74137a611eae8fdd47c101e09a12a0f5d47e2d3a1fe3248f87f0c10460e930beb973ba923f6a1f0bab82b7cf6dd611f86d08cb445ff20a18af0fccb44156616b304c59dd1c2e86175121b785ce2b43f091f31975a87e116a4a1f8b56934bae43f4bed3a295487ef2ae1ead0b875087e3ffe08f7219785dfad83f1fff32035307e3d5a17e124975507e18020a090fff825043f120af70b56910bae03f1e952f019fa82c03f08b52f655007e1286178704539e6a2dfdf169d0f9985ab4a0de0add2a7789752f7df169d0f9985ab4a0de0add12ea82e3c925e0c671a408b25adbdf17e1041b537beb73a45eebaf7c20dc13524790b2f7c38fcaedd45ef8fff9dbbc2da20a370b5b82edc3eee0cf70f7b85fdcbddf08770b569115c14ed76ef8b4e87f8c3ffe74672037913bc15ba1fc3041182a4c1d26080f06ff973be2d8a1f330b5687b8ca9df492f3e818319a89df1fe30fff97dbc1b260b930f7f943be3e6616ad06069040ce8e15f6f8fff9c9bccede09df2bb7c5ab4f2ad676fa0819adbcf6df1fff319785dfad6df1fff2697974bc2d5a0a8eb1b7da3b43de5436f8b72829941cca7612b6b7c5a743fc652330fcc85aec3d760d1b0b8d85d6c11f60e270b9391ebc3dba1ee90f5183354197a1ee30b8189422ccdf0c090b72991bc18295a6f8b72831c43f4a41aeb937c300414121fff04a087e2415ee16ad249785f8482060836b237c8a54835d446f8fff941bc13be177f063f82ab49a5d506f8b56981bef2ae6f36a037c7ffc3e7e0b5f065f85cfc18ee16bf2cd759ebe3dae64aea3d7c7f8c7f72) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xf021860485b943ffe9fc10b6882c242fce0a37067b87bdc2feeab80cfe0c5b943ffea3c104e28225c152e1eb706a78287c1c3e1e9f04cf82e7c2f3e0c5f052f9a87c163e1f3305dc85b14141a17610487826a4135a7e9ad1e0ef905fb820a1765207f70618020a0966e08210418920d9733d7737063ffec5c105f385edc15ee09f70ffb85ab4ed7dc5c18b72ae70411febd80dce0c5b943ffe89c104ef87f7c1c7eab80c4e0c5b943ffeb14150e087b0d570209fed0e0c7ffd5a8216ff06ff87d5c1b3e1edf0b7287ffc2d3293410f9f85b15158209b9043c9a6fc3f5ecac104f285b943ffe0dad054782d14c77dcac1b84f9adbb158316e50fff87cb4155a0dad04bf831fc151e1fb934df9e3b519820995068a87c541342783ec660c26842dcaeb416c6085f648f3e09e505f285d14168a0c0d245976306141216e50ff187ffc3f5e70a9044d85f6c3f760a070fb3a5d042e8a0b450b778207ca2420d65052c83654154a16a5072485e4c16c67112cba0f1d041b2a0e25270971d063ffe17a506b28207c18e267b722ff7ad06fd42701f0fb390ebc1136626b21ea91e7b268316e50fff822d42d8a9d413fcd87ebc1b72ed40cea0c26e5da832f3934df6b5062dca97810b72b550412beab80eaa0c5b94135ac941045a85d84171e0e8f5540bd10413720db90b629b91b92832f71554085ab42d7db1418fff827f415ae0bdf0bff87bfce23616ad065f6f9062dca169d53c0b690411ba0cdd04fe87b5c1bee0bdf0bffbf604131e1fb9388d832fce53e5b9eed20c5b95548217cf5ec06a907e482ca418fa785cbdeb01f2418600b7104128217b704fb87fddfb02711b063b9b7bc925ddc418fffae1042dfe09ff0f6f8277d6881f441cec085b93688316e50fdc9a6fc3ffe2f39329787cfdfb026c1edc20c5b95008297810b7285a75cf020add0f6182ffc3f72711b0b5f9d4bdfb025c9ec020c5b941b2e16d705eb85f5daf021fb90b78ade04887e1f96dbc0c28354d01d781e5c08205b2f030c3f55c079e065ee2aa80d3c0c5b943ffe081105f38285c3eae0ad706ebaae063f72aa80e5c0c5b943ffefd8106cb85edc3e9e0adf0f6f82f7c187edd80fec0c5b155b01bd818fdcac603bb031fb97040676062f7216fd34df6b6062dca0bb95ac0bd6061c5e7466dac0c30342d3a1fff78c087d7411ba09fd0f6b837dc3dfea9813ab5832fb530308b525f682684e8a5f181e0c0ac6063ffe1757047b85dfc15feaa80e0c0c7ffddd020b970fdb8277c1c7e9880f740c7ffdcd0217d7040782ffc1bfe756b37f785afbcd031761634069a06b20e9880e340c7ffdd5029a817040934bc3e7d9a81a69787e5bd5034d2f063b6aa0785020b570fbb82f3c15be16df0fbf833fce236643ee140c2005b90208810ba798afbb903988104eb8397c147ed881055f87ccc2ec20d8f04d4826b43d8a57fb0406821e413425aacec40c5ab4af2d98818400b820416020997066b9a6fd21024a1f0bcb64206101a6c94f040c2a75b602) (ReplayFast.packedGroup 0 0xb7287ffde04217a9070b838dc1c9e1fcf051782cbd5701))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 4 ||| neg 8 ||| pos 16 ||| neg 22 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 84 ||| neg 96 ||| pos 103 ||| pos 116 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 4 ||| neg 8 ||| pos 16 ||| neg 22 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 84 ||| neg 96 ||| pos 103 ||| pos 116 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 4 ||| neg 8 ||| pos 16 ||| neg 22 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 84 ||| neg 96 ||| pos 103 ||| pos 116 ||| neg 124)) (b4 : f 4 = true) (b8 : f 8 = true) (b16 : f 16 = false) (b22 : f 22 = true) (b38 : f 38 = false) (b39 : f 39 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = false) (b84 : f 84 = true) (b96 : f 96 = true) (b103 : f 103 = false) (b116 : f 116 = false) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [9, 17, 32, 45, 76, 79, 90, 113, 120, 169, 193, 206, 232, 249] := by
    by_contra hno
    have : (neg 4 ||| neg 8 ||| pos 16 ||| neg 22 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 84 ||| neg 96 ||| pos 103 ||| pos 116 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 9 : Nat) ||| 2 ^ 17 ||| 2 ^ 32 ||| 2 ^ 45 ||| 2 ^ 76 ||| 2 ^ 79 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 120 ||| 2 ^ 169 ||| 2 ^ 193 ||| 2 ^ 206 ||| 2 ^ 232 ||| 2 ^ 249).testBit k = false
      have h9 : (2 ^ 9 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h32 : (2 ^ 32 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h45 : (2 ^ 45 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h76 : (2 ^ 76 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h232 : (2 ^ 232 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h9, h17, h32, h45, h76, h79, h90, h113, h120, h169, h193, h206, h232, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 9/2=4 by decide, show 9%2=1 by decide] at ek; simp [b4] at ek
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 32/2=16 by decide, show 32%2=0 by decide] at ek; simp [b16] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 76/2=38 by decide, show 76%2=0 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 232/2=116 by decide, show 232%2=0 by decide] at ek; simp [b116] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek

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
theorem Packed33Bank.L0Proof : Packed33Bank.R1.H1 := by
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
  have result := Packed33Bank.L0Data.last (CertH5.Sinz.extAssign p w) (Packed33Bank.L0Data.link m sz extraU0 extraU1)
  have b4 : CertH5.Sinz.extAssign p w 4 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (4 : Nat) = CertH5.slot 3 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (3, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 3 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, true, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b60 : CertH5.Sinz.extAssign p w 60 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b116 : CertH5.Sinz.extAssign p w 116 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (116 : Nat) = CertH5.slot 51 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (51, false, false) (by decide)).mp ⟨i, (coord (q i) 51 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed33Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b4 b8 b16 b22 b38 b39 b45 b56 b60 b84 b96 b103 b116 b124


namespace Packed33Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x74b03ff40ffa1bfc0bfd01fec3bf81bfa05fd0cfe04fee01fc1efd077e81bf06bf415fb017e0e7e833f409f811fbc01f83efa0f7d03be0dbe82df6037c1d7d06be815f065f704be00be879f41cf80cfa1a7d829f009f438fa0c7c047df043e003e834b40a58325a092d804b078b41c5a062c1a2dc1458045a1fbd0e1607de830b6042c07bd041686ef000b787f302ef40f9a1bcc0bcd01e6c3b981b9a03bd0ede02e6e19cc09cd00e687b303b340d9b0d66056680b343998199bf02660466803343e981e9a074d86d302d34069a1d4c0d4dc0a98329a094d00a60f2683936064c1a4d0526809307137831301134109a004c0dbd0fc6c1f180f1a1b8d05c601c6e1d8c0d8d02c68663026340b7b00c60cde826f43d181d1be068c0a8d00de80a307af4391b075e06468123411183e1b81c301af4361a0b0c030d0e86c1a180a1a090d00860f06f07060306868341418041a1c0d830301034101a000c1ff5c1fe80fea1bf505fa01fac3be81bea05f50cfa04fafe1abc01f50f7a83bd01bd435eb057a017a873d419e809eb823d02af401ea1f740f7503bac36e816ea03750eba06baf02ba0cba80af4397812ea0175879d039d40cea1a740cbdc097814ea02750e3a063a811d6087400750fda83ed01ed7c3768176a03b50eda06da816d619b409b500da87ad03ad7035a0d5a82ad40568396a0cb5812d022d4016a1f340f35e07341b35059a80cd074d41a6b029a0c9a824d402683c6b838d018d4346a0a340235870d030d4086a08340035f87f503f540faa1bd40bd501eac3ba81baa05d50cea04eae01d41ed5076a86b502b5405ab0e6a045e802f409a811abc01a83eaa0f5503aa0daa82d5603541d5506aa81550655704aa00aa879541ca80caa1a5582950095438aa0c540455f042a002a87e541f280f2a1b9582e500e543b2a0d940595c3328132a01950f4a0f9e83a5606941a95054a80a507257832501254112a00941f15078ac0e28362a0b15018a0e8ae0d140515048a83cf01cf601141e15070a818506857f828500854367a1c140c15020ac1028002a1fe507f203f2e1be40be501f2877903794167b02f20cf282794067803cbc3dc81dca06e50d72057280b961ce40ce502728239003970e9e0fb283d940ec836ca0b6580d9034f40a7a1d640d65f02b20cb28259402c83cca0e6581990699414ca02641c65c18c808ca086500320c9e87e960fa407a50dd282e900e978769036940b4a19a409a500d2c3d481d4a06a50d520552e02a41ca50652812902294014b049e009e878f43e481c7bf0792039286c941648064a1d25834901494324a09240125c3c481c4a063d03120d128289602240c25021282090009787f101f14178a03c41a3d0ee2c1b880b8a19c504e200e2e0ec406c50d6282b100b14398b06620262823141478047be00c41f4507a281d106d14168b01a20e1e875141a880a8b8251005143c8a0c3c0e45021ec0c88348a0a4501220e22f06220222820f40078108a004587e103e140f0a1b840b85c07083b0a0d850fee07eec0b08130a018507420342fe07dc0a850dee82f700a1407bb0e420642812143bb8010b87c101c14360a0b041d050682c0a081bba090500820f02f07020302868141408040a1c0581770677413ba08040005c3ff01ff207f90dfc05fc80fe61df80df902fc867e027e7c03f03df20ef9037c057c80be601dc1cf9067c813e023e7007c0f6e83de40ef036f20b7980de075e41af205781979e09780edd00bc81b7079e41cf3033c0d3c829e404f038f3831e011e410f200781add87ee03ee40f721bb80bb9f80ee02b7405ba1cdc1db902dcc3370137201b9066e0f5ce0eb804dd035c86ae02ae405730e5c065c812e411700173c3e701e720739019c0e9c834e608dc05390c9c824e004e70f1c071c818e4347014720239870e030e4087200dc0839f001c0fec83f640fb037b20bd980f6077641bb205d819d9c3eb81eba075d00ec0dae87b660ed806d90d6c80b60736783360136411b200d81f5907acc0eb036b20b5901ac0eace0d5805590cac8256005661e580e59032c82d706967fc14b004b21c59062c022c8216600581f9907cc81e606e6705cc01cc876641b300b3219998266006643d320e98035de06981a990eae82a600a643933064c024c8226401303e3383c601c6436320b1803190e8cc1a301aba0519048c008cf8786038640c321a180a19010cc383018320419040c000ce1fe80fe903f486fa02fa40abb0cae01f4825743bd002bbc0bd033d209e900f40f7481ba61ae80ae90174873a0797702740474803a43ed01ed2076986da02da406d20e5c1d69f835a015a40cba1968096900b4c3cd01cd206690d340534e1a5c02690e34831a011a410d300340fd483ea40f503753c175014ba03a90ed4012e871760da805a90cd4826a006a70f54075481aa43550155202a9872a032a418ba04a808a9f00540f9483ca408b810ba005d87e701ca436520b280329c3a501a5205290c940494804a61e280e290314868a028a783e7008a438520c2804290414c00503f920fc903e40de4e0bc803c90ee4837201726079c19c90dce827202e77f00e40f6483b240d90073a1ac982b200b2439920cc804c9c119001921f4907a40da482d261d9c0d9d02ce86670267780d2006743d3a0e9c094900a4c0d383c920e4903240d4ee0a480a9d014e809207124189302240424801243f101f13e07881b890e4e82e200e243b1306c402c483274093833138262006243d120e8806890d44c151005121c8906440244f0444004487c241e100e121b0982c200c243a120d080509c121002121e090704044ec0c1034120a0901040e04fc18100812080900040ff883fc607f01bf1004e82fc00fc70ef806f8817c433e013e201f187bc03bc40de21af00af1e02f01cf10678813c023c401e30fb807b881dc43e3836e382dc00dc43ae20d7005710cb8c12e002e21e71078e0738f81c7019c4363a1a700a71058ec04e0063a1c7106380238e08701d1d003887ec03ec4376305d801d8876c41b600b63c33601a3a09b1028e00d887ac60eb006b10d5882ac00ac70e580658812c4116001630798039886cc416600663fc12383a62011d06980298864c6093001310f18838c018c70d180518808c4386018620431820c000c43fa20fd007d1e1bd00bd101e88774037440ba30ce804e8807443da03c3b838703b440c3a1a1c06d10568c05a039a20cd10268050ef8234003443ea20f5007510da8c16a006a21d5106a802a8e1950095100a8808707074183b020e0f28820741ca00ca3c34a014a202510e28062881146085000510fc883e40007703c80ff683fb40fd837da0bed80fb06e44172203901d91f83640164433221dec0ded04c8c03203d220e9102f60348e19ec09ed00f687bb06a441523077601488724419200923c112001221f110788038886c460b1003110e8883440144704880088878441c200dda061186840284404221c100c11f0d76057680bb439d819da04118204000443fc20fe007e1c37c017c203e10ef006f08178604ec19e104f0807803b8781b806b8415c202e01ce10670c09c011c200e104760fb0e0f6007610db082d800d8600ec1d610fb6835801587f0cb004b0805843cc01cc20f6d81db0198436da0b6c036dc3ad814c202610e3006b6815b60c6004610430801807e8783e801e8437420ba0196d04b6c07403b42016d06d002d0e19a01e6d07368268006843d430750035086a8415400543e066c0ca102508028069b414db0f900136871b41e4018db811b01c8436420b2003210e90c1a400a42192104900436f00360fd683eb402400f5a1a2186eb0288404420bac1c21c18400842082100100fe0c1f80075a07c10ed60de0fc17801b5a03c10ee002d68370605c019c104e0807007b070760036086b04158005821cc1866b03304098208c009ade00c01f4107a0806b009043883062002208210400803f0387ab03e040f020eac06ad0d56c1558055a1b810e5606c0f816006604130201801e810740c0d00195a1a8105400256e08ac00ad0f9683cb00a040e5b0d9602408220401001e03c0e0036020b0101800e8083406090001010f008380018070d000500808043800165b0600020080cb410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x176b057587dac2dd617870a938c7025793284905094cf263f060891044682e441a1a25c99ea0826ca73930cb30ed54a72651121daa98e4c282c2a562da10bdc4bb263c6616aa9b64c20041682154104f88e7c42f2122c98475833ac2d352cc98b7585c1a6993080105ce85cd43c421f5d0f78854ac5e931e3304394dd2614421db893a4c29243e113b498f998312c2e2933498ed287c2246931fff0ae5858ac19da0c4c92a4c278c3f36165b0fb5877ac2e4e0b27160087a4c13da1e529524c2e9414253249960083152449315330605858e258931f0305094d1263b9217149224c2a0415621f089424c78cc3f5530498ae485ee240930a810f588be2615a21f089bc4c21cc3de127898a99821aa77130ba50ff24ae263c660a0a99c4c7e0c7b11238985a082a027b131f0d05614b6262f060a129ac4c2ccc165525898bce832f465112989864687bc42cea3e898b3987ccc3a953689864682b0c3de235f104d54ca26157a1e529144c778415013c898fbc87f9259130c19040c8259249131dab05c88a226196617b29844c5db42a9120898f6887c227e130c8d12f88a7c42ce927098fcc8231276130c8d19844ac263c6a0a749984cbc846d423ea11684c26cc2f661e330659854ac3f561dab1e284f8263b662571053a4d8263eba26098f19854aa7413171504728284a641325f11104ce7c413e13c098ff282e74191a25f104d9876cc2f661e330599832cc2a560a730ed587d745b4209f1057e83454158535f18599829ca4be30c8d05c84e7c663e20a7294f8c552c63e30b330ed9487c63c66168a9f78c2a0c3ca52ef18623876726de316eb1378c316c18913af18b758766a55e309e30fcd8596c3ed61deb053d85e1c164e0c550ece8567413da26b097b8c302416523ab1062a827b42af61d9d0ef58291a5ae30a7504d5895c61666154a9cb8c25642d861df30599826aa7ce308f50bfa4b9c650820c489b38c302413c60c5b0f3d8211c2a4e30b106248567416520b1d062a8594c3d2520718f3d831527f6331b1062a4bec6181209e30e8d85c6c3ed609eb0fcd8789c188e0c490f4982c742b3929b18b7582c6a63631de50f49486c6666216eb18584bac63b3a203105fa49ac613a61e929d58c302413c60b1d059487a4c18aa1e270fb5829ea716316eb04234a2c6163a1e929858c211c2a4e2c010ece4bcc63ed6093a9b98c28cc4e631d9d04238acc62dd63331861385b8a4663162105c84f4c63fca1d650f6287e124a631da104308290252630801040485d843ec215909718c7f943dc630c11ed085b0a546308090ff282f843e121e730f198202c2d5616390f0a85b0a40632c610ffd4ff46173a17030f8187d742a560b2b0f1982ccc2d560c6b18608f3024ba31fe5186085b0c11860bd316d08f30416560b3306354eb463c4e2ad18fb585e1a65a3179d04f18581c2c8e1e2705c687f743d260ca30b7185bb42e9a3751841389d4619d60b069da8c30042f0e2d410fb582e8418c224609aa8c2e743dc616331b288da8262a30b9d0f71879cc5e4236518f1985ff43ffa20809528c5e74117a16e29128c23943b713c5198608e18258a30c7105f285ca248a308011a008202250a30b330e994c14610121fe505ce87b8c136615b30ed985ecc3c6615330599832cc2c661e7305798282c2d160b4b0465824ac2a561fab0bb9858ac3be60c2b0ed58c30466c22b610bae8570c17861fe30b1b859742bc621e10f848f444142a23c09188c55a43e813d11840087ffc73c20a810af08b844195a091d0fba8dd025c231fe511f0876947bc20c75040087ffc3eda15490ea082b44112223c10ff287ffc1a2a09430ad6825643f7209cd0fc282a6247c31f8304614f78610021fff05a087db42a9139e1868887e0c2a6a226090f0c200410121fe5050487d942e2222e105008b58245c308090ff287e0c11860ac30bdc87ee41a2a1dd904ac82a643eea1f8505e48343256c31f831bd04cd8610020b01068b8e1825ac30801040487f943dc61f090fb285c4473420a811c3087f8c3f061fb90490889863eea090c9e30c24643cb12c61867587e1a68c30ceb065d491862ed60a409c30c2e743dc637a10ffe8b68449820a129bd0c7f94173a1ee3046182b0c2ffa3da185e98284a5b430b9d0f7187ff46c4139a1840082e743f5208690adc4fa86100230a111604da863fca0b9d0f71858cc3a6608b30f1982ccc196616ab063587cac524130a184048cf047e432bc10f844bc863fca0b9d0f71879cc2ae61d730f1982ccc196616ab0595859ac524330c1050982f4c49820ac31b10c760c3eb926218aa582ccc3b6624209910c202410de1f089e10c20243ffe0baf0f844908611220b909c10c302419521ea90624480863f363fc18fb58bf063f8e16e29be0c77842f2127c184048db043dc52bc18b8882e42678315e10bc848f063f060ac29ee0c266c3b361f6b0b758789c108e31c196008567243830ca30fee4fb06100226c111604db0610261f089360c200410122ac18bb087d843b2122c197a082a02798308090f7182c24142524c18ff282f4c160616c29860c7f943ba6178305614bd061a220b909ba0c7e0c11220d0c9da0c5fc43fe2167111a0c78c414813d418f198232a5a83179d0bc38211c3ed616eb0bb58591c3b361ddb0fee87fc46f020cd89520c2e742cea0b910a9e8230c3d7216389220c2b542ce938418a9987aaa50831f6b0fcd4c1063eba2041854087cac196608b29bc0c30042f320a4115c0c770415b1338184648767247031f6b0b7585dac3b3625818520859c42fe129818a938b00475012181860082bac3b360a41053885fc275030b1b062d8211c14a20c510604856743b3a1d2905648312261031f6b0bb5482062d5608c29f80c7f942b4a0ac50b8a49c0618020aeb0ecd85fc43fe20a711680c58c41481350186048276c17b61f6b04f587e6c17360c49043885fc24c031fe5047285e0c3f7132018ecc8290244031fe505bc828e25803300104f14d00615021f090e9982ccc2ae530018fe9830cc3d25) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3c150f7e82bf440aa3a55840082e743f5208690f3b87e0c11220bb905c88a1565c0a0a0a982acc4142b652055840082024173a22950ac78213c10ce15970fc787d742a560b2b0f958fd943c660b3306598574413661573045982a0417223295848887c22452b0801040482e74662a16550f2a82d9c12ae08750f258552c3c660b330f39876cc7e413315840082024173a1f5d0a9582cac3e561e330599832cc136608730ab9822cc52623ea10f288254415e13c15840082e7465ca31e5100a8d7942caa29e4900ac2004173a1fa904348203c3c6a1f830448829d417722b890f254d79651ca2ae5046a8a79611223f0898f2c2024109e15970f1a829d43c9630a50aa54ab9659ca33089972c779c52621e351f044b396100208090f2882244781128e5856b8279c66121f8e9fb2c20242a560b2b0f1982ccc10e615730f8487ac415e12d658fc187a3a6acb09b30bd9878cc19661fab0ed58e8e27ccb08a30f294b99611ea080c9b32cb5e42e1a309916324a9961802179d0534859a416b12c65860085e74758a0a550eaa82d542ece15570b7b874bc17de0c1f1d12831546b4a26a49ed2cca6450921e4a9ad2c2be4764a0b6f0eba8d71413f60a6304f58289c15c526a59e528298c12c63b251de282dba794b0ae30513827ac13f61d751d9282dba614b1e330599879cc3b6637258f8489c963e220b909d92c2e7411f21d8f198487bf415fa1f5d1292c54ac16561f2b0f1982ccc196609b30ab9822cc7d413a25853d879ec2af61f6b0b75877ac130e0c2705238e1e4133a0ae305318258c2e3937c58f4989f163bda27f89de2c75d415f61efb0fb585bac130e37f89ae2c278c2c8615ed0ef687a4c3c4e1f6b057d8301c3aea098c9d62c302413c63bf91122877b411921f1d10a28e81451b216eb0a9382a9c3d2615d3159c85e747c72179d0ebe82b8c3f8e1f6b0b0387c1c61f220d898a2c77ac2bd52145860085e742cd20969196c8de642ee23cf9045d489161802179d04f18961414d2166904b48cb642ee23b790b758549c59f21f6b045d87f1c190a08a30f498298c15c52585860085e7413c635050fe38209c184e16270fb5833ac2dd61deb0bb58591c3c4e1e5b065d8211c2f360a410fee826742a621e630ff887b2413821e85045187a4c2a3a2d389a82ce01411463a0505714a41650a20c6a9882c54cc1815210584d985e427c0b1d911702c78cc136536058f6487f845ef13a058bce8278c14c61e631e02c7a4c3fba15270b758251a700b3331047185bac14c609630ec38dfe6108e27f98b8e8267277f3179d0b6e82a8c2dc60c010fe38209c3ed60ceb0bb5832ec14821531145c4bbe613c6176b057587dac2dd617270a938b6a279f31f6b167cc2aec40b2096305a24e3e63ed608bb06424c3e63dda1f1d0ec6874b25ef316430f648204413193b798f4d87aec3a8a0b4504b1875c25af30c01060485e744cf2166904b48ce6465b216cd0bb88d1624cf30c010bce8a6e43aaa1755056e891e258f3221918584d1e613fa1f5c923cca1e44f7138798af687dba50f30cf9183cc27a418aa1e7b0b758dee63bb60ad893dcc7dbc2bda30b10ece85bac3f0e0c27067589464114616e294dcc30041812223905318a8e4119230b905518238c5f8208270fb5833ac2ed60cbb05208a2e618321e84985cca3642dd608470ace8547442722d39159cc7fc46673179b0ef58589c15c52d3985cc82b8c3f8e1f6b054d82aec61b121398bce8f8e63fba16471b1cc7dac3f8e0ae29d1ccca642d852a3998588c8e62dd628d8911cccf6453b2179d04f1877b43d261e270a9387dac2dd608bb0fe38251c3fba0aa314ac4cf6613c61e6314ec877b43d2628d91cecc5bac2a4d29d984f18c2c43b3a16eb0bc38ccc43ed608a3156cc789c3d2532d9859b830c43fe237991a308566a49b31e6d0536826da51b30c2705714c3663ae208c4906cc5e7413c60a9b055d8789c194e1d71046287a4c16fa15d296acc298c3d253559850587eac4c020a1294acc3004181209e30ef6823243d0a0c19052087d8c15d60a630b758549c3d253459902c87dac1176178719c08de6240b30a9b055d875c43a893799860085e7414d2096904424ce6618020c090bce829a42cd2096906078258c168a0abb0f5d87dac2dd608bb185882324110932998ff287b8c3ba63da0964cc287410513499866c87dac13b538998471859141509309985bc87f9241331e350f588bc6614ea3e890f7849c663da209f09d8cc59d47d1209f0998cc56c42ba224509e8cc7a6410f12d198a9a82a026a3316d30b8e494662c861ffb04638dba2623308090fd5859ac3c660cb305b9875cc3e121ed10aa4488662dd61efa9e0cc54743d252c198ff885fc418622ce89c0cc7dd42c1928198f86878d44bd20ac29ff4c278c2dc60ae306298efa619a61e9295f4c78cc16661fab04d58284c3e0616c292f4c5aac3c660b4b04658898243d31ff11d788a6025dd317e90fee4dba62d061df49374c77ac3a8d3ae98f518220c3ca532e9862a827943d253ce98ef687a4a59d3087106244d3a613b60ad89274c30c44de138e98fb582aea51d33dc10bf84c3a610020b9d0f718282c2a561f5d16d08300c6e9217b891b4c2e743dc617fd0ffe87d0a4ad30ce904ac4e5a63dda0c4894b4cb5c42d8531698f19885a610e609f09f34c27ac188d2e69855c85c526cd3159d1334c747418913a698fd58b12254d3384106054c9a618420a809134c20243fca1e730505854ac3e122da10fb28c12240d316c3112487aaa5f5308bb065d87dac19d61f9b0f13859ec7042324896d4c794c3d2535a98ed285c524b5316c318608b12253531ee314548eaa42d8630c10ac98af244c513aa98404826ac3b560b330659829cc2f6609f10b2485e425153080919948c3042d561dab0f19832cc3ce617b31f904cca610121fe50f71898a43c661e730fd587c2414261f6515e08764c6c533b4905d9498a63fca09b30bc585aac172217910b6182b0c13723829861c85c52505308011aa882a024053) (ReplayFast.packedGroup 6 0x21838a998222a7d070c010b50822843cf12683859985e4c109617149941c300418a20a51045087b04148124838f1987c2a71071ee304b9875cc2a660cb30b05859ac4e070a130ff285e0c44a133038f7185c442b720a0b0b05878cc2a6616ab0435896a24207171b1f34876725c070c010bf887fc43f622d009501c5a9467f932038f4985bb413393c03840487f943dc61f03050987eac2cd61e3306598202c3ae61f0905f087694147133fd840485aac3d561e330a99879cc18161f0905f08880243fb0a170feb88da410be09ab167e82ccc19aa22fd8aa5859d279fb1ea504024b3f6100216ab04d5876ac3c660b330659858cc2a9617b31b3e49df63f4a1ed89dbeca5f43f552b7d84d582ccc2a962df49ebec76cc17212d7d8fd882a442e51257d8fae854ac52fb1e330f258b7d242fb176516244f9f63b660be10bc84d9f615022331053a4e9f62b463330953ec30246ce216eb0ecd85fc412521e291c3ec567418aa307d8523877ac2af53fbd8f14831525f7b0c0904cd85e1c2be209290ace4cef619d6159a91dec30242ed60aeb0fb585bac13361787062d87fc46a5a1d9c975ec7fc475e230b0935ec32345f693abd86758576a557b0c0904f182bac405216eb0a8e8316c2a4e30b11e7483122417b099b0ecd85e6c3ed616eb0ef58789c108e16271a664f4f6100208090b19879cc727b329505404a4f64eaa3308989eca5541001213d85ce8a13412b235650561879643a7a0c7d0fae488f62eca0a129e1ec2bec3df609fb0fb585bac13d61e2704238289c69992fdd8ff285ac416ca0b849deec32343add2bdd8f39855cc3c660b3304f982cac509a09589ceec79cc4e920c4898eec7c0c2c7121dd840082a0448a229cd0b1949b761002080919e085924150209b106784b3763eba17030461493763fca2d5d04d9856cc2f661e330a99832cc7b9a0c0b0ed5877847d1a1e150f1c4b5762f220be1101a495763fca385d1a2e877842f2209b305d9878cc3e661e730fb98242c2d161fab06258dc7268bb080119e68adb270bb1d33174e82ccc40bb0c6b194c4fe761802179d0534859a42bee08d9053688e7613b61ddb05ed8d6763ed616eb04f58789c108e30b105138e3325d3b1fe50b19824cc3a6617330f19854cc16661f330bc5823cc3d161573063585c2c2e2a16f9198e4dc762df23299198e85c52563b1f8306614cc7610121fe50f7187694174a1f09050985ac42e221f850ea9820a25c3b0b9d0f718e074170a17850ed882ef43f461dfd0aa9830f41985381d85ce87ef41931301d84d982ecc3c661f330fd58312c6532171495f6c200410120b9d0f718adb43f7a3f6d04d882884172209b30ed9878cc16661e730fb98242c2d1617ab053987c242df21ef1041487e143aa61ecd0fd14fdb610020a81064c824cc2a6616f295b6c20246cda09b117e6878cc136608730bc882e4419e209110b248b0b43e11366d8400820243fca0a810b19824cc3a6617330f19854cc16661f3304d985e2c3d160c6b0b8585e44653216f90b8a82e143c9223cc96d6c2e742c661d330459878cc16660cb304f985aac18d61f2b04ac8ca643eba1d3d0b614f2b614f61e7b0abd87dac2dd61deb0f138309c148e34cc9796c751c3fb9372d8ac187d724e5b15530fc24ecb63c661e730f844ccb6173a1ee30ae182f0c2f09352d8464831224a5b176b0575880a43ed616eb0fe38549c7fd230b09316c2004136216b10540891444b9a16329616c25cc2ae61533059987a2c161627cc9016c58cc3c66378897e6c242c2d1627cd8b7c82e12779b0c490a8e8f3a2679b1f19054048f362d6224509ee6cd53410012dcd8a95881344b9b1e330f68885a2539b1e3305f088412439b09111f66c2f843e112ecd8aa4856cc2a6617729d66c798c4e112acd8b5687ab42f3d22cd8f4982e6414c628cc9a66c29b4499b1d9d1c66cffa42b3928cd8fb18c33615461fdc9066c79b42c621ff097a6c30042f3a09e30534859a412d20c8505a28b53611462d589aa6c58cc61d20a809ca6c79cc2ae61e330599827cc3a661e59040082e742a323c610fae895a415012c4d8f78827c43d6233189c26c5c0c3eb9284d85ce85bf468f1204d8404854ac16561e330599821cc2ae6228c99c6c7b8c2a560b2b0f1982ccc2d560c6b18608b1245c61218d85b482a027d1b0b9d0f7185ff43ffa0cc29d46c33542ce92a8d8ae8833547631228d8f8487ac43de12c8d840082024173a16550f2a8555416ce09570a9785adc3ade0cef043a8792c2a961e330599879cc17961db30f8482e443d623e0d8fe482f325c1b08f905c74d83610e6260d930489d52741b320d058882a02641b08010fff855043c820ced04a649036127a16c29c06c26bc5bea16ae9806c285c13ce1de71498826cc3b661e330599854ac2a962755186a4b7d610021675053a8c35419aa0b351020487d6100224f50f19826cc3c9625f10bc8859d414ea16210aa087c4448a124f5840482e742c661e730a9587eac3e1232991f3a876cc2f6635650599832cc2a961dab0b3a829d4158631758a9e821f43eb93e758400820244be21791048885724150215410f20859d47d120af0923ac335415013875969a87f9250eb31511aa88230c53923ea097dac269c112e27b599848eed64a4a275495dac2e743dc634b505ae85d742b861dc304098345c2c6e094f0f8f8757c406a09b30f19879cc179627c10f58878d42f9934b58ff282e743dc63a350aae875742ffa1ffd06018304c142e1fd7042e8593c406a2d3584d9876cc2f661e330599832cc44d20a730ed587bc41a2a0cc29d1ace7543e5e0ce70eb7827dc2eae091f05c78ef543c6609b3101ac2e442f222bc106888778448a13bd5840487f943ce61f730f8487ac43eca1711164c4e75610023e5504b38315c3eee152f0f47826bc2d5e335513aa8c3543c96154b0f1982ccc2c661db314aa4c356173a1675053a823543a6a1f5c93aac2e743dfa0afd0fae4cd561002152b0f95878cc196609b304598a55617221791068888a227cab))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9ab0f1982ccc11960bcb0495854ac3f560a730fae856f45956246b044b899ac50d61ed69335cae8c3fca179d0f62857143f2e0b9704b1880aa48d7272b18354e1ae7b161fe49435c7cd42f99306b92968deac2f9a29ab0f6b4deae2c6a1f350f6b83004787a20bd0aba85fc43fe20bc11cd5c59c4148129ab9e1e882f46d5617f10a9682dd26d570c09146c882f42dd632ab8ff88c2c4119236709655c2e743dc61da3053e8b0ac4e5639cb1ee58284c13263b2a9395c2a3411ad3b2b8fff87b5c123a0b0d0f08822442b2e323906048278c18b60b5b0f3d8211c2a4e1e930ef28547458a20c5514218312258571fe50bce8225c574615c505cb880ae15c61fc7051387dac13d6164705ed87f742fd20ad89ee5c2f34103a28d91c5885672739709e304a98a3642dd6152718588f3a46ce126cb8fee87dac2c8d2acb91a585b0c49960b9d1b968d3cc3dc524cb85ce8235c151a15830fae854ac3c6609cb192582b5c13aa3c3d0bba48d2e173a16ab0f19854ac6e59254b8f508290272970b9d1b4587d742a560b2b0f1982ccc2d560c6b10f985b0a64971ee305c98564c14992c4b8bce8776c128e0c271cc58c12e3fba204b8f3182b8a7f172c8b17c5c7e143f2d378b8b51824c411c61ff10b13877ac2f353d8b8522830541089358b8fb58266a4b1717a30be64e62e2f3a0ad90b5e85b8a43171fe50f6282e125d1738b104ce4da2e2b0630f3049a829d255170bdb04f58289a45171fff06768a42a5917179d04be85f342c321ed704b1879c42fe2099b0bcd87dac3bd60b3b055d8591c2c4e1f450fee8238c154609f89485c29343da9310b849a87ed24217089104864f82e2dda1e529705cf8142a55360b84008b3f42a8217909505c2d943e11320b8fd5831ac3c660b330f2585aac1656280b923982b0a601716330e99878cc166616ab102e85b0a77e71e4b0aa58c3cc3c660b330a9587eac135628529cf9c20241292164904a6487ce15861ee30f8189a8a6de716331979874ca75e709350fae4abce15aa2d189979c78cc166616ab06358edca69e70b2b1279c2ccc18d626a29479c78cc74d130f38f258552c3c660b330fd5826ac76e7329905614adce2e2a17650f7c48dce75023af10bf84b5ce1802179d0ff88266c2b361d9b0fb5833ac2dd6176b0b2382fac2b761e7b052087f7418aa2c890fe0491ce173a167518ba829d260e71de10bc8826cc3b661e330599854ac2a9623b299d9c7e9460f123b3840082e742cea0a751220855043eba1791043e85ecc73920ac29b59c200410121fe505ce87b8c61a62cfd0b6182b0c60662e330f19858cc1716152b0fd5893d415020a091899854f469921f5d053a8260c2a960a13057289a0a626708011f848308453112e33840082024136608730f258db4c1722179104f8829d42f9216210b248914260670b9d11e9859d414ea153d043e8cb4c3c660a4b0f6a48f4e3c96154b0ea5878cc16661f330b19893d43b6616731769c9b742f2136d38ff2826cc2f1638290bc84cb4e10020b9d0b19854ac15021f5d04d8854f4531130d39b64859d43c96154b0f1982ccc49ea2b538ed98cf0266a71e330599854ac3f5609ab1c294954e19320c449ca9ca94c13392953867582f1a62a70c090bce8590c163a1d2918e187b6459852a5385768263264a71679063c832842d212c53860087c6c13b636129c29c2b0c50a70b9d0f7182e0c2b060a13126087d724f270b190fae4ee4e2d420a4095c9c302469260c490fcd8596c3ed61deb0bc382c9c3b3a159d1cf18278a5d270aed041a87d324d27179d1f898278a55270c090fe38dc4c5ce13c9385cc87f7259270cd30eb14d24e18020aeb0ecd85fc43fe21fb111a04fc4e2f861fc304714dc4e18120c270b1385bac3bd608470bcd85674125217f09289c30046ce216eb064d8766c3bb61ff11b09cae04116126138604828ec2c761f6b067587e6c2b36167b06248fef42fe1281386048299467c61f390b1d833ac2b361f8715f1cce043fe133e3860485d2415921ff10ece8e2c43b3539e38b7682d343d260cd304714fb8e3c6a20e29771c30242e9223229371c20243dc61fb50f25878cc3ce60bcb0fd587c2414260bb105d187f3241c735631dc14fd8e181221e90bf887d24650609e30b8d8bec413d6165317784d58e7b4a1fb492b1c59543caa1fb494b1c2004101209390b1c85d842db136638404827c43de21ed10f8487ac45c461d5f04af8ca6248c71ed9049d8331c598530638675823aa40c716eb0eed8a9925f4709e30b728298c5d853ba38ed88311257472623044b4ce8e3d622ac291d1c76c42de13da384ea82bb43be935a38bc3876724b470a1313e18a68e10121fe5040a85d9419ca3f229b51c7994578526a385c18284a75471fe50f718282c3f560a130bc1823942f7124a3840487f942e2a1d650fb28fc8e3df21f090b68820124e4708010404879442aa208049191c232442060a509691c300415b20cd904e08c802524735590f714c48e10121ee3059287be25c4708091a2487f924c47080104048794412a216f09111c56743b3a1d1d1de64d08e520a0a129211c200410121e510aa885fe240471fe50bbc859625f872abd0e8e880a24f8717150f5287f9257871ded0f294cf0e2dd636c291e1c20243ce6168b17ee87c224b870a7b18408a70e4a620c0098e1c278c3cf615271761c990c18a936c38b9d87aec13f20b449561c26943e1132c38f4982f9418a93cc39738829ea59871679043c82df4188538c38eb987c2251870c091578831242bca2f711c3e4dd0e2f9217531e014ed0e3dc60a0b0fd589c0a46872a0318c18f00a5a8724830fd54d50e3c6609b305c84e50e3fca1da50f68828e42de20c0b1b21c54cc18e526438b3287a4a748708f91d2a4a90e18020c6105d08290278871fe50fb28cc0a688715271221cf3a4616138438b648315250870c0904f185b243cca2f839e0c826726f0715d904b249e0e10620a409dc1c7b8c3c6a1fb50f258552c3c660b330fd5826ac53070a1318c1c2e0c1585) (ReplayFast.packedGroup 6 0x2d7712bb87f725aef172315288794a4aef2edb0b318cce252ef2d571fcb8bb5c4cee2e36973bc562c19661fca933bc278c48ee21810f3885bac3b0e08470a938df1248ef32b714db877b4576e16711da88e75c133a09eb05c385c72576f0c01052088ede2ed615eb0fb5877ac13b61fc7108b4a6de13c636470f49828c43c4e358b0ff849ade3fca16c504e28753a656f09e3061887fc41336159b0fb5833ac16761e27065d857e45e6f1e93045182a124e6f0c01052088b2416e133378f198272a466f1ee30fda89b8c3c9630f305a98af22526f080105ce823a43ed23040971bc300413c617f104cd8766c2f361f6b0b75877ac2ed616070f838261c3c4e08470b13829043d261ded04ce85c742cc635d7047187c8c3b1935d78b3185ad43e5939d7860087bac17b60a410bcc833625daf179d0fee8fe1c2c8e1e4704a38751c3bda1f6b067585bac3bd6099b0bc38561c18b615eb0ff88e2ec2fe13b57962d85c7256af21f10f854cd5e173a155d10fe82c7a5aaf179d046e8fe5c7f0e17230ef68b95c537608e2972bc809c54a21e53177c85c9c3e4e08a70fb5833ac2dd61f9b0ee38566c4fb628270ff84fe5e181209e30b0989eec15a60cd3062a879ec2af616eb0ef58766c148e1ff1046482672432f0c0915fd83154500e1ff104648c2c4652f16eb114bc776c128e28a6964bc7ffc2dbe09df040b82f5c3c1e0baf0f778c2645a2e2717862a8ec5e14f61e7b0fb585bac2c8e38a6968bc55947c2d35178bb5857ac3ed61deb04ed8845e3a8e24869f0bc300418121fe50fff8ba1c10620c310464828c42d9e1f9f1c738591c3c8e09470ea387dac19d616eb0ef58266c3f8e1fbb05e38316c2bd617f105208b16c10420a71061782b14111a09e305718768c15a61d631b2385f942b7a0993065c8da9a71cf09e304468bd1c2c2609931293856f464ce0c01057187f1c144e16270fb5827ac3bd6176b054d87e6c17b6179b052085fc414e22c5b179d8336264cf0c010ff287ffc3b461e630b31830bc158a33a7052085dac11d61f6b06758266c2d363c0699d3c2084714e16eb043d85f94197236a714d3c5fc4634f0b9b0bcd827ac3bd62c869b53c32c43dc63f27165382ccc13560c6b14c14b29e3de6098b12a94929e614e1ee29c53c776c514f0c2712434c29e3a6624f31b794fc9e1002080916d682a043ed2095915ee877cc3e120b330f888f5f24a4f179d0fee85c8c4b8e202715288794c5df217270f938229c3ed60ceb0b7587e6c3b8e159b10c08a09e2fe22c5b0eb14809e18021fc70b1387dac3bd6176b0ee385e6c148217f10b38829c43ac525c7860087ffc51b233391a4d8238c2dd617f105208289c114e16710f50827ac4b121e530f2f827ec1a061d750b618adf43a3d2f4786008278c6c8e0ad3142385fc469360a410b5082b8c144e09eb05ed83362628f0ae3067e87f1c3ed617469b23c5e7413c61e931fc38789c2a4e08dd0fb585bac3d8e3a7c9c23ccc24149d28478bcd8ec1c3bd616269fc3c300413c61e930f138249c2a4e1f6b067585bac13360bc705758860451b217f11cd58758a7d0f09eb04fd4ba1e3fe2368784cd82e6c2f361f6b04f5877ac2c8e2c8785ed8589c490f179d1cc582b8c19b220878fbe87f727e0f15c1051a4bc1e2e4616e29b83c5df43ae9270786418794a760f2d0704f14ac1e13c635071183c228c3d262d07856982b8a6a0f0a851c4c857e2720f08b50f964a41e501616c29883c2c7c420f0a8d04cf4f81e3baa0a409703c5fb4159936078676829324c0f2a7d177d4e81e13c608470a938a2c413393c0785b885fc2580f0c01053885a8414f217e49403c278c13361d9b1ee087dac2dd609d30f138910a57f70c090f3d855ec2dd61deb0ecd8291c57c539fb98fd8c8e46ce131fb860487d242d922ebc977dc302413c60c491b388aa4c3f362af10b758238c3ed61d9b064385e1c3fe21d9d062982d343fd9377b8604895ec2dd61d9b0bf8878a412520c55183e826724af70c090f3d8211c18aa0b2904ce4f9ee18123ab11fdd85bac3b3634930bf8878a418aa167b0abd833ac3bd60a87052387fb413393fbb84f1879ec2a4e32c293ddc302451b233390b7587fc411923d5a96ddc278c3d261e27141d8249a53770c090fe38309c2c4e1f6b0b75877ac2ed61f9b04c38211c2f361ff10bf88232471772c5b13fc4a2ee158630f31d468b3f27e771e1d0fa94bcee180216a105b849cee2eda1f929d9dc5dac3f362e03062448cee18020c090638859c418921f9b062d87dac2dd6099b0575883341481263b860485fc413361f6b0fcd8581c3e0e0c490ec6874742e59283b8fb5833ac2f0e158713fc4bf6e4c260b389bedc2074703127db8ff888f6c2fe12bdb9701830c4189123db86048f16c43012ddb86138aa4c2dd615ed04238767263b716eb0f3d8549c65d12edb84f18584c4f8926db95688567275b7087105388e16a65b71fa504f48221279b71fe905204b36e18020c090ee0820c46de237b8986dc3004181216a10fd88312411921f491ead85bac3bb60cd89eadc278c3cf608470a93831544d62099c98adce46c15c5215b8ff88b16c2fe12e5b86008302418920b71041885a6c60c60a409e2dc21c44a352c5b8600830242ce22d1a9c2dc946c1481285b86008302413c63c9b05468e66c14821fb10b3883124473708c90fa48267418aa259b84e985c7273370c0904f187fc42fe21e310418831243c520929062a82674453716530ff64f26e181220bd19554d26e6c72176a924dc7a345301389b8600830243c4e1527059387dac2dd61deb04cd82bac2cb61ff10bf88b46e14820c71128dc20c41891391b860087f1c144e16270fb5827ac3bd6176b05ed85e6c14820ad90ee087fc2583708090ff2856947e0209230ac282d94100a0bd10f844dfae1622090c93f5c30242ed60aeb0fb585bac13360c5b0ff885fc414620c7106244c7ae100208090fff8794412a21d510b4b8575c17ae08370f1b824247296175705368589414660b9d156582b0c2d56)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa49120f8774c17a60a150f0a83454162a088d39e08eb7af7830c090fa485b24199237feb9e0c9b7c54fe36ff3a009b904ca8259c122e0927041a2e74410f8f517063b4e744104fb5670616ce74410eb75270618120b9d0bce87b8ca68208cf0f978339c14261fab0635878cc16661f0b0e9982c2c165664c10511971043fe20831051887d243c3e2d570a9192d02c9836d012c6083344c88158c18400820142c0a1ef90ab48261415b209db05ed87dac13d61f9b05cd87fc42fe22e5b041082ba415014b418fee856f43eb953418400820243dc674410bb087d842e120a131f0287eaaca8308010f80822042c6e3cc105cb87eac18d61e33059987c2c16564e40b720c30c4c8814e41860482e742f3a242313918288c2e7a1f5d0ade87f74b8821ff1041887d245aad5c418bcd877ac2c4e16e2ba20db404ff02644198d387fc28883080105ce87b8c2f520c690fbb855dc66fe1ff8a020cda8c3d257f81840483024173a179d0f718334410620c310464828c43e922d570fee856f4de026981059287ddc2a5e0b4f0b57826bc4a1e59810a91895f2b303257f04025a6063dc609e337808284c3f560c6b0f1982ccc3e161d33058582cacc502648105118ccc42dc616eb1ead8584c5375628185ce855dc3e9e0acf06678dc3c3eba08d51f715920610020b9d0b02820142f52312304c28c3fc3eba1ee9054082084761d6f0185ce87b8c3ffe09c30ee182f0c139e0a5f11878201419160a8b0599832cc3c561dcb1b035b4061812179d12f789fbc6bfe09e30ff88266c2b361d9b0bcd87dac19d616eb0ef585dac3cb61f2705038211c2c4e2843062a9c8043bda28470f495c806180209e304ce8f56c13a62d7716f78e6ac711d7401840482e743dc617fd0ffe8304c142e1fd7046185aac3b561e330659879cc403d37ff8ff88566c3b360ceb0b758796c108e28430f644d7fe10621f4916ab8b9bc3fba166305714fbfe143a1e350b064dbfe181209e30b238791c70de1f6b06758266c14f617870ac388e6c3fe130ff840082e742caa1e550a978883c19de23370be74cdfe5a860a1291bfc7f5c172e272316a18f3024aff1f0b0445878cc2a661fab04a58ca642d5e09af12878b7d254ff0a8d1edf8591c3c8e09470ea387dac19d616eb0ef58266c14f60c870bc38561c18b615eb19dfc7fc450b617f09edfca4fc1336159b0ecd82e6c2f3633390fb5833ac2dd609eb0ef58261c3c4e1e5b05bd879ec108e09fb0b138fcfc18aa2a9f04188acfa7e7f0c0904f185b243cca3be904ce4acfe181209e3046487d24133a3d5b06698f1bc5db5293f860485e743fe217f104188232414621f4916ab87f74607e1f6b0ebd82bec3f8e0a351b8382b8a607f0c0104f185dac3f360987162d829042d421ea11cef826742e3a16d306698c51a73bf1f870423833ac2dd60b7b0f7d828d43ae926df98fd8865a75bf0c090fff85b7c13be081705eb8783c175e1eef194c87eac10d60c6b0f19854cc166609f30b7987a2c3a660b2b138f85b3c5d0e08310fa48ec5c18aa299f14d3832c4543e0c0104f187ffc761e08210b50859c414e20cd906178276c17b61f6b04f585eec3b8e0a2705718768c15a60c450bf28758c197215bd064c4a67e180216470ea387dac3bd6099b04ed857ac669d2a9f860085e7413c61f15056987a4c5e0e1fdd0b7185df43e460c530eba8fc1c3d91271f8618821943fe2099b0acd8766c2f361f6b067585bac3bd60b3b0f13832ec3cf61627158383152743f08a30f494a87e173a340f0f2c85c6412b208e90fae4907e181237ef0fa48ba1a603f0a8d0ecf4807e2f6637249ff7cc94c18012fef855e85b8a6fdf376f1ffb49fbe3cf620ef0b75820c43b361ff09ef7c20443d912def9403877b46c0925ef8f138e26c3ed6167110f7c266c2fe13eef8546832ba5ddf09a305424dbbe17aa1fdc9377c566419b13aef840082e743dc61e5504aa854bc2bde1fef13518583251df1ea50b024c3be11062e649077c300414f623810f3d4ddbe3ffe3ef7040b82f5c3c1e30991bfb8ba3c575e386f1737885bc62df0c630571485be5c1e3c6f05714b9be18021fc70b1387dac3bd6176b0bcd8960278df179d0b318809c605e1fdc9c37c591c128e1d470fb585bac3bd6099b062d857ac42b52baf8fff8797c599e2e0f1c97856f4535e23f705134a6be3fca1fff0b718228c2d9e0ae30ed18798c185e0ac5165788fdc17352caf8bf8832c44e6e082104468316473ae09eb063d825ec18aa15650bf2832e4594e0b330ed9855cc4e4a3c209c97c30042f3a3fcf181787f742c8e1e470ea387dac19d61deb04cd82f1c2bd617f10520829c43ac60ae29817c5c8c5cae08e29fe7c30042f3a1fff0fe38209c144e20270fb5833ac13d633391a4d8591c3e4e09fb0ff885fc414821fdd12c4828c43d421f9f0656875d43a3d2ccf86008278c2c262d4f0fe38289c2c4e1f6b04f5877ac2ed60bdb0bcd8cd3e148217f11ea7c5a8419b12d4f97fb830042f3a09e30fff8e63c3fe217f10618828c43f3e0cad0e8f8de3c15c616e305698298c157a0c55139b879ec3d4216eb0f7d875d26f1f179d04f187f742c8e1f6b053d87b1c18aa15a305698238a731f09e30ecd8cce42dd60ad310384ba3e181208c9174349a3e461e250f10878fc3c76122d0e9e47c7d042d6615330ad985e42711f179d0bf88b8dc411f26cb04cd4fc3e13ce0cad0ef34dc3e159e0cad06674ec3e18020a411c8d8d45a461f0a5f06568757a5a1f084f065687e3a4a1f16af0656826ba521f176b141d823aa421f095f06568217a5c1f09e30f498a6dc2a4e32b70b7588602441f1d6f0477832b419dd340f840082a043ed209589407c5d5c15ae0cad0f6b4ffde7dee2c9697fbc218c15c537f7841887fc42f361deb0b138f7da47ef09eb1ceb4f7de10621ff104cd82e6c3ed609eb0b2382f6c490d3ef794bb820c43fe2099b0acd8766c2f361f6b067585bac3bd609870b238789c3e4e08470b138fe5c4eed37778b21826324eef179d04f187a4c3bda) (ReplayFast.packedGroup 6 0x1e330a9982ccc149609cb051585f2c1656228b0fae8288c126a20210624821c418e21f9712c587b5aec131fe505ce823e42b2e338d0fae8b6842b7a67f10f1987c2c149609cb051585aac175630c11bd082b0c4ba2086b05e9828543c2a153311458582c3d1617cb045582c8ce62224230eec876e2cfe30b4b0465824d43eea210ab5f8c2e743f560c6b0f1982ccc3c960b2b1d7987ed2dbe30b9d047c8565c671a1f5d16d08c3cc621559f18bab9a7c64e565990a4f8c20f4111a63d12d9891ac4b5e27a30af78c3004f4c220cd0fb58ec3c13b63d4ea378c7e0c11221fb8ad78c7f94173a09e30fff965c42c2a65710faa823543e7a153d059e82b5c2d8608d70b5587aac13560aed0f19854cc16661fab0445858ac3cd60a730502823b43f260af105cb8f304112e093104a987fc41336159b0fb5833ac3c4e0b070f498268c15996571bcb885dc4b7217971a4b88225ab2e35b9126d8925c611ae6a71056b9d9c43d5615330ae588d242c46164cbb38c2e743dc624c1056185b0c17066c90b538c5e7415da58710b7582bac3b36094706138ccc4692673610fee87c8c15c6086316dd561c618120c5b042382674103a4fb112608ce247dc67db10acb53ec6181216ab04d5878cc16660b4b04658552c3eea37410fda8565c3c6a7db1847c87b5c90422668a6d8c2e743eaa08d50f9e854f4167a0ad70b618235c15da1eab0a998222c180a0b970b51824c43fe20acd13a88566a8d630c093548826ac16660a730aa582bc4112e1561152185d5c2ed60aeb0b3a829d43ed616eb0faa8235413360d070bc38316c15ae08d70576826743c6a1ed70e8e8312414621f4d0516877c2b6631fe505ce8774c17a60a150f0a83454653252110fd5821ac14d61e330a9987ccc1366080b0f258272c145616ab0f4587fcc8c6215610bab859d43e7a153d15208a58a8c635a313d18c9cac2ead5a31b3e887ed4d86216eb19988288c46fe164d0b5182b5ad8630c5b04238549c181209e30fff8235c19da0c4d056b878d415da1ed704ce854743a3a1e93062487c8c537616e2b3e8c2e7411aa0b3d056b88dfc6f1669910ed18be2ac7a31fe50bce9a144a6a216eb0ecd8251c184e6d510fee85d5c9da20a15068a8ca6410d60ae30a998768c3cc61e8b17c553b463fca0b9d2c6885854b9a21f3d0a9e82cf42d861eab0a998222c140a419105cb57346cea209cb0ae5878cc2a66152b0fd587aac70a558d1a0a882bc42e0608970b6187aac2a6615cb19989d44414460ad7046a85932cea31fe525a88225c3d8a204b0fcb52d46ea2253e1056b54d4618b608470a938c2c4f722159cb6a8c30042f3a0aeb0eed87bec128e1fdd0bba82dd4156a08fd052085f0411b1415185ce87ffc10e60c730539878cc2a660b330fd58222c2b96162b04d585b0c4982153d0e9e824f479820ced06268235c180a0953056b82e5c15da29d8b428c3004ff2217570b3087e844a5a0a40bfc8d6e4454860aeb101485bac18b6152718589ee468b2208d6adc8c7f94112e0af131c894e461a2a5210b1c8c21cc14e616730f1982ccc3e66152b04d58752c520d459186049af8413c559918ab09f842d323179d04988de2c3fe21e6310475064611aa0ad7046b82bb42d462730bb48c5e74f82215eb1a4d877ac3cc62f2cb548c2b0c2d8624c1046b82a342eae320b2e48c2e0c79816c91849e8284c2c9a33370fd55924618020c09199c8a36469367710a448c7f943d561533044587a942ff17f1185ce87c2c2d56240d06025dc462dd617f10ff88316c14621e313588c31243f620a40b988c2e743cfa167d1fc550c46156a0a40be88df0443fe217f1051892582ea231ff105188ae4aca230c0904f18316c108e15271858856742dda1eed39f050446f8227e118604882f4787a50110ff885fc42dd60c5b04238c2c42b3a08c9049483122a42332990fd58bd2457457c11a40883002b8230c09057d87bec3ed616eb0fcd8211c616258118ace857b44cd148118bd0829841481501184a38309cebc1401186048278c2c8e09470fb585bac2f0e0c5b0a938c2c42b3a6be18af6827b4e7c328b1062454f86189a164d05b68288c43615de18f81878e2dbc31d190540537864e322c4cbaf0c5e7451b216e305ba85dd42efa0abd0fee527862f3a09e30f318298c83c31fdd0b9187a4abdc308090f9785d5c19ce1f08ab70c233c3f9e1dd111d15eb862ba20a80ad70c30042f3a0b990ecc94b8679b61fdcb170c5e7417d217e934105738618122a931b3885bac15d61d9b0ff885fc457266b611cfd983845c062512b070c302413c60c490fcd8216c3ed60ceb0bc38561c2b3a092d066985c72d6c30c55153e8f30ae6c33b41060054d86b8420c54b1b0c7acc2a414361860487a34493621e911b985bac15d61d9b19418fd8c3a362a7d17385258618020c090f188d24c14820c490f5087e6c2aea1f6b0ea68d68accc309e30ff68be0af4c33b3b06045698618020c09062487e6c10b61f6b067587c6c2d3608b10b4082dc2e8c30c0904f191e84da424421062487e6c10b6165b0fb5833ac3bd60a7b0bc38561c164e0c550ef297084640547a1860485e7413c616432550824a43c521629375098c84133a17870fc387dac19d6176b0fed824ec198e15bb170187b6410f209650b3c82df42c260c42b750c5e7413c61643062a8f9ec14f616130fb587f6c48c54aa18600830242c860c490fcd8216c14b61f6b0675827ac13b60a7b064385e1c1236169b0a9d87eec2b0e0ac7061d87b64b6420c550b728779416e208a1160389bbc18855b2184f187c54b0423fef1a8c82672c6434a212c108b80c61020c86b690c278c126269211a49938842dd616530edd82592d2430c09062487e6c10b61f6b0675826ec2f0e15873310538861812092917458d24acc4309e30498825942c2616ed13fc5288613c616532c10825943d0e1deb05dd570864b3609e2b610c5ce412c94c218af28c54c18aa582104ce510867cf616ed1bbd56086453609e2b410ce75c3fb94821860487f941112)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d87042385b1c87b273d935ecc312497b315e518a95cf6618120889053294d8287b309e32db4826742c261de5320c87fb2abb30809060487b8c13c60b2d0f96874742a3a1da3062487a4c149209930f8493b6614260b831f9d55b6615d639d9306c51b66100208090ad888122d5b32f89054052b66140e098d328854b661002080904f887b44551a2448b66cc588415014cd99d8b85bac2d0e084706008302454864559241085fc473366b10b06cc5dac2bd61f6b0ef587f1c3a8e7958bbaccca646a861faab3acc7f1c3a8e5b18bdacdc16417215b5986048278c15da6918b9acc25cc3e1153598400859d414ea1541168c57566eab26d59925382c0c601575598400859d455e60a74a2acc79b46d0d79598fd692c62b2b3093518205a5663e4616e2a4acc7b8c11961fab05098787417060d0caf2cce81c18916e598400820243fca0b010b8085d843ec2170905bc99e6294b3151d0ef28318c2ba562598bce9b5443d7a1774ae2cc5bac6ce20889250c90ba2a8b309b30bd9878cc1966152b0fd5876ac70a5705984d9876cc2f6635650f1982ccc1966152b0aa5876ac501567998ec8826cc2f661e330659854ac3f561dab194c8e14a873362690ff85f6663c4a7e10aeccc78cc3f563298a6ccc26cc3b6617b30f1982ccc1966152b0ef9876ac427971998ece946668b22159cb0ccc7f1c71d21d44bf4cc5a8c15da3730b74cc74742a3a4041062455a66173a1f5d384c85b0c15861f03040487f94173a1ee30fae8260c18fa1e5904f9877cc3c660b330fd58212c142615250e9285c52e13308010b55826ac3c660b330b19877cc3cb209590b8c88632ce3317030bb48e5c2f63342e9062456c6615c66b19b18c85b8a96330ae3398cdd4642dc5531985189ac42c633179d04f18318c2cc641e0b68cc2bac54862296ba8cc5e7413c60ca30f919e4663fba08630f495a466133a1d1d0a8e831243d2628430f918fbc2bc33179d04a38309c15c616e30b31887028c3315b13d705e8664a5a29c3194b8a60294330c091e1e940442dd61e7b0ec38211c6162159d0b6485474a6c1641985328315288333fef053287b62b033358914265a0662a660932a40cc278c762e0c550f3287a4c3c4e76690a935bfa619620af0a7f4ceb443b3977e9856c96b8419b167e985118228c3e4615770bfb87744180973e98fa990fa45e92096aa1f4c200410121f530ab5875ac16d615330599832cc1266097306858262c19e61f090b58820a4188a0cf13bd4828842df256e984e882a02cdd31ddb393451ba613321599297056ba63ba21ead2574c593413e236430ae558ba62d621ef0a174cd10c13c57ce98f39855ccd9d31e330599827cc3a660b2b39b4513a65dc621e8bc74c30242c860c5b0e9d85b1c18920c430af2831e2fed31fc70b1387dac3bd6176b0fcd85e6c42b547698af589ba43fb95b69a5d48579463854b698b2082a02e6d30b9d0f2c9f5a44f254369849485c72fad308010f2c895a4dbc14d6984f18316c2cb616eb0ef58ccc4164e3a1eb4b4c278c3f36165b0fb5877ac3f8e0b271d0f8238adcd31f9b062d9d9a63ed616eb3534599a6151a7e10a334cc3045d924468ad34d49a43fe16a6984ed87f1ce4d309471243549a657b60c08b134c302469260a310624571a62c3a17110414531a6ca2216eb0ecd8309cea214469840082e743f5208691da1521a66d0e64490bf8541a612c628d8b034c200410121fe506728ab043e114fa9847c83152ef531fe50bb287e12cf5316eb05758a90af75316e50ea256ea63b361efb3e8852ea6181209e3062d8211c2a4e0c491e7482672db53099b0acd87dac19d61607058382e34199959a9bb489f044154671a99fe085daaa3531f6b0fe3586a6181228e91858874743bda0c48a754c7f94173a1f9d041e947242ef21ee32c1492ca4172e08e93f88878cc15e6168b0fd59dca4798250a906028222c2a661eab3f9482b0cb652272ca854c2e74127a48910b615fca62be61eab10118c3042d3177298ff2893042b4a1eab10c19d122b6531fe5342487b8a9653179d04f19e0a4d4525e293f14944a43fe2099b0bcd87dac3bd616470f138589c3fba08631d0f85b8aa2530931140789cacfc217e29a2e483022bc53179d12f78e1bc46767bc10fee830c4656e1563159c5a8a62f3a09e30bf88266c2f361f6b0ef58591c3c4e16270fee85b8c11462ff70f495e0a6b792179cac14c7f942f3a0a150f0a8ca643f56086b0f19854cc3e161e8b3a2482e5cab921f850fcb96f264e0216eb062d98f24d69217f0b1e4c302410e20a7106249208410ca0c951b325572618121da322e4ca3646672349b0b7587fc45c0624e8a8e4c7f9461325cc9050a8785465321fab0435878cc2a6609b30f8585bcc3d16744905cb9dd243f2e0b85121083262b9936e490f4a823e42b2e17030b6185aac3d561e330a9985a2c2f56088b2f2482e5c3fca77490fcb87594fa917749860489c042dd60c5b160c85e74d693099b0bcd87dac3bd616470b138c12afa931f970fc28768c6f16694904a982e8ca29232b7131d87b5ad2931fa30b669a7c4501d514984a982e8c656e233b0f6b5792698921fe4b724c7f94904236870ff885fc4af121e330bf9854ac3f565ef105cb9612478a21eab0a998222c98931ea53a24c2e74b31217f8b224c302410e236f11625561262db25f88b424c20542eca0a1312608788c3d562183040257e263fca17030b7487a9440d1578985ce87ffc13960a2b0b55893042d861d3d049e854f419da7f110f2682e5c12620ad6bac4c7f9416f26988b2c4c2bcc2d160c9905c2566262e7a0804b4c4d7224112e418905199862693e27e88a0c4d4e443fc97e8985ce8c7acd5121f5d0a95878cc2d5616c3047c8ff442b2d6a89847c8565c3b060ac304d582cccf9130a73057857226146649f12cf89e224d7e2329936f88c7aaf1131fe505ce95c241a2a31eb047c8565c671a1f5d16d082b0c2d561e3333f855c2618121fe505ce9d82463d648211b4382f4c653217f10fd5821ac18d6) (ReplayFast.packedGroup 6 0xc01057187f1c3ed61f7b0b0387c1c3b1a1f2d0f9087ad29fcb080104048302413c60963063187f3c3d2609b10b58827b41502099d3952874743c6639dca6f2c5dac15d615eb1a4d87dac2dd61deb0fe38549c3a8e6b18a8f2c5dbc3bee161f3f72de614bdcb6b6513aa5bb96151a1df70557919142c4a43051a4d85dac15d615eb2b6c87dac2dd61deb064f87f1c2a4e1d470ee885b8c13e26319055682a7ab1cb0c0904f187ffce4ca08f7059785ebc14de156f0b448244c155e798535b289d54115e0a3332b25ad96100208090a9582cac3c660b3304d99ca942ae6179105c888734150165658b1285984860a176b057587dac2dd60c1b053d85fec2f0e1ec70fe3877ecac721d9d0b71833e415da15a30508857547ce17265840082e742f3a1ee304f187ffcce4a1e0104808590413a2464504f890894e54a1e3305a5854ac3f561f750fae89d54142615bd0bde8254c8b4a1edf0e8f85894860a176b0575857ac3ed616eb0ef587f1c2a4e1d473ad2c7a4ca38a2f070fee516961802179d051990a942e3e161f0b12955e4850a40110b75829043fba1ddb061385c842dc616bd0bac823e4b2f20b8eb952c26cc6f8152a5857693fa4f2b142a5b65298a14a98a4304b652c5e7413c61e03066e8784c2b3e4305205285dac15da09d50fb585fec3be940a58b1290c142ed61f6b0f6387f1c2b4616e2b392c20042f3a09e30fff95a14a08a79850540820848c8a5745211299f1419ba1e130f6f8567cac4a27550b8f85894146643050bb587dac2f0e1ec70fe3876742dc60aed0ad1558962a560b2b0f1982ccc136615730bc882e4412220be11910508962f3a09e30fff85f0c3f8615df05cf90094113e1ead0b2f828ccaf8a0aed06138e2c43b394025a18285dac3ed61fc72be253f1615da09d50ba655f162c4a0ce2b3e2c7ffcd58a7ec513aa8747c2c4a43050bb582bac2bd61f6b0b75877ac3f8e15270ea394714693616e3318c9d4643cbe0aad0fcf5471613c608330be987a4afd8b152b0595878cc166609b30ab985e441722091105f08f082d58b50c52a6290c142c3e16ad0f5682a7c193e0a330b129d316d7726510aa62c2bac5f8616eb054f8549c155a2c0132888327aa18b0c01214282904198216c1046090c14e28a4b44aba2c200413e21ef12a1c830846a861e72a5a2c28ccaaf240110b758781c2e0e0c270b1285b8c15c6644505c68ba4c2f3e1e1f0ad885ab43de171458ee8827c419e21ead3a22826c43f9e0a330b128258c64725578a322c7f943dc608730639829cc3c6615330599879cc12161fab04458212c4b4574458f5682ab4123d6445b18c8789c3a4e1f6b04f585fec17f63e70a822c2004173a1fff0bd487ea418d21e0f05878323c3bee42852182827dc146616252abc85bacab0a43858bfb87ab4bb0b1dd104f883014eb0b2183063955616a9725e190b568203af30b1fe50f71858cc3a66173328c2c78cc16661f330f8585e2c2ae60c6b0b858968aad0b080105ce87ffc2caa1e5504aa87bbc3bde081f2a4258a16860a42858575880a42dd60c5b0a939164461615485851985894c6094485840487b8c14261fab0b35878cc196609b30eb98fb342f215f05866087cc2de0b09d50bba53c162f8a27dabb82c2094b4d15705a18291c12ce0b0923050951c161802179d0bba82dd42baa1dd52982d0c443fb96305be829c412860b5fb906005f416b2f208f90ac75b416bff21d6ea682df044151a0aeb0b75955e28a0b080904a4859241899690586048316cbcb17105840485dbcdef21d6f2ffc85adce2f26d1915218792c1296154b0b7585dac2bd656d90f19854cc166615270fb5877ac11de1e730ae5876cc3f8e1d470bc882e4415c616e30f888288cc6321f0911078e7cabff3080929fc821d43c96154b0f1982ccc3ce61db30bc882e443e223ecca9fcc2024181209e30f5685ab411de0cef057693ce4bc3216eb04238549c133a081d0e8e8547418921e9305248264ca7721f0904b9875cc2a660cb30665859ac75dd6af9a008955e42dd60c27057185b8c8ef264f90f5685ab411de5e190677593e6101208750aa58752c16661f330ed9859cc2f2209f10b2498de459196f79860082a34aaf216eb057597ee28ef31fe50bce87b142b8a17cf0fa794de63cc630ccb1bcc5e74bc321663047787f743ba20aa30fa7555e618b608470a939466461615979b4dc8224492f3354304655c5e63ade087515219b4642ed615eb2b6c85bac3ed61deb11078549cceb17a7984659a6e2b4f31e8d227490d8294f308090435859ac2a660cb30665875cc7dfe1f08a63cc7b8c11961fab05098307475dd78798f418330ab0f309e304238549c640570798b75941e63df66079b12c8dee280f308630fee5fee6103a3aeeafdcc7e842cc20a40a7dcc78cc195577b98bc38211c3ed616eb371c5eee61a060cc2addcd5b6454856bb98b7597862977309e90fd296ae2a7731f1105c88b81492b17db9863187a4abb7342e91b385b6e613524db9929690442eb731787042387dac2dd61f9b2cdcc766cbc7169b9844887e0c121971b98bb582bac2bd61f6b0b75877ac3f8e15270ea38d26c2dc67519318c900e2b5731e990b72831543cf616eb0eed85d62857308090b618d5942d563aa915e08ecb2a9730c270b719786415c60ca30f918203c3b463a05305cc2ddc3b621ef11c359bce643e20872a79cc7e6c18b6165b0fb585bac3bd61fc704a382c9cf2b173398f258552c3c660b330b19876cc6f823ec0a69cc266c2cb65e38aa9cceaf4197565398ff287de4b72179398b43948e2b2731e3305a55a4e6180246e90bce5c4e613320a40a89cc590c10f216790acc8310abc73086d21cc5b8e62c8e1e2706139e562ac730c0904f187c94114a0c54ad1cc27a43f4a2fdaa51cc7bc4a87209f0a91cc3004181217f10ff88e66ca6316c398fc88a6c4452d74398f4c9eea2a8730801040485b4413a22448ac1cc5bb43e460acca41cdb464476e6e69266c580e6a5b21ef0a01cc302418b6083b0e9d879ec2d0e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e5504aa85adc3ade1e253e8283004da323687373488edc2dd61ff10bf88b16c3b0e08470677922b498f230db0f19829043c961e311107821d2fd5b0b9d0f718278c3eba27550ade87ef42f7a09b70f12974b42dd60c5b0ec38211c2a4e632d1b4388edc3fe217f1162d832c4915a1e933f968254c684548ad86048278c2c2609ed21b482672fe5b0801060087b8c13c61e93186d8254c14820a130b20821ac15021533058898d82c65b08f905c79f4b6e1ea2d5cae96c30042f3a1d9b0f6d8776c128e0c2733748a3642fe21fdd0b71823e42d7a08d90b508551410b16e2d840082e743ffe0ba90bd4831a411ee1e0f05878323c3bee1d3732ca828cc3c4a095329e6980b42dd61d9b061399ba43fe208f90668879dc180a24832234580b6181209e3062d8761c108e15270f49827b4133a3a431b4388edc3fe217f104948ed5aa79b0c0904f18a90c18c2176b0575857acadb21f6b0b75877ac3e36099b0bc387f1c2a4e1d470b7182b8c3d26631904f682674521e08890494822c43be17acd8ff287b8c2a560b2b0f1982ccc1366178b0ab9831ac2f220a1305f087a94c0d21714a266d4d34115a080105ce87ffcde9a17a906348783c3f5a5d850bfb5bd363ffe79852322827c413a21dd125a687bbc3f5a08eea5a6c2004ae8a0a80a9a6c30043fca179d0fff9293417520a690b3482bdc3dee090f0f8785a3c17ee79852f7296dd42bee0a8d051985894aaf216eb0eed85d6411f209770f528c4f411ca3628a526d9354e899724d85ca949363f2a2c010f138549cb89b1f6b0b7582becc0f1744d8bce8278c3ffe49350ada98cd4f30a464529c685f0c3f860c930aef82e7c14660a8d0bb19fdd4184e165f0b75877449dea09f1055682d7aa71b0c0105ce85e743ffe7df50f6f85ebc3dde1e9f35b296dd43eba09530ade82ef42c4a4c8d0fca947143c4e09270a9387dac19d616eb04ed82bec2db60aeb04a38dee419b21fdd2d709a4e410b215d504d0875d2991b09e323869fc34e11a16e30fe396c543ed60bed156c5c2362f3a09e3065187c8c78097f0d84f193794bc3216eb0a9387a4cbfea6958a386c5e743ffe1f9f0ee8827c419e20aad06588797c9bca4e0d0f138249c2a4e1f6b067585bac13b60afb0fe385b6c128e66e9283485b8c3fba08f90aea9bed29c1b0801060087f9413c61fff0f4997fd42dc60ae3318c8258c3c8e15470617833ac13d6176504d88221c120e0a810ec685904e54a0a410f19832d412d60b2d040e87d4abfeb0c010bce87f1c104e0a270fb5833ac13d6164705a3827ec3fba15d50b91972d43ae97df58bce8278c146646f50b49833743c26159f2d2a9fdd418be16250ee8827c4155a155f277a97bd62dd66ef58ae38e9f29deb0c09062d8211cb0221d9ca37adabd4165e53350bb75abd6173a6b650fae856f43f7a5b7504a995dd4155e0a8d0b12903d42dd61e7b2b1c823e4131e313d387ac224413661e331491503d63df65010bfbac2bb413aa1d9d0bba88864108d5775a99a8589494ea4f3932ba56dd610021ee3050987eac3c6609b3395285e4417220a81041c87f6412223c02b2bac5e74ccea4e750fb587f1c2dc60ae3065187c8c740a1fdd0eb18a54c3c8d4e758bce8591c6dde32d0b33ad78642dd6152704539c654b0f14a758bce8327c3ba209f1067882ab419620a9f26f29dcd4cf6a16eb0f6d8776c3df60947061388a5ca0d21fdd0b71823e4157a6fb58b5e875d411b20cb5042c59ed63dc609e3062d8211c2a4e08a728da87a4c12a6151d0509826743f560c6b05b6878cc16660a4b04e59ca942d9616d50ac687932a36b0c01060485e74996a16e31b5187f1c104e0c490fb5833ac3a3a16070f838591c168e1d8d0fee82cb43cea5cb5865a8f36c13794cb584008278ce7aa1723062987dac133a1d7b057d87f1c15c609630b16820bc3aea09b125b4828d2ee6b0c091e1e940442dd60c5b0423856742a3a1d1d3d8c54cd6151a6534b19ac7ffc11ee1e0f05878323c3bee0a8d0519994d680225579214285bac3df64704a49ac2004173a1fff28f29d154e46a17a90fd4831a43c1e0b0f0647827dccb2a0a3304a985894ff297235840082e743ffe798523229d354b5aa171f0e8f875bc14666b650b1287d742b7a17bd264a8200410121fe50f718787c3ba209f106789d114196245d539ea87dac3f8e4a1505715cf562f3a09e30b0387c1c2c8e1e270ec687f74c632172d0b918f0628bab0c0904f1880842dc61fc704138309c3ed60ceb0b758581c3e0e1e270f938211c3b1a4fe5374c85cb2b5ab080105ce87ffcbdca16550f2a825543dde1def051985894bff174d5840f97b94113d64d58fff96394beaa0c8f040f8577c173e798535b282a344eaa089eafaac2e742f3a1fff232a87b7c3c1e17af0f779e6148c8a6b650fae89d542b7a1d1f2182858942ed60aeb0af587dac2dd61deb0fe38549c3a8e51c50fee8d26c9bca16e324f08797c19460c2f0fcf876c43ba20cf0a32ad695414667c54ad2ac2c3c3bde159f3cc29ad94151a27550b8f5f156ddca51e53a2a8589488a97455847b82cbcfdca08aea22ac2004173a4e950bd487ea418d209f732ca8254cff2b438506048278cab0a4f39057685bac10761d3b0ec385b1c2a4e08a72c3c87a4ce32a1f230b8e8794c16521e9518a98e952cb2b1fe50f5291102f32b09e30b7182b8c3e463be8b8cac302413c6151d0e8e87a4c18921f231b5153a5610020b9d3cc291914952a7a958b2a8795412aa6304a54ac2004173a6b650fae89d542b7a17bd3f0a932562f1a0aed2c4a9545413e257452b74562562f3a09e32d8a85b8c15c60ca30f9187f74740a16470f2387dac19d6178705e38b24c13395b158bce87f1c104e1f6b06758581c2c8e0b0705c687f7419461fd50ba6554563ffe16cd2f0c826b42dd6082b0423878cc133a0b4b04658df6afc2b0801040487f943dc61e1f0ee8827c419e27445065896054942b09630fe7826c42d620a813952878cc3ce61fab0f848284c678209a50bb28d8a2b02b) (ReplayFast.packedGroup 6 0x9893cc18569ad9871ee304d98a3cc6ac954c384488cf24172278c38fba964e4136568c38bce8ffa43f8e1f6b0fbd8591c136a1fdd0aea825d29e87179d04a395d0e184e28d90f318c3342dc55b4394268e14ad6870c0904f1855b43ada1fe70eeb8583c2dde08df056f85a7c2f6e0a8d0f1285a742f0e475d04235250e18125c430f54826a419521eb7064b82adc18ee1677059b856dc2b4e0c4905469a90e3f360c5b0fb585bac15f60aeb3e21c251cae095c43a42191e0c16c20ba70ab385d9c2c2e0b170b739a5b4134d484386008302416a2175105c4828dc2a6e0cd7064b82a343c4a20bd0ef851e0e18020c090bce8278cc1061f81042087e243dce09170f8b87a0413020a8904c48569c151a79838f128f0f4417a1561207a85fc43fe27f7505ba85bac3b0e08470a938c2c42b3a09ed1ff4878b43d261fc704138289cb8420cd30fb5833ac13d60a9b055d87dec11360bdb05b8826d4116208fd046c8241416896083860085e7496061d5505aa85cbc2fde0a1f0fb782a34aaf216eb0f7d825d29607179d04f19840c2fba0c9305cf859dc151a4d038f1289a4c3f8e0c270fb585bac2ed608473e08876742bda2a92b081c30243fca0b9d04f19a3f413260bd33bfe87c94114a0af7053782abc156e0a8d0f1287c0c174a156126ae903d4131e16eb16ae8cd54108e15b30bd98d5943b3a1533065982db43cd61dab0fc98330c147a2da0bbfedd1743c4a6dfd054682fdc2b3e156130ae823e42f1e1f0316ae87e0c53920cc2b6fed4074d3f94dfd849d854ec3ed60ceb0bc38216c124e7198b4fec5e749b720cdd0acf85584bdfa51bd2cf657bf69dfa673cb77edfdd4b2794efd8ff282e74136615b30bd9878cc2a660cb30b19879cc2fe6152b0605876ac3e060ba5283e824e46aca0cc30f1c878f45b4216d8b47ec5e743dc609e32f1e8777414061e03048185a4c19ba1e130acf831dc151a1e25049f833fcec7a15610bef9fdd4167e593d339e826cc2f661e330659858cc3ce60af30bf98242c1696152b0fd5876ac3eea32990509878fc3efe0b7f0abf879fcd3da1df90b7c946f4b37a45bd2d5e941f43fbe173f323e955742f063aa32a3ec5f641985647d8b6c91ef4147e0abf063f87afc2f7e15bea83ec20041802080905f0877843e120a8104e482084477a0a40a3dec300418121f3f045f832fc107e16bf04df9f2f410420a410bb588ef43ed61d290bc3856728b7b6f5d2e5e97af2b37b0b9d056185b0c1306384ca8dec7754419a17751f4382e6abd7b0b113e5e826fc2d7e0cbf0f9f85cfc3fbe5abd99f18284418360a1b0fb5833ac2b367a60be5ed52f43b7d5cbd840487f942e2233492aae552f618021e4f0b6c8e074147e0c7f043f82efc2cfe0c3f0b1f87a64133215f9052087cec13d61eeab39ec5e4417220b112d9ec7c4498b96b3d8635859ac16660cb30e99875ccdeb97d3d840487f943dc60ac30b6187f64187208391ba185c52b27b0cf914098aa4c2dc65a3924f68568c2dd615c6af1edd8f4b8796e3d84d9976649b31763db26e936642f220b91251e8a134ce325698a51ec2cac3e560b330659855cc11666f5cae1ec30243fca0b9d0f718278c8bba1f25045282bdc155e0ab70546878942ac240f526ae85bac131e084716ae8cd542b3a09b30bd9820743c660cb30fd5825ac3b56329905098f14411ca17830fa98330c177a384ca2eec2e74c03a4cdd0546856dc3c4a156130ae9e3b411f2178f16ae87e0c66aa09b30ed985ecc3c660b33065987eac15561dab194c8f14419861fbd061e877f299bb4d6d0adb87894b32164dd994c87eac18d6166b0f1982ccc196609b3306ec74cc3ae67f5d8bc882e44debb0801040482f843bc2393cb3aed2d741721475d8fb585bac2ed67c11207a52d7610122bc1068896974509a394d14148cf043e114d5d8ab0823e44e2d555d8ff287b8c5aba09b305d9878cc3e661fab06258e822c2bb6d191d8b9b9a48ab223b70b7585fc43fe216870ec38211c50b55a5d84008202416561f2b0599832cc2ae608b30f849b17667820a80a62ec778443b9745d855b831dc166e15b70546935b2b0bb08090ff282e743dc6799d0fae876f4177a0cc30b5587aac2b561dab0f19854cc3e660cb30f398242c3f56096b04458312c2f660a1305c88a68c2e2a1f5304d287f243e11799d8ff287b8c2a560b2b28c285caaa33b0b9d06818790c899a7acd214e96a7449b21e6d057e85adc3a6e1f5cad4ec7ffc3c1e1eef0fdb89d5412da1d1ea14ec3004173a179d0fff9b8b4d83a1edf0aef8243c2f5e1eef0fdb87d744eaa1e250ade87ef43a3e1561368e99474a38a1e270a9387dac2dd6099b04ed82bac128e37b90bf8833643fba1fe91dc95b4763fca1fff047c9adb4149d651d8f718da1c3fe20cd1290e878cc12161fab050987f943d4a5a1d0ad982ecc2a661f3304458312c56e60804ad0ec5e4417220be10ef08f4f2a43b1fe504d987c2c2f22083914775b076173a0a3324b6856d4eada1f5d0ade87ef49fda63ed057b940763e1e601d85fb82cdc151a1e250ab08fe729fdb179d04f185f0c3f860c9305cf859dcaf8a0a8d0f12855845bb563ed8bce8278cb5da1693066e8784c2b3e0c770546878942ac259edbfba9a7b6bdea49ed86048316c108e1d9d0ace857b418922a93049485b8c2fe215a30acd833ac138d5aedb476856dc155e1e250ab0974b42dd60c5b0f3d85a1c3b0e08473c768da1c476e33bebc76c23e4fa5a178eb476c30243fca09e30546935b42d120913055b995943c4a5d2d0b75879ecac7208f904c79adb63d4a2d5d04d982ecc3c661f331da18a48c18962e68a6b6d8a14a669756d8f7b82cbc3bde081f0bb785adcd2db4d05299a525b6ccda6e6d13aa87bdc165e1def040f9e9b2dcdb08af0b8f8227c2bee7a6cb336c5dbc4eaa161ebd36dbeb4173a09e30b129feb43eba27550fde826dca79a2a430b0985dac69361f6b066982b4c13760a7b0bc382674c65a15ed1bc183152ff5b08013d4a82e72df5b080105ce9fab42caa))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5304b2b9c3004d2e61f5904d082902d2e7179d0bba82dd43eb217d520b9c23f43fb97e738f2c825643a320b19149b5d9ceca2216eb057596ea28ce7168d34095e9ce10020a750f258252c3c6615330b1982f2c2b9617cd0fb8856c448ea164caa39c5dac15d615eb0fb585bac3bd61fc70a938751cc0e716e324f082b8aff67277d0b3c57eced5a6262cb7d9c7bc4de721f84bbd9c59cc13e157b38f3687eb43b5a0a770eaf9bb4c14bd4bb38400821cc3c9609f10b3a9c54c47115db3860085e742fd20be92bf1556ce2f16084b0f1982ccc2c661e730539928e2e36717990fee546ce2f3a09e3057185b8c14a649e10f4999acc80f156b3856087a12cd67179d046e85af410b21758b559d471418a94ab38f868efccf96552b3860485aa411520c48be59c2004173a0a750b3a98f4c126a0b4126a9512ce15d678b38eed8251cefd168b38b728f462916709e30f8a827945e6d60b384f182e643cc61f45055d87dac13b61fc70bac87d8c11460b0519745acce10020c0126998290410421d99054087d142ba26fe8a699c20042c8252d30540856c415e1793384418da8ab267179d04f182d8c14c61e6312a487a4c11061fdcaf19c30041642172104625d8ce13c67433391982d1414c61e9306328bea45e99723384f187c5413ca1ee50f49875c4114638f9054d5d0ce3e8a1d4505b187c542eb2553906425a0ce16420a40a419c78943be1703384f682a0c3fe96033860085fc44fb65fd38b5082162dfa724a70f818c02aefa70af90b12831544b865752bde9c29d4eab23af2b5e9c30042f3a16c117f7830d2c7a7080105ce87c3477e670d32eac9656414e955d38b98820d4159945d38f368225af3a7168306065674e2f3a16470ba39834ae3a71f8305dc8a0642c162789194c57b4e3c6631c8b769c2004c2a66ad30540856c4166a17cd20a982f2ad5a715d1066a92ba2e5a735a90ff254b4e19a21dd10ae782fa42d095cd38b7282d12d9a71f6b0fbd5334e3d2608a30fb15534e3fb6093b30295134e2fd20aa30b425634e15061ed8b469c962411060c0cb869c7c3477e67152b069c33f43fb940d38b1282b8afea709a105ba57d4e13560b33053993782eea773531ed155d4e2c4a2716b3a9c300418120b510468854dcc6a616d6b9a9c7feca6a72c610ece58d4e15da17ad04ea87d34599230b0a6a9c7d74eaa731690a955554e3df66f04b2a9c309ca549455385759e54e3bb6094734a9c2b64d2720cd8b8a9c7c342a6a0a74b0a9c58cc82a71e33043993782bca7080104048ca643f560c6b0b35878cc16660cb30439874cc3ae609f1362987bc284a70c0904f1876b444456c538ae887b4448917453a36c87bc2a8a70c6b0b35878cc16660cb30439874cc3ae64a38a829c2584115d60538f6c821e280a70c8d0b0f5fe4e2ac215a6afc9c302413c60c5b04238e0842ada1d6d0b4e5ee4e13c617f114748266c3b36151d0fb585bac3d261f9b30d45b64e61325e930bca87e542b2a08f934f19e78c3c9e1617041b82c3c10de1def05ef9f24abd277913043782f7cb92617950fca8565411f269e33cf18793c2c2e08370587877bcf9272d0916ae5724e2f3a09e33c8982ff42c06090305498585c3bde40930eca8e08418b660938b759f44a812716250604828ccfa2616eb062d874ec108e1d9d0ace857b4103a0c490e9482ca42cf254c30f275f44e18020aeb0eed87bec19b20b750bba826847c0d791386048278cec26156d0eb69784cd3c61e9d05ca9504abc2708550eca9504c2d397613b3f187654cbc63820a309c26a4144a17f0ad09c54ac3f562852a509c250414420a80a909d6874d67a4a3d37ae878cc601616ab31515d04e151a6412aa09dc1e4108d6413a1429a04c2dd61efb3e215a04e2a4e55e2a409c300415f609fb0afd87dac13d61deb0bb582e6c2fb6334eabf1d1da4148167e3a99a90a1458021e270a9387dac2dd60afb31f1c251c8e0943e38aba82bec3df61f6b0b758789cabc72c012abc5978e3f365c4d062d5e78e850a6ae2acf1c268419b169e386048278c2ada1d6d0b078237c15be169f04ce82a342f0e08470fb585bac2ed6164731715ab8ea49a5579200885bacc5c71efb2b8250b8e7d1a7ce38b55876ac3c660cb30bd996872a9c70c0904f1828ccd6865d630f92822942ace0af7059785cbc18de0a6f0ab782abc156e0a8d04d4878942ac24d5d207a8263c2dd6084731b1c567486c7081d2a615f58ec54616c2aeb1c5e7492c60bdd0bee87c5c2a6e0b9f0b3b82a3413524d02a4b1d968c151a1d9f0bb7856dc19ae0bf70f7387dbc2b3e099f0b73832bc13521e250ab09b18cc2ba5263847c9898e2f1e4263844887e0cef460b90b631c7f9492860d15339e826cc2f661e330659854ac3f561dab2da15418e2c161e0b0a99832cc2e960acb0fba8dfaaef470b9d04d9876cc2f662d090f1982ccc19660b4b046587eac15561dab0fba9a6e465320cc30bde94a8acb47179d04f1824fce78615dd0eee82ff4140616030f018240c2c2e0917051b821bc3bde0bdf066e8784c2b3e0c7704d487894854552a38b81877f2c54776c30f7150a8e8e4615612cf682e44a94608910f275528e18021e11047c946f481460a4104cc83364ad862f3104ed5028e2ed623bd0fb58dc4c5f7a09db0b7187c1415b1472384d9876cc2f661e330599832cc2c661e73048582d2c2a561fab0ec5876ac3eea32993081878fcd386284d0ab092f0c2fbe7f75059f9a7b43bf251bd2d5e82f142df2507d0fef826142e7e1f3f065f85afc137e1dbf0fdf9bf0c2bf2163f053f825fc3afe177f047f82bfc2dfe1eff04ff857fc3bfe0bff0bff854fc3c861d3eb7e1c2cec2e761f3b0fb585bac13d6099b062d87bacb4d14bc38ab09bbf2e7870c010bce9270c3aaa0b55047382d5c3ede1eb704d4955e42dd61efb0ab0855d2d38759bd36615270edd8609a9064b82cdc2b6e15a735218e082dd874843300e91b0aed8759bd162455b0e14f20c9504bc51b0e18020c090bce8278c99ba1ee70f40826041512) (ReplayFast.packedGroup 6 0x4a1305c85556e2c4a515ab2adc7b8c5836495abcadc7b8c7e0241f324adc2e8c1425715b854699f8aa2b7766b0b869d16a82b716010b049d622bcb73eef0f975b96e3d1e2d65044885ee2acb708f9114b8ec5cb5d616eb2069820ec2a4e1e990b728be8c14c61e630f6c92064f1d1745b8ff282de488b5645bbde982e7288b7080104049fe6c3ca20951058487f5c2c6e5b913d185fe6e3fca1ee3394d9d26c10260a7739cd83454bbe61e330b199206cbb35739bbecd858ccc7371e3321cdc26ccce797d9bb6cd9766e603e1f1eb6cdc7f9490361615354d9266c3c6609b30f2594d642f21499b840085fccb43a16d90ad9876cc2a660b3306058552c2cea715329ac82a042e820a38b54dcce2411222488b94dc2e743dc617fd0ffe8304cb9377ce304615b26e653228492ef95d26e3fca4d1b068a9ac6c7dde589b840087cbc9e36691b0aa582ccc3b660b9105888c1cc15014f1b8b19822cc3c660cb30f2585aac3e562906b58ddbf4ca6354b1b8afb9cc6e151a0bf6a98ddf38c158616c305c187c0cb6e96d1b847c96baa9a374a1b065b9786c77e6691b04db82a342b6d691b85ce94d64eab20a750bc8824d46c1209b2af0dc58cc3a6608b31b79878cc16660cb30b55831ac3e562852a50dc2e74e7d60a8d3cf587cbca6d6481b0b19878cc13661e4b0b5582e4414ea093505068b3729037080127f5876cc1666154b0b3a9c54c6d920a80a7f5c20042f220b9129ac82c443a960a810f9987904ef6573eb86579e7aaa7d71e8f16b282244172228550bdc5b7ae13561dab0599832cc14e617b33c755e7ae10125df30f19879cc3f5632993775876ac75520cb3100f5bbaeb4260ac2a775c202413563aa9059987c2414e662e8ad75c7f1c144e1f6b04f58591c17b66952a175c5e2c10960c4b0f1982ccc3e661633053982eccf1d71ef12e35827c2d1d7179d04f18fcfc19a63d5b0b8e8794c2cc60c2d057a87f742e9a16470fb58341af6d7151b041d874ec108e152736b554dae2a561f2b0f19832cc11664bb2b6b5c278c15da1f231d03826747ab669050f4985b4c3e2a4418b8b5c30243f4a0c550af285b94189215f9059882a12ecd77f733055820243fca1ee30e9282c9418ae1d2f0fd7859bc196e1f792a35571ae1002179105c88790464d1546bae5587cbc191a0caf20089a04c2dd6177b061387f942f3a52a50b7182b8c2d5e1da335d587b142b8a1dcf29bc82d3ad757179d154699aac3d1e08f922a99af4c8b561dcf0f3187a643fba16bd35b9516ae1002179d37d9826c43b620a8104d7858cc2cc61e330fee826cc54a2179104f099112cd57080121558773cdf6609b10540858cca5571e3304d98908285570963399c8e032b957252d218299f8c195d74ab860083304ad6564ab860085e743cc609630fee82af412ea1f2104da582ae100208090ff2934ac3ca209510aa8875442aae1fd70b1b85824112e41890fbc9b4ac2eae252d218282234c3116d2b8646994e29a571fe53c65824541a2a4bcb053b821dc3d6e462aa495d84ace25716eb05759f12ac2571e7b04238c2c42b3a6e2b86048278cbb72367104e98e10a8c57778b04db832342b6e26bd2008937f4d02617370b758309c3fca52a5047c876dc2dc60ae33dac8a2ec3c221e8337e587cdc158a08b70b7287a643cf16fcb8bce82a8c3fba1f7d0431879e453b21f150af68a30a97971fe50f6285714eb960c1f0f178273cd99668130ecf5d72e1802179d28e58755416aa0bef316582dbca1e60974a8e5d3b2c3d9e5c4b284582c7c191a3356a765d8b2c4a5a6acb046787f3cd99668130b0f5ab2e860a63f333f194b2ea6e648f2b165c3234e0b221f519e098f4ad99716eb06139d32e2dc60ae305519132e11463a04bc65c7f9482960c1f053b87de4c19550cb840e85672c197088d2ef9878cc2c661e7312969ed2c3e3e430533f18767af697080132a582a043b3e4011340985bac184e52a5052f980e42ce61f330ea59c54aca9708091b648fc24531216750ae48552c3e120b3315a95052e3fca0b9d0f719512c2ffa1ffd05f7821dc3ef26a4b2e2582c7ad4970c8d0461826ac59fa0b331b6488bf2f8974305283c5712e4a5a63f3047c94dcc2c9d544b8ff29122c3d6e1f7929c58ca643f560c6b0f1982ccc13661e4b0e9999e2c136e778b929690c14f515678b840083234eeb217910b3a829d4e7171541366c54e2ef516252d2182826dc191a15b73dac90044d02616eb061394a943b6e28bb05889da2c2c6608b31805878cc19661e4b0f95891caed17080105408335477e61674bd45d0a2c2dd640f5114b826dc11f23b090b9b50a2ed02615b6be45c300415d61ddb0f7d9896414827f53046c5122e3fca0b793f855622e10121f0904468cf02e1170ae90b025422eca2216a315985022e2f261714bf85c30042f3a6af33a858755416aa088d2ef9878cc2c661e730fd58ca643ede68130b7587bec12ea0b6f1d849c02aea174cf3129698fcc111a420abc85c7f943dc6510b0aa1885f483e5510b840082e743dc61f433d058fc04188a0a13063e8326416a67af2bd05c20243fca1ee3040a82d942eca5af30f845082ebbe61e330b19879cc2a561fab194c9c02cc016780ba51c9602e14e6680b8599876ccb439700b9b5998e44c071600b8bce8233c2c3e4011340985bac184e0ae30b7194a9415461e1f0fee8598c123e5f533eb158fce181243052e2c941e2bbe708010404826cc10e6179105c8827c43de216490f20830842b922450a8f9c2a8cc3e708a33c8c507ce10121fe50f7185c547e0209a5050987c242c3a73e8bd79c24843f995af3939d8284ad5e75373247990044850a68130b7587becc9e657052279533ce111a0891168482e42c9e708f90ec7513ce11f20b8f06468c34cc7a548f3847c85e3ae1e754530fd5543ce15f61efb1ace827eafee70c010ff285e7414d216690b4b833dc151e1f7925b99adce473a1758a5b9c23e412ee537384469f24ac6e708f9345950dce2a561df339b4575ce2eea0b7532b985f043d7a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6367b4b687c7a86cf0ba932b3827dabacf75670b4b82644c10d7567b4b3875bccacf0a8d26828c2c42dd65552b4b3d859c3e5e0a8d26829ce1ac2cf0a252f3385d5c920d5e6785469d9cadccf179d04f18280c3c06171f05469dd4af4cf426705fe820dc161e086f0ef782f7c920d4267840082e74ff4e0c8105d487ea410d21f770b7b8343c111e0c8f04078289480ce42270f3b5019e112271d2bfd3c2004173a59a7052a8795412aa09570f7b854bc2bde1fef040f87894ff5a59c7047c8563c3f0669b904658332c3c6615330b55821ac76e559a7bd539661c834e5ea705478307cb14d41a78b8782fbcb14d5ea7b35395a9cb14e1697248355a9e2aae4906b353c33dc3a5e68a6bd53c5e7413c61ec30be18208c3cde1ddf05af878944d260827067582c1c2e9a1f550f1a8efcc18e958a7acc39a29e3dc61e2537938204cadb22a432ce3823e49c8d6f2785ce87b8cc64e17fd0ffe8304c3fae28752b6c8a90c2c9e08f92ce358c9eb04e0801040487f94c44e1e5104a8855443aa20b090680858243dae0b972b6c8a90cb38e08f90acb87e0c11221ea5140c8774c17a60d15194c88dfc9d521fab0e91878cc17556227b6139241a844f08f92b6c8a90cb38d6c27840487b8c3a4a17252b6c8a90ce9f659c6ac13c278c12627e990b519371c2dd6095b0ec38211c2a4e08a704ce98f1cd20a1e93043287b2419a616f504718dd445c0d63c78632922b47c164833057a9b6a29b8f1e070b8382e34119965c7850b8345cdcb179c78f188ba4ab38f0c092410915649e7217f1271083122838f1f2f24835fb1e72d2099caf63c316c108e152721295db1e4fd67360ab63d4d4c160d66c78bba82dd419b20ad904d085f04148172c786048309c2c4e2a930b75877ac108e179b15f15d31e2f3a176b0af58d26c3ed61deb057d8751c2eea0b750aea85df43fb97f4784cd82e6cde8f1f6b04f58591c13f64704b3a3c30041812176b0fcd9ac42d68f0c430f3c52d1e11f20c4eb9a3c2edc195a1db6b1a3c302418b6083b0e9d879ec2d0e08470b6393084189145478ace827b4783159478ff287b8c3c321d650b8a8ee2414263b430bc185f643e854e4784a78988460a22420b323d691c146653350ecf5691edf0e0a332523d4cd4195d7247860085e7415d61d9b0bbd833ec3df63331146c87fc42fe27047052087a843aea0abd051a5c11e1802179d0b4082f043aea177d04da5be1e1466715b0ff28235c2c4a4b87249587de42e1a5386a5c3c55e4a5957387b6c9832baa70f099f046b832bc920d7d87b4c387fc2bb0f0b9516008789c2a4e0b270fb585bac3bd64d38acc3c28cca30d69879bc0980ca930f15e90ef49a082a30f0c010ff285e741322555b0bb8928ec111a40872e83859a43cd21697067b85c3c3ef26286a943c818cc255628785fb9d21c96365fbb278d8efccd2357487a6fe9821c76125fbb382c9ed649e3609770f089ec1cad856087aa71857da810f0c010ff285e743aaa0b550aab874bc17de1f7935835ec1e3d0630f336dd5ac1e77e65e1b348d94c1e16de1f6f0ab09f41e151a43e2ae83c7f948f7665070fbc94aec620d65078ff282de4aff67ffb2f2d9241eb80e7107aa2c82004173a0b91058887c44b4ba62070f1985aac158628530ac1859ac3eba0cb336ac9481e3ae64006b103c20042c661e7320035701e10021fe505e98ca64494e1fab0b35878cc196609b30eb982e4416221f112003d622c15017ffb8bab8558410120b0905129daeaaff70801040482e74edf61e5104a8855443aa20b090b0085824144a49f11df9859d414ea09350fae854ac16561e3305998292c139616ab063587b54653216c305618c92cb92176fb840487f943dc6487b0e9282c942e4a1e090ef1832bc144a627b068a9adec548654fb3a7dc23e4a7d554fb86049b46490423687373485bac90d20c4923098211c3b9e0cb1049487ec418e2099d18ad82bb43b46380d223d87e12d6f708010bb582bac2bd654732b6c87dac2dd61deb0ee785abc3f8e15270ea385b8c15c60a230ed198c64701a1e4b04a58552c3c6615330599858cc2d1615cb0b15876cc3f0a179105c883084641a0a80b13dc2e749e365bbb0f19854acc8b6154b0599826acf0f5447b90f88792af0f716c305618560c7099487bafdd93c6ce0b27b5939dd9484c2f215fbb994c87eac18d61e330599874ccb77547bb9e4492eecab755bbb84d98792cdb754bbb85129d6eae7771e730ab9878cc16661e4b05959916adb77167523ad829d2eb77252d1521556ee144a46bb2cdd9dcec195d59bbb35d9c6ead3775ce10f8a8a30ae377773b3ecc8587ac3771ff120ddc2b8cd2765d2d0431935a4ee0976bb8400942ec101166bba95d9a2ea8d770c090bb588ef440521f6b0494887baa5770b9d0f7185ff43ffa1fd70461826ac3b560b3306598552c2f66360b0b3a5a2ee100208092f9d942ee3ca209510aa88754482b55f3b99849dcec91e64838bb9dda04c2dd61d9b066d8776c184e1ff1349d9dc143f36165b0fb5877ac2f0e0b271266534ee3fca17a51844554ee3fca0ce50b0e820a2f2771fab3674831aad2770c010bce99ba419f25d2d0571823743efa08d90ee082862ec771fe50f7187a943ad25a3abd1dc27b4d1a55a3b8b8a8c77444794a3b8ff282e743dc609c305e18204c2c6e0a8f060f87de4a3b60cc5068a822343fca179d04f194f6c5486176b0575857aca8e61f6b0b75877ac3c5e1fc70a938751c158a09cf0b71947cc15c553db8ff29cd6cd536094f047c920848ab26e6911db921a4ee0a09cf0562878bad3b71fe50fc187d942f7151db851298d6ce6b60801296d858cc3c6609b30f2585e4417221675053a855042c421f1110ee54b6ed6b60b3306458552c2cea1f550ecf8200489b6715305405136e10020b41066a85d04180a0a5f04e785a8c12620aed279c95b64159a2a4305838cef4ee09475b840085e44e7160b90b5adc76cc2ae67f5cb9add758c3e3d535b8f199a02ac6b7170d06468767c9ada1f1eb6adc20042f22) (ReplayFast.packedGroup 6 0xc490eba8336414921f49055e8276c18aa1f6b0ab2877942c8e1e930fee8264c2b7a2ca70599855cc18d61d6b276c8f082959f1e3104189c11cd9a62c52a167c30042eea0b7505e08952a999f1fe5050a8785465321fab0435831ac3c6615330599826cc3e161e8b0e9985814dab60c44a7a7c30042bf648130ef5877042fb60ad8ada7c200457820b911e1083444d8b9634f8fca947143c4e09270a9382c9c3ed60ceb0b75877ac133609db0b6d82bac2cb617f10ff893c1418025c8f066c8de04bfa5764fb3c787d7c146671b7047c91564762e23b72e479b9a42fe21ff1293496bac2dd60ae30edd8281c3b0e08470a93984ac180209e30b2182634915a1e93186d82b4c14820c5504188de0aaf1f0a151f4659e3e173a1ee32b6b8270c2b861dc3066f92adc14be0a33047c91564476e5c8f373485fc43fe216eb06588334458b60a070ec38211c2a4e612b11878757cb5d60ae304f18590c131a48ad0f1a87a4c2f9a0cd305e5826743c660b6d04e582932b91f08f922a95b23e3ffe15df0600828cc4d261fc705138589c3ed609eb0ef585dac17b6179b0ff8823e415b20cd90ee09c4e2ae1f4b0f0f61878dc103e1ddf13da8553a961f080105ce87ffcc81e16550f2a825542aaa0957057787bbc2bde1fef0ac7828cce36e0cef3d3c878cc136609cb0b559503c101208ef110787e0c112269b90ec88332c159645050a99832cc94f209730f058ca643e120cc30fec9a76aa81f178d209b5903ef01e440f85199403af01f1fff0b6f8277c17ae27b505275403e100208090fff9e7dc3ca209510aa8875442bae0bd70feb858dc2c021609255b90fdceb1271b7140750fde4eaa71b70e9582cac2a660b33066587d2c8bef4a7720db5e7de3ffe6af7237b8949483ee1f5f255b85b7a83ef1fff277b8a4f4e1ee66f6a77bc7ffcf9ee3309337bd2adc13bd46f78fff8293c189e4ab6b57bd53dc3ffe7cf7267b85b7c13be3846be7bc7d7c19be33090627533deb30e71b71347553de3ffe70f738db903dc2dbe09df1dda8293ae1ef1f5f066f8eed4189d40f7abbb9bddc3ebe7b76b7bbdeddcf4ae0cdf13aa55dde109e1d5f04af8eed2f6ef0b9d0f71878d4c2ee7a573ebb8200cb2f2164ebebbc2e743dc627550ae18770c3b3e230f34bb83254c4ee7c76b4bbd15642fe20cb132db85f32c2ef09330e99822cc2a660b3306598332c3e961f2b253b9a6e42c9e094f13aa529de173a1ee3040187dd2c4ef17cb340c996daf8ef0c01060485e7413c617cd0ee6832c4103a17f104cd8766c1736179b0fb585bac13d61deb0f0d87e6c2ab616470f138211c17b6162704ce85b8c15c615ed04f6831243d261729043187a443fba0ca10b5e82362cb6f0bcb0be5878cc2a6609b304b99fd72e36f25ef1c379fda4b63141b78f6b8565c3c6a69b8b75bc200410120b010bb087d84142e0d17170589d52d56f1e35043a52ade2f1a42b70ab38585ca26d42b786048278ce26e09250f928229414ae08f70637829bc12de0a330f1298cdc920e27550a9582cac3e562a430f1982ccc1966176b04d9855cc11661f6b1f50829ec9f52098eb19bd241c4eaa152b059587cacaea61e330599832cc11f209b30ab9822cc7d42098eb89bd075ca26f79d72ec3930da826f75b9231b5f8de1336179b0fb5877ac2c8e1e270b1392c628c6f56d9279c966e42dd61e7b0b438549cefae73613b6b948e415f26fd6a61bd00dc3c4a4c693adc85a34adb24f39057c966e4762e45590b759e4e2806f5bd73b6b87894dfaf4f3928eb966e2efaf099b0bcd87dac3bd6164721eb56f5e3c4a25ef1c379db1c2f361deb21ebc589cf2b17dd7a36b8b002bbaf0b9d0f71875742ffa1ffd060987f5cb93579d78512828ccb77169d786048316c108e7ec6a8ebc5bacc3af1643256c5075e17fa08370587821bc17be56d6bb6bc2bb4f5ad56d7a48399b5e962e2754a36bd9ea42a4d7ad7860485e7413c665e72fab82f742fba08930f8b8344c2c4a26930fe38309c2c4e1f6b0b75877ac2ed60987042385e6c5486099d21b485fc2beaf0c01060498d5c16c20ce10f7087a9c2f4e1d670fb38785c2e2e46572b7358d5e8aae0bfd0b0b820dc161e086f0ef782f7c8cae6e66a2abc30042f3a6257052a8755416aa17670aab85bdc3a5e172f0b7782fbc183e725705b79195e4eaa7a578a95878cc1366401705c85c95e151a2c7904ba5895eb0ae6457362b9a78c2a3d6c57a173822bc144a4496aa2bdaf64133964578afb92c6c2ac27f74ac2bc30042f3a16253f4b82ea414d2166905d385a5c19ee0af70f7b8583c2e1e0a8f13aa854ac16561f2b0f1982ccc196609b30ab9822cccb2e1759047c8fa8412ed659784ed8776c17b61f6b0b75827ac3c4e084705139e65413397e97a7f398c5c892e1567047b82cbc18de096f13aa854ac3a560b2b0f95878cc2a660b330659826cc2c160ccb0ab987d2c11664316a24bd3ce4b77259b90b758211c2a4e099d3cca87f1c104e16270fb5833ac3bd61607058385e6c171a79c72ff39184a962f152b0f19826cca02d6317a3f387672862f0c0904f185a34c22e09250f928229414ae15890b898a43c7d422a4304c7823e4aea56117840487b8c942e1d250b929b96cadb208f915219154cb5d616eb3db585b8a942f179d0fba9405c3dae1e3534dc96254adb21597046e8a90c11f23b513ca996bac133a16eb0a939e652a02f0b91251e85e42802f2725058896972bfcf1ff1051899d1a9fcf0c0904f1875b4133a47e78bc387e1c108e1f6b067585bac2ed608db0ecd8776c184e2a43199887fc42d46693ab2f3d971cc3ce15d70507876bc15de1f5f066f9241ac3cf7ae70f5385e9c3ace1f670f0b85c5c920d56e7857382754151a2eb0bd73de39c124a0a57047b82cbc18de62e784b79241a85cf0a8d0ece85e1c108e1f6b0b7585dac3df67c1137825e39e1802179d3d339b99cfece47670eaa82d54a60d7f678bce8278c2f860823044f93f14151a56c6a3b3d0d9c96ce170f05479759a96cf63672eb39a5b4163d))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa211c0e708061002b4010fd1937843b620a7310c59962416660a210ed9897c368036fb30bc2826c47039e40185ce87b8cadae09c30ae18770c17860a8f04b78307c19be0bdf0b2e82f8c3b3e0a33062c85894b77e0a5f0f569c1fc139e67ff0f1790efcd3fd67ff840087f943ffe1ec52fd9977ccdda66ad310169becc3c660a8105b282d2c1196092b048e929dc162215350f065a7fe2f3a62ff054a826543d52382117d487e6c18b61f6b0b7587c6c15d60947225996bfeea7e6cbf2d7082e64619a1e84b17fc30243fca09e32c3f8757cdda60c150f1a9e9ccaafe16eb062d820ec3a761e7b0a939b5fc129e16e50f4c92ee418aa1ed9063282194d1660c790f498312415221629046998dfe108608c52ed992cfc15756d7f8448965e4f18625f0aabfc200418020aeb0eed912cce4fe7cbf0bac85b942ad20ac104a7985dc148262772a61820842f9a0a1d0540931743ee20cd51e475c9fe10020c010b0c85c843d320a4104a7985dc2c821f8323789418c1501787fb665918fab0ff1dad277a8258c6471707f8ff2857143ba25df33569827c464121e3306398f4f42a6609a5044582012b77f1fad279c918fc704216eb20089954a877f08090ff287ffc11f2094f16ae822443f0654c304d9878cc15e60a0b0b4582d2c1196092b253b824343c6a1535048e87d94179246f11e9882a62b57f179d04f187c5418ca22cd3e5f58afe3fba0aa33a555f2fe128e44b3365fc30042f3a1feb0eed87aec2eb20ac10bf4875843fba1e632f19542fe3fca165b279c877ac14be0b27318c927843abe1e2f0f629bb4af67f7ce33eb19a70cfdbd4b3f8fb58276c2eb1533fb69f87a64b26636c304f485d62da7f15f9196d8753aea7f5f050600554fe9e723820b29fc2b8c2dc65b193a8c8ab32d27f179d04f18798c14c61fdd3d1d87a4afc7f08a31f78578fe181209e32fc9990fcc255563f84c78313c8c7f5f9334095e8fe887e0ae30fe387dac2ed6783f361f823e4e87e5c3f8546950fad87f503f2c1f530fef07e743fb01f8b832a87f503f0bc7590fe2ada1d9ca21fd4d7c3fc9783fa32b9c41ab07f403f2d7585e3c151a0b8ea81fc9ed4c07f1f832fef500fe2e3e0a8d0acf57f7eef462d5cb7efc22443f064979058655f7e930e179cb3efc5e7413c617c30fe18308c1926735f326e95b7c14662693061385bac108e5f930ace82074d3be154f047c9db7ad3bf2d5d04d9878cc169608cb253b8dd02fdbf0c6b0b3582ccc196660dcbb6fd7d7cadbf08ad0519829b43f5a1dad044f8597c16be62cb316fc7f944eaa1f630a9587cac5b9a1fc70413878cc19661ec50fb5833ac10e608b3049785dac15760cbb359957d7e86be0c0105198238c3f8e0a270fb5827ac2ed60bdb04fd99b1ae6bf635f05cf54d7e3b8a763cb1afc2a3486bf089f3eafd195c920d5d5f84058302c3c6615330ad996872cabf0c090ff285dc416f20a3304719517c3f8e082706138589c2e1a1f6b067585bac3bd6176b0fcd8226c150e1e7b042385e6c3fe2770504c89e17c151a52391ccd9117c1161545f85199cb1c11c5445f84448a6eaf0bf089f364795c3ad0bf0c010bce8755416aa16ef0bf787dbcfa0e0b6eb7cfc5f9490314f9f8fca823e4bb3e1e730ab9878cc166609b3059589d545aba0c4f05c7879b4bac55d9fa0cf8793cc9e60c6706278553cb33e1e6d274f5667e171e166d299a85e3ae33f0c6b2b4f9547c2e29419fbb4f87eac3c6609b316ae53a7e2b6a570ebb4fd427cad3f08090ff287b8c102a1f65047287c2414260be10f819527c3b220ab904dc878e454d20cc2aa4fc56cc2f66153306598302c3b565de10b5c8330aa13f08090ff287b8c863e09b30bd9941bc3c660cb305d28769414161dab050987c242f0617112a3e85ee2863f1fe52a8f85c542f161e330b199fd72aa3f08090ff287b8c174a1da5050987c242f0617110ec882f6418723aa317648330a9c3f0c090f9482aa41891661f8fff87894adae1d1f31a783164e36e741ea90fc2e74187a1e3d049c5f07e173a1e3d051e85812983f17d138455d07e18121fe50fff908bc197278af0f4a833e4bdde1ff104cd8566c2f3633390fb5833ac3bd61f9b059d8591c3c4e0cbb0b1385b8c93c20c2f0afc87594d3de0c4904e4957bcf3de16ceaaf7c5e7413c644d330f95e7be3fca0ac531575a7be3ffe51ef3f7785b3aa3df179d2269901e4656d7eefb43787f92bddf1fe50fff96dbc2fe2099b0acd82e6c2f367e37199c87dac19d609eb0ef585dac15b616470f138226c17b616270b7192784185e1d653877991bcdedd70ef860085e742d021dc1046c87df410b16f6f860085e7411620a410f8282a8ce36608d8adb7c30041812179d3ad7939bc11121fb133a3829043ed60aeb0af58d26c3e3609db0fe385bac3bd616e30a938751cea3208b10f8282a8c410e08d8a737c300418121fe50fff981bc14820a71061787594c8de6747062487dac18b6099b0fad8276c3f8e16eb20dd591be3fca1fff061885b3cd0df1ea505628b574a0df301d0ff2581be18020c090bce85dac15d654730fb585bac4e6e1f5b04ed82bec3f8e0c5b0f5085a842dc60c490eba8236418620abd050c5d6be3ffe1e310b18820c42d9e71af2d30951cc9d5d71af8ff287ffc13920871061782b143aca62aea757c302418925a610fcd8316c6a021f6b0b758266c3eb61fc720dd58abe5aba09b305d9878cc3e661e730fd58312c7842329939695e2be18020c090bce8278cda323b171b4388edcdcd216eb0bf887fc4ee0a083b0f1d876ec10f64f4f04ec9f8bc72363b0f206985b8c3c6208310f608770417822cdb1629875d43c521f6b0bbe95d4c2c8e1fdd0529822f4d8417e2f86008302413c61fb1053885a8418920cd90fa482f6c18aa09eb0bf28289c15a640d2a117c300418121fe50bce87b8c13c61fff05279723c11f216eb1d8b8da1c476e6e690a9385fc43fe25aeb3b82832c419a240d30b7185b3c3b460a2327a79596c185e0ac5266792b3c148208210fd887a842d42) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16570eab830dc126ec5c0cbb0c5e7415b20cd90fc8858443bd21fdd0b31823f43e59eb618ff282e743dc6a66105ae8270c178608130f8f9661d47020a770f568297dd2c229c3057c9b46c15b20cd93bf48253c2ad262e10b0c878bc3aca09cf0f6287a943ff22b5719967a5861812179d04f19875c15dac3a127238267411f27ce30e8e85474e32a0c490f498340c11060af5046187f74d1d6174d0f4185664105a0cfcd330c2004173ab2610b2a8795412aa152f0af7875bd470216b77930d7fe42eddb261c9309661ba4c39b81058f649861812179d04f19775d20c21f2f51c0832dc3d5a16af68309875cb6b20aed04ce820743a3a151d38ca9530c18921e93044182bd43d1e1fdd2c1c8566411f21d310598a3c03a0c3168d06576418618020c090bce8278c2c86099120e3a8e052a4261d72dac82bb58742099d0e8e85474e32a0c490f498220c15ea1fdd2c1c85d342cc61d310598820b414820a190bcc85d6419fa08f9052168e862da20cf0e1d0c278c15da1f2317c16f6861812179d333087634111230f90b96a94842d6a1d7d0ab8827942ba5a5a184f1831651782e4a104578339c3ade1f1f058f87cbd3e025b1951c08591c136e1f6b04ed875ed6a42316f0f498264c13220c090ff28278c2c861f7954c082b8c2dc6096305118314c10a60a53045187f3c133a08cf0f6287474131a0c494a50831542fcaaca135e98b99413c264dd0f529757ca43e519d2c2e6b28618020cd9056c8266414821dc117bc65286c9ba4c3ef250c2004173a09e37790859543caa0b2f4f80a8e042d6eb521047787ab52142316f0f4964286132608750bb78792c13da1e3304ce8232c3f567fb8f790c200410121fe55d9087d84142e0d1732e389d542a561e3304d9bec863ef225f0dd90c7f95524209250fd7859bd3e02a381065bad4842d5e1ead2cc389d5415c6152b0f958258c3c660cb30ee7826cc10e608b30f62b2a036a43316f3cca961e32a431fe54dc0b07034a430c010631854743a5a172d0f5087ad332430c0937cf8312352431fe505ce87b8c13c60ae30b718598c18c609630511a98843b860bc304b7a7c054702708d0f4987de414ee0a5f045187ab4e0fe09ced310c7f9413c684214f8096c6547021e9354108791c14a60c53043b833ac133a1f7917da8221c2c5a092d061685cdc920e08f913aa831543a560b2b0ab2854cc1666156b0ab9831ac653255d8c210c7f9418de56390fbc823e44f6a098ed410c202418121fe504f19c2343d2608a30629826743a3a0c490524a6f054f82085f051787b3c3d5a1dd10f6287de464125df30f888ecb34f831fe513aa87cac196608b30fbc97b9337831fe52cc387ab410bec1c0c5e0c300418120b510ba882e242d4e16570eab830dc126e1f572d8c8591c3ed6099b24198325d0b8216d76ae0c2b8c2dc6166306319c2338b83c1c10ff2617063d5a1fe504f182b8c2dc60c6304b187a4c10ae08a30f6285e5c3ba2755313aab07063ef24906c0e0c7f9415d61d9b0eed8251c184e0b79040087f94173a179d4a209786415c616e30b318258c14461fdd041e85af41546bcc10b2a855543aae0b2f0eb7823bc2f9e1f4f0562a8e04b5d216b6de60c2e743dc6f8c10ee182f0c10260d17049b825bc3e3e0a5f04e7a8e0414ee1ead383f7e3063fca1ee34fa08304c142e0c37063782c7c10be0a2f0f6782b15470208770f568774413e25df329ad829cb3e830c01060487f9536820b510ba887d5c2dae08570bcb920cc4eaa0ac5064b87ab43ba27552cda0c20243fca1ee37aa089d542a561e3304d987c2d1a8209250a9282c942d5e1dcf05a7a8e04158a0cb70ee8820131a8329313d2b7d5063fca08af067387cbc3c3e1fcf046782b1418b2a38104db87745a88208017f20858cc3c6609b3043982e442f220cf10f888308498b9fe41840083005b4821e3304d9821cc17221791136e833c411221f1106108b83448a217590b20ae9062e420a40ed20c200410121fe505ce87ffc3ce60b4b0465824ac2a564a770fae8560c2f7a090d0b068dfac3e22091d054087c24b116176504d2941bba883743f124365106cb8e0c010604bbe0416a217510b2b8755c186e09370fab920cc192e1fe50bce9786415c616d70b318258c3d5a1fdd042b820f43d8a4ab2f7c0ff6058f02ab8104b787c7cb30e5e1951c08297c3d5a0a76e3c0c31bc163e59872f0ca8e053703085f0f56821db570341c72f0cba604b30ea3812483832dc3d5a16aed1c0ca90ce36dc38194e182be4490dfd81840082e742caa1e550a9782cbc2bde1fef0eb7831d43c96154b0f1982ccc3f5609ab194c8ce24ff5a5c8f0ac77a606124a62e6d4c0c5d5c838dc981858f92adc421e0b1ed8c0c30243c4e0b270fb5877ac2f0e165b1b347fa063ece1d570a97857bc77ba7dd73fd673a06111a65c6c740de78c2eddf681847c87a64d1663499049d79a062fd23c93066c71a06f3c60caec340c5a9418a9fa81910c918fb750308010f789186413e1ea819377aaa0613325db2e540c7f943ef278eaf940f8a047041b281a6f290c13a5030c010590855c3c5031f9b062d8596c3ed616eb0ef587f1c128e0b272d8c6b206180216470f238251c3ed60ceb0b7582bec2f0e1fc70ead823ec2a4e40d30b719e654d3ae587904ce82f9410c6154d0eba826d43d420aa10b946020614821fdd05908d75bbe0339d94f80c5dac2bd61f6b0ef599d631e030a190bac7dc0610020a810fe88308415e1e70185ce87b8dc802095d05fe85c3c18de0bef0faf8217414ba17e304cf831643fca0a330b1296efc10be1ead295daa4042c9ec5011f46828541a2a5df30f19858cc3ce63dcd1f50857444411c5018b55876ac3c660cb30b19879cc2f663ea0d480c7f941972e6010b7287a65ec02095f6080a84061a2a42e2e080c7f94bbe642eb2fa9878cc7d1a1e730fd5878551c03580b1b317d8063b5a0963231f9e1fc6785e6018ff2828bc3d8a5df30f19858cc3ce60af3048585a2c2f566deb1f46828558402780b0b7c788061002) (ReplayFast.packedGroup 6 0xcf90b71855e411f20a4f4a58830bc3acabcb104468957379631fe50f52941bd196217156658c2234c9b98cb18bc5878cc2c66088d189e652c6180209e304b18298c3cc649e10f498591c3c8e08a3178387dac19d61f5b04ed82bec11f60b750bba87754136a0a1904d082363be631fe504f187ffc198a74c7207a9fd1d726216eb062dbacc43f6e1ec50ae2830bc2d9e40d316a685b8bd6630c01060487f943ffe4e1f3b8285fc43fe216cf0562be4c386631e270a9387dac2dd60afb057598f8bda630a5904d2876142e298d3184008202413a216d1054087c243a322fdd05fc82963f2633adb06176e4c63f8e6f470513664c618120c290eb86a4c73462156705978c26562639a310637828cc2c4a74c7207a85bac108eb6310bca823e42b3a563f040e82234a985f6318ba1993736c63bc31057d827ec2bf61f6b04f5877ac2c8e0a270bed8921b3463aa310bca9e44b54638a3134f199f8b14631f953c897c8c62f3a0afb04fd87dac13d61647051385b8ca6f20ae2de18c300591a2177505ba87dac3baa09db2cf1829036863179d04f187ffc140616030f018240c15261693066e87b743c260b130f6f8c265406208550eca85e54c1265f92d018c58950061c03184469241b0063afd104ea8f68c2eea1ffb067585beb5fa30a335be8bdf431fa3088d221f7df4727a2b3d0dbe8c30042ed608eb057587dac19d616eb057d823ec9dea088d05ba858d4136a0aa104d0bd34367a30c0168e88290327a30c010eea85dd415f616fb0f7d827ec2bf61f6b067585bac13d61deb0ee3832ec3ff609c7277a8289c2fb617f5057185b8c13821ec10eb18568c15b208d90f4a879141109d1d18604b6b4415f61efb04fd87dac2dd609eb0bf58261c3b8e0847277a8289c2b3a0ae30b8e822343ac61d290494876642b4216357a6876b4618020b750b1a87a84196a0aa104d082235e9a216eb0eed87aec2f8e0c273e899bbd411b20ae30b71832543ac60d050ea27d3463a7608472b61856743c9e081d37ef713463d3a08550b4e7e3462f0eb8d18fb585dac860998d1e868a0344cfc5a8d18ab082adb91a3176b0b2395c13e1a3087319a9829cba1a36285042ab8346bf26a0d18b7582bac860980d18bca9d84bfea30aed04ea82fd3bea309e304238549c8a8e30b0e7a8c2234e20d8f51b3a98335beea3715b0bb76dd462a4e16eb63a865d4613c631db63a869d463b623122e3a8c2bac860a78b2fda8c2a343bedbb5184008958c17399b518f718792c57d2154ae5a8c20041012db910440859443ca2095106848295c3fae16374ea885d5bbaa34ab7044b6754770a285510b238251c3a8e1f6b0b75877ac3f8e15270af5ad4853ca18551f140bb9442af20af9047c8565d7ca216eb0a93a7c0547020897422887ab415ae61d7057690d8c1339be518575978653ca3a3815b287b947cca215270b7597864da32b651856b8225c3d5a8450f328c30243fca179d04f1a7c04b632f05151c08209c144e08970675827ac11b60b070f9382f6c3ef284510f5682b5cb6b20aed61d082674103a1d1d0a8e9c654a9860c490f498220c15eab2110acb61146b30e360d05786e1462f0e08474c28c7dac2dd616470f13a2146184e5b18f828c590d3e025b1951c087f1c104e0c27051387dac19d616eb04f582a6c2f761f7b0b0387c1c194e0a1b0add82a1c16361e7b050382f6d8522098cedc8e07042dd60c5b04ad821ec3cf61dfb04038281c3b0e08470b638549c114e0aa752d087f1c104e0a270fb5833ac13d6176b054d87dec2c0e1f070b2385d1c11b60cbb058382f6d91c2c1910b538595c3aae0c37049b87d5c4eaae1918ff287de4f4adc191862cb7a44124a1567587077a474702ca9104b3854bc3f5e166f0f9789d542a561f2b0f19832cc136608b3040087f943ef20b9105888df041501ca918ff2b5b8583c2f1110eb787c7c163e1f797f8870a462d1a29c32d7582b64efd262e12befa9244133ae49134eb85bb43dda09651fdd792463b1a8490d248c74742a3a9920c248c278c3e3ae8910f498318d7b41e89186008302413c616130ef68594c97520c550f14854a4d87209c14bb07fc462c86099104c6830242f3a09e3281f82e3cb5d6c3110576b0e84133a1d1d0a8e9c654f9c664dd062487a4c1a060883057a8330c3fba68eb0ba687a0c2b32082d2ce970c4618020c0904f187635c3c21e9304f6826743a3a0c491421831542dcad2815c88856646bae17590560829037223179d0fee9cf54f265e91185ce87d743bfa4fb90a957c4463fca0b9d0f7187bf415facfe105ae8270c3b860bc30ff1829dc3ef20c090bce8278c1322377778088253cb5d6a411610882bb58742099d0e8e85474e32a0c490f498220c15eab211970387f743a620b310acca3c0384230c010bce8278c3b1a0a5f70f087ab4e0fe1e9304e7827b411460c653a558eba50101a41184f196d643b1a0a5f70f087ab4e0fe1e9304e7827b42cca7e3ef808d530cdafe0891040e82ed43b6ab6e104ce856cc16da0aed0a998297c2b96084ce7f0c7f94173a1ee30b21826443ef2e9e10aae85ff410060c030bf1821dc131a1fe541f08593d8a02597904488fa34176a0a15068a97b4cbbe583e1860087f9419725aeb3e719757c7d1a1e150b1c855a42eb21e9904cc82904198216c16cf082bb587420accecf0c217da4c2e600f4f0f27842d6e4656e4f0c2004173a66d70b2a8795412aaf260f0f0e948410864a58e0f0c2004101217010fb08285c1a2e0ce75770c9d542a561e3304d9adb87f6421fe4eb70c200410121579047cae3843dfa0afd597085c043ec20a17068b897c515c327551304826cb65c30b9d0f71b738416ba15c305e187f8c17c643bf053b7738610020b9d7a708795412aa59790ac77d3863fca0b9d0f71a52842ffa0c030b27a1386f9c6578f126e6e38619ce1d6f0f8f82c7d2941a8e1866887b2391c365c770708249561c30b2f04b7a1084115de0e18ff2a3d8416f2eb60c070c20242d5609ab0f1982ccc3ce60a7351d087c231ec3))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15f93a9f8cb6beb931fe5054a826a470420ca90e9b87e6c10b60c5b0b2d93ce43ed60ceb0b75877ac2fee1fc70b5d85cec128e5c8f059387ab5cd920b770f62b3c243b5a080f0ed887bc410e60a730f1982ccc7cfa23c2f364c30051a121e9904fc8751416423b78ed64c32e474a99ac98600921a414e22782e564c323474858ac98ff28c2650e920a150f0a834546532506f0fd5821ac2cd61e330a99832cc10e6080b05258792c2c161d730b1287c35b19208f90f3b858e412861db8ec64c2025419209a91c10874dc9e720b910bfb87ab43de2a74904f86832613220b9147a4874dc3cdac3b1255b8203c2fee0cad158463d261012c7490b3a87bc413e21ed553a4c57244111c7498456aa5230e93ea890b1287c35969208ad0ed6bb52356931ec505bb72d27fd12177159a47cd262d1a7a18d9a4c7f941322f18954a4a59242c2a1ec50ae282ddc2aeead4976a4fea24101dad498604a662412c66a9b0f3b85b9418aa2069043288d0c13921f11062482e44d2d2095336616a5262c861ead0b5685fdc101e4f392f0cae1442dd60a070a938229cc256098d057682674e32a0d031ab285e4417221f111518659263fca1ee30efb9aa6c3ceecc4905bb85b953892080f104c878d414ea29690f258552c61e61e33059982e0c1716084b224282b9481159c49dc28a66250d02b048e624c7f943dc6c9890407ae1453312b049040aa21243c661e730b4585eac9dd6178505618554c3f4588498b558db4c2d85b049cfc485fdca9724f39057685bac133a15270453b3624e3299f898bce85e35531215775dc48789c2a4e1f6b0b7587f1c128e0ae30b718598c6199bb8984f1a7c05b31216eb062d8229c154e8d890f238551c19d609eb047d8221c120e1d8d70f087a4c13da0c651f32b36261a062068c6c4d6c643f8e0a272d7587dac13d60a9b0fbd8581c3e0e0bdb618876626128e8850ccc4c29ed30a21e7ad4c4c77452a11c9898f1a876c45e31f1898ff2823e5a2121e77040a82e946606466922427fa2610121fe50e9b92adc2feea689047cb44243cee08150ed282e9466069e08d344f0ec4101e0cad7d44c78d414ea30f305c1a6d43d5130a9504ca876542f2a15a904d48e0843d522fa90e9b87e6c10b60c5b052d8596c191a1f6b067585bac13d61deb0f8d8276c14761fc70b93854ec15d6173b04a3830ec164ec8895444c22b4ca7dc8898efb87f942f3a79590bfbafc243d8a15c505bb855dcb5fe77e8df84f3c255e12baf13a9fb9c235e13f5090abb73c2615c616e32d8c8768c93c260b9040779c26193a1dad0407b8c243cee29a9215c8340d96125d850abb72c2613c63e650f498254cd9862bc11e0178c274a121ed97a84855dd1a120b770afc876c4110a3689349cad8231a131e993e5f7d4263fca1dd10f52a542613e275850bfc69427921215770ee8827c464120a730f0882ccc1356fbb0e484c77e465b6533f04c2857e3a21308f90f3b881a43e0646691e218f00bfc1309f10f78857444c599e099c4187c23dc130a8d0b4f6b826100208090f2882544da55b6098f41831e3ac130c090fd2831552ea216e50f728276554120c48ed04c7a0c78062a0306616a826181209e304f4874e416721749042987a1411760cbb0fb5833ac2ed615db21828b48bd813547321826b02618020c090b3087e85e46215d92e1fa9fc4bc7e0b510ba887d442f120c89066b82845201209950ace8c2c5bea260b33461640279fe248b3044282a1489a61559045187514740a0abb28d49034b9fe308bb065d87dac19d6164704139a4fc15c5a7f18600830242f3a09e30f92832943cae0aaf0520b23442bd6349b0fb5877ac3cc608bb0ea3976cd07e330cd06427f7c618020c090fff87e043f120849060b82b9c3cce0a670519829b49e8616eb04238549c114e0aa73e718b57413661e332e1f87b9c3f5663630f718278c152a09956f7887a4c132609ed7fb877bc686c6daf0cf78c5e743f8e0a270fb5827ac2c8e0bdb734082b632de31fc7051387dac13d6164705edaebc6c5c20ad8ed78c7b8c12a60a6305098574c3e067878f978c20242cd63119065982f847185a2f1da188567b85e35c690f8460bc666aa2d5d2eaf9ecfcf9c609b30f19879cc14161fab42786d3c63cae0af70b9782abc151a0a6d5898613c61012a8f10f8482f84a43e2da13bd16a3c63dc6171168788284c3e062b1ce878c2e742f062601066187ef4187a1f5cffb8c284c7cca17833ddc67dc61812f6810f4c858a419b208c51c748276baee3088d4eb865dc62f16084b0f1982ccc2c66fb718539aea0376e308090ff287b8c3eca08e530a9aea0410e60c730f19854cc3ce61fab0bb987c2414261ed105f0934eb3ae395712955858cc3ce61fab2da78ca64ad3e506ecab8c7ffc149e5c8f0b75820ec3a76ea70dcb8c2024173a16330f3982d2c1196152b0f8485b456ce2ee710661876f43eba7c1f0445854cc2b660c7317697b9c63b5680e10659826c42f666206db38c2e743c860c3d7488b69043eea17bd0ed88dfac19e239f131037a9c63ffe15d92eaf993743db2d471061787a6419b209db0fb585dacacb608ad05d6831b485d61f9f7a38878ccbbe5f4718f3987ead1c01d471840487f943dc6d0710f19879cc2fe61fab0b6c96874a0dea8718bb282d9414261f0905f097783a0e31fe50f71826cc2f1616ab0b8a85d95ef620cc30f818284c18d60b330e9996dd3ef631e830b3c87844172197b1864695b5bcf630c5b0f3d8549c9c3e6ab2fdd8c2b0c3d060c0165d8879e418227138e5d8c30042d860ac3068187a0c11721e790560ae90387636d196f80a8e03fb631fff5ed8e56c43d3dddb1847c9a54b3b6317ed0e988f7bb5b632eef0f49736c62f3a177505ba833642baa4172cad8f0cc4a38adf310b12830042f3a1fff3a63903d4fe8eb9310b758316d6c6240d3067ca6ac42dc61795047c87edd296277050bf887fc4859e0afb0b7d857ec3ed60ceb0ef582b6c11b617db3877829042d4208d90b5e8286335631fe50fffad8c481a6) (ReplayFast.packedGroup 6 0xbe590b66b656372b3a1010ff276566bbe61e3340ac828bc3d3216e553b4a2e6414c61e6360acb040410bdc159ebcc8278b02b31db12c0587bc37cb3095f6dc8b9c033cb308ad5b2c85dc42d5ad2615e2c8257b6cb3087761d8b26032cb31fe505ce87b8db13209c30ae18770c178616370b2e87de4191a9c590456a896414ee4ab7712cf0ec4461da2598f5685ab414be1d5f5e2cd7865b7228b18ce2cc7f95433217716ecc95eccbbe659870f19879cc15e6168b05e5a01643c5eb40105b289f04149290590eafae145c502db9158c09094b20b31db10be68e1ac166a0c98c02cc278c3d3216e553b4a2e6412c60a630f318757cdda60a5f6bccd3ce4e11a16e30fe38309c3ed616eb0fed824ec198e1e270423be0643d258b99857187f1c144e1f6b04f582cec15760bdb2e6985d643c0a09f8eeccc30243fca09e30f62857143c5e09cf5accc7a642dca4bb953b4a342410ca0c650b758316c10761d3b0a93831243db21e933459831e414c60a910b1498dfb43330a770f369b4658762764f255b85bac3abe2a4306308316c10761d3b042385b1c2a4ed9a96bf485dac2bd60ae30b71878bc3ed61deb0f8d8266c13b61d47714ca9265cf61e2998bce8278df0323f3f0f498218c3fba16bd0551878d42eb208b10b0c877c4196217cd173b8e1ab493309e30ef287a4c114653cd0ecf76266100208090ff2a4c643ca209510aa8834043ef20c8d438cb9c64112e45d32cc389d55b352d7e90e9582b8c3f2e15330ed185bcc3d16381d1c3579c662ee20af11b06ab8230e3308ad798c87ab42d5a0ad70f6baac6796a2cb19af0ca2c662dd6612af98cc225dbaa2c3b1140764c674c321fe4f18cc3004181209e3279c85a8c15da16e30fe38209c184e0a274b7887dac19d616eb04f587f6c12760b3b06638789c19760b070f3d8211c103655d338b5826743ac21ed925ec826643a420a7934598312410f21ed30afc82cc410caadb0e70cc3234fabd8e198ff287ffd6c3316df04ef8205c17aea6198fbca5ec38c331fff330f87edbf43316cd65a86e86610020b9d0fff82ea42f521fa90434831a43b4e17a7054b87a5c11ee16f705078783c1a1e0b0f04478323c3c020c5d0f2e828cd15921625184cb2b25efd1a4198f36bcd25d03184198ed187d8bf0330c0904f1879942ca65456f40cc300413c66d190f3085bac8ab26e691d8b88edc10f61687042387fc42fe2399b4d64829055fd330db0fd88584d3241f7e984c8832352fd1d7e98b72b89a32fd3dac90f3bbd72599d21fe5068ab37a517d21d370f6282ddc2dcaa768c5f4c7f9413c61e6d368cb66a42dc616eb0a93b9ec42dca1de505bb87a4c158a08a30abb737a618121fe50bce8278c3e2ac6e90bb8879b4da32d9a9713492adc2dc60ae30b7582ddc14a60c5b05ad8211c2a4e612b056287a4c7e7e157706698218cc68e6905062482a8c2e0a2d7d067a827d43fba2d730ea38c5145485c6e9860487f9413c61d370f628571416ee15770f4c87e951a120c65043285bac18b6083b0e9d8549c18921ed90f498272418f209536d04733a618121fe504f1a71a43d3216e57134874ddc6d208ad0fd685fdd4ed216a554c4855dc3f4a8d090632821942dd60c5b041d874ec2a4e0c490f6c87a4c139268b3063c8254c54061e110f418f00c17220cc3050a941bb4ed30c01062a96ae414f61e7b0fb585bac2ed60b3b055d9723d1a1209f905609a0cce871e3698600951cd8ad20c552ba996ae414f61e7b056087dac2dd60a41059d82aed1a12e6c904b8827e4e871c56986048590c2d4a8e6940b485fdc9e725585062485bac10761d3b05038211c2d8e612b25ec8e54b02d31ead54c4855dd1a1216eb062d8549c154eeb28c734c292410ca15774d34878cc10161f0b05d58c7743ff217f90ee88748b34d308090f3982d2c3e121f750f8894ee41722305518ee789a63cdad9a92a3982b8c54860a63240c921a338d30c0904f182ddd93521d370f369b46587624ab70b758203c2fee0c5b04ad82d6c10761d3b0f3d8211c2a4ed9a90b7182b8c14461da37ed485a943e2a0a531f9f87a4c18920cd30469878d5a7521e330f3985a2c169608cb0fd585e1470d61f75194c832c42e521e1105c8824342b661e430a99879acf415d3a984d987c2c17221ff90f089fecc2aedfda986048278c18aa15650ef2857942f0a1e93062485a2c3bda08a30f19855dc13661f0b0bc8b3ca41809d9a98fe387dac2ed62a432d75726a62ee281290efbabaa4115a1fad0ed685fdc101e1db10f78821cc3c6623c305f08e50b5d530c090bce8278d0a5216eb0a8d8316c12b6083b0e9d879ec3bf60807042385b1c2a4e08a70553984ac3db2c8a90f5685ab42fee080f05769b5accb2e099d0b7192f64e32a151d0fe38209c189215f5057a87a4c3ed60ceb0f3287b2461de1647046da76c416620a195094722a6181209e34794831543bca15e50f49831243bda0a4911e1878cc136608730bc8827c59e5309e1547063ca6181209e30b5287c55d65217f705768267497b20c491ff7879942da61e92f594c302413c6f5090abb8319410ca69050f498312416da095304e4bcbc4780633fd194c858e41986080b060587a0c3c661533252c879cc18e61f8b1b31614a62f3a1ddb04a38309cab0af4290b7185fdc2d4a1ead54c4855dc15460b055094c7f742b321758c094f7f25745216a50fd2829942cca15774b1485bacab0a17f70f56aa6232c5369056314aa6250c51c6298f56a18a62fee0aed30eb6e8a6181209e30b21bd0a42dd60c5b0f3d8281c2a4e08a73095831543bca15e50f49831243bda0a4911e1878cc3e1667e91f7882633e853080906048251c184e5585057185fdc3b461ead67848789c164e1f6b0ef5829ec2cb60c550ab285794df661785062485ac43d160a490a999cd63bf9308ad0fd6876b42fee080f0ed887bc410e60c730539878cc2a660b330f3985a2c3f5623c304458212c170a386b194c829242aca655b0abb8cecc3f4a0c5517d4829ec2cf61f6b067582cec1136)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb910f8882c44c40df70584dbb0ec4123e87050bc69db5cb7726fd6c382c590c3c3e6d190b758316c10761e3b0edd821ec3cf60a070b438761c108e15273095b68145486176b0af587dac3bd61ec70fe38751c15c616e370c8be814119e098d040083024173a09e329e68584c15a60cd30ad183154133a083d0b5285b2416da1f5d06248560c3e6a09c9430297b8417a2439b0f19858cc169608cb0fba8dfac150262070af08bb330c0b639b0f397e8162f3a51f304f17681618020c0911db8da1c2fe21ff13b82a6b25817209d95a02829045cb61dc1041887b04733609290f148267418aa48ad0f7a9b083680bafe904f175017f4324252ca02c251c184e5b19057185b8ce88a75190f0f760163fca0d152f297a0162b6a1f0d4b7cab7e5aeb20801040495b5c3ca20951056b826454ff2089761d88a03cb30e15fd67fce4fe4da32640f0b75821ec3cf6152763fc69fe63d5ae718e3fcc278c54860ba10bb5823ac2bd654730fb5833ac3bd609db0fe385b6dc7f193f9865ca5763c7f31d47057185b8ca3660c55056985f943d260c5312bd6b7e6173a1ee30bfe8300c142e1fd7042e8297410bebef9043bb498511f2e9f979a48267bd3f31fe562808fa357cb20d1530a9aea04bbe60a730f1982ccc3ce61db31f506fbe63fca88f97b7c8a90ca8e60a2f0eb289373edf388f9065ca9064d5ed96f9d9bca9be3cdf3aee132e369be7b5f29af9050b9971d15c22930ed7cc5b3556319af98ff282e743dc680f90afe82bf43dfaa0f94fbcbc3e42ffa1ffd060187f5c12be88f962808fa34142a0d152ef9878cc2c661e7305798282c61d23dcd1f50876e43b663875054c82ccc15a21db13e44623e7b172164ef87cc2004101266d70f2882545ce31a0f9843b8225d9c3180f9acc3a7de410ee08973eaf67de62d5a095f0f6ba37639ef308090f71854943a4a0b2504b38315c19ee1d2f0fd7878243bc686b90f97832357f72c9790bc6b4de566f317716aec74de6196efd7943dc85ab4135ec7b9658c7f5e610021fe50ae282d3ca116c7b90b569661c4eaa152b0f95878cc196609b30fd9821cc3c9608b35b7085e45ee021541355b725e610021fe50b57a99e4196e1ead2cc3a1ee43dfa27550ae2854ac3e561e330659826cc13960a2b05d5822cd6dc2179105918e8334cf31fe50bce8278d876209af12879661c4eaa2a43368c854ac3a561f2b0bb5857aca8e616eb0f19854cc19661f6b0ef58773c2a4e0ab304e5828ac3d1608b304cd8276c3f8e1d470b7182b8c14461da3543c82b14a3e60b4ed43cc20043f0a1785065885ec42c324833054085d6419a2320d066a88c437f736e69114b88edc6d0e16eb3095a0ee42f1ac7b973dc930dc196de7b98b56bcee50f71c7b9e5a8826bb0f73598713aa854ac3e561e330659826cc10e608b33c757cee63fca1ec50ae28773c169e9ef10b5185b8b07731fe50b57a66e4196e1ead2cc389d542a561f2b0f19832cc1366087304599e3ac3d8a15c50ee782d3d3de274caccdcc7f95470246133b8287fc44a1e0cb105a783345359259870ee789d54158a152b0e95878cc2a661f0b0f45820142ff20b850511855a42c3216e3154582d630d73eab925237eae613c679590f919f6e55901eab9e55caca04135dcab98ff290c142ac254732b6c8d26c196e1dcf0b578768c3b621ec505569becb3973179d2d8c8598c3c4e1fdd0fb582af42f0e09750b16856734973178b0425878cc1666163321b9762e618b2b5d8cc5cfed449255e8b98ab0874db517321072495722e610121fe50f71aa1c42e29d0b9846ba42e6151a492af05cdd14c13e1a0b9b8ad877db8173a73904db602e63a5615330b059b96bbe73715b04cf67ce6173aa7390aae875742e1e0bef0eefb9ce520720b1ef39cd69e5d471a7398bce8278c13228b3905ee85f742f861fc3058b8323d4fb18b39fe9c82ea4174e16970f7ba0ce42b6a4b1b294360ce71a7215f6fe9ced4e414aa17670aab85bddea720b6f469cc32351bb1f5398ada9a17b6a730c09751cb68e5cc72d139709c85b344bdecb513dc99738418e21f1506248981c3f36092d136d744e62e1a69bb2029784e6b91e6e69243488edc8ab2c7d90b759dc142bca083b0e9d876ec108e16c72ba9be0646f05e639860482224e36ee0392e4785bad6fb1da39840083205a071ea3986049b6e4ccd271b7691c8222454fdd2398604b60e4c9227e370ff885fc5a8721fb106248316c2cb616eb0ef58251c66620b273a8c750e618021e31052085dace3721f6b04cd9d1842fe1d839b1a385bac15d61d9b392387fc42fe2e281162d740e7743209f6c81cc31653eb1e039860487d243fe2099b0ecd85e6c3ed616eb0ef58789c108e16271f9f82b8b6fb31d8773d887794b8424ba8d3ecc344ccabdc7d98600830241892cbd9062d87604170216eb2e4772f6618120c490fcd8216c3ed60ceb04cd85a6c16e24612c1ecc21ccbb32f0d0deecc2004101275530f7885ac413626ad8c6ecc7f943ef27d5edaecc58952bb1d5d9843692adb2bb31fe50fffa7d6410aa0a9504caad8642b5209a91c1087aa419522fa90fcd8216c18b6165b279c87dac19d616eb0ef587c6c3f8e16bb0b9d8251cb91e0b273a9fb9b242bf2fad9536c79b663b5ae280d36cc7f943ef20c8d796c7eb66100208090f28825443fae1637044baa225ce31f2d9fe6c822b43b5a0a9d416c8269c10eee8d8c16cefd65ce01fcd99010b8a0415c60a230ed1957bdb1b2f8d905ce87b8d7eb298d904ae829742fc6d9e1295d7e366134e08774c6c76366ca7e7346cc6cf2365d1b30a77336b921eb91b30b9d0f71a436581b21dc3285f643663fca1ec50ae28753b81b36c9b2ef989834c595bf59868b8fc3c60199f598ff2826451c320a334bac87de4191ad759b75b9971b2eb31fe505ce87b8d2cb21ffd040187f5c3ef20c8d4f2cbd56410ee1e6d61d892adc12be085f31cd858cc119608010f1a8fbfc6fd60a813103833543b662571043a7d5662ee2b95942ac87eb43b5a085f60808257b0ab3) (ReplayFast.packedGroup 6 0x2754f672c225dbaa21e257d0c8a03be9cb1fe5040a82d9572e194e59c10b0f13c9cb1561064b90c1389cb0c01060482d442ea20bf1064b6639618020c090fffa3e9419c20ae10b7087b843f1217a70fb38305c3d0209810544826241466cf6557b2c2a343dcdcf65bfc985dc413c6cc650af3ab99574ca83650b238251c3ed616eb0ebd82bec2ff617870fe38549c15c60c630f498314c2e46de657662b134306cbb965146c82b8c2dd61fc70e9d87dac153616070f838763418b2088d7cb2b4a058acb637321318319bf2cb390739ea6e5962f3a63190b318789c3fba1f6b0b9182af4117a0afb0bfd8321c2f0e09750bfa858b43fda169cef32c278c18a608530ffa6b996666216e30b7587f1c3a7616c70fb582a6c2c0e1f070ec6ac99574cb0be70556a6996c2a6ea65f932b5e1354cb1d653cad8fc045b11f2658446bf09364cb0c59044687b9c84c6df51063382a542f2a513934598318c2a3ad2810b9673197a8ca5e190b758201d7f49d46584f1bfe942c8e1e4704a387dac19d616eb057d85e1c3f8e08fb0a9382b8c2dc679950f9185a743d26154d0431a0196136a0974ffd2f7e957f4bff510f7377e962ff608070fb585bac3c4e9f24c7d2c278c3ffefba50519820cc2fa617af0f49a83442a4dfba586048278d6a4afd250bb8b9c95be4a08a5065282a94165e16890ac48244c2e26b5a5054682abb7b4b43050fd0823ac19d6091b0a9d82b1deb4b1691289c6d6962f3a1643282990c142cc21fa10bb5823ac2bd6349b0fb5833ac3bd61da30f8d8276c11760afb0bc387f1c123616db0a9d82b1c178e1d470b718288dc14a1eaf3a9fa6a9412c616630fee82af412ea162d0621856742f2a3fef335966a962b5e0aad30a9aea0410e60c730f19854cc1216168b05a58222c94eecca50bca823e42b3a098f040e8cf23994b1fe50bcebe29411ba44d30eb185d3c130a1dd118918f3f3f14b179d205287f743bf2a7f10abe87df42df20bcf063c876c47a62098ef052c5e7419461fdd0bbe825d413aa0aaeef92c31655e499f25946c9d4646661af25c792b3c97c1a2f524c792c5c34151acd2546129feb4a4c5e725840082e743f520c69047b90c15650256d90bb582bac2bd6080f0bfb87dac2dd61deb055687f1c2a4e1d4767847f497d172a8d104b0b3495ea4a170d2eb1734967042a0d1062d7d4964a5a4304da92c7ffc3c1e17af0f77b14934a4b15610fdb714963ffe15612182aca043f6e176b0575857ac693688250f2f87dac2dd61deb0fcf87f1c2a4e1d47055685b8df40a16cf0ee8ab896111abc24e712c251d50498e2586008330415820884eb12df9cc13e615f30f19854cc2fe60c0b0b6c9d8ebb44b165b3734877ac164e51c4e512c5894b77d8a258b758549ca389b2258bce8278c2c8e1e273ad268896184a33317d028a363f84b9c2504396f096bbe609f14e12c78cdbe09ec258ecabca03584b1e2536dc730963c66090ac612c2e743dc6c3c505ae85d743fc60d170b1ba6f157f8a1f1f0ecf82a34850a63f2d412cccc493c228d8c412c5dac15d615eb1a4d87dac2dd61deb0fe38549c3a8e7318dfe2c56d4191ab7c5053bacde59ff215fd712c9661b6f8b17717200be8643abe1e350b569b5fcb30e094f0afea4fe3378b1d9f0b46919cc802242850b758776c184ec380c9e2ecde5f432230ed1e2c76c4df65c3c5840087f94173a89c548e2829542caa1e5504aa82d9c12ae1ef70a97857bc16f2c9c50bb7a42e43ade3bdd3fd69b4142d6e82c5258772717e692176ec4e2c2ea43eee16f74c5cb68e3238b309950e2787162e1e88f8d0e2c30042f3acf7955628755416aa17670aab82fbd4d8a170d309585bac3df61f0d04ba82dbb4d8bdac5309585bac3df60975756276b163ede0a8d7562e376416ddaac5860085e75998a0a690b3482e9c2d2e170f35b9b0b162e1afcc4c162c32e53e71fcc5b98da37642beddcc58531827941689ecc58b16828d412e9ccc5f40282235a989f4c58b1e85b53698b35f10f78753161322e3854262924ac151a16e6c262f42e51189f8c58ff28771419e208730f19854ac509a83d8c462c7f956e8a0d150b0a87f94a9c61ec55cacb3d1492560a8d041785e3ca8e696452b2d73d163fca54e30ee2a0bc36e8bfb4524b1a9d1551724262d3a2e1d15768a099ec3a2db8f4ceb9fb45d45cab913768b1fe5299a82a348022ce4530958f0f412be16eb067d8ccc451b20a230ed1992ac145e1db15aa28217c155a5f531f46828543c2a8544daa2c5e7419460aed04ea87f742efa7256c2a2c2ab4bbe661530f789becc3c660c730539859cc3ce6090b0b45854cc16661f330b7c8ee8c11161db305f9a34c4dab61604d722e091492c5ce45854690044b822612b0b75bc1132c8b0c0904f190c156502176b047582bacadb2349b0fb5833ac2dd66347053d85e1c2b0e152704448fcfc5db63fb0c122c20043fcac445050a878546532506f0635859ac17220b33065987c4416221d33290371116ce7a09b30ed9878cc166616330f3982d2c14e61f7548227c116184e33314e5c8a363208b492b054685e3d2f0a0a9f6bc28327cadb24305114b960fcf47e16eb0b718549df571d7858556aea032f0b080904f1aca049bca22972c1f9e8fc2dd616e306318598c2a4e1e9338468264cc68e53b913a478e1619ce1757058fbdc142ee2443f0ff28278d530a0d150b0a87b142b8a1fcf0467a0bc4171e16e50f4c9f2fd4ed216eb0632a2e642a4e2d58d4c2fda14452e6e6911db85bac2a36083b0e9d8211c2a4ed405048f8587c84c60b8f2d7585b8cdad6a0850f0f7da17cd0a426305c775a17f432b85131b179a161812161f6542be86570a21d9d0ace857b43a3ae281062472a16123ea981040083004173aa0850f0f95b6415dae3192c4a9965c119e15bd0accba4442eb21e3d051e82b04148208214842826cc2b661db30f19854cc1666163304858222c14e60a8104e8830154ea20cf0c842c5e44b67a0b90d042dd115810b5df330a9878cd7502df05853982ccc3b66)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc0ec4dac33143fcac6b50536879b43b5a15f7059b857143d8a1d770bbba5ad59d6a0af97faa73ad62eb209db0fb582aec3c4e7632cb5ac5c351bb1e6b58ad4b73934d6bdab5435a71ad7858a82b4c35ac28cc2c4ac2c57e5a76ad6115ab2b50536879b42bee0b370646b0363656b1fe5068a829b43cda15f7316582cdb056b0a337e5ac7f943ef20c59725a82fdc8c7e16eb0eed85d6411f209774a5ac223484c5e4b584c8832344f6a0977047ca87141352ff55059b7a2d618020c0904c8ae8d416c20ce1057085b843dc21ea70bd38759c3ece1e1704c082a241312b5350bca826a42b4e088d739aa376415cde7358ff2856d5832ab935207a85bac100e15270f7387f9413c6dd356f32bfd4481a61e930af38318c14c60be70f3382ab56b29dd358fe38289dda6b1f6b04f58591c17b609fb66d86d4d71a720ae71e1e822343fca8a5532d1ac4d5726b98e50ae287b1414ce1e6727a185bac3a76c564d89ac5e7413c650110bba82dd42dd616350e9d85a1c108e152718588567418a6154d040e87a4c3fda16d30a8e9a30cdfbe08fd2b618319b746bc8d561e2ad0d5006a0c570fbb854bc3f5e252d047c87a3de86a1f2f0646af0d5806a0cb6de1accd544eaa59870f5685ab42d5e74c504d77d0d6860ac680da1ac200410120b010b8085d843ec208e1050b894b411f20867501a8339c787a430505ba822342c6a1d9112e49a6e3406b0c8d737c700d6eb768fd4c01afbb557baa93d57dea93374136e75bb1296a3f56e58e239d63ea85bac108e152753eace3346161c7d58ecd8336cc375fbd585ce856d4191aabd50aaeae95357abf3d50b5ba2f56ff5aabe4f9eac9ed411f2fa550b9b64f56112e08f956129d6ec2eae0c8d2b876f756100208090bb8a3b542b6a0c8d7cea822043ca209510febb9c653ef25ec70b75af943f3ab1fe505ce87b8d83aa155d0bfe8300c10ba0a5d047c8593d7cb224dd060aa1b9383ab080105cebfd542caa1e55357c85dbbddabda39129690c14c6698ed5cb6a875bc4a5a4305474065b5769aa2e0d0bab82c7c111a64dd0b0fb28943c3eecd5716a8b575ad0a1db3048f9d1141666fb70f16ac7f942c661d330f1982ccc1366178b0ab99c67bd9ab1fe50ae287b14119e787f0fe76d3564a5a3c3d21829e78c11f2501105ba85bac111a1635042385674103a8314e46ac5e54135238212fc98596c2dd61deb04a38309c164edf54ffaac56d57eab0c8d720077d56100220216d1293ce5b3120a23679282b8c3b4649e17d02a6d55b472a3550b808339c191abf58cdaac20243dc61d25059287cbc196e09af0ee7b636521b2a3c4d1aaf68e5daaa08770b5b826dc4d7a9d55c9fc85cdbdaab1fe50f71a4365ecaa1d6f4a0287f3c119e091f0bab82c7c3c3e97710ed89c3cdb00a5f532b70821cc18e60a730f19854cc16661e73057985a2c17961e6b0ed9968755caaaa653c856b9563a860b433d05907cbecab080105ceb6364191a86550b2a87954c9f18655fd6cb9c03f4ab75bb2b876e9563c2e087704d4a3094eb7608f922076295618020c0972ca8594416a217510fa8823443b120c370f4487d5d58aaec55d0ca87f9358ab1625199885b8c2dd61fc704138589c10761d3b0efd8201c3b0e08470b638549c3ed60ceb0ef585dac15761f07065d82c1c2f3680557272b139300ab1fe571ca82a54132a1795054285e5c2b8a0cd727e285b5c3ba209e32131ab89411ea1d9705568275de72a169d0ffa854743d2658d3289c7ce5613c6089d04f69f6e42e59e3958ff28278c2b3a0cd733a9b7d44b842171d04eb8334c155a1745042bad6563d8ad5958ed8bc9943de1e595ccca87a9c2eaefb150b12b3c94f3c608d6cccac300418121fe5684a85b843c2e098104c482b9d832aa195a9af9cf0b832b1625199885b8c2dd61fc7051382c6c3a761d8704238549c3ed609eb0b2382f6c13f69a950ad3826a42ac208512a7166a562f3a1771664a85e55852a177505ba8336415b208fd0f5e87f73852b1fe54c72834542b8a1ec50f3398dcdfbe20c66e64acc2c42b3a081d0ff28278c3dcedf510b8e97084d1860cd3169c8799c3d8a98e566d882dd411f2163537ef8319ba12bb715058fbec542c4acf2546128ccc4787a0b75047c85bac2c6a164f0423bdc56a1966fdedb8ae1c542c4a16e3061385bac8c7e161ec38afac55f62b1d95159897e4bb62b15732c0c9f3a3d62b0c590b128ccc44a5a16e311ce85bac3f8e463f0fb58591dfa298315b7ef85e3bfa2b43056ed89898bba2b27550b12880842a561f2b4a72878cc196608f904d9822cc627a1e8ee28ac32dc3c4a09a959bcb3de5f432250f2bfd89d5411f280b8f88ac2004173ada3941f2bb8543caa09550fb38755c2c4a20213e82a5393dc2be6150fab82b9c2eae0c590b128808571c294e4f30af5d65942a1d950bcaa68542ca21ea7550a6685717cafc15550ac808529c9ca15f40ab50542bfa0afd0f7e85895782ac3e545f2b3315f82b0c3746ec6f056100208090b288794412a21ea70febb9c653aa29f78ea0af10542ca21ea70b12b6053882b88150b12b60543c2e4906ec0ad661df4329f78f40afbf95e02a1651440ac30dd8b81f015eff2aff943c4a8be52cc3acde5f432ccc5047c89a3b7fcb0877248377f963d4eece52cc37bf962bfa0afd0f7e858942dc61fc70b1387dac3bd6176b0bcdbcf9597ca1ea7044bb33145486abe5847c95c3b97cba3e545f2c785d1bb1f3e586008302416a2175124198325b47cbccc561f2c23e5e9c183e585ce87b8c16ba15c305e187f8c1a2e17170b1b824dc2cba0be30f8fa0794198aa9e56972be864b30e1d5f5e7285ab414eda9e58afe85b8c40421fc71c1087dad184a176b047c90efd4dc981e5f97285894404216e31c1087f1d184afa190fb5823e4aeee176b04a7a1b954dcb0a7715219e7db0dcb16ad16ae977cc3b661e330599858cc3ce60a73705c7cb9725ca1d956972c8084704192e5acc3af39414ee16ad0eaf8589596a1bce58f12a4f13b9cb0af961e2673965b9a) (ReplayFast.packedGroup 6 0x15270b75b3733679b1fe504f1ad7342b8a1ec50bcb8215c81eadd350b759034c2dc6152716a6737363bb61efb04a3b36c36b9b40f50b758546c10761d3b0efd8201c108e16c70a9383165ba6a40d348e685b5d4faa0a950ad4a8733239b0aed3ccab1343439b088d0b48823d5bd9a42630ecb77b37359a085747668275c155ad594c766c318dad9a1ed97ad275b3613c60c630b3187a4deb4ab225381987dac2a7234e8cd66c590dba99eacdc1fa8295c11ee0b2f7a467cb363ffe16a70ab38205dadea724d5b3a70b362af217950fca856543ffe0c59057c823e5499ad8cd0b2887a9c14ae0bd738ad8235b499b1fff05b085a9c2aceb435040b763363ffef0cd0bd387a5c11eea0b90f077c3363ffec0cd0fb38755c165ef7510f777033618121fff4ba682e242fae1d97207a8f0f42dd60b750423822342c6af714cba6c30258e9a1f895da671d363ffef48d0bd7bf6c3769b1fff75a6bd2357b61eb4d8600830243ffe0ce1057085b84182e09810544ad4d3469b1fff0b86ae5342faebd4d85468335bba9b1e9905318798cd68dad4d8f19bd3939a9b179d056c89bbc5dd1b54d862d8296d2a9b16eb04f58251cc5c237b8c2a6c5b659171f94d8f26823bb729b1fff74a6abd94182de94d860487f9413c61fff4f26824943e4a08a50ab38295c11ee0b2f0bd7825bc3ef2c90ccf26f293414660a8d0b12be9342af20caf0efb85b9c2ede099f0ecf8235de919fa4d8ff282de5d49a166f61ba7a937184ada251c10729363fca1fff0b6f8277c102e0bd70f0782ebc3dde16250fbcb863410aa0a9504ca85e54c9ba1fff5426a3f443f6ee7b1270f85bac2cb609470ef582c9d9c4aa225135b9d8f3509b1fff6d1288edc452e4e1f0b7587edc10761d3b0a93a7634920e4263060087f943ffe0a4f2d7585b8c15c6b38d0b67a66342c8e1f6b04ed82b6419b21e9904cc830bc148215e90f6c9757c3d4ad470d9c6c278df40a08a30b2387a4c3ed6086304ed82b6555020cd8cec6c7f943ffe16150f628571505e20c2f0b678293c3d329ef158fa85b8c15c61f6b0b2392783331b1fff24f096c64ea320c2f0f2f87e7da31b1db10556bb1d3c31bc6197e46993743fca1fff47e8a5a34a38a23b74346858543d8a82f106179596c149d968d8fff8549c2dd645534e4661a363ffe3b17114b85bac2a4ecc8d062a85595051a16cf0ff287a94a0de17150bc5878ccb439828df6468278bf91b1fff47e8823e5391b603f05277b2372de223070b71732362d4a1f156bb87d237611a151f7846bb825f4ea1787042387dac2dd6176b0f7db2ed42eea15953e4585f54daa1f08df704abbd3611b0c0904f1a84343e4a08a50457b24342e1a0aaf5898abc35ebeaa8d0d786c7f941466870d066285b14138a1dc505e785d3cb3520ab6c386c20243fcab90d4c72878943f8a0c25055b82f3c2e9edb157a868a1342dfa152b0e9587cac3c6615330659821cc13e6178b0f45822cdfbe9f50dbc9da92e4fce609f30ef9878cc166609ab2ca3b5893721b32990ba1a3e94f2761fc505e77243618b20a337086ae3d41972cef52a71784362b5277d2d086c7f95996283f50b86be0343d1a0a8d4b06bd8343b8a0a332eb17d8361466c60d0bb89758b2c1b860d04d4831658c1bf5f50adb61837141a0c597afa856dc144a1561461293e7ccc8d8a0d85ca87e5458021e2704938549c164e1f6b067585bac3bd6099b04ed85b6c15d609470b2db903418b243053ca9bc7d3c81b43056ed883364fb0e15b6fc06c31655feac80d051985894987e91c4e406c21543b2a09a91c10826dc18b6165b0b75877ac164eec254a0293ce4123e9a650f0f6bfd63fca0cc50b0a82645c7ea0855054a85e5413520ca91c10826dc10b60c5b0f62833ac2dd682f10fe785aec2e762297736482e3bc7eb0a3346129098c5c1983f5862cb37d3fbeb8d31067885ac413621f09149bbb4c39beb162544fa637d618b2f5f5dc7a832e5e3e9d5f5860085e743ffe1d5505aa85cbc2dde09ef05b787dbc151a0a337d40825d313eb0a33745a7c7d739eafef4d8fac5e7413b61fc7046c85b8c81a616bd22657fbd61322cef50b4f82a356262aef5fc68be9d39debbaf5537a8267d6deb0a8d4c6875bd63b2a17953895ba9d34deb0a330b12ae8d42e1a5c3edd7ac31bc2c4a0a330ff2ad3c4155e1fa10b3090c1531ca0a8d0bb5857143d8a1f6b0ba782f3c15f6a7f0ce7ac25bc19be8cf50bcabedd319eb8775062d85bac15d64305180fb2ed349eb17951c108316d41a26e68dc7ac30043fca179d57ba8755416aa172f0b778307cc9e61f79407a858941466a1c4c07ace0843f361f6b057d825d4151a1f6ed7bae6dd412de0cdf04a7823e576ea4305057585bac18b687759c10bedd6e8261d9eddbaf4dd4e2b61d9ecdbaea9d5d2ea83750faf8593c11f2df3969bac765470420c5b0b759154b86eb6e694a7260dd7daea1fe50fbc85a7c151ab130f6bacc2658aea1d950bca8e08418b616eb283c82a348aa6178ee2badc56c146616250446a309411f2543ef4baec5d42f2a4b4778ba625d611f2164ef8badd04c91e5b175a18285dac15d61f6b0b75829ec2f0e0c5b0a93b59d4151a3099473a85a7c70418e758b4f8b0056ceb16254612759d7d4eafa7510148c2c45802162537157e9d6181209e30ab6875b589a1ea75842a97e4b54eb0c0904f182294154a15890b898263c11f282752829af69304eb1fe50fbc82abc151ab13105577b1d6100208090ff287b8c3ba216f10439831cc14e61e330a9982ccc3ce61f73057985a2c2a561fab0bb98222c2c9615cb04258a134cab6b7b5040a85d9416cae7b5050987c242eda0923269d825342a8216d4dbdac20243fcaa7b50f7179ed63ba27c1ed3dac5c547e023ba304d28284dc402553b0f847aed63fca1ec55eec72ed61802179d0eed87bec128e5d72c9dac5895cd69e3b5860085e743ffe0a690b34825a43f4e0997057b8583c121e1f0f0b47876054d6a89b50b12b1ad4115a0a6d0f3687eb43b5a15f7059b87fdd39ca)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ec50467bb6743f9d9d9daed985d63db3b0c0904f182645296a0b8f1706ad663ab3b179d04f196afd533a09e50f498228c3ec609450f318bba42eb1a99d8bce9f2fdde5a0b99315f6c677d25a0a6d5eb66467610020b9d4f8e859543caa09550eb7828cc14da812d04468589549ea6304fb4ec75bc1466d29d0456876b43f5a1e6d04778323576a22c8d04a58552c2a660b330ae5876cc8a0a1790e94ec2644191abc9d0b5b826a43c4a8bd546126f27618ea1e4b04a58552c61e61e330a9982ccc3ce61fab0ae5876cc109609ab194c82e442f2216c3040487b8dbe3af11505119f41417061f110b12912143e1294e505c9859249e72f94cef8ef2874fa799f1df90eadc742ca216a70f4ba2873ee3b8d390fab6dc763ffe831d0ed382a5c11ee16f705078783c161e0c8f7636827dc14da812d0ff2828cc2ac21d370b1290c1554da547355a460c77ba3a1617041bb00c3ba3b1fff668e8205c17aec030e68efe4742fce15d70b7782b7d0a3a08ad5956856d5f839851dc69cbd233f23b08010404aa8743ca2095106848295c2aae1e370519b0474115a0a6d6b9685d5b823bae1d0bab89cad584a08970446be3159be9ae1d8ada83235743a861d0bb89b4ac3d5ad415056b87654aa7d861d844b826a5bfc9ba1df50e8225c3c4af02cf50efe3154859aa1de740a2873943bfc6d0ff2628779962cf50f90ec300418121781042485e9d8d59a21db3a9b7d44155a09d6fe0ef5eb42a3dbc1dfdb6abdb3b83b1fff4096822b5a83a09250ab38295d34da17aeea0ec7ffd483a0a6d05eb690763ffef81d053682ebbf03b1fe50fff829b4102e1eef0fdbae3b513da0c2f0f62b7fb42d9e1fff05d6abab5d0da1e5f58d6b4633bfdbb54d4556b3d4509da96f122a985bac10761d3b0553b6fb42c8e1f6b04ed82b65d5020cd8edf6c5e7413c6cd4d04ed8576c3ed60ceb0bb582cec197615f974f6b37b413d217e90f6c87f7418f208430abe9334b9bdb0c090bce8278c110a0c850ea4ace3411460aa3062487a4c3fba0a2904218574bd3db179d0acc9a4e507e189ed8ff287ffd8ea216eb062d85d6c3a761527045394acd2dda16150ae285b3c175ab6ed0527bdbb6111a82f0db76c7a65175abfcccb76c7ffdb5dacf5105d6a13b43d328bad0f4f76bb618020c090bce8278d9ea20bad427687a6419b209db0fb582a6c16760abb0b23827e4168adcc50ea28798c93c21e934c98830a43fba08a10ed49534c16922706c276c7ffdbada0a4edc76c7f941a2ad80557567a3b63ffe88ed6076bfdb311db09e30fff87c4c162e1e370f37abdb42bbdc0ed8f6f859b514d9ff6df7b685f9c2bae1daf69367bdb612da812cd7b6e5db42cdaa36d79b6a04b415defd6ccbb6c59dc3d6e16b70ad38325dd259fb6dbfc9a61b5c6da8b6d65b6b9ab544d9cb6d8ab085adb16db1561063b7cdb6181208490ad3859b50259e36d8ab0859db46db08e705ab8287de4d9fd6d856fb49b37adbb6f50bb7775b63ffe8d6d047382d5d50da09eec6b6c7ffd9cda15df060b85f5c3dde175f7b18abab42c4a892d045682eb43cbe977173d693785e2db08730f1987dcc3f5608090ff287b8d76e217150ed282e943e120a130f58971a39cdbb66d0eabbd9b71fa294b4db36c5e7413c6fa6d0be187f0c11261f174fd67e9b7d4da1fe70577b5eb334db0b2f74967a9b62c4aaa6d8ada829b512598a6da01fa8bc3e4dbd5f50b3687adba4db1fff0eebaa4b42ebda26d8fffa949384db166d0ab0a04b3f8db0cc50ee2a27d3b8db1f955ba894713d8db15b55d0c6b1b618da922d218282bad144a8824ea36c590c2ff61f473ce9691b62f3a0a330536b9ab417ba8fad1349661b62ac20c96f436f3a0590d9a86d850fadeb390db1fff67a8859442d2e0a570aab8575c17ae08370f1bbfeb62eae0a6d5b7a8235b3f5b16250519829b43ec68fadc096ae3443f8db7ad8536b57d3af5b1fff749685d7bcf5b1e730ab9878cc166608730e99aea03b75b43054ad687bac13f209eb0f9d62eb62f3a09e34b788336413b615db0fb5833ac15360abb0b2382d1d0d5a1fdd0bf482a8c2baa09bd0fb18220c5ab195ad8fd090c1411d60ceb0b4d85aed32621d44ecd6c7f95935a08150472b52b3935b08090ff2b86b42e29b1ad8ff2876c43acae8acf0d6cce8dd159a1adba1c82aec2d761f6b067587f1c3c8e092730396bab63ffee6ad04f785d7c3f3e16250636a24b3cd5b0a6d6afabd2338d5b0917439661ab613c63acd0f31a64c43ec63e8304518210c3d258aad8a93a55343a4db2ad8ff2b72b416de171f0a8f857dc19ce0b796656ac233b95b1fe50fbc83234cb8e4906e656c9365695a1fad0f0f6d2b7b00acf50ea56c7b8c10e60c730f19854cc3ce6090b0fd58222cce0a24a2f456c7f943dc615c50ee8956cc2e2a16f10ad28269410e61e330fd58284c10121e730fb9b0bc3de5b0c0105758251c89660a410ecc9b2fbae5b080104048794412a2e71922e961cb618020c090ff287ffc3f02084105b087e243d4e1d67060b8785c2e2e1f174a96822b5aa5a1dad0fd6879b43ef20c8d05f38579c2b4e3b7d194c98b2baa5b0a6d0573654b63fca0b79044687b9d17ca0ae70546b37d41466ec54f496c29b5e919a92d8bdb859b5e919892dcc72a04b3e25bf48d40968227ba25b1fff0f6f8577c2ebe922d0e8f604b63fca179d04f187ffd245a1ec30be187f0c19260b170f8b878dc2a6e0c8f0f378207c3bbe15df0fbcba8b4151a0b9ef516e28b43b2a09a95916628b62c4a545f5916c59dc111a67dec916c7ffd469adc2d0eb38595c175ea9310657770b63ffe8c2d0b8b824dd39ea09dec616c7ffd085a1e17061b85b7d5262099ed216c5895d169c42d8eabba2d3085bc2cd184c8300418121fff581685e043f1283f5060b7c0b618b289f4d816c7ffde59adfcd05eb85f5c3c1e17af0f77bf6c37f9b1fff0f4f77f3618020c0975668594417121e970eab856043d120cd75de687654172a08950b4a95d4b779bcbcd59e6b13941336ed3505cd72f365802) (ReplayFast.packedGroup 6 0x81f45016a80e2c4a9202e501c7de509f98a038fbcb1f73e40717790afea7c73a4070b796ffe6480e3fca0b7905ce87b8c3ffedffd7a01ad00c17fa17fd06018785c186eeffcfa01c237d09f9b4038fffb900d080617d6f201c7ffdf0061edf4201c28cd3ff9f80384f187ffd3ffa0a33041985f4c2bbe0c170bd7827bc3d2615270b7582bada5ba1fff689690c143a3ddffd8b87b8ed33ffb088d6bfe7bff618de0bef0eef8217414baa3dd0b6f75ff62f3a09e30fffa93f413ba15dd05fe8240c15261693048b828dc19ba1edd058987b7dc7fa8dd90b8f78ff63fca15b564fe877143d8a162f201faabf545e243050bb5823ac3ed60ceb0bc387f1c2a7615870ace82b8c12c60c090b8ea52d43a5263730f27727f6807eaafd517890c143f4216610bb5823ac15d61f6b067585bac3af60afb0bc387f1c11f61d9d0ace85b8c15c6fafd0b1693bd412ea154d051a7ebf62abee4fd517e8317c155a6152d57ec30042f2aea750b7582bac3bb61efb218299b1b45fba2f121829c6a4860a1fa10bb5823ac3ed60ceb057d85e1c11f61d9d727eba99418bde4fd8aa6a019349fb84fd04c8ba3f309fb1fff0ff38775c2ebe0adf545e7a3f63ffed0fd047382d5c13de0a1f4a1e743f63ffedf7d0f8b854dc3bbe15df46eca91b4113ddf7dc3beabdf58ef9ef7dc5f2a50f35efb0b9d0f7185ff418061e17061b831bc10ba0a5d7eee71df6cdae9f1cc3bec7ffd72faf37d65beb1f742dbe892d0e8f72df63c2e892d05737cdf63fca1dc50ae287b1506fa943d0f0bab5f306fb1fff060b85ebda25a0c2f76048747b5afb0c010604a50f415c216e105738799c14ce812d27a185bac3a76c294dcbec300418121fe50fff82d442ea21f51046887624171217d7061b87a243eae9f1d326ea04b5d4fa1dc50ae287b15f17a1797042b85bad7a9ac0bd50d68586c3cf608070a938229d3d7a179556047a9f7ecda763d0ecba86b57a9a0857066ba1815a0fa16d77e3ebf095fc11fc7d840482e74155afc2577de858cc2e661e330f99826cc149609cb0f6582e442f22158d0f0887c4413c2588b0f84ab1543da209490511bd3143c99d07dbbdc82bb413aa1f4d068382c1c3ed60ceb0f138209d2399efbd8400820243fca09d759deaaef42dae1dd10678826c42d620a810f848cf04134a09b356a6941bb577b0aed04eab57046ea21f4cd9dec7ffd877a09ad041594d6c1855c3bd840487f955b7a0cf10ae887b4454162becd6dec200410121fe50f71826c42d6208f1054087c24678215e104d9856cc3b6617b30f19854cc16660cb305798242c2d1617ab0fd585dcc15561dab0b7c934ec447a2e1ccf5ec7f94787a3cad0446bcaf42b8a1ec57c5e85e5c10ae16eb605ea86b42c3608070a938229d5812a7d5064a87564c331f2bdfb368765d435a0857765e85bad397a0cd733a9b7d45810a09d6ce5ee887419adecbd84a38309c666228d94e5c8275c3b62c4bd101682ab51ea1c4bdfe12b5e151ea1f8bd8ff2857143d8a179727a18215b517bef3d0bf38575c141e0aef0b7787d7c19be8d397e0e702f62f3a1787042387dac2dd616472ba17bcf610021fe5699e832043b4e0a97047b85bdc1a1e088f7636827dd84da1d370b12828cc14daaa6d409687b14860a547305bb74cf63fca0b9d0f71a50f416ba09c30ae182f0c3fc60d170b1b825bc183e165d05f1b50f43e3e0a33711e829dc13521e6d0f12a3094192a1e950f86acde414beb23d3be9823e4129ea6e541f285dac15d615eb2a3987dac2dd61deb0f1787f1c2a4e1d470eb282b8df40a09cf056287a945aba080104d9856cc3c6615330b1985a2c11161785260f8cf33647b77d3047c894b54dc9e23d8bb8831642c4ab43d0b86b30f4877e1e3549fc9b5fc129dcc3d8eaf876b5d84acb50da1ec26457ea9d43d8536a73d3287b080163ee85c042ace1767050ba7c754fba0ce77bee828cc14da812d0ff28589558da15612182aca0413ce09a72a398779c526216670556876cc3d8a1db15a627df762e1a0a330536a10b42c4acf24d3eec7c34dd6dc7dd85ce87b8d5bba155d0bfe8300c3fae0c6f05f78217414baa3dd043bbf77584da0b1ed1eeff774163e0a6d46fa7f7762b6a1fe50646a1385dbbb897570e26b7772bba0a57059785cbd1a729a6d0457657771aba15b54faeb47759c320a550b5b826a42c4a0a330f36a4ed5184afe811deeaaf93a3bb080105ce85dc5a5ba0a550b2a8795412aa15557b4e857f414661625636e822b42f6a16ad6216833bdd84afa18e36ecef7410ea154b0599876cc2f220be1164685b343b5aec256dc8b10b3a5bb9f1d13aa854ac3c6609b35fae60b763e1a08010404b237415e2c4dd0ae887b4411320a810f8482cd410ea15210fc68f83389bb0801040482bc42ba21ed1054087c2419222c98e46ec20043ee215b11fb282a0419aa17e1043a934ec2b9a0b230b266fd76191a40175b7067d761002080904408794412a215574f8e89d542bfa0a330a95874ac16561e330a9982ccc2c4a0873066587d2d06bac35d44fa85c3415e29f797612af05386bb08ad057860d76112e45d304d4a27d5184a170d4ea8823e48bed8d5ddaae8555dff59b55df2ae82955cd5a0b6ef2aee4675633a1d6f5846822b449b217710b1287f9418b2d79d042a82a54132a17950ad482a7470421ea90654832745f521f9b042d8316c2cb6f6310fb5833ac2dd61deb060d87c6c3af61fc70b5d85cec128e0b273cac876b43c3e091f422e82054182ae7ad4bb8a71743aca1fcf2259aa6749bc2d9ad046767176171e4553736487f3c9bc208730639878cc2a6617f30fd58302d0a99845d8ff2a7e743f9e15f90f62876c5573a0b8f763a9154c119e753f0542a389489a632db045182844186ad46d0b0f67e763fca44b354ceb9b24119e0b8f0ae2ace73af3b0a330ed687eb4123e1e1f61cea6993f73b4de137d9821cd984a16f8f5cec2e8c5491ab9df3d6a5dc5635a2e9d49ce6ce77cf5a977164d664e77e2daba80f1cec7f952ee21714e1cec7f942b8a))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xb2b0f95879b43b5a1fad0f19854cc16660cb30ad382f9c2bce087305b98792c13960bab0f59823cc2de617cb0ab9822cdb9062dcce361c7ffd958616a70eab85f5c186e09370536bdc7395871fe559618237d9405b2c38ff287ffd058609ef0bf78287dac0582c38ff287ffdc506acc30f61b580c13bdacc38fffb4e0c2dbe15df040b85ebc3dde1fff062cbee0c3a3e16255461855e411f294b505276a30e3fca1fff05d6831b412da1e5f0fcf87edc13221f794f8ebd8c572860855054a82655b83a1fa1218285dac11d61f6b06758276c2d3616bb4c98b6d0d84860a4eeda1c7f943ffe0cb94ea1830bc3d8a977173d69378410e60c730f19854cc2fe61fab060585b659a859d438f4c8eb353b3adbace6a1c7f943ffe0c2f0ed8b46354a860815645c6950e3fca1ee371cebae75f739b9438fffb490c3f4243050bb5823ac15d61f6b067585bac13b60a3b053d8246c2a7616bb062d820ec2a4e51c559218293d34ca0c090ff287ffc2b8a1ec50b67830bdac1216e50f4c87b6418aa08790bac85a443c0a16293a1c6c90f44861fe4e921c7f956f06fc435121c32e5848784ed0b0abdbb3f8870c090ff28278c3ffe0a4f22a985bac18b6083b0f3d8549d608615c50f6285b3c185e4bb90b7287b6418aa08650632831243d260a634fb86c10fc0860c550b52b5dc3c08709e30fff855942dca1de5061787a4c3b62d18d0b67bee752de208a3420c6de0ea38adc6d0a93a2ab42dd690d92e47a13b3f7071fe50fff856d42c4af38349fc8293c3af2b382f9c1c55e56707bd034f8e74e0e3fcafe030ff2ad80c3fcabd830ab7b580b7b071fe50f36aca0c2b6a0a330ed687eb5f3061677043baa2f5360615790ebc858953aa9f9838ff282e743dc60c590b12a860c2ffa0c030eef8217414baeddd0ebca8f7343071fe56341bda0da5bab2ad0abc875e44eaa93f904278b7343f1df6838ff282d7c2cbe2dcd13aa87de53e39c6838ff285e7413c60915545ea7c742f861fc3061182d7cc5be165ed941cc265517a0a6d044f78a0e3ffe0bfd0b0b877bc17beac830f6f7720fd76a0c150ae2a0b7359078d39053685c7b19071fe50bceb780de10615dd0eee82ff4122e0a370ef782f7d54060c770fbca34e42e3e8b6d74767c20e3fca90830b07b280b21071fe54041a820e3dee0a8f69016020e1802b70306208755c186e09375501a34e43eae986d40966dc0e3ffecd030b6f8277c2bbe0c170bd787bbc13deaa03758166c0fe4061fe4f581c7f943ffe1f794f8eb8c0c2bfad12d51368747bc6071fff5e81b44b43a3eaa0351366f40e2b6a0c8d1dda9e03c11f2b5d8e681c7f95d206fe030ff285e757c060bdd0f618777c3ef28d39044fbc4b55406e36cf481c7f943ece1e170b8b87c5d02061f790bb8b040d783a0ae6e081c3235def98103cb018569bfc07081f6b016f80e6132a8bcef01c7f943ffe0b610b5382e9c102e16175b01c2c5dac071f79545e6580e3fca1fff550187d9c3aae1ef7057787bbc3bde) (ReplayFast.packedGroup 3 0xc8d6de1ac88d6dc2ca810bc885714169e0b234d1187eb4741a16aecd11f3de5d16add15047cbe8642d462bb4d911c32dc3cdac515745a7888e18b2162504c8832343fcaafc3054a826542f2a09a91c108bea4196e1f9b062d8596c9e721f6b0b75877ac2d5e09db0fe38251c164e1ead736c826bc701a1e4b0ea5878cc3e6616330b39aea05ff871ec50ae28773c169ed59d22596bf0e3fcadbc32cc3876b43f5a1e6d1c06832dc3c961e330b199206c1a2a589aede1c22b5d16ac7b90b56b1453978715b50536828cc2c4aeab9409664f0e3fca8c830456bf70c174ea082fee1c300418121fe50fffb1b0c2f020b61042487d9c182e1e17048b85c5d0e5a0a6d0573a6c0c3dfa0afd13aa854ac3a56)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb250b928259c3ace1657067b854bc3a5e1daf05d787ebc10de166f0f37878243bc6cbc30f97828cc16f21fe5711187bf42bfa27550b12854ac3e561e330659826cc10e609cb051582eac1166ae23054a826542f2a09a90ad48e0845f520cb70fcd8316c2cb64f39736c87dac2dd61deb0b57826bc13b61fc704a382c9dff86d784d711c20043fca) (ReplayFast.packedGroup 1 0x1fe50fffa228c175217a70f4b87ddc3c1e0b0f0647b580b114708090ff287ffdbe461651058487a9c2d2e0bd7041b878ddac05df23840487f943dc61fff49e1824943a4a))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 4 ||| neg 8 ||| pos 16 ||| neg 22 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 84 ||| neg 96 ||| pos 103 ||| pos 116 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 4 ||| neg 8 ||| pos 16 ||| neg 22 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 84 ||| neg 96 ||| pos 103 ||| pos 116 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 4 ||| neg 8 ||| pos 16 ||| neg 22 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 84 ||| neg 96 ||| pos 103 ||| pos 116 ||| neg 124)) (b4 : f 4 = false) (b8 : f 8 = true) (b16 : f 16 = false) (b22 : f 22 = true) (b38 : f 38 = false) (b39 : f 39 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = false) (b84 : f 84 = true) (b96 : f 96 = true) (b103 : f 103 = false) (b116 : f 116 = false) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [8, 17, 32, 45, 76, 79, 90, 113, 120, 169, 193, 206, 232, 249] := by
    by_contra hno
    have : (pos 4 ||| neg 8 ||| pos 16 ||| neg 22 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 84 ||| neg 96 ||| pos 103 ||| pos 116 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 8 : Nat) ||| 2 ^ 17 ||| 2 ^ 32 ||| 2 ^ 45 ||| 2 ^ 76 ||| 2 ^ 79 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 120 ||| 2 ^ 169 ||| 2 ^ 193 ||| 2 ^ 206 ||| 2 ^ 232 ||| 2 ^ 249).testBit k = false
      have h8 : (2 ^ 8 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h32 : (2 ^ 32 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h45 : (2 ^ 45 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h76 : (2 ^ 76 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h232 : (2 ^ 232 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h8, h17, h32, h45, h76, h79, h90, h113, h120, h169, h193, h206, h232, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 8/2=4 by decide, show 8%2=0 by decide] at ek; simp [b4] at ek
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 32/2=16 by decide, show 32%2=0 by decide] at ek; simp [b16] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 76/2=38 by decide, show 76%2=0 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 232/2=116 by decide, show 232%2=0 by decide] at ek; simp [b116] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek

end Packed33Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L1Proof : Packed33Bank.R1.H2 := by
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
  have result := Packed33Bank.L1Data.last (CertH5.Sinz.extAssign p w) (Packed33Bank.L1Data.link m sz extraU0 extraU1)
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
  have b16 : CertH5.Sinz.extAssign p w 16 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (16 : Nat) = CertH5.slot 15 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (15, true, false) (by decide)).mp ⟨i, (coord (q i) 15 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, true, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b60 : CertH5.Sinz.extAssign p w 60 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b116 : CertH5.Sinz.extAssign p w 116 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (116 : Nat) = CertH5.slot 51 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (51, false, false) (by decide)).mp ⟨i, (coord (q i) 51 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed33Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b4 b8 b16 b22 b38 b39 b45 b56 b60 b84 b96 b103 b116 b124


namespace Packed33Bank.L2Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0xffe).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 2 code 0 1 == pos 96 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 96) := by
  have hr := Replay.Compact.run_sound f s0 2 code 0 1 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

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

end Packed33Bank.L2Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L2Proof : Packed33Bank.R0.H2 := by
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
  have result := Packed33Bank.L2Data.last (CertH5.Sinz.extAssign p w) (Packed33Bank.L2Data.link m sz extraU0 extraU1)
  have b96 : CertH5.Sinz.extAssign p w 96 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (31, false, false) (by decide)).mp ⟨i, (coord (q i) 31 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L2Data.block (CertH5.Sinz.extAssign p w) result b96


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 :=
  (Packed33Bank.R0.main (Packed33Bank.R1.main Packed33Bank.L0Proof Packed33Bank.L1Proof) Packed33Bank.L2Proof)
