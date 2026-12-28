import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (∀ z ∈ ([(59,false,true),(59,true,false),(26,false,true),(41,true,true),(31,false,true),(55,true,true),(7,false,true),(7,true,false),(38,true,true),(44,true,false),(21,true,true),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(59,false,false),(59,true,false),(26,false,true),(41,true,true),(31,false,true),(55,true,true),(7,false,true),(7,true,false),(38,true,true),(44,true,false),(21,true,true),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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

end Packed33Bank.R0

namespace Packed33Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 1275109379) (.fork (leaf 4496334851) (leaf 738254851)))) (.fork (.fork (leaf 1275125763) (leaf 4496351235)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891))))) (.fork (.fork (.fork (leaf 4496449539) (leaf 4496580611)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (leaf 13087318147) (.fork (leaf 10939850883) (leaf 13087334531))) (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 13087367299)))))) (.fork (.fork (.fork (.fork (leaf 10939949187) (leaf 13087432835)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283)))) (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20341837570051))))) (.fork (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741)))) (.fork (.fork (leaf 81922811273347) (.fork (leaf 81923079708803) (leaf 90719172731011))) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117273036364967636236304517) (leaf 1105927)) (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 21441080778755)))) (.fork (.fork (leaf 39033266823171) (leaf 12645390409731)) (.fork (leaf 21441483431939) (.fork (leaf 21442020302851) (leaf 39034206347267))))) (.fork (.fork (.fork (leaf 39035280089091) (leaf 79187223900077411688054791)) (.fork (leaf 83022322917507) (.fork (leaf 109410601984131) (leaf 83022725570691)))) (.fork (.fork (leaf 91818818592899) (.fork (leaf 91819355463811) (leaf 109411541508227))) (.fork (leaf 109412615250051) (.fork (leaf 1122313) (leaf 22541666164743)))))) (.fork (.fork (.fork (.fork (leaf 40133852209159) (leaf 40134925950983)) (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981)))) (.fork (.fork (leaf 40134926082057) (leaf 79790579942186610048679940)) (.fork (leaf 79791760605864921497911300) (.fork (leaf 84122371432583) (leaf 92918464454791))))) (.fork (.fork (.fork (leaf 110510650499207) (leaf 92919001325703)) (.fork (leaf 110512261111943) (.fork (leaf 84122371432581) (leaf 92918464454789)))) (.fork (.fork (leaf 110510650499205) (.fork (leaf 92919001325701) (leaf 110512261111941))) (.fork (leaf 92919001391241) (.fork (leaf 110511187435657) (leaf 110512261177481)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110512261243017) (leaf 1138699)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))) (.fork (.fork (leaf 41233498071043) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003))))) (.fork (.fork (.fork (leaf 1155085) (leaf 24740957888517)) (.fork (leaf 42334217674757) (.fork (leaf 42334217805837) (leaf 81000833945388945089052676)))) (.fork (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 112709673787525))) (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 112711552868493)))))) (.fork (.fork (.fork (.fork (leaf 119691183188135269071143044) (leaf 1171471)) (.fork (leaf 25840603750407) (.fork (leaf 43432789794823) (leaf 43433863536647)))) (.fork (.fork (leaf 43433863667727) (leaf 81604190059559036492267526)) (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 96217938927759))))) (.fork (.fork (.fork (leaf 120295719893927177397289094) (leaf 79724190736521)) (.fork (leaf 114908697059465) (.fork (leaf 114910844559497) (leaf 120899075936032527735685256)))) (.fork (.fork (leaf 120900256527653245146988680) (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916))) (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731)))) (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 15944596496389))))) (.fork (.fork (.fork (leaf 29139004497941) (leaf 46731190542357)) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093)))) (.fork (.fork (leaf 46732801187861) (.fork (leaf 86321931657349) (leaf 99516339658901))) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077)))))) (.fork (.fork (.fork (.fork (leaf 122109329903209914249134212) (leaf 122109330011298504329281668)) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447)))) (.fork (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279))) (.fork (leaf 47832447000599) (.fork (leaf 30238650327047) (leaf 87421443301511))))) (.fork (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559)))) (.fork (.fork (leaf 118208171532423) (.fork (leaf 118209782210711) (leaf 118209782145159))) (.fork (leaf 122713866609000723063652486) (.fork (leaf 1253401) (leaf 18143619768341))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13745439023113) (leaf 31337759301653)) (.fork (leaf 31337759301641) (.fork (leaf 31337759285257) (leaf 84626873552489231146975240)))) (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))))) (.fork (.fork (.fork (leaf 119307280507029) (leaf 123317222723171364021371016)) (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)))) (.fork (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379))) (.fork (leaf 1946378259) (.fork (leaf 2080595987) (leaf 2080595979)))))) (.fork (.fork (.fork (.fork (leaf 3959676955) (leaf 1812094987)) (.fork (leaf 3959644179) (.fork (leaf 3959644171) (leaf 698225385127853240133640929290)))) (.fork (.fork (leaf 10671595675) (leaf 10671579275)) (.fork (leaf 12550660251) (.fork (leaf 14698143899) (leaf 10403078283))))) (.fork (.fork (.fork (leaf 12550627475) (leaf 14698111123)) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410)))) (.fork (.fork (leaf 1286173) (.fork (leaf 18143888236557) (leaf 15944730714125))) (.fork (leaf 33537051025429) (.fork (leaf 51129237069845) (leaf 33537051025421))))))) (.fork (.fork (.fork (.fork (.fork (leaf 51129237069837) (leaf 85837127663781805736230924)) (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 121506572230805)))) (.fork (.fork (leaf 103914386186381) (leaf 121506572230797)) (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559))))) (.fork (.fork (.fork (leaf 18144022454295) (leaf 18144022454287)) (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 34636696870927)))) (.fork (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582))) (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311)))))) (.fork (.fork (.fork (.fork (leaf 105014032031887) (leaf 122606218076303)) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945)))) (.fork (.fork (leaf 35736342749209) (leaf 35736342732825)) (.fork (leaf 106113677910169) (.fork (leaf 106113677910161) (leaf 123708011454623))))) (.fork (.fork (.fork (leaf 106113677893785) (leaf 106113677893777)) (.fork (leaf 123708011454621) (.fork (leaf 106113677861009) (leaf 123708011454617)))) (.fork (.fork (leaf 123708011454609) (.fork (leaf 1335331) (leaf 54428308889603))) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 24741763391493)))) (.fork (.fork (leaf 55528357437477) (leaf 55528088969221)) (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 88255274414891845003001860))))) (.fork (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349)))) (.fork (.fork (leaf 125905424130181) (.fork (leaf 126945623585576176900653188) (leaf 1368103))) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759)))))) (.fork (.fork (.fork (.fork (leaf 56628540153895) (leaf 56627600613383)) (.fork (leaf 30239724199943) (.fork (leaf 88859811120685952419553314) (leaf 88859811084653856798556166)))) (.fork (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943))))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (.fork (leaf 127005875298439) (leaf 1384489)))) (.fork (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 92919941079177))) (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056)) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)))) (.fork (.fork (leaf 128759233702949702855835786) (leaf 1417261)) (.fork (leaf 59926403964965) (.fork (leaf 59927477723179) (leaf 90671650296583557193433100))))) (.fork (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 103915460059301)))) (.fork (.fork (leaf 103915460059277) (.fork (leaf 130304812884133) (leaf 129361999467265690067828876))) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770408741611182047372) (leaf 1433647)))))) (.fork (.fork (.fork (.fork (leaf 61027123585067) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)))) (.fork (.fork (leaf 91277957943850287122137102) (.fork (leaf 105015105904783) (leaf 105015105872015))) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307114532419996565646))))) (.fork (.fork (.fork (leaf 129968307114532419996532878) (leaf 1450033)) (.fork (leaf 62126769446959) (.fork (leaf 62126769446957) (leaf 62126769446953)))) (.fork (.fork (leaf 106114751783081) (.fork (leaf 106114751783057) (leaf 106114751766697))) (.fork (leaf 106114751766673) (.fork (leaf 106114751733905) (leaf 92487031319405306755432466)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)))) (.fork (.fork (leaf 93091568025198314593222676) (leaf 103915996995749)) (.fork (leaf 134702859460787) (.fork (leaf 134702322573477) (leaf 134702859460773))))) (.fork (.fork (.fork (leaf 134702859460757) (leaf 134702322458773)) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)))) (.fork (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195880447467618452) (leaf 1499191))) (.fork (leaf 65425170161715) (.fork (leaf 65424633159703) (leaf 93694038668630720082395158)))))) (.fork (.fork (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104730989123407757334)) (.fork (leaf 135802505322675) (.fork (leaf 135802505322663) (leaf 135802505322647)))) (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110))))) (.fork (.fork (.fork (leaf 1515577) (leaf 35737953558581)) (.fork (leaf 35737953558553) (.fork (leaf 35737953542169) (leaf 35737953443865)))) (.fork (.fork (leaf 106115288719529) (.fork (leaf 106115288719513) (leaf 106115288604825))) (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67624059232283) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243)))) (.fork (.fork (leaf 138001528610971) (leaf 1548349)) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925))))) (.fork (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723839311901) (.fork (leaf 106115557138605) (leaf 106115557138589)))) (.fork (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))) (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735)))))) (.fork (.fork (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079)))) (.fork (.fork (leaf 69823350956063) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167))))) (.fork (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 64) (.fork (leaf 4362592317) (leaf 4362592313)))) (.fork (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 8657575999))) (.fork (leaf 4362575929) (.fork (leaf 4362575905) (leaf 8657575997)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4362543153) (leaf 4362543137)) (.fork (leaf 8657575993) (.fork (leaf 4362477601) (leaf 8657575985)))) (.fork (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601))))) (.fork (.fork (.fork (leaf 12953575585) (leaf 17248559295)) (.fork (leaf 12953559225) (.fork (leaf 12953559201) (leaf 17248559293)))) (.fork (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289))) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265)))))) (.fork (.fork (.fork (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))) (.fork (.fork (leaf 54431396159491) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451))))) (.fork (.fork (.fork (leaf 1613893) (leaf 46734412161093)) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55531042054213)))) (.fork (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 55531042086981))) (.fork (leaf 97926681079912863791333380) (.fork (leaf 125907840344261) (leaf 112713432342661))))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377215173) (leaf 125907571875973)) (.fork (leaf 125907840311429) (.fork (leaf 136617030286625992909299906) (leaf 136617030250594996665729156)))) (.fork (.fork (leaf 136617030286623793684693124) (leaf 136617030286625992707948676)) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863))))) (.fork (.fork (.fork (leaf 56630687899719) (leaf 47833655336967)) (.fork (leaf 56629748359175) (.fork (leaf 56630687948871) (leaf 56630151012359)))) (.fork (.fork (leaf 98531217821732469624815622) (.fork (leaf 127008023060679) (leaf 118210990497927))) (.fork (leaf 127007083520135) (.fork (leaf 137221566956385805480247430) (leaf 137221566992417901034094726)))))) (.fork (.fork (.fork (.fork (leaf 1646665) (leaf 40136939708425)) (.fork (leaf 57729259986953) (.fork (leaf 57729259970569) (leaf 57730333810761)))) (.fork (.fork (leaf 57729796874249) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896))) (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768))))) (.fork (.fork (.fork (leaf 99135754527527676485861384) (leaf 137826103698209809360273604)) (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103662177163849269384) (leaf 137826103698209809360273544)))) (.fork (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233316286277107722) (leaf 138430640403999518663131274))) (.fork (leaf 1679437) (.fork (leaf 59928551710789) (leaf 100344827939109294114947140))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)) (.fork (leaf 100344827939109294114897932) (.fork (leaf 130306155323589) (leaf 121509793800333)))) (.fork (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)) (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 139035177109789777520525452))))) (.fork (.fork (.fork (leaf 139035177109791426989293708) (leaf 61028197556295)) (.fork (leaf 61028197523471) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726)))) (.fork (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590))) (.fork (leaf 1712209) (.fork (leaf 62127843434573) (leaf 62127843434569)))))) (.fork (.fork (.fork (.fork (leaf 62127843418185) (leaf 123709085556937)) (.fork (leaf 114912724066449) (.fork (leaf 123709085556881) (leaf 123709085524113)))) (.fork (.fork (leaf 140244250521373594172883144) (leaf 102158438020456222074355730)) (.fork (leaf 140848787191137255437123730) (.fork (leaf 1744981) (leaf 64327672045651))))) (.fork (.fork (.fork (leaf 46734814781461) (leaf 64327403610133)) (.fork (leaf 64327135043605) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)))) (.fork (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164))) (.fork (leaf 134705007206611) (.fork (leaf 134705007239381) (leaf 134704738771141))))))) (.fork (.fork (.fork (.fork (.fork (leaf 119311307415701) (leaf 141453323896930263275028676)) (.fork (leaf 141453323896930263275028628) (.fork (leaf 1761367) (leaf 48934106488855)))) (.fork (.fork (leaf 47834326425623) (leaf 103367511432038939215151174)) (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822))))) (.fork (.fork (.fork (leaf 103367511432038389123694614) (leaf 135804653068499)) (.fork (leaf 135804653068439) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)))) (.fork (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 1777753))) (.fork (leaf 48934106603593) (.fork (leaf 48934106603545) (leaf 48934106505241)))))) (.fork (.fork (.fork (.fork (leaf 48933972287513) (leaf 123709622509769)) (.fork (leaf 136904298930391) (.fork (leaf 123709622509721) (leaf 136903762043081)))) (.fork (.fork (leaf 136903762043033) (leaf 123709622493385)) (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 136903762026649))))) (.fork (.fork (.fork (leaf 136904298930377) (leaf 123709622395033)) (.fork (leaf 136904298930329) (.fork (leaf 136903761928345) (leaf 138003542139035)))) (.fork (.fork (leaf 138003676356763) (.fork (leaf 138003407790235) (leaf 1810525))) (.fork (leaf 68725718556749) (.fork (leaf 51132995575837) (leaf 68725718556701)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68725718491165) (leaf 105181121531399715726917660)) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218701)))) (.fork (.fork (leaf 123709890863261) (leaf 139103322218653)) (.fork (leaf 139103053652125) (.fork (leaf 143871470688569400049107100) (leaf 1826911))))) (.fork (.fork (.fork (leaf 69825364418639) (leaf 52232641437727)) (.fork (leaf 69825364418591) (.fork (leaf 69825364353055) (leaf 105785658228184424664186910)))) (.fork (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862815))) (.fork (leaf 144474900589715786290544798) (.fork (leaf 144476007394360208863641758) (leaf 123710025212121)))))) (.fork (.fork (.fork (.fork (leaf 123710025212113) (leaf 141302345441489)) (.fork (leaf 145080544100153216969933008) (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960)))) (.fork (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968)) (.fork (leaf 145080544100152117189804192) (.fork (leaf 98) (leaf 226))))) (.fork (.fork (.fork (leaf 7181475939) (leaf 6778806339)) (.fork (leaf 7181492323) (.fork (leaf 7181459523) (leaf 7718330435)))) (.fork (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834))) (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 15369789635))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15504007363) (leaf 16309379299)) (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731)))) (.fork (.fork (leaf 16309313699) (leaf 15235309731)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003))))) (.fork (.fork (.fork (leaf 64328477483107) (leaf 57731139264549)) (.fork (leaf 59930162520133) (.fork (leaf 64328209031205) (leaf 55531981545509)))) (.fork (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 134706081079523))) (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192197)))))) (.fork (.fork (.fork (.fork (leaf 134705544192165) (leaf 125909316706469)) (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267)))) (.fork (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 61029808365639))) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711))))) (.fork (.fork (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271)))) (.fork (.fork (leaf 128108608643239) (.fork (leaf 131407143526567) (leaf 135805190037703))) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 1908841))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129454243913) (leaf 62129454243881)) (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 62129453998121)))) (.fork (.fork (leaf 108807751456828358694338600) (leaf 136904835915977)) (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 136904835899593))))) (.fork (.fork (.fork (leaf 136904835899561) (leaf 128108474212521)) (.fork (leaf 136904835670185) (.fork (leaf 1925227) (leaf 67627280851043)))) (.fork (.fork (leaf 67627415068771) (.fork (leaf 67627146567755) (leaf 67627146567723))) (.fork (leaf 138004750229731) (.fork (leaf 138004481728683) (leaf 1941613)))))) (.fork (.fork (.fork (.fork (leaf 68727060930661) (leaf 62129722662989)) (.fork (leaf 62129722662957) (.fork (leaf 68727060930637) (leaf 68727060930605)))) (.fork (.fork (leaf 62129722466349) (leaf 130307497500845)) (.fork (leaf 148707174052606756505026732) (.fork (leaf 148706731317236538923385004) (leaf 1957999))))) (.fork (.fork (.fork (leaf 69826572574823) (leaf 62129856897103)) (.fork (leaf 62129856897071) (.fork (leaf 69826572574799) (leaf 69826572574767)))) (.fork (.fork (leaf 62129856700463) (.fork (leaf 140203773452463) (leaf 149311710749391465442230478))) (.fork (leaf 149311194236051052899713198) (.fork (leaf 1974385) (leaf 62129856946281))))))) (.fork (.fork (.fork (.fork (.fork (leaf 70926084202605) (leaf 62129856946257)) (.fork (leaf 70926084202601) (.fork (leaf 62129856913489) (leaf 70926084186217)))) (.fork (.fork (leaf 70926084186193) (leaf 111225898279995991999184976)) (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336))))) (.fork (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219)))) (.fork (.fork (leaf 67627683438675) (.fork (leaf 138005152948451) (leaf 138005287166179))) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727329300565)))))) (.fork (.fork (.fork (.fork (leaf 68727329169461) (leaf 64328208916533)) (.fork (leaf 112434676557187077582389300) (.fork (leaf 139104933028069) (leaf 139104933028053)))) (.fork (.fork (leaf 139104933028021) (leaf 136905641205973)) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 151125025714356761367576756))))) (.fork (.fork (.fork (leaf 2023543) (leaf 69826975162455)) (.fork (leaf 69826975031351) (.fork (leaf 65427854778423) (leaf 113039213253971786519593014)))) (.fork (.fork (leaf 113039213253971786519461942) (.fork (leaf 113038991888536552793096246) (leaf 140204444672231))) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 136905775554777) (.fork (leaf 136905775456473) (leaf 152334099125940578825339064)))) (.fork (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)) (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250))))) (.fork (.fork (.fork (leaf 8523849851) (leaf 8523833459)) (.fork (leaf 8523833451) (.fork (leaf 8523833403) (leaf 8255332411)))) (.fork (.fork (leaf 8255266875) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147))) (.fork (leaf 16980599019) (.fork (leaf 17114816747) (leaf 16846315755)))))) (.fork (.fork (.fork (.fork (leaf 16846315739) (leaf 16846315707)) (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938)))) (.fork (.fork (leaf 2072701) (leaf 68727732084845)) (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727732019293))))) (.fork (.fork (.fork (leaf 68727732019261) (leaf 114852675792886373586534460)) (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067245757)))) (.fork (.fork (leaf 139105067180221) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236))) (.fork (leaf 2089087) (.fork (leaf 69827243728991) (leaf 69827243728959))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919)))) (.fork (.fork (leaf 140204578824415) (leaf 140204578693311)) (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023743041))))) (.fork (.fork (.fork (leaf 70926889525313) (leaf 141304358969537)) (.fork (leaf 141304358772929) (.fork (leaf 141304224751809) (leaf 141304224555201)))) (.fork (.fork (leaf 141303956119745) (.fork (leaf 4210947) (leaf 4235779))) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))))) (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4227333)))) (.fork (.fork (leaf 4260103) (.fork (leaf 4227337) (leaf 4276489))) (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4260111))))) (.fork (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4210971)))) (.fork (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659))) (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210975) (leaf 4260127)) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983)))) (.fork (.fork (leaf 4260135) (leaf 4309287)) (.fork (leaf 4227369) (.fork (leaf 4276521) (leaf 4358441))))) (.fork (.fork (.fork (leaf 4210987) (leaf 4292907)) (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757)))) (.fork (.fork (leaf 4292909) (.fork (leaf 4210991) (leaf 4260143))) (.fork (leaf 4292911) (.fork (leaf 4358447) (leaf 4210995)))))) (.fork (.fork (.fork (.fork (leaf 4243763) (leaf 4276531)) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4276533)))) (.fork (.fork (leaf 4358453) (leaf 4210999)) (.fork (leaf 4260151) (.fork (leaf 4276535) (leaf 4227393))))) (.fork (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (.fork (leaf 4243781) (leaf 4211015)))) (.fork (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553))) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4211019))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292939) (leaf 4309323)) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4292941)))) (.fork (.fork (leaf 4211023) (leaf 4260175)) (.fork (leaf 4292943) (.fork (leaf 4342095) (leaf 4211027))))) (.fork (.fork (.fork (leaf 4276563) (leaf 4325715)) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4276565)))) (.fork (.fork (leaf 4342101) (.fork (leaf 4211031) (leaf 4260183))) (.fork (leaf 4276567) (.fork (leaf 4325719) (leaf 4227421)))))) (.fork (.fork (.fork (.fork (leaf 4211039) (leaf 4260191)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))) (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4260199) (.fork (leaf 4227433) (leaf 4276585))))) (.fork (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4227445)))) (.fork (.fork (leaf 4243829) (.fork (leaf 4211063) (leaf 4260215))) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325755) (leaf 4358523)) (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4211071)))) (.fork (.fork (leaf 4260223) (leaf 4292991)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))))) (.fork (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727)))) (.fork (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4440453))) (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4489613)))))) (.fork (.fork (.fork (.fork (leaf 4407695) (leaf 4456847)) (.fork (leaf 4489615) (.fork (leaf 4424081) (leaf 4456849)))) (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4473237))))) (.fork (.fork (.fork (leaf 4407703) (leaf 4456855)) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241)))) (.fork (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707))) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538779) (leaf 4424093)) (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4407711)))) (.fork (.fork (leaf 4456863) (leaf 4489631)) (.fork (leaf 4424101) (.fork (leaf 4473253) (leaf 4424105))))) (.fork (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4407723)))) (.fork (.fork (leaf 4440491) (.fork (leaf 4489643) (leaf 4506027))) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645)))))) (.fork (.fork (.fork (.fork (leaf 4407727) (leaf 4456879)) (.fork (leaf 4489647) (.fork (leaf 4407731) (leaf 4473267)))) (.fork (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501))) (.fork (leaf 4473269) (.fork (leaf 4407735) (leaf 4456887))))) (.fork (.fork (.fork (leaf 4473271) (leaf 4424125)) (.fork (leaf 4440509) (.fork (leaf 4489661) (leaf 4424129)))) (.fork (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433))) (.fork (leaf 4555201) (.fork (leaf 4424133) (leaf 4440517)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473285) (leaf 4407751)) (.fork (leaf 4456903) (.fork (leaf 4424137) (leaf 4456905)))) (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4538825) (.fork (leaf 4407755) (leaf 4489675))))) (.fork (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4489677) (.fork (leaf 4489681) (leaf 4407763)))) (.fork (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4424149))) (.fork (leaf 4440533) (.fork (leaf 4407767) (leaf 4456919)))))) (.fork (.fork (.fork (.fork (leaf 4473303) (leaf 4424157)) (.fork (leaf 4440541) (.fork (leaf 4489693) (leaf 4407775)))) (.fork (.fork (leaf 4456927) (leaf 4489695)) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697))))) (.fork (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315)))) (.fork (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4440557))) (.fork (leaf 4489709) (.fork (leaf 4407791) (leaf 4456943))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489711) (leaf 4424181)) (.fork (leaf 4440565) (.fork (leaf 4473333) (leaf 4424185)))) (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803))))) (.fork (.fork (.fork (leaf 4440571) (leaf 4489723)) (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4440573)))) (.fork (.fork (leaf 4489725) (.fork (leaf 4407807) (leaf 4456959))) (.fork (leaf 4489727) (.fork (leaf 1204235) (leaf 1138707)))))) (.fork (.fork (.fork (.fork (leaf 10201686040) (leaf 286731)) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435)))) (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747))))) (.fork (.fork (.fork (leaf 1532043) (leaf 548875)) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579)))) (.fork (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859))) (.fork (leaf 13691347020) (.fork (leaf 14362001419) (leaf 14362435670)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1794059) (leaf 1794187)) (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 876555)))) (.fork (.fork (leaf 1925131) (leaf 1138795)) (.fork (leaf 1925259) (.fork (leaf 942091) (leaf 1990667))))) (.fork (.fork (.fork (leaf 1138803) (leaf 1990795)) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739)))) (.fork (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443))) (.fork (leaf 11677319187) (.fork (leaf 11678146606) (leaf 12080021523)))))) (.fork (.fork (.fork (.fork (leaf 12080799796) (leaf 483347)) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051)))) (.fork (.fork (leaf 548883) (leaf 1597459)) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643))))) (.fork (.fork (.fork (leaf 13422977096) (leaf 13690830867)) (.fork (leaf 13691412556) (.fork (leaf 14362001427) (leaf 14362501206)))) (.fork (.fork (leaf 1794067) (.fork (leaf 1794195) (leaf 15033171987))) (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1204331) (leaf 1925267)) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339)))) (.fork (.fork (leaf 1990803) (leaf 10200834072)) (.fork (leaf 10939990040) (.fork (leaf 95667712540696) (leaf 10201030680))))) (.fork (.fork (.fork (leaf 12550602776) (leaf 10201096216)) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 112160387203096)))) (.fork (.fork (leaf 117657945423896) (.fork (leaf 14698086424) (leaf 123155503644696))) (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 10201489432)))))) (.fork (.fork (.fork (.fork (leaf 16308699160) (leaf 11677319203)) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868)))) (.fork (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355))) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363))))) (.fork (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 14362001443)))) (.fork (.fork (leaf 14362632278) (.fork (leaf 1794083) (leaf 1794211))) (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 876579))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1925155) (leaf 1335403)) (.fork (leaf 1925283) (.fork (leaf 942115) (leaf 1990691)))) (.fork (.fork (leaf 1335411) (leaf 1990819)) (.fork (leaf 98967723868206) (.fork (leaf 11677425710) (leaf 12550783022))))) (.fork (.fork (.fork (leaf 11677491246) (leaf 13087653934)) (.fork (leaf 109962840309806) (.fork (leaf 112161863598126) (leaf 117659421818926)))) (.fork (.fork (leaf 14698266670) (.fork (leaf 123156980039726) (leaf 11677818926))) (.fork (leaf 15772008494) (.fork (leaf 11677884462) (leaf 16308879406)))))) (.fork (.fork (.fork (.fork (leaf 12080078900) (leaf 12080144436)) (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 112162266251316)))) (.fork (.fork (leaf 117659824472116) (leaf 14698315828)) (.fork (leaf 123157382692916) (.fork (leaf 15772057652) (leaf 12080537652))))) (.fork (.fork (.fork (leaf 16308928564) (leaf 548923)) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627)))) (.fork (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13690830907))) (.fork (leaf 13691740236) (.fork (leaf 14362001467) (leaf 14362828886))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794107) (leaf 15033172027)) (.fork (leaf 15033917536) (.fork (leaf 876603) (leaf 1925179)))) (.fork (.fork (leaf 1532011) (leaf 1925307)) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019))))) (.fork (.fork (.fork (leaf 1990843) (leaf 13422362691)) (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772)))) (.fork (.fork (leaf 14362001475) (.fork (leaf 14362894422) (leaf 1794115))) (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072)))))) (.fork (.fork (.fork (.fork (leaf 876611) (leaf 1925187)) (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 942147)))) (.fork (.fork (leaf 1990723) (leaf 1597555)) (.fork (leaf 1990851) (.fork (leaf 112163608428616) (leaf 117661166649416))))) (.fork (.fork (.fork (leaf 14698479688) (leaf 123158724870216)) (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 13422714952)))) (.fork (.fork (leaf 16309092424) (.fork (leaf 117661435084876) (leaf 14698512460))) (.fork (leaf 123158993305676) (.fork (leaf 13691084876) (leaf 15772254284)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13691150412) (leaf 16309125196)) (.fork (leaf 14698594390) (.fork (leaf 123159664394326) (leaf 14362173526)))) (.fork (.fork (leaf 15772336214) (leaf 14362239062)) (.fork (leaf 16309207126) (.fork (leaf 15034179680) (leaf 1794155))))) (.fork (.fork (.fork (leaf 1925339) (leaf 1794163)) (.fork (leaf 1990875) (.fork (leaf 15033262176) (leaf 15772418144)))) (.fork (.fork (leaf 15033327712) (.fork (leaf 16309289056) (leaf 1990763))) (.fork (leaf 1925235) (.fork (leaf 97) (leaf 109411004637315)))))) (.fork (.fork (.fork (.fork (leaf 114908697059469) (leaf 46732801122309)) (.fork (leaf 84023517546408279781031942) (.fork (leaf 124806046703747) (leaf 55528894275589)))) (.fork (.fork (leaf 125905692565637) (leaf 125906229436549)) (.fork (leaf 129363770408741611181998220) (.fork (leaf 103915996881045) (leaf 106115288703145))))) (.fork (.fork (.fork (leaf 117111478853765) (leaf 125908377182341)) (.fork (leaf 127008023044231) (.fork (leaf 48933166964805) (leaf 130305886822541)))) (.fork (.fork (leaf 121510330671253) (.fork (leaf 141453323896930263274913940) (leaf 65427317907539))) (.fork (leaf 65426781003847) (.fork (leaf 142057860602721072089448598) (leaf 6913040483))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15504007331) (leaf 107598678076773038304034852)) (.fork (leaf 128108474425541) (.fork (leaf 65428391780451) (leaf 131407143526599)))) (.fork (.fork (leaf 148707174052606756505026764) (leaf 139104664461525)) (.fork (leaf 139104664461493) (.fork (leaf 139104664330421) (leaf 151125025727869210456785108))))) (.fork (.fork (.fork (leaf 69826975162423) (leaf 113039213253971786519593046)) (.fork (leaf 140204310323415) (.fork (leaf 69827243729007) (leaf 4210967)))) (.fork (.fork (leaf 4243813) (.fork (leaf 4211047) (leaf 4440485))) (.fork (leaf 4473287) (.fork (leaf 4424173) (leaf 4424189)))))) (.fork (.fork (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 136349643374616)))) (.fork (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 136351119769646))) (.fork (leaf 136351522422836) (.fork (leaf 16643981371) (leaf 16644530296))))) (.fork (.fork (.fork (leaf 16643981379) (leaf 16644595832)) (.fork (leaf 136352864600136) (.fork (leaf 136353133035596) (leaf 136353804124246)))) (.fork (.fork (leaf 16644792440) (.fork (leaf 136354475212896) (leaf 16643981419))) (.fork (leaf 16644923512) (.fork (leaf 16643981427) (leaf 16644989048))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 33, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [53, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 4 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 4 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 4 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 3 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨extraU1, (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), (sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed33Bank.Shared0


namespace Packed33Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x1e780e7a1b3d059e019e874f60d3c053d049e804f078f7071e031e828f40478387b061e021e820f400783fbbc1fb80fba1bdd05ee01eec3bb81bba05dd04ee00eee1edc0edd036e82b700b761cdc0cdd026e823700377c3eb81eba075d0dae05aec06b83aba0d5d02ae04aee015c1e5d072e819702976025c1c5d062e811702177801707e741f3a079c1b9d82e700e743b3a0d9c059dc1338033a1e9d074e034ec1538053a1c9d064e024efc1138013a1f1d078e038ec3638163a031d0e8e068ee051c091d008e878703876061c0a1d010e870703077810702074003a1fec0fed81fb06fb417da03ec1dedc1bd80bda09ed00f60f76c1dd80dda1aed05760176f873b033b409da08ec00ed87db03db40eda1b6c0b6dc06d83ada0d6d02b604b6c02d83cda0e6d03360536f01360e36831b408d810db00360fd683eb40f58375b82eb00eb43b5a0dac05ad826b006b43d5a0eac06adfc1558055a1cad06560256822b600ac1f2d079681cb06cb705960196874b41a580a5b04960096878b41c580c5bc1458045a1c2d06160216c1058005a1fcd07e603e6e1bcc0bcd01e687730373605cc09cd00e687b303b37c0d98159a02cd0e660666c0998119a00cd0fa607a6e074c1b4d05a680d3075360d4c054d04a6805307937839301934149a024c1c4d831301134109a004c1f8dc1f180f1a1b8d05c601c6c3b181b1a058d04c600c6fc3d181d1a068d05460146c3918191a048d04460046e1f0c0f0d038686c302c36030c1d0d06868143024378043078341c1a060c0a0d808307034181a040c080dc00183fea0ff503fa0dfac17e807ea1df506fa02faf827d007d43dea0ef406f586bd02bd405ea1cf40cf5c09e811ea00f50fba07bac0ee836ea0b7501ba0ebaf06ba02ba825d402e83ceb073a033a829d404e838eb831d011d410ea00741fb583ed01ed4376a0bb403b5fe1db40db502da826d006d43d6b075a035a82ad40568396b832d012d4116a00b41f3583cd01cd4366a0b340335e1d340d35029a824d004d61e340e35031a828d008d70e1a061a810d41068006b0fea07ea81f5437a817abe03d41dd506ea81750275601d41ed5076a81b502b57016a0e6a8335409a811ab006a0faa83d540ea836abc16a806aa1d5506aa02aac12a802aa1e55072a032ae0a5402550e2a831501156085400550fca83e501e57e1b940b9501ca8765036560594099500ca87a503a57034a054a80a543928192b024a044a802543e281e2bc0e28362a0b15018a0e8ac1a280a2a0915008a0f0ae0e140615050a8085070560c140415040a800507f97c1fc80fca1be505f201f2c3bc81bca05e504f200f2e1ee40ee5037286b902b9602e41ce50672813902397803907d941eca07641b6582d900d943aca0d640565c12c802ca1e6507320332c14c804ca1c6506320232fe086400650fd283e901e94374b05d201d2876941b480b4b8269006943d4a0ea406a582a900a94394a0ca404a5e08a400a50f9283c901c961b240b25019287490349702920492804943c481c4b03120512808943848184be04240825001287f103f1607c41bc505e280f10771706e202e28271403883d8b0762036282b140588398bc1988098a08c500620fa2c1e880e8a1b4505a201a2e1d440d4502a28251005161e440e450322829100917e1c440c4502228211001161f840f8503c286e102e1701c20ec2836140b08130b00c20f4283a140d08150bc0508390a0c8502420442c01083e0a0f0503820d82e0b0403050e82834101416090401050f02838101817c1408040a1c0506020202c1008000a1ff907fc03fce1bf80bf901fc877e037e605f809f900fc87be03be781be06be415f202f81cf9833e013e411f200f81f79c1ef00ef21b7905bc01bcc3af01af2057904bc00bcff879e039e40cf20a7802790e3cc18f008f20879003c0fdce0fb807b90ddc82ee00ee61db80db902dc826e006e787ae03ae40d720ab802b9872e032e4097208b800b9c3e701e7207390d9c059cc06703a720d39029c049cf804e078e41c7206380a39808e070e4187204380839c00703fb20fd903ec0decc17b007b21dd906ec02ecf04ec00ec87b641db00db3056c016c8736419b009b38236003643eb20f58075986d602d6406b21d580d59f81560256402b21e580e5981960296404b21c580c59c08b010b200590fcc07ccc0f3037320b9901cc0eccf06cc02cc8266403303d33074c034c82a6405303933832601264113200981f1983c601c6436320b180319f0e8c068c81464123002330f0c070c818641430043387060306408320818001987fa03fa40fd21be80be9e03e81de906f4817a027a601e81ee9077481ba06ba705740174873a419d009d30474007487da41ed00ed3f86da02da406d21d680d6902b4c12d002d21e6907340334e0a6802690e34831a011a6086800690fd483ea01ea786ea02ea407521da80da9816a026a403521ea80ea9c0d50155202a90e540654c0950115200a90f940794f81ca06ca4165203281d29834a014a4125201281e29c1c500c520a2901140e14c18500852082900140fe4f07e403e486f24179007930ee406e4817241390039387b203b240d920ac802c9873203324099208c800c9f87d203d240e921b480b4980d2075241a9205480949c02903c920e4903240524c049038920c4902240424f00240fc483e240f10371305c401c4876241b100b138262006243d120e88068982a200a2439120c880489f0444004487c241e100e130d84058480c243a101a1381420242402121e080e0981820282404121c080c09e04080809000487fc03fc607f01bf105f880fc077c706f802f8827c403e03de30778037886bc415e005e3fc39e019e204f10478007887dc60f7007710db882dc00dc70eb806b8815c412e002e30f380738819c414e004e3c38e018e2047104380038c3f601f6207b10dd805d8e03b01db106d8816c026c601b01eb1075881ac02ac7c056039620cb102580458c01603e620f3103980d98e0b3003310e98834c014c6093001310f18838c018c7828c008c438620c300431820c000c43fa20fd007d1c37a017a203d10ee806e8c0ba013a201d10f680768fc0da015a202d10e680668c09a011a200d10fa807a8e07501b5105a880d4075460d50055104a880540794783940194414a202501c5183140114410a200501f91c1f200f221b9105c801c8c3b201b22059104c800c8f87a403a440d220a900291872403244092208900091c3e201e2207110d880588c06203a220d1102880488f00880f08838440c20142301080e088304408201023800407f841fc207e01be182f800f843bc20de005e1fc13c003c21ee107700370c35c015c202e10e700670e04e008e1007087d803d8607601b6105b080d80758783580158412c201601e6183980198414c202601c61c18c008c2086100300fd0c1f400f421ba105d001d0f8768036840b4209a001a187a803a840d420aa002a1c3940194204a104500050c3e401e4207210d900590f01900e90834840a40124300900f10838840c401443808807084184204200821800807f041f8207c01bc1f82f000f043b820dc005c18270007043d820ec006c1c158005821cc106600260c118001821f4107a003a0f0da005a080d043a801a8302a004a0805043c801c8381900290404821c400c4181100210400821f800f81f03c00dc082e0407003b0306c002c08260403003d0383a001a04150202801c81832001204110200801f01e0f0007010d8082c000c061d000d0102808240004070f00070081804140004030e0006008100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x21c9040048f26100217bd049982eac1ab60b7d1d108228c439322f10ffc4fb262f7a0933059185c8c14253ac98fcc822e255930add0f144cb2677220d129164c2ee453a21e2305fe4d3263f7608169264c7b7466a138c98484825241a660d510b1887dec11f616bb04dd8281c110e0ba7042b8219c189a2c010566823342ca216dd1048878a414e61f3d11904e92618020857052b85aec17761f7b06dd878c470930c510b204a126100208a10b908e2027f130bbd17c4caa8414e53789861182ff24f130dbd1dc4c24f43c512b8984a4834cc162a17150f14829cc1a0e0c7b0f2b4a6262d76085698c4c20042f7a0899064c85b5c5c621f6317508272a6513177905098d90413552c8992448344a69131f730b594922660e209da9c44c5b1c3d8e16bb04dd8281c10ae16271a608a1c2761325710f184ac263d92161505aa48c2611962a309e84c200479420a809a84c5e141249250984dd829ea72130abb06dd85aec17760be7052b8ed026c1333b10b59498263ffe0b370456826da64130d2d04d18f0263d1a2b9106894d02617160d1a9204c24b442622b910f464c0263ec60bf89004c24cc2ec63a21135085aca4fe3098b0f6d4efc613162bf18f658b8c267e32e310bc448fc61ab20a209ef8c30047bc20bbb06dd8590418a21e310fbd82bec2d761fbb042b8205c6bc12af184c58232a65e328e1067d48bc63e420bf89e78c5ef416fa3a21052182fe271e30a950f0a85d8c14261edb05ed8262c10961ecb0f758b8c416a92371849687c327ae31e29051a8ef84140d25718b5d87dea72e32411047d4a5c6102a1fd898b8c23942d65217185aa87bac10960bdb1098499c63c5216410f0382eec1b7522718f248272c3c561ec906d88296270e30b8b10384a1c658020a349838c2e2c7f61207184ed884c27f6309ab04bc4bec62f4616b29bd8c79a416a927b185d88eec6150208f10f644cec613160a3a91d8c79242f7a0933059185c8c11460bb7054787bbc14261edb06ed8262c3f161e8b0f6582eac15963231171882e242f120bb10f64879a42cd21ff89798c2a0415e2273184d887b2276630b8b0b1d4acc61712178905d88f4c63d9208f10fd882a024a6308e5054a4e4c62ca21e289498c7e2c1bb621318fb1824b412252e318f2482a542fd20be90f644a8c6176217889918c20042cc20d6105404b0c63c920a95049987b2c14761ec90b5985fa43eca1e1505c48ef4616aa0acb0fc585baa47a316cb04258206a5ba316410bd0858124ba3098b0f4582a0253a31fbd05dc82d0c15713ed18bae82aa25da308f50b464db4618021fbd069985b8c18420acd0f8185bcc19f20c629268c7ef412ea175905668240c17713f5185be8262c1ab537518f0a85aca4ea30db505be4ed4617160d9a95a8c7cac3e713351857d882443f7616dd1aa8c205c1779255186d08292272a30bbb0f03878a262a30bbb0ffd485463d4216309f28c34cc140e0d070b5d831ec144e0be70f2b828d4177a0dbd0b6e8e04270a309490f748a044146a16dd069382ef418f60c169dc8c5a3457230ddb0fc587faa472316410568896425b230b7d04d18344a4b230ae10b184e64611720d130f95886463f160dda9f48c89043c512e9184a4834cc3c0e1e270ff38295c7bc21e2906de87ba41a7a0a350f79829ca61233e11051a4824612920d330fbd82bec2d761fbb05038215c102e1e290539834f41b7925118b4687ce418360a4b04554844617760cfa9f08c225414e52e1192f082eec7bc12611860087ef42e6a08b50b6f87b74177a3ea1066649046137608669c08c782c14e5281184a4834cc1a7a1ee90539828d410ae3be18b5d8289a57c30bbb0f134cf8617761fe691f0c34f414e53de18ff38295c6bc32c0105de497863f7a1e1705cb82ff4146609430f194bb8618021fbd0b4c8375c11ee162f0b578313c130a0c11182082ae451c30bbb05c34c38618021fbd05de82f9c2fce1fe70b5d826ec17760a1705b382e5c3c660a3304a182ff42e6a0cb50bb64f9863c920a9505aa879a42d113a618f24822a419521f729130c2a54102a08a50be24d1862fa60a331c30c30043f7a09970bcb85aec3f760abb050b85e1c17fa2b41049c836e45b430ae105f0859024b431eb506a64e686152a093318a0898841a253ea19b108219a5d430b8b0bd582fe24d43175b0fc5878ea554308570b5d82f9a4543167305394f2862f7a09330f458fc84444138a18bde824cc3d9627c11f90c262c16461723174049c863f7a09030581878ca66431e1505fc48c86192a09e89e90c200468021e489a90c7d8c15ea16130646820b44243164d04264f886109a082c9710c33643e71362184dd85f9a4c43170b0b594e8862f7a09330b918eb0244430a950bde824cc3d16178b06258262c3f160a4b0f6d878ec11b621c093e0c2a542f7a09330f658372c2f96098b0fc58292c3db6175b069d88706628216b30b858950412263ac186b182df255831e490fff8217c3d913cc195a085ae259831edd0f144d30612920c190f0c878a251832b410f194c30617f61ffb0b5d82eec10ae1fe71da0cb0041b792b418fde8588c10460bfc9ea0c792412660ac90b5949506152a170b0f518344a62830a95058585d8c12252e4186b8859026c830b8b04ed4990613161edb1520c7e8c2c2532418fa882a02448316bb05034f10616fa2c4185408d10611b60a4b06254e10613520bbc9420c308c1b713041852b8b00457013f818600836ec3ff627818b208202414912b81867d8781c3fce3d818f18858c412920dbd05de85ba417521e2890c0c262c12353e818b5d82aea5d031edb0b094da06152a17650f9282d5255030c0106dd87fec1492164904048920612e216409c40c2a542e0a1df89840c2a543c2a176304024bc06152a17a3047285de276031e390b204ac06180209490fde8356416b20bfd050b8785c1a2e16bb05dd831ec3ef61e07043d858c454031e2905688590244030a950f82879e25803300106994d00615021ec90bc587e2c1b953001844582a2c14e5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd331ef082ef417760be712f085aec18a6085705394f8d610ba179d05a74d8d613a60a72931ac2eac147630810b594c8d614ae0a72911ac57ec1b8e0d090b124d0d618021fbd0b4c826643e893035860087ef43ffe16350b9a87cd4116a0cb50efe878dc3fee1e2f044f82a7c3fbe0a3f0b1f834fc167e098105c0823f419fa241906a785a2c130a2d54966ac25241a661e290b74834f410620a730b6e825425eab09b505404dd56152a093305858988256ab098b0f9d4cd561a5a1fa30b5a8f0225aab1e490bde88d6419be28050b8e89f14113a09df168a8fc54146a1fe5058a834544a72176f06a888a54158609c30b6182df41ab60b5b0bad8262c17161f8b0f55828ac2f560dcb0f1d8b8c44d2a09290f6482bc47d2b083d0bb44ba561b7236958b5d8261a4d2b09490f148281c2d763f24914ac2524152a2c450b2a89c543c52160704dd82dec5e293f158baa8a3925e2b0a35068a827424e2b16e51154828d43c620d151f5c85dba5a2b0949054a8289c2c4e1e27049385aec13760bbb0fdd835ec140e1e7b05c382bec2c621e3106a889f9413923fe516228595445513fe58561836e4187209d093f2c25242f7a1e290f6885dbc125a08f50fb18d394158609c30b6182df417720b5b0bad8596417161f8b04a887c6c2c360a4d1f104d396152a2c450b2a8a06251cb0a95069985b8c12ca16e5057287b944f4a2c450b2a8d19414e609d31532858c44a721f7b069e85aec108e0b470f8b82d5c3f723cd89532c252450321e290b03887e446f1346584a48215c3cae16bb063d87dec1a0e1631140c878a24f4b17bd069982b0c138616c305be8356c16b6175b04c582e2c3f161eab059d85eac3c7638a505398215c2d761f7b05138fc942c6232050bb74e296152a09330af9898844e493f25849987dec130e27989392c2524126615f304e985acc2f46342506198265c172e17970b5d82eec3f760a0706e3833ec2f0e1e290b1882ee43ed2164504924d0963d260d450fb982ee412ba0d5d06c385b7c13763e9893e2c25241a6616e318208cc64177609fb05c38271c172e20c5051a85b943dca20910b188c814540a16e906de82f9c2d761f17042b82d5c15c60a7304e98242a418b1755068a85c542ede25451ea282b0c2c660c2506dc4f516152a2c450b2a8f9124a8b2b89062989c1416e20cdd18704f91612920d331f5c878c42d520ba9138282ef418a62f889622c2a5412663005058585c2c1aaa16b3051d858ec3c76093b069d8262c17161f8b04258292c11960beb0f6d87c6c2f161e1b0be58c8c410021e490bc482e243d623c0518208cc64177609c705cb8ac142eaa270506298ae2412523d309382c28cc104a0cc49582c20043c920a350b7287b944122163106a88c8142ede2a05043487b241362092d1a9082a02540b2b7904a44c8163da221f91d8c4f0163c92089d04ef8901617620af10f644a0163e0a0a949802c25247fb2253906a88dde41a2a21f90f148a8a4124e33190fdd87874113a0afb04ef88aa43c6121f986998281c2c0e0d070b5d826ec18f60a270efd82f1c3cae0a350f72829cc13a62f790684830e416492f79844e884626ef309490bb78c5e456f31e290b0388de613760b7b04e84b5e63d1a23d10bc4495e6109616ca9cbcc7bc43f623d2098bcc7924152a0933049485b947d721e310b2885b7c3f460d2d06898e2843db60bdb171887b241316084b0b0a85c6c10760a3b0f9d87bac16aa08e50b5985d8c147a0a2d0ff9823d419ea0ad29f5cc34cc3ef608fb057d85aec13761fbb042b8219c12ae0927040b828d42e2a0a7304ee8314c177a309904f9878742dbe16a3069685ad4794232311e04494e612920d330b1887dec15f616bb0fdd8281c3dce085704938205c3c5216e5051a85c5414e609dd05de826f4113a173c9fecc25241a6616e3043482c5458b20a35057287b9449b216310fbd85aec110e084705a387c5c10ae0b571ed487ee414e60ce904e98f36612160ae31a6cc30e42c0924d984a487b442dd21f690bb78f5643c3a0b1d18208277c177608e7060e48d662f3a2f189eacc20043c92092d10988e28479420ddb171887b2464621f8b056587fac2f12168d04d88f16615ea0a80962cc249c66321fbb0f0e85e74113a0afb066f8277c5032163093ccc58c43c620db905dc835443d222ea896ccc78a43da2163092ccc252411f617e70b1885ba413793e998b718219c162e2328934cc792414760d3b04c58292c3f9617cb0f648b8c417620aa8944cc5cf4137930998b28833324133176904c5830aa5e33304106c682eec3d4d3b1985428a8a42c61331985138249c1a4e16bb0fdd831ec140e0afb060b8f60242330d3305038341c2d760c7b051382f9c3cae0a3506de87b9468331e3d053949066130a30189c0cc7e8c1a25281986a88d5a26033094915548fda42fe21e2905038341c2d760c7b05138265c3cae2c0110f48caa273d3092d047a8d1a4122521e98fc48aba4146a2b8905128314c14652ae9869987b94168a0a7304e9828ca69d30d330f19858cc19e630e98605829ca41d30aa90f644fda660d216bb05fd8217414913b6984c587e2c14760ddb0b5985e8c1a2535698f6885dbc125a08f50fb1884c43db60ddb04c587e2c1436171b0ff5820b43e1a16b504264d1a63db6098b050d85c6c7c41306984a48281c110e08570f148b004162a3da90b748217457913da98699858c413d20afb069e87eec14e609270f72828d25d530d99046c8c2045e0216b29554c59c46553085d139448aa6152a16510b6f87c143f460d2d0b5a8344c1bb61f8b0ff58dca611ea1f0c9394c592462a230409594c29645e01332985ac82ff246530c6304664f4a618f60d169694c28ec2ef2252984c587aaa72530c0104a482aec140e3e298b2087e443c513629851a85c5414e53a2984ee829ca545309490f688345478531e290b72828d268531f8b058d490a63c920933053288802605309a51770480a617f616bb06e34bf261a663df11d2485b7414e52bc99860829226793) (ReplayFast.packedGroup 6 0x33038bd182de412f208591d3085e424a071e510b2885f9252070be7040b85aec3f760a07057d881724c0709490699827743de62bdd0f144f00e17ca327c9601c2d8c2d653403867d89d742ca21e309401c2e8c60070d5d0fb94800e13162ffc9ffec256417f92ffd84a587b6c426208e09dfec2bec2c612bfd84d488a743c6123fd860082ee41b7217c11d80497f64c6a09329cfec5ef412662009040285eac17160b5b0b1d82df416a616b2997ec792412660c6505c24b3f63c920a9506348dec271fb3abd047d8cd4413761edd0b288b3726efb08010f24834c41662098899bec2ab414d9237d86d1835e27afb1f2b045c4b5f61b7a0bbd049e89b3272fb1f0504894a5f65cfa080098bec93b4127a39089f3ec5b042f112e7d84d882aa4128217889d3ec2d541aca0a94993ec277413e5227d84c58eef278fb0a351e1e8d1f6144e3e811c3ecb6841801287d86998789c14ae3fbd976e828d25f7b09ab1b564def614e60c95051a4eef63d5636ac95dec2524144e0d270b5d831ec140e0c1713c44e6f6120a16050ba18338a437b09491f28878a43e2a3851100e4eaf6427a0c00955ec94f4126532bd8f758212c17b53cbd85038781c120e16bb05dd87eec130e1e470f0b8591c10f2293c939ec2a541266313d0fd1823941a261edb04c5894f617560a3b1b4e4a4f67fba1fbc989ec7e8c5911213d8b18878c42da238489b1ec28ec4c7b27f104894e8f66b3a0a3a951ec2b942cb20d151e1ec28d43c4e0bbb05c3830e41571283d8fde82e1c3c2e22c89feec59644fd92fdd8600858c443da3bdd8b688590257bb1f150f68828d467da163096eec242c14e535dd854a87d9417621e7904c4826ac7dbb0b8b06654bb761bca0a729b6ec30043fc21ee10b204ab763db60d12996ec295c74523de09e6ec5ea414692cdd8b8387ea269bb09ab1b208344a71bb0949069985ea417ca34190f5e4bd7610120a710b2049d7612920cfb0f038b66266bb1ed10f1448d76146a1ee505394b5761a2a0a349aaec24cc11ea1f0d05f587fac13161f8b051d8376c2d660b6304894a97610ae0a570f2b85aec17760c7b0fbd836ec1a0e205c982ec2e2c12d5205d8600825242c621e310b6887b447c512b9d8600858c43c620da105e0859026b3b098b0f3549676126609cb0be582e2c149617ab069d8da762d66269d854a85d8c66412a9d85b287e12653b1e510f1848a7615f634c905de4b27618020a490b2482fc44901289d8539833743d79209d935082df27e3b0ae50fdc4bc762f7a1e8b06258262c14960beb0f6d8236c3e1a0d13050182df2723b0d330f1387f9c146a1ef304de4b87614720db89b0ec23d46bd9261d861c87812743b163905fe4a87618a216cd1cb8878c2783b0949174882eec3ff60a490674823a4403b0dbd051a8305c18f60d2693f6ca74417723ded0b7c4cfb6124e1fbb057d4f7b612060bfc96f6c33a41b7935ed8f868a4c43fd539ed8fde836341a861f8c90f6c21443c613eed84dd8361a5ddb17c1055c4dbb612920abb06dd85aec17761f7b0f03878c414a21e289276c25241a660dbb1c8482eec3c7a1e07052b8f78474521e2895b6c200416c23fcc91b6c88344a193d6d95a08d3a25adb0bfb0ffd8301c2d760bbb063d8285c10ae1fe70fcb88d324cdb1fa305bc4e9b6154e1ea704d385aec17761fbb050b8215c3fce179711a64c1b6152a0cf1060a82f125f5b0c0104a487ef43c520a070f0385aec177616fb0b63836ec2c82169904cc8d0d4118a1e5305b84dab62f4609789356c20043d160a8106ec85bc47d993cad8f1d8dd52595b0b2f0491830043f7a16990f4c82cbc1372179d1b96c261c170e17870b5d82eec3f7608570ff38f7842f2e23cc9c96c5ef4170617d89896c7a2c2f160c4b04c587e2c14961edb0f1d8236c6eaa2d909e16c7ef410f63dcd063d8288c3f860d1705fe480b612c60b7c9fe6c798415012fcd847282d526f9b0801054082384579b1e8b04c58252a479b34e906de4f73615760dbb1c8485aec17760997052b8d3a47bc13ecd863585dac1b0a0bc49366c78a43c7a3a289566c3764150132cd85d882e4415513ccd862582a02599b0a850f774d336150a0b6e9266cf134100138cd8bf48a3361ab6290d04c588c227e9b0aa105404bd361a660a7305ee8274c3ca6099d051948d363f7a179d05de836f469d2394d8fe18288c17f9314d8b2982ff2429b0c010fde834cc2d321e9904cc823143c4a224d86298d8d2789b1e8b11e482a02689b08010bde82b645c420b7d1d6482a027f1b2e8d15788c6326f1b0801049987ffc3de21709054082ed4151a0aed12c6c21b414da0973046e4c6361712178905788e5e25d1b1e49054a85ef412661ecb051d87cec3d922e311baa82bc42c2a0b89056587e2c2dd60ddb05aa823942d660c3d0bb187fcc14260b531a86c368c16f9250d8bde87b0c4169290d8f248356c2eb6098b0fc58232c1b9621f49d06c236c16f92a0d99188c836688237749106c292c11b53c0d84998356c2eb6098b0fc587b6c3c76314117d88e6825feb0b9905404dfd62f7a0933059185c8c3c2533f58fd882ed45af13df5851a8289c124e16bb0fdd8e4a415f61e3090fac7b245c620af105c44dbd64af20b88937ac35a43dd93af5840087a342d1a28f505da87bd4588134f5850185e0c16f938f585da82a0251eb17bd0f4685a341b6a16f505be4ddd62f7a09c30b6182df256eb1e4906ad85d6c11b6098b0fc58292c11960dcb062587b245c623231057887a224ceb1e49054a8e2842c261ec9171887b6c2c2a083d046882bc441313075861585da240eb1f6304b74fed618a609f297dac3004676a164115a083564177133b5860087ef42d321e99055c4d6d62d6a33550f468a6d66eaa33b105f5486d613161eca9f5ac9fc43d952eb58fde834cc13a60bd3155ac29cc17fa0a5705dd8785a596b173d0f5e4d2d61b8e22350be987892516b16bb0b6382312416b0dc305be4fcd615861632979ac262c17160a3b04ed8dd541a25333585dd8295a466b))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2beb86008265c2f2e1f970b5d87eec18f60abb050b85e1c180e164114c987f042c9126eb854a837c4182a3ecc9975c7924152a17651b408364c138a0c150422831c43d9120eb8ff8878a27ed708010f2487ffc1a620b310b9887cc4199217770b878223c2d1e0b8f050082d242e922dcb050785e741b4a168b0bde8f0ac12261edb06ed8262c3f16176b0b8d87e6c3cb60d5b041d828ec15960b7d0b418c6ac5b5629ab06874b6ae2fa62e2b12d5c22b473570bbb15c04a6ae2bea09ec98d5c5ef412661fff06a98210c18863f2b04568d4ac665616b30b1e859cc145a0d510b1889ca4542620909f95c25dc5816388b04568d4ac19a6332b8f7685f745c5633e106de4d4ae1a6615f3171582eec14ae3de11d148ba425c571fbd0f0b82e5c74570bfd0b198340c1465222b8b5d8285a78573bcb06898c0ac2f7a202d1399824ca605717bd04b182df41ab6098b04cd8eb2a779717bd0f6d8cf2e13160d5b10164f72e3f42164096e5c5ef42d163f4b05be8356c2eb6098b0fc587b6c3c7622b306894eb2e12660b730f39831b245970b631b794f32e3f7a0b870f0b82e5c6f162b4105fe82f4c2c653f4b8b418369441160d130f6d8276c1bb6098b05c587e2c1436171b0fcd828ec2e9609ab0ff58258c5495364b852485d9c2d760bfa9525c7ef445161e0f042685e443e5a338b15c082eec170e1e1705cb82ff46f171fbd14c98ad0419061e3299c5c24cc113a0d0f0b7a8c02c2d66082d06a8858c43ef60cfb0b5d82eec5e020a1705c3836645325228b867a8922a7917162305ac87eec6115248b8b5a87c3271170a95045282f126117178705dc4822e126616a31ff98258c466609130f6d8262c1436171b0fcd828ec2d6615f318058343c113a0cf50f8682ad43f461e0f042687cb45f9238c904164b02e152a1e9506ca8bc0a701717870fdd85e5a601716f505a9827b27fe7093305b9879cc12c609131f798276a67e7098b0f6d8bb4a7be71e910fe84b7ce19ea1f0c9af9c57cc2d6525f386898f0241bb61f610fc58352a7de70b8b06cd831b26de70ba30b5949bce3c7616b29d79c20042f7a23331a598244c3d1a168d0f6d82bd413160a8106ad85ed416f92f73840087c342e8230329db9c200419ea096311998244c3e1a1edb0ba08262c60660a1b1090485ce14761e3b04c587e2c17d61edb0bad8c9ce47a609129139c5d743d913c738f2482a5446fa17790bdc87e542d2a1f650bb187b24147a1ff3047a8234415a6176906e2897f25b671e8b0bc58262c3f161edb1e568344a43670beb0ff588ccc13161f8b06ad828ec1bb62b529159c244c126617a316014d2ce3d1620b30bc54e2ce405a16129459c33d416f930b38bda8f1624167098b0fc587b6c3c7629329399c5d6c76671f8b0f1d8b00a66670cf50b4648cce17d61feb04c587e2c14760ddb1499cdd541225313384008268c3d6a16130f868373416420d4d04a082a0244670b9105bc4f0ce3c920a6906684d0ce5702315105244e0ce12c60b6319e94c0ce100209130f6d8262c3d16171b054087884105933d39d6985aca47a717bd0f468d3d42d1935d385be8798c2d6539d384c587e2c1ab60a3b06ed8ed4a5da7096304894db4e6eaa3a3d05224eb4e2f7a0a3b0f1d8262c3f161edb0bad8b64249a709490fde85b8c1a7a16e9143e87ee47379375385be8798c12253b5384898ad4e2f7a093305b18258c2d66254105be4954e3db20b7c9ca9c79ac148929538fde8b14c1a65215384a48265c48a63e909b29c24e417f926538600836ec3ff60a490b2482fc45c812c53864982a4c1465245384a482e5c3f2e0bbb063d87f9c180e0dbd06748292277270a330b198340c12a5239390c985cba7b2708010bde824d47d260ade9cc9ce78c2d65299395a082ee2632738410b244864e11ea3e93854a85ad46c261f0d0b8587fac432225e29149c34cc3d6609dd144c4d24e17760b969249c25243f7a16fd0f7e85b3c2d16085d15c082eec1b761ffb052485924573a2a130fbd82bec2d761fbb05038205c5bda1e289709c21745dc13613847a8d78a4c27089d0be985872542709490b548aff2442716310f18887b414a22a009209c34cc54ba3e1119314c04e12920d330fbd82bec2d761fbb05038215c124e37bd0f144f78e1742164096f1c7f742d6535e39c718d5724bc7355d1cf1c2e8c1a2529e384a489ca414921ea915ce8db8e1a660afb104887eec3de635509171c20043ec6361d1cf482ed4648138e394da87c3251c70abb05038a80241c70c010fde87dec19f616bb05dd82aec142e0b8706dc82ee412b21e5905fe834e42c8131639978878c242c732310b5a822325cc708010f2485de412f20d110bdc4c98e57ba0a351efa8249c2da21fbb1dfe4e18e3c922e310bc482e2417621ec905788b3f416fe097f1baa4ce8e180209490fde834cc7a4617a906d487aa4137a1e3106058582c3ef608fb067d85aec13760bbb055d8211c168e0a17053d85a5c172e1fb9048285b442c822b4106198254c11060c8305104f48e4eba17e505dd87f1c104e0dbb0b5d826ec140e08fb102e4d88e3f7a0d330b7187acc5e8633c30baa87bcc137a173d0f68896642c6209bb0fbd8311c2d761fb905a387c5c737933c395ee85cf4638609bc96e1c2f9c7d02290292e1c279c498609bb0f5d4c70e1802260304ee85b74140e16bb0b3d87dec130e0a270b18878c47f060a349261c7b9c13ce16bb04dd87dec2c0e205c97a1c379457ba36ed14818bf743ef616bb050387b9c4c06289892a1c2ef47ada0dbc94a1c25241a660a73044a828d4488617e7040b826ec3f760827057d85f941b521e309221c2524177a0dbd0bd4834f443053f8385028bbb412a1378384a485b74177a0be7040b85aec3f760a07057d858c43c621ed11c984c60e12a60a3290c1cc20c3c513e83842b8795c2d760c7b0fbd82f9c1a0e3d809141c34cc1a2a09d31fde4d20e1a26091304d1880b2510709f10fe24c20e140e17e50b5d87f1a5e07377d04bb4dc0e10021e49058885c443ff1) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbbb0f038295c7bc2203706da8783c5cae32089d9bc2a5412ee2d371c9b8f4de2caa3cd6969bc2a543d120a5506c44e4de11960acb0b658262c3f16084b06ad8376c103630fa951bc58b4586e161104968283a586f092d05078c0dc177628378f538fd5a606f0985108d480de1292315706994bf5e130a34671ef349f5e3c2223d69debc78a417e2164099ebc20342c8123d784a48b5b474da3f570b248292417761e070ff38f7841b7a09a90674878a275af17f50ffa82ff43cea16409e6bc2a541aaa3755051d8abc45e0528d786de87b74771120d785dd8fd5e3c2e0b9711cb4dd5e17fa275784a4834cc142e1e170b5d82eec17ce1e07052b8f7841b7a31578f6e85b7447c21e28972bcdd5414760ba504c58266c10da0a6d04ae87a4c5c2134578bd182de248af16d905404e15e12660ab305db82a3c7d923eb517184de5e18023c2d1dcbc5b842fc2164099cbca8c4631923978fde8865c5c361e330bc687e343e86088305fe4865e729a1fbc9f4bc200414c20961054049a5e7d0e0ba316d94aa5e100208db14668292c14c209611e664925e3f7a0d3305e98274c412f0bfd0fc9829ca5e2f1e490b4f8283c166e1ec8958bc30043f7a09390f1c8b45e56b60bfc9a8bc7ef41ab20b591eb34a45e12920d330f148281c2c0e16bb04dd82f9c13ce0dbd0ff68302c2e792c178fb18a902682f1e490f6d8276c13160b8b0f65820ac41d12fe784b1833d4145927e786898244c17462a7a99f3ce39c146923e7847c828d27bcf1f2d17488d0cc4e5233511cad4a79e129208ad108d89ca468660bbb06dd87fec573a29e30fbd8f0747d212ce784a485fc41a2a3d709c73cb26c1a6528e78f8a8934c146a1ebd17b3ccc6c1a653767931e85c6a4ecf2a7b04894ed9e126616b3051d8cfcc75a53d679ae382ff25acf1fbd048187c0c17713967842c82a0252cf0c2d0416823d42c793e67841e823d42f993667860f85a7c157e36d29533c25241a6617a905f28c3a43d79346784a48bd1c3d5235fa9433c5efc60cf172d0f184819e77261fbc9fd3c30043e5a1fd105ba85a0413a12ba78505829ca674f09330b59880246c792da7842b8e86c2d760c0905fd82922634f163914204869e100217bd0499824d41a6a1f1f041f878fc580617cc9e53c285c3c2e0d170b5d82eec18f60bfb0f03821ec50b52f27974a8285a6e4f09d30b1949c9e625a17bc9d93c30042c822beb1ea348c9e123a0b9e9e93c247412fd2d2784008344c5b660ddb15b682a043f160b991ebe4b89e438e16d3102d4989e18020c0906d089f1c13ba33fa9e13c7e4c4e4209f29a13c7f747c752427855d821ec2d760c7b04c38265c528d2fc785398314c198927c78fe887dec15f616bb0fdd87b9c102e2cb49ae3c30042f7617870b20834e41b7121c784a4834cc3d6636bb05058302c146a1e27069382eec18f61ffb060b8592413521ebc9863c2eec418f0b870f0b8da1a5e8f31471ba3c28d44e8f0a270f1385aec17760a1717434f51e1576087b0b5d831ec130e2947868b8ebea628f0c0104a48d7ec14e2167104d4879c42d523047050b8345c2d760c7b0fbd82fec10f625869823c9c1c550e0bd314c34be1e1802099705cb87e5c2d760bbb063d82aec19f60c0712c3c59044aa21fd094c3cad04180228870b194fa1e4d0e09329743c2e1c6d0f0b971d7d49a1e2f163b331a594aa1e3f7a0bfd0fc98e21c4e4209f316fd8355a710f0c011443c265c3f2e16bb063d82aec180e27809383cf41c67f53b078b1985e5c660f1fbb0bc3836e27a0f0c010fde834cc141628070bbe8e1ec17760cfb0fe88d01c14920da10b2082aec2d760a9704cb8c60a680f0c071c7d831ec3f2d280786008b8ac4736319b05dd829242c820cfb06d087f4267f70d3305398295c5bf70bbb1fc04d7ee2c9225fb85fd8201c180e16bb0fdd831ec142e17870fcb8ebee3f7a2b411bc5858cc1b7208c305fe4d3ee3f260a230f194e3ee1a660a0b1fcd4c3ee64e60d12907dc344c1a9a340904ed4ddee14ea164093bdc33ec1a8e1e270fe882be4180a0a3496bdc792412662a7b048987b6c13161ecb051d87cec3d923cbb0b594e9ee6c121eda953dce0cc1265327b8f118de2244f70d330ff38295c47c21ebc923dc262c72a5387b8ffd87a5c172e16491ded828ca5f770d330b7187d1c192e0a570fab8581414e62dbb85718242a6b7709490f1387f9c146a1ee90f5e486ee1a661e27052b8def26d770949171588e6c1776164904d48856a79770a95048a8c4ea69770d3305398215c7fb60c56985dc2524132e0b970fcb85aec17760c7b055d8281c3dce1fe7060385924149209a9194d8b2d262770a3d0ff9484ee1b2630029f1dc244c3fe62b550f6d498ee12920a4905fd85aec140e16670bb3878a42d5a093d050e4a0ee127a0a1d0f3687af27fb716bb04dd82f9c13ce2cb49dedc79c412a52bdb852482fec2d7608c706e38d4226bb70949154085b9417761e070f1485fc414920bfb060385aec18f60dc70fcb824943c8a0a329a6dc592461b60a489c6dcb2742ce21e28986dc252455363f809fadc292440520d249badc2eec3c4e0a571b144ad6e2eb2164099adc300412921fc105388e5445079255b8bac8ec0272b70bbb06dd8ae7262b72b4106dc4856e1a661e270ff38295c146a38110f5e4a96e3ef620e30b5d8285c56812c5b840082d843d1a1ec1045c4a16e2c92329b05244816e104616329fcdcad042c652f9b8600825244f370da105f8878a42d521fd091cdc7ef417f60c070b5d831ec142e1f971d154c66e3f7a0abb043d85aec18f60997068b8e8aa553717f113f54ca6e1802094906048bfaa59371e0b0b9e4d26e454216b2924dc25241a6616490524835c414e21e290474833a4146a1ebd198dc7bcc17b9231b8fde82aec10f616bb063d8265c1a2e394d0b194846e115a30409f0dc5cb465392e1b85cb8b8ac3f8616329d0dc300412920857052b8795c2d760bbb063d82fec1b760d070b24829245fd716410ff889fae14e21e289df5c320c17f9) (ReplayFast.packedGroup 6 0xb3b0f1d85acc2ce60a73042b85aec132e16330f1987a4c4a621f7304ae85f4c697541418499834cc418e0bbb052b8a01414e616730b598fabc14755a4186998f8fc418e1fe505dd8295c500a0a730b398a9ecf7014c41849985ccc3e6608b30af982ccccc0269010b16981044c124040b020c22b419bd4041845687cb41a5e0a0f0b9f8237c16c6213f3f409ee0666de0a9506998909c418e0bbb052b8a01414e6091316bd82f6c1aa6084b0f7582d54e3020a33062983594183d718184cb85e5c2d761fbb1caf5fa0615865501106382eec791e17dd35408bc5c500a57012e405aa063d9609cb04c582e2c15b608bb3c4087fcab9030a3d304087e2c2db678810ff98fabc3e7578818bde8354c130616330be185ff470c160818bde8376c19761e131e5d8268c13060b7cab80c5ef41ab60b5b0bad8262c17161f8b056d87b6c11760dcb0f098bc5c13463cbb04c185f0aaa030a950442894347d5e0d5aac80cde3c15a569019e5782eec198e17c70f0b82e5c5bbe5e01860087ef42e6a1f3511ac8337acc030c010fde8c4fc2c6a1735045a878dc3fee1e2f047e950042c5a0d2d1308859442dbd5401854a834cc2dc634ff1c1f888fc54263e830ff2829cc13ba0bbd0bf3826ec2e3a1707043382c5c12ae1fa9184c829442dbe0a63163785ad43e0a3c031fda87a4c103e087106b282d547f5e22a915378ddd269ff1e49054a87cb42dbe0b6316378f1fc2d86377505ad85d6c17161f8b061d822ec1b961ec9048a828f47976356f04cb82e5c2d760bbb0f738f23c2e7a08ed0f6282b4a78ff353f1402891fa68ff17851a5a491fe3c920a9504998244c69662d7b10e787b6c1bb60bdb19188354c3be61ec904c587e2c10960c2b0b8d820ec3e760acb0f7582d5412ca20bf051a8c2fc413e08d11bc785da4145a0ad306768ebca617f0d150bb7482fe1a660a270f1385aec1776085705cb829cc14660c5313378207a6a7f0a9504998265417e62d7a989fcb0fc427f1fe51f1fc34cc4e8e0a3505f2829cc10ae24cf052b488fe7fbe383f051a4b0fe56be30c71e57490fe3ee22d369c1fc25241a660be50bd48fe227fbf0d3305138349c2d760c7b042b8305c14e609dd05de4b77e18021fbd06998a84c7d060a7304ee82f94177a0be70bf38205c2d7609bb0fdd85c1c12ae0afb0fd48f09c2c623929119a82ff41b420b390bc28ed7e17a60d2495afc58b45cbe09970bcb85aec3f760abb1cafc285c2f0e315f95a08a64c7cbf2b1706dc4b97e10021e491d4f82c042e020b110f8887cb43e6e0b6312cf8d5bc2fba3ccf10d74817e2f7a1edb04ed8262c1716171b06ad8346c105a0cf516cfc2df4134625a092cfc86bc17763c8f0bee830b42e36098b0f6d87e8c18253a9f854a8e47c793e1f0514674f27e158616330be9886bc17760de70b9e8f23a413f1e49054a824cc2e0a31411c508b5ec3db61ec90ef98262c19e208d1183a4e47e10021e49069989d1c435e0bbb06f38295c791e0a730bee82f94146a27ef0f80834c416621f3105008240416c6356f0b8e88c3a4fdf0a950f6282d8c53de0d1506e785cf42e0a17d31f9a8a53a53df0a951ab78cdbc2e7a08ed1d778262c6cdd3aef8400879242f7a1e8b0f65820ec3e7632310f6487fcc15a608430b8e8cfd42d1a0a81040d823c46de9336f854a879545c623eb504894d5be158637750b1982d6c1aa60b8b045d87fca5cdf33f505404d9be3db6397c9337c21c42e3a17889537c236c521a0a4b1e37c312c64612c6f854a879545c620dcb10e787e2c2eb637749fd7c33ac15d6098b05c582a6c1b36337c99d7c300414a239ae9ed7c7a4c18a617cf043883112735f277b0fe88796477b921af85c38d93a7d5f098b1757c7b6c6d5f1fa30f0949abe14721639168b4aabe14da32af8bc48fb741b353caf996e834ca595f2a1313944d2be129216e30f0387d1c192e1e29067187c543c09372f84a48781c3e8e1e290f8a87b4412093d2f84cb87e5c2d760c7b055d8281c180e285a9097c21ec7a520bfc9717ca96c10a21fd09317c7ef417fa2b410b1c8ec1a445f1e4105404f0be54b61fd09617c7ce4739e25529217c34cc3ffe1e7f1e538b69c4bf62b4105398292418123dcf15f587e4c3c653dcf8fde8f29c759e0dd305fe4e73e10021f391d648915a439f1ecb14c78262c13462adc9367c2d8c684d3acf9e538302456822beb0b194f33e17763c8e9667c281c3c0e24cf8b5d82eec7c9d28cf8400879242f7a0935069a85fdc16c609130f6d8262c3d96171b0f64828f42f99254f84008893c3c91294f98a089fc4471d214f86c28aa3a7c9f098704cb8d93e3c2e3afa9327ce36c12913a4f84a48994c3ce21e289127c2c443e220cb705b187f746ece0c2c9427c345459ce0a3505248c5443c4d378f8bde828f4627608d10421828b2471f08010bde8226419322abc92c7c97ec7e1e0a4894c7c5ef43d960dcb04c587e2c3db6175b1ba94ea3e3da20a4e9547c2a54142a17c49147c34542c493c8f84a4834cc3c0e1fe7052b878a474521ebc9047c5aec132d3f0f84a485fc472a23cca9387c2a541b460c5906b28b222461f0a950f828c43c521e168b1c87c97dc7c1d290f9e9b82a52621f168b12fb8b83a7c1f09851fb54b83e641e3c0f1c078dd5477ee3f6a9907c283c115a27d69e07c261468ce3de70b5a8783a701f17bd051d878ec13161f8b05f585d6c51661f0c9dfbc5ef4190a0cf71e0682df47442233316f9497de2ffa1739151b885dc6eee39770f96826143c1e09a30f5a8344c13b60ddb05c587e2c1b361feb0f86823d41a1e0a6d0f498d1826eef0a950b2a8dd5479ae0a3b05848262c12960beb14bb8e5de115a0a0e94bbc36d43ec21e8c90bbcbadc64ee0bbb05c38785c172e2a7784c28ebea64ef1e070ff38295c7bc20dbd04ae880dc3c1e09a30fda821b413362f3506cd49ede18021fbd06dd82e1c3d4e1e1705fe8e7b41846178d04068330c2c820c2104dc4bade18020c611e5b8283c102209e11e1685902796f3b371b6e836ec7212)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f2d33b88595412aa3755051d858ec3c76098b05c587e2c17d6091b0f6d87c6c2f16175b29f082df491e25d3124988c4cc121e6cb0a478c20043c920931069882cc43e620a0104808783c79ae0ba52f3859dc6cb6208010f2482a54ace20931069882cc43e620a0104808783c82e2098b209887ad4f2e21f053b685e5c63d1a1f0d0630823d41a1e0da5044e88c3a82e30a950f6d9d1c2bce30c11118783274d9a20d0eab38c5ef41266647120988262c3db6280506898244c12c60b6305be85d6c3f161e3b17d85d1c63e0a27e6aa38d54c42f796471854a9eec4af6209a30f5a87c14100221b336988c8249c625d310f868250415ea25f2abd8c243c500a21b32e585eec610020a950b928315443666d312e98924c412820a81057a87c343d6a090f20d8596c68fa21e0f04878a01443665cb10b929fac4ba6241b1b6e885d3afd6317bd0499904c413161edb0489884c412c60b6305be85d6c3f160aab0f1d85ee497c142b1b6988adb492615cb1ba589b2c62e9e09a536e85d2c63c9217bd0499974c48262098b0465833ac3db60d1304898258c16c60b7d0bad8236c3f160a4b06e5878ec18962e310b598c8c42f120b890bb98b3f417621ec8ae98dd4c4da633e870f518b6caea6332312498554c61b160c4b05c58292c3e3608db3718524c610021e8d185985a32c263085d12fd504c62f7a171b06ad9b8c6a7c20b7ca718d7f4456da1eb53c18598c62f7a1e8b06c58312c13160b8b05258246c3e3608db2ee85f0c6100217bd0f4685a343d6a09b52e68590c65b660ba324185e0c62f7a7f613c3082df2906309330bc589c9c69661f8b0f3189bcabfa317bd0f4687c3456da27270bc18d2ca8fa328050bde89f9c3db609db04c582e2c2e360d5b068d97746a7c22d9eb6e8c300412920c11042e94e84599e274712fd8909c68ce0a4905dd878a42dce1fe705f89d542dda3099d15a095e82eda317bd049982fac3fd6233304c587e2c1ab60a3b06ed8344c13460ba31ae95734615ea4cd0b668c5ad46e514cd1867a8f102e9a31fbd05038781c2d760bbb04c38785c5682299306dc82564743940d185dd836ec170e1e170b208ad045c3957519a33883ac1491475186008252490a20895051a827943c521ed11269827a43fa22e2f047c8b742eaa3249b0b205554644f61e28b2a8c20043c920a950fff82c042e020911068882c442e221f110b648235c3dae08370f1b85adc136e17b7053b87d243e0a5790b928cad049f41525184a48794414621ed10626878a413ca1edd0fd482ef42d9a0ccd043182db42ee9485184a4834cc14e6287d06f287c54675e1e28b7c8c78f4112a1ed3048555e46152a17bd058c99c44ed220d0b0585821546eaa0a3b0b1d878ec1b4a098b05c587e2c3d561f1b04ad85d6c130a41910f969cf843e6e791105be506463ffe70e1059b8a59c13c60b78bb48da2443c3a7a910bce82cdaf52317bd049982274196e254f047a90f842d6635e3051d878ec1b6a749184c587e2c3db6175b10168244ab1232a5b194e5a2461b4a168b04c28831c1776304121708368cebc16f118fde89edc3c460a830fc659c4618c25c112c888e1f41b760bbb052b8b0041b4a387d043d831ec1a2e2b411ee687cb485c21f373c88c268cebc159118bde8342c6eaa0a3b0b1d878ec1b4a098b05c587e2c12361f1b0bad8e1f42c22087b059b831ec1a2e2b411ee687cb4e7c22d9f0f9b570463c3a60111baa828ec3c76179d044e8262c3f160b37065b82fac2eb628f4b008def841266179d044e82cdc1b6a3c0910b987a8c4a9e16b2bdf0c5ef42f3a089d28f052f8687c216b2b9f0c9824a7c30963067a820b287c30a9504728d15c2f4634dca6f0ce93c2c9175e18f96898243e6e25a10f5a8246c41f649e184c5828ec6ea951e1859b832dccdc2091304b182df41ab6098b05f58bb42cdc317bd0f6d8376c13161f8b06ad87fac16fa16f50b4650b862f7a1f2d130487cdcf1c20ba3068987b6c6796205ebc70ca9ec40be2766b470c2eec1b767360b870c5e74a1c337971d368835c57017f618bde9dd842f061f8312885dd862f7a091311998376c2d1a1f8b05218ad4296c3203706de5cd8618020ce106f08590286c3168d0f4685e24171216c13ab0c3284150155618bde87b6cb4c23f50bcb0c7924152a17bd049982df43cc61f830f9c85cac3e56098b0fc5828ec2dd616b30fd28219416a95a61840087b6c1bb6098b0fc587a2c3e561f39045c827645fe94c6186d185e647321546186898244c1b463a20bc30c20041ab608db04c58292c2e560beb062587ce42d1a2c5b1fa653e862c6677a1add0878caaf43163321d0878ca8f431fa30f265ee863ce23bd6add0c7ef41a661ed306e98825aa7430dbb1b6e8831a87431fbd06998294c10a60bfd0b69829caab433dcd32d0ce1f4cb8145a18fdc89872f3431e49054a8356c2eb6098b0fc5833ac1b962e31158457a86152a0d33276087acc8b82169f055f834bc141e0b37046f87afc3e0a65c10b1687cb42e7e54212c9089a5c6e8e08010f2482a542f7a09650b728307c3f460d130f6d8276c17b6098b05c58212c3d960cab0b8d8356c13561eeb171887b2416aa161505b4825a42f722e6313878216416fa0a8104b1877d41459592186008252415862747051a836a4484e20c705dd85dec19f61fe7052b87f4454ce163304cb85e5c2d761fbb050b85e1c53260db905d08590413a2175913175508618020949069987f942eaa0895050587dbc3ec643c10561858cc132e0b970bcb85aec17761fbb06bd833ec42b6178705d487f4413a20ba106dc50f06152a3b6719b78244c17b6084b0f758bf32cb8330c7182051706115a09491d368fd5c17761e2706f387f9c7bc20dbd0bd4878f467cd4ec1b480858b4152a17bd0499834cc4c1208ad0f9685a7c157e0d2f050785cfc11be1ebf2d2082b0c828209630f719ad0416fa0c0304018909c418e718105dd878cc14ae0a730b398314c2d660c1f051d8359410e2247ab5a0c24cc1a660d5b0bad8262c3f16) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x29e6b7ecc24cc2e361f1b04c582e2c3db6163b370c56f6612ba1ebcb5ecda46411be4ed91baa828ec2c760d3b04c582e2c14960beb048d87c6c2f96171d0f2487c3417c61fe306a68793419521ec90be6835a410594ed98f24824cc2e3a44d906308223417d617eb04c582e2c3d96171b051d8346c1b36561937cc85acc3d920a3d10d351366b33278d9b46c939643dbd68d9844e8831c17761fe70f24824cceab216b305b18babc13161ecb0b8d8869c105a17dd051e835443d7a1ec92b8482574df321e9105cd8d0a412997559851d858ec13160b8b05f58246c3e361f0d2d74825743d7a17dd0be687f343dc66318a72cc792412663e933acc8262c1236099b0f6d9de643dc66f99342c85acc3fba21a70f8d8226c17161f8b04e58316c3d920af10f765a1663c92163b069d82e2c14961f1b0be58f99c3d916f9985d882d7410d977998f24824cc3c9a1e1305ae82d8c2d66163b069d82e2c1496085b0be5976663d920af1041e87bb2eb3309330b8d828ec2d661fdd10d3566663c920a950499859cc17467899044e87b7cac320d5d048d8346c1636098b05c587e2c3d961f9b057585fac1736088d0fd6821b41ae60a890f8482ec416aa1eed05b487b22f1330d33106389d1c599e242705dd833ec150e0a470fa38325c14ae0a732e8c8784c3db609db04c582e2c2e360d1b041698c661a9a0d510f4895c22ba3316630fb182dbc8ea2089522d0594662cc61e12a28cc34cc3fce0a57144e5a466115a70e0a48ccc104e2330bbb288cc7a9cbc3161199dcb8300282331789120282e22bc336f11141e5b866122622cb06895d8663eba1f72ab0cc2e8c1aba1e4ca30cc278410221640ad0cc262c15b56a198b2c82b948bd1721984f2878a2a433093306898a33c6de57c199e578ba42b8330be70ff385aec17760a070ffd9662288333e970f9c97fa41171681994a9896ac172d701984568924aa03317bd0fd185e6471657fe9845694382bfd3080105c485e2411420ac1054059fa610020a950bde957a43c6a09350f8f87a3417d6098b051d8dd543e0a093337748cb22abd34ee904179fba28bd30c39068a828d4144e1e270b5d82eec142e0b871e605fba6152a1f051ada5bba645962332a774c7ffc99d2088f042f82a543e0a4bf0ad74c5ad48f416ae98fd68ed442fd572e985e683734bde162e986ae8264c3ee57ce9854a821545a523754a674c792412661739381485e943f4a08650532830dc13ee1df705178227c3f3e165f05af8232411660b1904c28a014b9520a950bde85a2c1b4a786906088e1f42c9e0abb043d85aec18f60987068b85ad456821e8d05f585fac3fd6098b05c587e2c1ab609ab06ed919a42caa09131904880b28cd30a950bde909a416fa096304898355467ea7a28a134c7ef42ffa09a305fe8584c40ea16390b5c8366412f17869854a952a4f8620beb0ff58206c13161f8b042587a2c1bb616cb1c0c859541aaa0b890bc4906a412de080119fa821c4f4520a810bf78268c3de2161305cf8598c113a0c39068a89d1c599e20c7151482eec3e8e0d04a0d4c200417d617eb040d8262c1716084b0f4582eac135616cb05c485e2450920a810fa082b0448517ca99f7687b1ab9530c610b4583694c95254a9a8a48593ac95332310b3087a2c1b160c4b04c582e2c14961eab05f587b6c3e9617ab046d94ca413f24b290f868f3c4134620750b0952ca63d6a3a21152054ca62f7a096f0668994a43d6a0b7d04b1951c42c9a1612b294c5ef43e1a0cf505be8268c2c2608f506e682e7ccc62089d0f48825e4ae122747166783164545217eebd14c20042f7a1fff3e1882fac1036098b042587a2c2e361e5b06ad85b2c15020b7d05c487bc42e42163d17f3520a6dc12387cb814c20043c920a952764824c41a620b310f988335c2eee15f70ffb85c3c2d1e0b8f050082404c3920b09148782c64130a1f051d9b9db4418c23f6b0f5a87c342d160da51c878227411ea0d0eb0e4c25dc1a3209a504c283044a2914ec9ab649e622ed931e21040255b26152a524904aa8dd54c8620a3b0b1d878ec6462098b05c587e2c17d6091b0f6d87c6c2eb608010bde8c4cc16fa0cf504b187c342c2609b50b26976243c4253e0b7a4c2674cb814f4984a4834cc2f66168b042e8a54c132e0d9705cb87e5c2d7609bb05dd831ec15760a070f7d82b9c3c4e1fe706038926c2c922f87132785aa42ee151498b4582174a742274716678909cc51253f0bb24c300412921f8104488324410ee1e770b4582174ae115249840082a542f7a093331c485ad43e0a1fa33b688344c3e1a1edb04ed82c8413160b8b2ec487b2c18560cab06ad820ec14761f3b04d58250416822f010b59833d478e60b7cb9c4c30044d5e1fbcb1c4c2a5464621f0532185762610021f6115e682a02eb1316e30b02824142c720ce2bcc4ca014a411598986ce93782d31329890fbd52626132e0b970b5d82eec1576387d15c057a262d6a1e8d05f58206c1316084b0f4587b2c2d965108b544c25241a6616650f32828d2c51309490699829742cba1eb70b5782f7c19fe16ff0f5e82f9c3fce16bb05dd82aec70fa20c6b044c2e24ba121788bf84c300412920a490b248926cf74157098fe888444418d47098bde824cc17260d9305be85acc12c663098fee82d4c3fe57d09861c88a3aba1308010f24836c42f623bb0aa84c30444bf60c48a284c5dbc149e0c113484d4e84484e2ccf39f854426f4120b88b084c78a43e2a24d2bf04c598c16c67ef0b704c36ec666a45f0bb04c20043c921ef11798518264e620a80bd04c20043c92178905d88cfd477615209840085ef4c86260091baa828ec3c76098b0fc582fac2eb61e8d0b4687ad4136a0b7d04fa82a02c01308010bde9db443d1a168d0f5a826d4150209f505be8356c13161edb1c0c52fc643667c30b9f8c9d1ca7e30bbb0b7387f9c180209491b6e984c468ce0a49124d8ef5a8be30abb043d85aec18f60997068b9bb42a3e30997068b9c94283e36d312a385fbc6df22349aaf78c2a542f7a) (ReplayFast.packedGroup 6 0x16bf04df82cbc2c1e0cdf04c293594133a089d0f9f87ec4a48a50a506d290d9470fa0abb0f5d836ec2d7609bb05dd87dec160e0b270fd382f9c2e8e08970f038291c2f4e0a5737b2826f4d6ca52510fdc923941ba24f24a472c7ef414621ed1201283134fecb17750b8185b32decb0949069985b743dba0a730f1483254e6ca6b65bad287dba96cb08c306195cd96a4a21ed10fdc8d36286cb0c013ad287dbc81a23402a6b2d67e497720bbb1c3e83694418d79658fde834cc2f3a6ba5273287bf418e6098f04c2858441b4a6404a732c3004129274650620820a43f1e09850b0883694124620c71d3687e3417760cfb1ef087d3460cd746584a4834ccc0ca16650f32858bc3ebe09853282941961b4a3746b032dbe942c220da504c29a062df4b4bb913ab99e94f74957a58474878a2cf4b450506d28b2b2f74b611910cb92be2d74b0c010fde85cd43e6a0c0f054f858fc167e6d792cfc536962ca22610bad2c2a54126646a50bc48fe3411960ccb056587d941322098b05c587e2c1476082b0b7582aa416aa175d1ba851a96152a17bd0499836542fd22e3117468272c2f96098b05c58292c3db608bb069d87d8c14260da30bd182df4c61216b2b852c2df4a14b0d5b0bad8262c3f1608cb06e58cfc29e4b09490518859443c520d3d0f8a9d622b64b0801054a9a49410aa0d551baa828ec131608cb0f5582fac2f120ac10fa085b043d1a08130bbc5a496f04a2e310f658372c2f96098b0fc58292c3db6175b069d9e892ac4b0da53144598964eae2b412ad05e896125a2b5319b75a8961b3e4a25869699fa2e44b094905de8f7c417ce08170b5d87eec140e0afb2a12c58c43c620ad11c985e0961002092d1c9b886cc7cfa1e8ca812ddb14d38a7bc4a012c252415760dbb0b5d82eec3f4e1e070bd3933143c517bc5bce282ec410021e4904968e4dc43660b890b4693d1419ea3d2105408ebcc2cd20dcd20f85e7162f12092d1c9b5a716152a0be90bf48b8c47a421ecb04c582fac9e896ec58bbf8227452a576c5854a9b3142fd22e310f658372c13161f8b046582fac1336165b0bc585a6ca9896cc584968cfd2998b1edd06268c262a98b09330fff87ec4176a0d891bc682ab44b1970c585dd943161b760b870f0b8a64c5682738906dc53d16125a0af50b4655d169772387cb3a2c200416f208c104bc56d163d1673450bc552d16810a1612b9a2c262c3f1608cb06e59f812fa8b0a9522a2834b4bd124ce906aa8795470ad45458fdf87cbc14fe5245140285a2c908a0a070f0385aec17761f7b06dd8e1f42c620d510496886cce962168d06e6833d475e55245840087924152a0d551baa828ec3c760d3b04c587e2c149608cb0bc585f2c56614845b5c28a01417c2758504a4858c43c621f910f14821a43da23d59047751e1611de0dbf0fb18e7a2d70b0c01054a93a1417760dbb0b20858843e0a387d30c29d6163ef60afb0b5d87eec10ae081722429261612920d33044e8b5f2c30b205d0477824b448120bb51e8453a16152a097b067d831e43e0a42851820878c4113a095106df824a49109428586d28e1f410f60c7b068b8ad04ab42089d2242c36fce10a0a950bf49221654de5084b842ca334a10b092d10d98a3d2810b1edb06ed8262c3f161e8b0f6582b2ca21167058496823d44366168cad82dd82417116b05849699542960b1e3b069d8262c3f160a4b046585e2c2f966088a682c29341a5a65512674594162c221e9ea282c5844165d79058fdc85812b20b1e2d0bdf5a416180251050fde5c4163c5a1f36a882c7a64605161058f9f82d3cfc0b2e3119cb5781612920d330f0387f9c69820a5d0b2e82af2f40b7c0514818eaf48bf236e2b902c30043f7a1f8d1d6b85e32f80b3abd1c7e8a84c66a14c05868a89872e80b165106288a802c80b09231cd5830041b760b870f53836e42f1a1f8d04308ddeafff3094906999cfe414ba165d2dfc963e42d7a17d53cfc56fe6186a0bd53cfc82af2e7f343f905ea953e4698143f98fde913e495f217d506118788c6ead55f9868c82694149145f98f6e82ef2f3f371190ff3567e614ae74f8b4fcc30043f7a0aa704d38369c2d761fbb063d82aec142e08070fc385904149217a1193d836e2d5f3212f0b2052be6d4f24bb916008215c14ae16bb05dd82a9c3c2e55b8ba7ccb004cd7154f98503905e43c0d44f9a5dc96de2f1f3086106dc563e612920d33052e859742d5e0cff0b7f82efc3d7a0b2d05f387f9c2d760bbb055d8285ca6f15b79a4bc99ae44eae0bbb29bcc7a9cdb7163798689824cc8af22fb0aebccad4c69656d7985dd87a9ceaf3092304c6555e6177a1edd10a9515e62f7a091306898798c6a194979841a8b00410ae0a5720bcc5aec17760aa72f0c5b9e63f7a0d3305298214c5569667984a48781c3fce28d705de5a9e6165a2757335c92ee417761ea72adc5f1e61a661e330b198214c61d1747984a4834cc3c7a093d0539878a410a63c02a43cc2aec1b76087b18cd85aec17760c7b04cb8295c1a2e77a0abdcc34cc19161f0b05395eee62e3a0d1d0f9f5aee660ba0ccaa5dcc36ec72120bbb0f038295c406e3de0aedcc7a9469b56db98fde9bae464f655b9860087ef43f1a178d063a829d4937333d705fe5c6e62ea60bed0ff98316c3f160cbaaf5cd18e415bd6eb9a30c830029d7309490f0395542ad730bd318a659ae63c0e1fe7052b92d847bc16ab9aa5c83184e9722e310f658262c17d61611046f85c74111974b986088253aa973753905618261482722e310f658272c1796098b05c58212c3d56091b0f6d87d2c3e3616ab0fd191e843c26095d0fb18f0cc5cc61fcd06cc85f743d7a1fe705dd82e1c17717539854a9f8e482722e310bf487b2c2f96098b052587b6c1a765218a09cdb0e4129d7e398f248d3343f4620fb0689834a4f4721edaa31cc2614c4717a3984c587b2c2e361ec90fb18234410596239b5ec8253c1822085d361cc3004129253a1309889d1c599e0bbb05248592419f616e70ff38926c4f363b26bfecc22b4595e))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6f2d1001828eaa15b0c01152e92ed4b16a16d135da5bcb63c920a950499904b4b25a16950f0a85acc2f46792d329687b243d96098b05a587aac3db617910509857e416f1652d85d885d7410d9792d9c388366ab25b0a95389687d9442e1712d8f2487b2440061ecaa096c7924152a093306a482bc42c2a782d05aa833ac15d616eb04c582e2c3f161f9b0ba5878ac13560acb0f7685e4413120c3d04388aca42d65782d854a824cc11ca16b30bb1830f43dda71b90fcd8316c14b6098b0fc58212c17d61edb0fd5832ec16561f0d39668284aa79b0d2d226c58f36a7ea0c6104c283004f59a0bf70b1782a7c12be1f5f0f4f934141b4a0d9f35448289c3c4e09270b5d82eec3f760abb050b82e1c15f66bf52e065eb36959a78cd20868337a959b410d0b075cb363c9217bd04998378c2ee616790ffc85acc4d3a0d690ff98310c3fb178cdb6069a234821a08010f2482a543e7e173f0b9c878b4a71a738d24a6821546eaa0a3b0b1d834ec13160b8b05258232c14561f1b042d830ec2f96504d1be69553612820d4104c482bc43d920b5d134c5253610021e49054a9a454dfb21edb04ed8376c13160b8b0fc587b2c18561f9b041d8346c1b361fdb0565941346f9a094106a085d0413120af10f6482d74682e0b4d2c26c59b419ca0b6504d185e4aa09b08010f2482a5412421e2105908262417621ec9041e85da41bda0a2d048a8258c11a5738d84f897632a71b0a9506aa8b8c47d6a6914aec6c20043c924e8d1baa9a4543db60ddb04c587e2c3d960acb04c487ec4176208711be687b241a4226eaa746c20043c920a3b0b1d878ec1a76098b05c587e2c149608cb0fb5859ac2f9609890fd882ec410e237cd0f64836141a42306cac46c34b499d1688da08685afc137e0b2f06d283004b21a16812c5a8300417420ad13386c2524b122430d0b5d8281c142e1e292e068594462c5430d8fbd85a1c130e1e31055c836e42ca2162304118ac043eb1590d86008e924b16a589134da92ed42c81410d991887a2c2f160c4b04c587e2c14961edb0f1d8236c84195a0d8f58821c42e3e0d5905625483618727c0cb106c2e84b819420d8496975e2f81b0d150f12570361b4a315ab606c300412920d33052e859742d5e0cff0b7f822fc137a0be70ff38205c2d760bbb0fdd934141b4a0abb050b82e1c15f60bbf18ad9afd62c621e3105d08e122a7eb0c0104a4834cc85ea6775052e859743cba1f0f0b5782f7c117e167f04de94914b68a6a753b3a82f9c2fce28f50b5d826ec1a5a0abb043382efce6ea16210f7a85904151a0c51055a8333285eb0c0105fb858bc153e1e9f0bcf9a894b68a524504c29cdd42c420da535448289c124e16bb0fdd82aec15f616411c3e831443c616775b1ba85afc1afe6a753b3a824b451e9737584009a49415016375bb4a82614e2ea65750587832bc2efe09df33da595d6dcea0800a2bac34cc2dba16f304665a5d6108e0b473c825c5d6137e0cdf04009bed42c1e0b0f373ad6d14f8ea0a80bb3ac2fac1036098b042587b2c2d967e04b53ac2a54719a2a6eb93ac2ff412723b5eb13ac2d642ca60ac4be3ac24b443664f44b63ac7ef42efa08c30fac835141865447584c582e2c119609cb3f02521d63f7a2b4118ad8a64c184a09391df5830cadf6b67b505979f514a48a5bb4b3dad4914dc6a7d452ddac2934a0496bb5b4da85902976b0c510f1887dec11f60cfb0b5d826ec17760ba7050b8219c162e0b8706269a4d4532569b584a487ef415761ebb06dd821ec2d7609bb05dd831ec3ef609870fe38289c132e0b7b1a018345c3c6209d1252a8ad04532616510574859cc1b720a350bf28351496ca2b00ac5ac30043f7a16312c4887dec11f60cfb0b5d826ec17760abb05d38285c104e0867058b82e1c189a2b4114c9836e4d26a1641069c82ff416b22d67054182b34119a16510b6e85f9460256935860085b8c18a224d1061083334159a16dd06315b8d610020c010f9f92454b68a0da50540858843de269150b9f9b354952a0c4d38ea87dbc3ec60a130b5196f542c82387d0628858c4543a1f7b047d833ec2dba1edd0b5d826ec17763013050b8219c162e0b871b688a64ab7ab0949054a82aec1b7616bb05dd87dec3c0e0a310b28878a42f46086916188262c11960b890bf48a4348d4971d584a493d5470fa0be1055d87aec1b7616bb04dd82eec3ef60b07059387e9c17ce17470f038291c146216510f1487c54e6c96cd584a49b5543da24f551c3e8374417c20abb06dd85aec17761f7b059387e9c3c0e17a71660923929eab0d331d2496244680625c316e182eec6c460dbb05c38785c14e6241317da8225467456d55860087dbc3ec60a130b519de54749217a3252a8590418a21e310fbd823ec19f616bb04dd82eec174e0a17043382e1c189a2993061082b3294ab09490499834cc15761ebb06dd85aec13760bbb0fbd8289c16f61e3104e887a4410d216e9057489664723a0a3504ae829cc12ca26991af95de5612921fbd06998e1f41ba20be1055d87aec1b76087b0b5d826ec17760c7b059387e9c132e0b7b0bd38295c1a2e09d106268ad042dd20ae905668e4742eea088305398274c186576958f2096c94bc2a1f3f0b9f94914922a6914a54ac2e9c2f4e16bb05dd87dec1b76387d0b185b256130a0da52ad08ad043c2e0d1705dd831ec6082087b1c3e5c2561aaa3755051d878ec13161f8b046585cac2f164418ab8ac248c1b4a1632a38ac20d45802698905185ac5610c2178ca58ac285c17f97315869987ecc2c226818a18ac78b4c86227e70f6d8376c13161f8b328ac7b2c15961f2b171891062d22b1e2d13f3524563db60ddb04c587e2c3d960acb3f025785612920d330b459605414ba165d0f5b87c3c2d5e0bdf067f85bfc117e09bd0bce82f9c3fce16bb05dd82aec142e1ea7308c9e056432e55b8ac0ac300412925de50fc08210411220c910514821dc3cee173733f282614146167e58fbd833ec15f616bb05dd87eec142e085705cb8205c1b4a234caef2de5943d3e) (ReplayFast.packedGroup 6 0x16b8b021c34ccc70667830f128274c14e61ee51c4488532cf070d330baa85c54162a0a7306848314c516a15fab1c1c34942c4a1fd3041985d542d727ca904625560ed60a0c0104a49c20cb8060c410520824c411620cb10efb8263c3f1e168b054a87c14f506085d242e835daf507098506d2954241aee092d32be8c8c4a079428385d283122f9070a9504429f4f2d9071f7b067d82bec2d760bbb0fdd8285c10ae0b97040b8950ae1070c0104a487e0410820891064885a4414521629066b830dc10ee1e77238a82614152a0a310fbd823ec19f616bb04dd82eec142e086705c387c14ec0617d731019040c1b4a20c7044e99c14156d410386d29d92415ae3231049688882ec0762030fde8ad04b81a0da505dc858e417fa0a8316b382b32c4070c610608940f415ad5c03854a87c14e0061f9f0b459a00cce0a167f044e9200ad0075fbd2401c2614ac497003acfe85e94145e089f0b2f82d7cd7fa47fd0b2785a2c90ba5744a3fec2c24e6c276dd25dc5aff6a7fa083534fe8b002a7fb5dfd0b279db74134a2fd6aefec300490ba4bb92cfc89d5c17760b8704c29a1f2b3fb168b377e5a7f6129208570f2b8e9242d760c7b0fbd8341ca8496efd84a4834ccdf7a0c612fde90bf42cca1e650b1782a7c12be1f5f2d1e58bf6c1fa17bca17ec30043f7a797d0b9a822d43fee163f059f93694b3f2335105dd824b43ff60b973fbe583f656da42b1373e5fdf6129209850b18878c43ca2657d19188353c134a55f9139487da43c520a071f2885aec522e1fc70fd3828cc8aea0b450bf2595f67d0e17a316d95e5f62f7a667d0b4782614125a21b306d28924c64625d31373ec312c69660a4b04b18e832ccfb527d0b37967e417760b8704c2836946769527da63e8261484fb2b8105dd82e5c1b4a2952a63ed2ee4b3f2275705dd82e1c130a0c01343edc894cfba1edd06288cd442c82620d0b1857ef690ba68dcb7ded2ef42eee15f70ffb85a3c171e6bbd242e96372d77b098526b252ef68c7a0b09309e82174db7a7cbd0fd793b72db7b09490b1f82cfc9b4a59f919a882e94125a21b3338282eec2d1a09df0ffd833d4577a09850608957e4d67a1e311f4187fc42ede1e510f148de0c437a29430baa88462f97b092d10d999c142d1a0cf5359e82614d17a0ba52c5ec3044492568bd86088fa0c570261dd05dd836f4177a0dbb05cb85b74ce7a0ba514a959cf61a667a050539878f419dd6b3d8bde87d8c79423af32498882746ea97d3d8bde824b4436642b10b469e1845165653db9b08a16a8a7b099705cb85aec17760abb0ff39cd84aaf1613d84a4834cc2cca1e650b1782a7c12be1f5f042e968f28c7b523d281e8793ab47b098506d2828d468fa5064a91ed5774f87a485d236e5f0f62f7a603d1baa828ec3c76098b0fc582fac2f16175b049685a34926228b2a81ed6c949bb9603d84c29ef72807b17bd04998368c2ef238f10b018d222afbb09e5057c59f763c6224c939125ef76125a21b30b46833d475e60dcd05e69d2c42d9e09cf0627935929bbb08012cee85ef2abbb08010bde8353cb64a59dd8496886ccf8ea5d31266885a32c3bb0be7040b85aec3f760afb2b3653b762cde6904bb6ec21742c9d56ddb2a8834b43e6d46ddb382822743e9d5add8b28878c43ef608fb0b5d826ec174e1727043383134a9b94cdd8fde9fd94199954dd8fde87b742ca27f65184c5637610ba0976b46ec3184d60a085d044e85b3c1a9e09cf04678313c12ee0d770f278593cd0ba1f4f05269d974130a0c790496886cc11ea1f0d055a82ed4f2ba2b6d0f308b49c76e62f1cbcaec200418025d8906d2962d42c421e2125da8590473d240250fb18ea3aecbb0a950bde85c2c6eaa163b0f1d824ec17161f8b042587c6c2eb61e1b0426826141b4a58b504968d84c1aa253e113a856176192a1e28b42ed62342e9d485d8f24824cc1612651d0bd287e9410ca0a650feb827dc3bee082f051787c7c113e1f9f052f8597c1abe0b5f0b4f82274173e092d047a99a7418c232310f4585e2c130a4d0506d28262c3f16099f05f58586cb16a1f0d0426835441b6a5470b34ed29b42d1a099f05f585fac3fd6098b05c587e2c3d160bab050d826ac1bb6084d04c29f47412de0da5061c9cc7470fa0abb043d85aec18f61f7b04c38345c568216b906cc890a412f21e9106d1828c41aa24130b98ed62d4b1221ed125da99c32fa3b0801054a87d8c426233c906aa8b9baca3b08010bde98fb419021719044c832642dae0b770fbb830bc3c5e0aaf06d782ebc10de0c6f2d0e834baf43b252904bc56876125a0a95049982274115e2393047a826141b4a0a4d3bf6831842d1a0beb0ff58206c4666098b0fc58212c16c61ecb051d85bac2d9616b304728e18aefdb58b52c4883544a15a0dcf0fb185fe473d217ab1d988dd52c7db17bd0499907b42cfa0b230b9182edc151e0abf044e825fc125a16130f6d9245413161e8b1918507b69dda0c7732a89bbb6125a0b36a776c5ef41266726d0f3e82c4c2e261f1304498363c2f1e0a6f0baf834fc15fe17ff0f5f8227416fe456d0630859841ac232310f458362c130a0da504c582e2c17d6099b042d824b411ea09ed0f8685bb415e21f090b5a85f747a420c6d063f824a412ba58912c5a826f4976a0be70b5d969b28adb08012da29f9b415021ef10f7a827b43f364475042d5f9b63f620bb505368aabc77e2099aab36c58c43c62466d862885944b4db0c0114718252294db0a4d25125c9b610021e4904ce82274c75a08810498834c416621f310bbb857dc3fee170f0b4782e3c14020b4905078a43c1a1e4fad04968ecda9f5b0c6104c2824b411ea21b30f86836d45b956bad8fd88cabce75b1fb105da821b2c75b08010bde98f342c6a1e35049a834d4166a080f04978327c1bbe0c3f049f858041a020c7d046f87b7ced5a2e313d5687b2aed5b6aad36568dd5414767aad84c582fac46e16aad8f2482a3417d6081b04c58212c3d9616cb208c5b2b618c2176104c283694a79a0adf2c48942b416de)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x43430fb485dc4109168f38fff96e4cce0a16ef0f3f8d00c2d3a30c6afb9c7ffc199e410d3cd95ddce3f7a0d330fbd823ec19f616bb04dd82eec142e0827043382c5c2d2e0b8705cb8ad0453260c3306a28320c15e6250335395a5ce3ffe0c61223996e4c2ddd61738b198925c3c657e73842b8795c2d760c7b05138341ca3660a34a339c7ffc18a60871048f5a9ce2dc609530631835b412da09cca139c7dec15f616bb0fdd8215c124e5473abdc828d2c8e77095054a511ce3ffe0c111c3e8333c15761ebb06dd85aec13760bbb051385d1c3c0e0a47052b946ccb76617253cd956ecedb661fb93cd99cece152a1fff06528247caf725db395149774adb670a950fff9e6cc194a091f2bdc9a862f367092d10d9974c4fe6549b3865c87de42c0951b384a48586410321e28bf59c33ec3c0e0a57242853ace1b72738905dc55ace2ce616b2b359c2c64ea66162d0f969954499d24dd30b6f829fc3c1e1f2f06cf821fc177e099f045b85a2c1b4a0a95239987c14436660b33699542cec5fa7c82b059d74c4c1867f33840085ef42d1a1e8d26ee833d42d8270a4a399c2a5418aa165510d982614dba2685d306185a3419ea72e91d795b4ce2e9e098536e85d4ceaba64dd32b6e962342dbe0a7f0f0787cbc1b3e087f05df8267c116e16a5054a826142d165fd337a49970410ba089d342e908cc143e0ca50f829c9b28467280531d682a542caa603305dd833ec3c0e1e270ff38295c2c623b1924c2835448f09603386dd82e1c3c2e315eafe9c2a5418c20c111c3e9a17415760dbb3ea285aec17760c5505f38781c14ae49853382836fabba70d151a6c5b74e2c420a80a6e9c235cb11a090eaae9c300412920a9505269560c2e4a0c550b2a9ac14dca60c410520824c411620cb10558820a418521df704c787e3c130a50d3054a85a2cd9a60d7706529334c3ded6cd3842e9542299a7715305dd8789c14ae43533fa98588c16b262753e5482ee2a1a70c6106089794c1aed7f538fde82ff4142e16170b5d826ec2d8e0bc739a982494146a1ee5175a5cd4e1a6617550b8a8bf1a86a70d33049c82f4c10460d2506e385aec130e09970b5c830cc18a60d451b145c54e3f7a09c70be38785cc4ea7274af29c24b4bf456e5384a492e4c2f4a0a370afb858bc153e095f0faf82f24c8a60c610b458e1f4157616bb05139aa24150a5b9306b75914e1802168b04c29aa24144e1e27049385aec17761fbb055d835ec142e0b87057d8eaf42c6209d105d08c56ab727092d10d99264a97271fbd06999da4c2dfa1efd0439821dc2d1e165f38c9826144926092d10d9995f4646246a2a4c9cccccd6797193863085a2c70fa0dbb05dd99c141afe089d333c5da4e3f7a0d332989827f42bfa17b30f3b82e3c16be168b25898273c130a789306308e1f4157616bb04cb99c14dd897893ad8982274e186177ea449c2004180277130b20858843c720a81069287ec4487d7713840087904b41a0a810f788b4dab62729531a498ae029627085d229e8a54aa627168b04a482a541a664813052e859743d6e170f0b5787e7c17be17c904de82f9c3fce08170b5d82eec3f760abb06bd8285c3ff60b87057d9084c119e0ca50f0f8ad04130a387d1a8b82ee28427736104c2858c4757a092d04e882bbc444241431171957e4193a167ea409c300412920d333eb182c24e9c6084104488324415221691066b830dc3d020dc904c28304414621f7b047d833ec15f616bb04dd82eec3f760b470f738215c2e4e08670ffd8205cf5c655f906de828242e7a38e7055b824b42c16657d048288b8c2fad7ae38699832741b3a0ab7266e85b7414e617150496995f445c634d90beb5d38e96c6085d2cfc92ee417761ffb05cb9ad8c10020c010fde85cd4116a1ff7044f93694182233510496886cccafa7f7d31b15ad8ee6c22fd6a5b1c30043f7a1e99170958d8e3d1a4f451c7a5f58ef8c609770b278313c1a9e0ad70496886cc92c60c61236e95d1292c7426304c29bd24cc4a589125da96b74113a657d2d3687d3c2d7608f5117187dec3e1a0a4f055a87b44804a3abca131c2614b1697c63854a82294194a098534d19368cb3f20bbb05c385f1cdf461ff7044f8207c606a092d063097e8e436646a2b7d1c24b418021fbd3312826642eee0a2f19da886cc18c267050b46832bc19ea17d3359e94834179d4da38600825243f020841044883244d9060a30b4d1dba8c19ae0c370496886cc113a0ab730618ebd2dd47089d2d5185bdc2fde70c30b0f51a8e9bba0bb50f4656a8e133a089d34119408cc1460b15245182f8470fa45c3055d87aec3dba16bb04dd82f9c13ce38e704de5228eb1224bb52d6e9170ac147094929919ec8c70fa0abb06dd85aec17760a270f038f0a2f64709492c4892ed4b5ba7cc30f1454c8e129209c93291962d4b1221f6925da9ff0c761246c2b291c34cc17c2387d055d87aec1b7616bb04dd82eec3ef60b0704c38289c164e1fa705f38265c178e08970bab8295c146a1ee505729350ce5860a730518834f43da21fbd0b718274c12160b250ba182b8ad047089f181a9870c13bd50238bbb828bce1860caebfe1c25248b867cc320e1878a419d21f692c5a8e1f415760dbb0b5d82eec3ef60b0704c38289c164e1fa705f38265c723a4d43051a5170e18021755058a8beb415c258b505d099c32c3870c6133825070e12927cc30f1491b0c2d760a27051a87b94e58546c3855d8221c10ae5a6d1c3e8f6a2e5871f7b0b438261c132e40c2be61c281c3c0e16bb05dd85a1c130e0a2704cb836ec3c2e0a351c3e90d0ae187092d33829830ecafa3230a061c300447220d330f5d836ec10f609bb05dd831ec190e0a57068b829cc1a7a09e906e890d0e861a299315a09b1d456014d438600834cc828616410f5d836ec13760bbb0efd8295c1a125e4305395050e18020da110a85790e180209490b71833a43ed216310f50859043d760dbb043d826ec17760c7b0ba38225c2eae1e07052385e9c1a2e736515a08274c1866090b06a282b8c1272) (ReplayFast.packedGroup 6 0x1fa30fb2888cabc770801054a82ec416ba0989049082a042e827c3b2c268a5f2947709490f14824a498825ea0a11dc2bc413117c3b840085d0412820b4ca61dc2a5418aa16550f4a85e54b075783b84569bd6ab0770a950499834ccb3b6169f055f9b25493b61f2d04c296eac3d26173f05a79a454194a1edb04ed8307c13160b8b2d4d8314c1476173b1c3e980cc17760a570539857cc500616b2acedc22b4130a50e0a4edc2a542d3e0abf364a858b43e5a09852dd585cfc169e6915065287b6c183e098b2d4d828ec70fa603305dd8295ce9b60a330bcb8f22c70c174db8499834cc1aa617d304e987cfc14e626cf2b595c36e1a7e1ebf04569bd6c3eaa16d52d1e5bd6e130a1611248c5dd6e2f7a09330fff85834ebd60b130b8987c4c11260cb3063b859dc1b1e178f053785d7c1a7e0aff0bff857fc1632098524ad5a56e3e5a59f8a4adc2a54e1361725062a859549f360c610b459d16c99360a951918832943d160b1f10638b33c4e8e098b32e082eec3db6162d052387d1ce935745b842e87b3c64620a89064487a2c1b16098b05c5822741336085b05bf829b43c1a09eca7cdd166ccf36085d0f6759e6e113a0b7f0496823d41002168d05f585fac13160b8b0f4587e6c1b3609ed044487bc471ea0a6ca2cdc2a542d164c9b065282c7cb536387d106399704599e274705dd858b43e5a0a470fa3831fc9436749aad4dc2aec1b76087b0b5d82eec18f60997052b8345c56826172a64dd6eac3d9d749b8489884c42cc60def151483454146a3f1d04825c26e500a168b358d5826e13421640a04dc7cb497727a04af8dc252419f61e070f138dcbc3c521ed10f8a88f9c3fa16b1b86d29c6ac3d9e6e1b06308c8c4e8361e8b0b1687cb413160c7f0f6d9786ca18a0bbb063c87e8c148e1f470b0987ee42cc64c04af0dcb05c1bdd6e1bb3f59506c1bde741b0b1687cb418fe1f6315209286e10021edb06ed8262c3f161e8b0ff587a349e8a2f54ba0dd9474cb81541ba86282eec90360c7f069687e8ce035481b8f968d00ae0370a95200d83554bd11401b84008344c781232c90f6d826d415ea25d0b3f5ce1f415760dbb043d85aec17760c7b22b68265c14ae0d1705bf8ad04113a4fa0baf5c2a542f7a09330fff93aac1a460b230b918228c15660bb70fdb82a3c3d1e17af0f2f828fc11fe0bff043e829f43dfe0b190f82969ac599a1eef3bb583184e9d60acf3fb58c8c2e9d77bab16008215c14ae1e57152e85aec17760c7b065e82fec1a0e5db8bfb5c7a2c13161edb04968584aeed70a952ab585c942caa17951f648276c17161e2b04d59d5ac159e0aa506529b5ae12f26745052c5d5ae2d165baaaab5c20042d167bab0567824b42c261edb06ed8262c3f161e8b0f6582b2c3fd62e3121b05d9ae3db60ddb04c587e2c3d166514ad35c2a5413f26bab068582e542caa0d55203583694b7560acf28359e1ac130a66253ea25e1ae2c5a16130f6d8262c67ea24cca835d94742c5a4b44a035c3184f7560acf19188f284130a0da50b1698fb4cb817bab85d296eae130a71aab5d5cfb243db609db04c582e2c135665aabed5c2a543d2a0aa5045282fe467921fd8b2d5c2614835623b10567826942d1671ab842e83044cc165148a0d5c2a543d2a179533a2893329d571fff3359827fc3bfe09b706db8223c191e09af042f8317c3fbe1f7f140282614d2e644aaa655c30043f7a0b5906ac9abe2895742cb06d29c2aab157094905248d19caf4970ab8b9c91caca36640aba7658781afe570ceb0b758262c3f161e8b0f6582b2cc111472bbce582934125a1fff2a95934ac2dde50c505dd8789c14ae57b916ae534ae444232312dc9554ae3ffe0ccf35158342caf720a5705dd943142dde21b32dc9884c43ec61edb04c58286c109a2f73047a879fc2d3a2da6b515c200418020949069987ffccc16169d0f3f886cc11ea67050f86836d4176a5d890b10834843c4245cb0b779431417760cfb0f0387c1c3c4e0a57051a822543e2a0a730f14859441bba1fd10fd48281414e21641055d821ec2d760c7b04c38345cb81945cb91109622af3971fff0bdf928941a5a643119188333c436676cb2f65d5ee414ae4ecb85dd980caed9709490fff85ad43e1a08f50f3f85a74b47a2ccf1a3396174485d42cb84a487ffc2daa1ed504ea85d54ee9617bf2512834b4c8623231066785ad443661f0d047a879fc2d3a2ccf12fd95d42ee970a95052691e2c2caa09490fff85ce4125a21b33aa585bbc9c961e5104f29d34466ba3c2ebaa5c7ffcb72622210fb1884c464621edb06678262ccc160a1b0b4e821343cfe08f517b95392e10020d330fff9431417761e07052387d1c3c4e0de7052b87d5c3f7273b306679982c2d3a1e7f3382823d43e1a0ab506da82ed4bb121621069087884c11639e90b31824146e5e1ed105f282cf45bb9478b840087ffcbee60b093605858b4436650b3330585a743cfe6705047a87c34156a0db505da976242c420d210f10831e4cafa588b0b779c314180209490b718781c148e1f470bd38319c2e2e1fb906269922c2ca217a905f29342c3d9a1641063182aec6d2a2d66b245c25243c521ed12ee95622e152a22e339f985c2c172a39fcb045c354c10660c790fff995f4e7e616ef298582aec10f616bb063d8261c1a2e0c392e0654c2e1802164106289afcc17761e072685c25242dc60cfb0bd38319c2e2e1fd1062687b443c5217a905f287aa43d9a0c6316b385d641b0e250905105982e1802094912138b33c4bf634670524878a417e21f690b2083144ae116c0bb479957cc1aa608010fff824b4436662fd32be917cc2d3a08330f3f823d43e1a0db505da976241a4273f30b778d00cf7e70bbb2df9c36ecd7e70b870f0b93acae7e717bd0fb18f03445c60b7d1baa8590c2c760b8b066d557ceb12261f322f9c909c418e25fb0b248292417760cfb15ce587ce180209493bb982e743c621631062885944b4da16bb0b7d82fec2d0e098704cb90c341742164106dd821ec17760c7b0f038345c3c52))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e35049a834d4166a16370f8f8327c107e1e3f23139429c129e171d3af3829cc3da61e3d0b19828cc3d7a0ac30f4982574d5d21f0cbaf3c2a542ce61f2d04c28e1f415be75591baa87c14f1b151e7a0f39929c9a8d41e7bc7385e948c4e50a70b279db9e2e3a64a72d4359b9e18020d333273829cc8a320853066e9f1e4e8f20a330b1185fb42eda1f6d0ba68208416e964e78f698816c8b4d78e7b45382b0c5682162304118285c2c2e0917068b85aec13761fbb063d82c9c1ace0ca70fb38259c10f667a7054a834cc3e5a09851c3e9dd6cd5123ca727d385ab4a0ce0a730b3985c74159e174f2433914242e0a1f631c508d1843c920949069982bcc19e60a350f5e8d6ec3fca17dd0f1487b1412521ec90468899041266171b041d828ec3e762fe7056985acc6eaa1ff2a433d011c1a2a3e3ea833c30043da61e3d040e828743f420c0ca7d3c25241a6616e32dd359e9e2ebe50a7245396a1ab74f45a705399b9e48a320cdd0519824f4e8f217ed0f148298c2eda7eb305288fe9a8b4f1ed30f1e828cc3d7a5b470f368a0ec103a160906065fa9e180209490458832c41052080f0f4785e3c2c1e7251050b85aec17f6428306bb85c74d14e0ac30f969374a994f44a7046d5d29e3c2e0b972c535929e158668a6a253c292c78de50a4ac53cad04d14f17d30b195229e2e3a1eceb853c5c74159d50a79b6e9a31ac14f387d153b5029e3f2a6ab8bf93cf49c157d5f278600824f43fe24283060e83704c13547278642830e4bba60b470ba385aec137609870b0b929ec1b715d27858c8c5f4c2314d27858c9e0eaea4f34c105038781c1a0e16bb05dd831ec132e1e170f2b93e82c24f317d22a39846417761ea70f0b8865ce409562786dd97a1acc4f33352313c2aec10f616bb063d947c2944f08010bde82a8413b20c8d0f0182df2b84f08010f908e4b2984f0dc70b5d8261c2d71642785618ddd418660d5b046d8265c1b2e098b052585aec137608cb062582aec1b8e1ec7244959f1eaa8e4f490b45828ccb832099706cb82e5c3f2e16bb04dd82eec18f60abb050382b9c3c4e0c073f845e71e1576087b0b5d831ec130e0d173b635871e180617c2a0e3c25243fd20a190f145bb1e142e17873f435db1e3f7a31a71ffe82ee28d8f17bd0ffe8300c2ef16ac78bde8300c10060a44a963c30043f1a178d04108f72ab98f0c0106d39a7e418f61fc10fc382ee2898f0a952e4382d52b18f0c8528625a31ede8e3ca715a05c31e3ffe15ff1e5085bba818f17bd049987c8c10996f4796d38f29c7a5e4fa0aba3c23d4111967478fb19a41a8e8f168b2d1e5ed1e3ec636aeada3c25243c0e1fe732a35cd1e19ba08bd10dd85d5413d17d47860882614ae116d47b08487af29a8f0bb7063b99542aa8f1f2d34a35951e55921ebca2a3c781c3fce0a5724c25a51e130a168b213e5c51e3f1a178d06dc82ee410c20c210b205b91e12920b970fcb8854c17760c7b0ff38301c63256a478fde82aec10f6231b0b5d831ec154e0d1710cb87e342f1a0c750fa182ff2888f0d59048485902b08f0a950ffc82d542cf24306a823c262c4d596047848e87d3a808f09490f038291c3e8e1e270b7387f9c192e28e70f145ee1e3f466f3b06895ae1e100217bd0fc18290c13b234b31199832343d820a80a6c3c22b4eb0f0da537ad5561e1a3a0d0eb2c3c794c2fc94587b543824caf30f1e49054a824cc2d2a16150f0a87b24ec3216b2bf43cf97c17715e8785c38785c507a4a7b1f2f55a1e1a26314104d182e8c674d5a878b459dbead50f1ecb0be58873c13160a4b0f6d834ec73255c87867587bac1316084b06ad82f6ca8c14487854a833947da15887854a82454187a1768b843c24cc65d660878ba985aca810f0c85106389d1cb00e0bbb2b8a8291c14ae7b06a383cd20c2f797b07861c83454450609d305e987ee47c7e34aea183c7924152a16950fb2823943d92267516bd96404878179078400822843fb1690784008300411b21e390402859043ea2222eaf03c7ef41a6616e30baa87b942dca4eb90539822f45e9a09d3048585e5c15c6174319835f01e3c920d490b9482ca43e5209b1201e889c46511780786429601e132e17970b5d87eec142e178727595001e17760dbb31fd57fee3c4e1fe71ef0836f412920d333e0c8ba443c163cdcb5fdc78cc2c66165306298bad2c7f76eb9288c50feee71a494cbefdc30041b760b870f538785cde221641253d9ac54137159fb868a82c94146a3be106e3547ee3c2e0b971460507ee960a0a3abf7dcdcb42d715efb854a9fcac74f94efb86429774aedf7775b297d82cbc8a0a0985108d82eec170e16a519da54beed9f61ff705079f3ee115a16a537ad5b3ee18021fbd386d9d5ec2e6a1f353c7dd810419be09850b088bc62e1f709490508836345e320aa70b5387a9c134e0dd50f4285aec13760bbb0fdd8281c10ae1e7b067d87f9c7bc2080706de8592413522cd4babdc5a94a4f5557b854a82e8c2eca213abcbdcb0bc2f79597b8fc685e34c2f60c210541926e2c2f70c013b3d87ae410c21640b73dc2004168237ccbb3dc7ef494f61f8d0bc687ae43cea6a7b866182ff294f7327b0fde5c9ee13e24e8ca93dc2a5498761f0525dd83184d776169f055f9eeecb0f6173f0f969b252b0f70c111c3e82d3c1576087b0b5d831ecd22a0997068b9245456821f3f0b198374c90f17bbb860894914169d6bbb84568de5a97770a95305d82c2c2e16085536dd9e0ec2d3d6dbb8499942ec2d660a3b0f1d824ec13161f8b042587aac3db6175b0b559e2ec2f7276baaf5dc7dbc2e7e0a85204d5daee2f7a09853ff487dbcd92a409b13a38b33c2c5a173f0fd182de45cc616130f488258cae120b7d062c8a8a4183d78bbaced9b2542c5a1f2d160b85cfaa177783b055f582ee130a7fe90b4f82afcee756f3ba630955829e7717a31af95dcee3c926c952dd58b33c2c5a1f2d05a785cfcd22a538d321887b6c13b60ddb04c582e2c3f161ecb04158346c1b361fdb0565928ec10d21ec92f1d8a8c28277) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f570fb19f8bc13161edb0f0987ff42f461fa32ecb85acc2f7e0d830b1d824ec2e5a0b8b0425858c43e361e1b06a88f882fc5f1e490bde824cc1a6616e30f4587b2c2e360a3b3d6787b242d66560f0b3985e8c14e61e1304e98276c171609ab23639765c2d060d830571828b42fba090ab817c2a5416aa0ceb04c582eacc99d5fcf840087924152a17bd0fff82e546eaa0be3051d858ec3c760d3b04c582e2c3f160a4b0f5585eac2f16175b0be5980cc1776097b0bbd9eb3c100a0b8305be91b1c3d22560f0fe88c19c3d9217bf043483644dba609d0bd67c200412920d510fa8858c43fa20a810b96836a43c820950b667c7b241502083d0ba885da2c99f0a9505aa8caf4a49d58cf8fff85bbcb18e0bbb0f038291c3c4e53770fdc830e48e4e0db90f6885b44545209870b5d8231c68fd4b4f854a85ef43ffe0d5506ca8b8c43d9609cb06e582f2c13160b8b0fc58212c3d560adb0f6d85eac2eb616ab1bba832fcc0660bbb067d9613ca49e16ef313b85efc3f461e1317318258cc38d524f8bde87ffc3ec61e130ffe9765c1706080506a887e8c2c62172d0bdf5613e2c5a578eb427c7ffcb76e0cbf04919323c2c5a558f2bc757e3e152a09f1040a8ef441311578f8fff9ee3c7c365904bdc7c30042c621e3132c78281c3c0e16bb05dd8261c1b76283d06dc85f047bc5558fa765833eacb1f09490fff858c43c620da90f16878a42f7e0ad1339b9bcdc18a27b370b5d87aec153a168704c382a9c132e430d04dd82ee4d8ea0ca7158087d64141a0c7505c65323e3ffe64f70b779c31c71422e31301982eec19f61e07052b9823e781a1e4904a482a541a661fff0fb19e83c2caa1e95065295184123e1edb0b7287b9413161e29053982eac10d215f304e987b2493ae560f194483664177209870bc385aec3f760abb06e385e5cd20e1e250f22830caac1f1fff0f4882e4450cd7a0f8f2482a5412661fff2cfb87874153a7c770f3f9dfdc6eaa6379226390fec13b61e150b0a85efc171616b324eb87b2460ce082b04d585cecf80e1e9122435dfde2f7a1fff051d858ec1276098b05c58212c3db61f1b0f0d8584c3f460da30bdf8213416fa172d0afa858c41aa2082cacfbc7ffc484e76f71baa828ec13161edb0b0987e8c2f7e172d359b5dbde152a0933069995184898e1edb0f0a8262c147616b30b39829cc13a65715367bc265c2f2e16bb0fdd9bb1ac9ef0a950fff9631c17760cfb0f038291c3e8e1e27052b95ddc1aaa2e3122c3989dc2f7d57778fff989dc2f7e53770fdc9cecc82ee7c77213b54dde180209490699827941bca287d3ce3878a4be36080b0b058238c3da21fd11717823e42c820a3917dd505de3ffe1fb90fd1909dc3c3a0a9d0f3f90fec6eaa0a3b061c8262c3c0a1edb0b318584ac4ef172d1a01509de484e4086be3bc7ffc3c3a0a9d0f3f8a334a48a491522bc9275c1a2558778fff8304485961e1d3463946dac0ef16e30f688f0bc2c626fb78f28832b29f6f1e070f138295c838e5472a3dbd4e84cc4e50a6addbddd6c3c3a0da526db5cede10ae0a570b5d82eec130e0dbb0f0b99a5a9b6f1fff335b82464936e61b72bdc8295cd1c22da6a4dbc7ffca36d71b79c3e980caa36f091d0f3f586de182268c6a0dbc2c643ffe0cbf0f3f82464eeb60b1d066759ade2e3a0ccea35bc7ffc2f7e16a504c290adca23252b785dd8781ca36542b7a88c82eec19f67f37339b821ec2d760c7b04c382a9c1a2e68b78fde929ec3f1a178d06dc831d4d4f57f37867d8781cde6f0c0104a4858c4e80a3066b39bc58c48cda3066bd9bd4cdcaf725136b59bda91c12467e36b99bc89343c655337842b8295c2d760bbb0553836ec3c2e7814ba9bd9f5c3fe5553784a482354162a79379c988c19ab26f4a370b4582c64130a7fd6a89bc248c1b4a6a473f1bc2614b86e0aa704d38369c2d761fbb063d8285c2f2e1f871d7d528dea46e1fd53ffc548de846e58f921fc508de106a7ff8be1bd5ae42c655c378600980dc3f1a178d0b5d829d4130e78f90b20560de2d7a0c35055e520de2d760abb375c540de3c220976b01bc2aec142e6db8bfebc5a94d5122be1288c53f5e4f620b88bbebc232c73a60acab3ebc30f43d9147d7852b9ef5e17764bd6adebc34cc6eb64bd786dd9bae4bd0d53d7869982aec1b7616bb05dd8289c14ae2c0111ae5575e401217b936b55175e12660beb1db487faad3af0d210fec5275e2f7a09330bd18368c2d660a3b3a48878eaddaf4d270b4f53b5e12920d15051a8e3743c521ed1316b56b5e3f623c58b56bc3004129209710b38899c2c5af093d0f049cd1c3d795cd7840087924f2ae08810498833242bee0a0f37ab8285c1a2e16bb063d8265c10f650a73b73825dadeaf2b4104c29355c10ae0a570b5d82eec130e099706dd9829ae6af0be70ff385aec17760a17042b82e5ce4a14d57a3139c9442f2e1fbb0bc395a5af2af0c0104a482a54e94e0bbb0bbd833ec3c0e1e270ff385c5c14ae0d570fab9e25c132e17970fcb85aec3f760c7b055d8229c2ece0a170bc38301c8b2e0ac33b4b85ac410521df7040787a3c2f1e160f1bba8356c2eb6098b0fc587b6c3c7637550f968243c3e0a093306999f65cab2e73978539859cc2d660b631b575f65ef68e0af6aecbc5ef416fa17c32d0c8356aab2f506704719be428b2f669706008252411620cb1040787a3c2f1e160f0624835dc2e3a66b2a74bdc29c157d769784c295a5e70fa7e86b34bce1f4130a315ebd4bd7c9c3fe20a48b54bc28ec2c761e3b04c582e2c3f16172b069585d6c11721f391a269289c107144978542967eaf12f0a9506999fa9cf02e1e9f059b8237c3d7e0abf0b4f9189ce4a250a7050b8585c122e0b4f0b5d826ec3f76098705938359c194e1f6704b399b9c2d5a5417053987cb4130a387d345382b0c987648670fb785c143ec622210be9828cc3d260cf305798314cb47a35bb060f87f9494760871042a8dd546cce163b06cc82e2c157217ab34835505e3da6163304119419af02f08010bde834cca3ce) (ReplayFast.packedGroup 6 0x9f01856a8b004111653d7052b8e1f4f7e5b701d58094adc9abd97018f0eb1c0416124e96e380c2b3c8f6e7f26fd80d329c17622a6eed80c37b42cda17dd2dec6ac063ffe4d5f05dd85dec19f61e0705438291c3e8e0c270f138299c3fce1717064b8295c1aae57b93c7f87bfc2bfe09b70447a4004199e8601063085c74eeb609c31bba8356c2eb608db04c587e2c149608cb0b1587aac1b960aab0f1d8312c5c6217b963008247c5aba0a950499834cc12ca1ee5053987c149e766d6ae300fd00415298601854a87ffc5aba17554c0087874eeb6377506ad85d6c11b6098b0fc58292c11961edb06e5878ec18962e311baa8c8c5680216e5048fbd006194a6088da00c2524152a1e2913ae87b443fa2d8010fdc87c14d5fdd8018b719bedb30032427640082b0cb76dc80186999601c3c66163305798d8d320030c1116ae8300412920a9504b285d54c9fe1fb90f8290ffc4bf61649052487aa43c521ed105f887f4417823b26a1ffc24cc1a661fff0f0e9dd6c6eea0d5b0bad8262c3f160b4b0f5587b6c16760aab0f1d85ee46eaa6aff05f285b9414e6091f0af985acc1b26557b19815abfe129209330f1489d746e5e1ed10b168598c3c2617a30b59857cceb1164ff84a4981dce43178ff96ae85d54fafe50ff042e9f9faa1ff0d33327797fec86be162d0539959fc15862b412dd59dd6c142e09770b5d8265cc08e08ed3c4b58dfe2c260c5910165f5fe12920d330584830e4fcfe435f2d4d829cc70fa475137b787ee42fca1e050bd48582c3d797e7f8f0e82274eeb60ac33a3f5d9fe2e3a775aab3fc25241a665b5f04f285ea454ce1fb90f5e858cc2c160997048285aec17a20abb3c035d1fe187245df06dc8261c2d760abb046391d44dede69750bc285b443da234b4afdfc23b4b9ad6fbf840085ef43ffe17190f8c8226419320a990b6b8275c16ee1f770617878bc155e1eaf06d782ebc10de0c6f0b459387c15860da5140282524152a0d3304c282c64125a4a3f0b2a87a542f2a7d3f06e790cfc109e0ca50be7999bcbf3e0bbb0f038295c1aae1f57285f828d42e2a0b150539878a42ce609dd1fda8aaf42d467a1ca85fc25241a6617550f7285b9414e61e2904e9834f41216166305fc82eac2f56098b05c587b6c2c766caea19fc2174da3d7d3fa6af82eec19f61e0705438291c3e8e0c270f1387f9c192e0a5716ae85d54cc7e084f042e9e47cc9de163321af8a99cb6bd663f854a832942f9e0c39350c9bdba947f0c0104a49557c9abe0bbb0f038291c3e8e1e270b7387f9c192e0a5735ef8213c10ba0c113098859241492791f327787ab4484e249b202385904139216a90f548b89c4c4d6bdf854a82c24b9be1f95171887b2c13161eab3cef8b5742eaa7cdf044e9177e187259debcefd206c903d59df84a48e1f415c20abb0f5d85eec2d7609bb0fdd8261c3bf60bc7056385ae4e5be1e290f689774c93661fb8b96fc2524139216e506849147af9bf64ef240f5737e1a660c39068a828d412ca70df21af96a6c14e6387d2c038dc9ae1bf1e1d063c9bdbc2f9e44ef043887e1418c20d6b240d87e2c2e5e0dab380f56d7e808e6e0924149e01c8ea265870f1950d7e12920d3305f287bccda8d4d5f86dd8e1f4b18d555f86e79627c3c3a085d044e8213c115e579f0f24825241a66666f2fcf82eec3c0e1f07052b8355c80be17550b8a82c5414e61e290b39824a413ba2abd12ce87b2413160af1046587aac3cd609891ed787ac413e61fa90b5187a441af1405f851a82594df3d5f9f86dd9c6dadf3f0cfb0f038295c8f3d579f854a836546311479f8f24825241a664e9f0be787b942dca0a730f149787c13a608690f6482ec4d33e0c610bc48232cc23e0ccab4cfc2524955e0c3305a28791499a61f710fb48f7cc6bb94e9f8f24821c489de1f850686879ac12d60b6b04c582e2c14961ecb051d88e3c19960aeb0bcd8dd541b2609890b368b3f444e5589fb27785cbcb536666f1c3e8831c17760de7052b94c7c146a09653d8f8274c8e3f6cf70b195ec7e1a660a730b399c07c4a522abca98fc5c54162a3c8f38c09a29c71cd6d1f8608984c4484e551f8b249c47c1491451f8bc29f422f23f09970b5d82aec6dba5806b88fc30045eba258eb08fc262c17162fbd11c75787e3d96227d12ce5387e152a280523f782e5410aa16551baa828ec2c76098b05c587aac2f560da5320f832141b9e097904f182fe2c83f401f063082c64a03e57ef240fc5cbce03f1fa304bc5407e109e085d2c775007e16325bab042795fbc2e5e171d253655fbec9de1f2d307751fbe16320da50496997bc3c3a085d044e8213c115e098511c982934d1de0c610f969dfb2cbdf78ef04c2993bc2e5e171d253683184599e20c732e089d1c17760a870ff38295c8dde2393045751bbe12920a95049989cf41b9e4ed7189e87e8c808e1795047287d941a2609c926208e9eac9df1f2d3312513be10e240eebc77d6eac109d58ef9a338963ad1df08f50b4688ccc16c645d6b077c787490b940ef8bc49aee43f095f6f84c299f1adedf1e07052387d1c3c4e2a293c8251dbeccde7b6f84a482b942cb2526f051a82c54d2de387d055d836ec2d760bbb0f238781c148e1e29043c82944afb9696f84a482ee4797a098706c3878a42d7609bb05288211c128e08792bee599be144e1e270b5d82eec15760a1705c395a5aa4df0d151e3e589be3c3a66b2a137c25241a660ae50b2c828d4b7ae0d15058a821e43c5216f9057c85aa4935e08f30b62929ec445616c6afd7c22b49a4e16110b1882b443c6209bd0f4e87c745ece7f37339b87d343d76087b0b5d826ec18f6098705538329c1a2e4a7b05c6836e412720a0ca4d7c25241a661659057c85be42d5208f30b6285b1c3d8e16bb04dd82aec1b0e6eb911fe5aabee66e1632a557c265c2f2e16bb0fdd8285c2f0e5caf9a8b8a64ad95f09330af98274c2d66090b0bd199462f15f7bd70f03562beb09e0a950bde824cc3ffe58cf04fc831e4bf9e702f0b0a87854ac4e0bbb04bd8325c14ae))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16b5265382e24111a1fb13ab073b8618021fbd4ba0b99842e6a1f35065a877f43c6e1ff7051f8260411fad2e10b1697fec17761ea704969d5e419bdd2e1e67096a1d79c2171d066f981042c225e00de70c353d6f020c1147c08247413bdcce18561bcd84bff6372d05dd87a1c3d4e0b9704c6858cc3c660cdf06a98ddd41ab60b5b0bad8236c13160b8b0fc58292c11960beb042d8372c189608010699ae2042e3a32311718b1804103e17d304e98314c13be0a73047a8215c111a16bb05da82f9c15020dbd0f7885f741bd9f361840087cb4c08216df04e18ddd41ab6175b0fad8236c13161f8b04258292c11960beb04cd87b6c2fb60dcb0f1d87a6c189637550b5ab7984155a09df5f308353c64622e310b8eb1804111a0af5054087ec4e75a0a6d06ae85e4b7cc30c1147c077986123a08f504468318464627b4706a7a01042eddd661847a82c7442c5e661860087ef5af4216990f4c826643dae17770bd7afe842c5aa8610657b8984b50e091d4830789863e5a08ad0f9782cbc2d6a3775048e823d41ab6175b046d8262c3f160a4b05f587b6c3c760c4b04468dd5418c232313da38313d7c820bced430f8184b50ed0610627830456881d0618b8ea4186115a0b2ef030c2b0c2d7217870fdd85e5cd14dbfa19770a3e84165e7efb0561b85039f4317d3290663e8612467efafbd0c274c2e2a1e24ebd0e14854342162d364a69e863c920a95049987e8c3c261edb04ed82f6c13160b8b042587b2c18560deb0b8d828ec3e76082b068d85cec3dd685a10b4a823943eca16b30f64828f46f1e08d10bb4828b411e20af105fa616863c920a95049982d542c2a1e153cc387b242d660b910fae82aa42f5a0b4cf0d0df8243c25a1a1bff482cdc141e0abf219f82d3c2e72f6a0f750c244c1a2609a305d19e583ed436c95327797efc3e7ec6a1068e96a1b8d430ac371509b824905220c713a382eec1bce0a574460836e417720c0112adbd483c5437bb954e08831c599e2747121382eec19f616e706f387f9c192e0a570faba12859142e0a15250c2a542caa5244c250c2524808e580704e4858cc54cee981051a722862f7a8d212ecb82e0c1306c7217050c2524152a531f7a90828d4bc0e0c1f0652928ec13922f670f5e93ae42dd21f930fe8878cc701623fce390c2004152a0b950b2a835546eaa1fe3051d858ec1a76098b05c58292c11960a2b0fb587c6c10b60c3b0be58a20ca09a37cd5690db9ec12827ce8c690c5ff5ea430d33298f8e184146a16330f1982bcc5d698521840087924152a09330b06824b43d5a81c1431087c449a8e0bc304e18ddd5e7820d5b05ad85d6c17ae098b05c587e2c123617ab0f1d993bc3e6e16b52b0c85acc40121e151b81618878442433f04bb85c74b50e290f05e18ddd41ab6f3c132778262c19ee1e0f0f6d9ed1b844388210630ab084b50e5bab501097efccb81ac2185e18ddd41ab6175b046d8262c3f160a4b0f6d878ec18963755191890cfcc9def3c10ba79ed1c149d8821e01096a1cb756a0212fdf8c5f4cb41a0218b8e9811b80430ac31bba8356c2eb608db04c587e2c149608cb05f587b6c1b961e3b06258dd54867e87c0e3e0d2abcd55d87c1b2779568553825fbf59e0add042e9e091d0b5a95d1be78309f95b806cf061a6620c7166789d1c1776177b067d82a1c148e1f47061385b9c3fce1717064b8295c1aaec0c12557858cc3c660c5305398282c18160a350f5e85b945ecda9c19c3e82aec1b76087b0b5d82eec18f60997052b8345cc2e581c1854a85ef412660b230b9187c8c176e0a8f696090cfc159ed8c1274b82b0cc9de55a10fdf97efc2d6a097f047a822343fd676750fc5859541bb637f4e960c31854582433f056768b063c9232316c6087a2c1b16178b0686993bccb82098b05c587e2c3f7e5fbf048d87c6c1b961e4d04bf8f99c16ba1ec8ec60e5c04b50d98c19baa828ec13161edb160b62306130e17870b5d87eec142e1797376868307ae8208b8e060cb8c53e820dbf3da39e3fc19dd9f41858eb1804143e08f510b163d078a821eeefba0d6c14a149b741ae6b87d3bae836b87354b65d063fae09f705178227c14be7fe90b4fa4d0418c2b3410b2785c746462320d2d436cd06484e25fb72a064d06125afd410b8e88c9c8f6e164efea0d6a1c158637753277956841ab6099f4aa08262c2d6a0beb2ba365506b9ae0b9ef2a0d57e4e23e1648e2a0c5ce5a1018541a09d82a53f2830a9504998356c2eb6098b0fc5833ac3db61e3b05aa8784c11ca2c02f0a0c5c74b50da1418526964db8283080106409befc1a5dbe41860087ef528821e9904cc8ced4d20a0b870bc3822b43e5a0bbb0fdd82cbc3e5e1fe7040385e5c2c920a490f5887dc42d6ab44106578247411ea775b05618ddd43c66163306ad82d6c3d260d5304c582e2c1336085b6d806d106141217d31fad651074082d0410b6f87cb46f063e83198c9b91c4e524da51048a22043c621e5115748a50ba0837fd92f5db81062e72ab00d020c2934d2128041860087ef42e6a1f35065a8260411fa1ead4bc063e061412364b48c06de0619be6041387d65e06f1f6f5816dc0bc604808e0bbb0473a4603b703094904998277c123a775b05618ddd503020d5b0bad8272417ca16e50bd48262c3f16081f1a5d82cec3c7615f31baab7c03eb030949142782725e30209df048e9dd6c1586c98105dd8379c9f6ee981844a8e39c791dc98185c3830e41b71f181db4085aec2ece918185048984bc30317bd0fd198dfce03d8181a02382eec13f61ffb05c382e5c2c920bb90f1985d142ee1b68184a4834cc3ef60bfb0b438261c3c8e0a2705f382a5c132e16492afc826a43d5216710b5487af4146a1fd10ff683014140a0a33103382ae411e61ef90fac6b206119649e13beb632062f9645870525834ec6ea99481840087924994e0b89067885bc48c11b88186a7830444e520bb9063c85d143eb1888186998fa0c66323090e840c36956e019081851d878ec13161f8b0f6d85d6c6eea4706ef80d55ec2d65) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbbb1f258a02c42f859bb18b45b2343d763a3b106d2a2ec397631e5f42d862ec69a4e09490699b4ec62cca1e65058c91d1b476309490699829742cba0b190456ba6c54b6216bcd6d8c2f543faa40074cd87d6c62ebe0aff42d8756c61b761e17253d9afcb4b630be71115929eb0b630b193e7d7e6c6a14a0bb11486766c6190a1eeeccd8c30d4bc09e9b18b08822b4130a583705f387f9c2d760bbb055db44c3436308010f2482a541266087104c48232c19960acb04c582e2c3f161ecb0615824ac2ed60d5b051d820ac12d609eb06cd85cec2dd6250d3843bb2c42d2a0a15060ab92c42d661ec92abd85d741b2644870b368330410e9ecb18f2482a55be620932c658c3614100209891c4587ec45599e4b184389ab1b496309490b5292f5c17760cfb0f038789c2dce0de70ff38295c2c621e311600adcc413920da9114996f5b016317bd05c187d4c3f89df3185aa8da0451060b650b599709cb10e1ec8db98c25243c520b150b7497ebc1469c7318f6d886d410021e49054a87b6c13b60ddb04c582e2c3f160c6b04b582b2d6a61e331840087924152a0a3b0f1d834ec13161f8b05258232c3cd6166b0be5ad4c6131232fd049082bc4dcf62a9d0f64614c66eea66b2fc98c34b4f68db93197188c8c532630a950452a5203526308f50fb18784c2f9a17a316f1744c61802da310fde784c61802c6310fde704c6152a0d0b042a859546eaa0a3b0f1d824ec13161f8b042587aac3db6178b0bad85aad5461c6318b088c10417760dbb6d18c2e1c3d4e1e172cbd6a8c63f7a0d337ae882bf42dfa0ca3055187df41b4a0b1904c2a0f442d7e37753359aa7442d9e0c111249858b43e5a1ead043f824741afe2c1704f7b80c415760dbb0b5d82eec17f60a27067382f9c3c0e372f124dada03c06308010600825242f7209ef55e882eec3c0e372f329e827242ff6266d06c8b860413761e9105408347c14f617270b109ab5c1aea23f10b206af463ff61e670473957e42c9216ad3d4b83024d5aee181068f60f461802092304568584457020bbb06dd82e1c3d4e7146fae8c7ef41a66a1d104fe8324c15260b1964e88273c1b4a0985398a826fd53a3323170e872746174a295304cb85aec157673612fb7787462e3a5244d0e8c3695e9a1c1d1860087ef43ffe16990f4c826641bae08f70b1785abc135e1faf0b378360569a20ac3596885a2c1b4af4d10f0e85e7410ba089d05978313d39220caed968c5c94152a168b7a6882174113a0c4f065287f3c130a16b904c385aec1b8e085730217d3461632bd90da68f13442d160da5058c82615a3c1c4d18f0e85e74cd660b2edc68cadb43e72797b50607a346479a3de0d468fcf04149dc8d1858ca2346130a4da351f06c346180209490458832c4aa120d76e068c312c46da6430ffa8ca015aea20c370efb820bc3e3e0d5f058c83694130a9740eba8c20058282db510b808244411ae0c77464882cdbb6a30801054a85ef57f221725052a859555aa21e35049a834d4166a09370bfb8203c107e1e3f058c87cb4bd71ad51c428bb244180209497f2882a443f6e1737058c87cb4116e09852b848304415ae767f05618ddd43c660d5b04cb8262c2d761edb05a393becf68e17d6ff28c5ef41266ba5105918228c3d1e087d053e8dfd416321edb04edaf84413160b8b1666826ac8355ba51854a82c64bf7e84517c2883294180209490f96bd244130a08b1065882ac4161e090f0f7b82c74e2a6588d05dd82b0c3c4e0a570f19b514686a60d973fa9826ec3d8e6274c228c583dc921f851860082525e92209850458832c4d9a60d76c428c5ef4126617130f898224c2cee0d8f0bc782c64130af210dfc8f3e442cee178f058c83695c921cf91840085ef517221e35049a834d4166a09370bfb8203c107e0d01058c87cb415be0da574f082a53172393910fdb87a3d19220abec9c8fb2441632dd910b0785cdc1b4abd9184c2a8f83bb23ae910f96826141b4a08b72b848304415aee5910b8e9d7abcb230933069982b0c6eea1e3306ad85d6c11b6099704c587e2c149616bb05f587b6c3c760c4b042b82d5c6eaad661055b9ed1c2fae1fa370d06ba4618020949054abd24411620cb10f96826141b4a090f366997efcae120d77058783184163a4a6d1bba8356c2eb608db15378262c3f160a4b0bf48232c1b960c4b7ba067247f6023774f648c24c419ae0a0f4648c2c65e9230da504c2a1483a9231f6353d065246411e0abaf248c26157c21a491c98894e343c5a691537ec89a5c8b0e1edb05ed8262c10960bab041d87cec3dd6098506d2afc44186a2ccf28d96fc47862209236688825243ffe1ec52fcf999bc17760cfb052b95ee52c2240870b7787d8de6222ac10494878a4162a0a3504b29823be6230a95046885854b08d93118fff85efc2e5a46b6e188c78b4f70d831185fd87fec2d760bbb042b8789ca8e5ad1184c2b54439a230d071667831ec3cae57b8ea88d7e7d92220bbb0b248292419f61e07052b8be6c2fe257b919ad8ec9b92230bfb040385aec3f760abb050b85e1c94f67e86e088c7ffcb76e0cbeff08c2f54ea4dbe118bde824cd47c21e7d04be85c4c3e260893063b8363de42196118fde834cc1576087b118d85aec18f60bd304e98265c1a2e0bfd1a7d829cbe4237fe90f5fa704418fe1f2d34ad89d5c97720bbb5e08c2e1c172e60a6ce08c34b42e72080179e0837bc867e1ecf0b8e96a1c158655a12fdf82dfc11ea1f635ff08b8c43d9609cb06e58262c17161f8b05f58216c2f1609ed191887bc45eaa088cdff0c5ad5cfc2323177f0c7a2c1b16098b05c58266c10b609ed0f84829b3cfc30a95044682fac3fd6081b04c587e2c10961e8b0f6587e6c1bb616cb04f69d8242f1216551b5768f8610020a950bdeb2785a3c216350f1a824d41a6a0b350b1b85fdc125e1f1f041f834043e0a0a953ff4993bc11be0adf0696ba7868c720d552053727862e32082f0f179ffa58281d1e19402b3b8323c31ed7702082f5b43c317af47a070786163af740c0f0c20042e3a) (ReplayFast.packedGroup 6 0xa0f0bcebf424a06e168b045682c64c24e55873b7d7e0a61292cec96564aa0a330531f9d0508bf42350530d330b45bff2410e60c73043b85afc2f3a0b190b52826152311ffc984a4abf242c5217370bceb7b235f93b7c90b7f822fdef93179d62386df278f928b097838b1c242c2209bee3e4c78742f3a089d1f1a826fc3d3e41b70f9f8b8c5dd920da504c2a272470fa0abb0f5d836ec10f616bb04dd82eec18f60a270ba38781c148e0d1715a0a2124152a179506528307cf6de1fb92ed987e8c3ede984906896a726119e1f9d6238627261632098568246c727161281c90b6783464142216a5418460727e0e2fd0905088273bbd931e774f64c58456a11eec9854a82a954b11cec9854a821542caa0d551baa828ec2c76098b05c58232c14561f1b042d830ec1292d2c96564c30a4131ef2c98b07acb262f3af648e964c20043c92f4c90b9ba93243c3a089d1f1a991cc3e7e7e05393d94134aa9a0a80fa64c25242f3aa4c90b14821ddec91a4c9c584aac25826184c9854a87ffc13fe1dff06db8223c191e09af062f87f7c3efeb6490685859541aaa3755051d858ec3c76098b05c587e2c1196172b05f5828ac3e36085b061d85d6d12920b097ca4858342c22db4984008792412921fff7d8487874153a64730f3f9f814e4f60da504c28248cccde5f9f05dd833ec3c0e51b34cb8828d4162a1e29049487b2415e2098906a0941341501f9498fff832fd71a20da504c2bcf05318216eec4a4c7ffc199e0ba5048cb3924197e75eb0f0ea05261822098512fd89d1d9a2258ab2c3b828d39c93160d062ebd9262c22fd08db24c7ffd8222160d43248333c18bab048c324cb8c4130a16110fffa3c243c3a0a9d0f3fa2927c4920bd55924d46cc3c0e0bbb2fcf78926152a1fff642485c942f2a0ca5048f97e7c12468df105dd999bc148e0d470fa38295caf72426f0fdc87e8ce7660d130b77a612613b60b8b0415b1e239093a5894424da45487f64914d824c28451e11d049cdc4b6e245c62775b0bce822743ede1f3f2b438276c1bb60b8b0fc5820ac1596e78952c490fecfc09e789854a85e558f131f630fd1899d416ba32ccedc4d33a47c699b89854a9dd6d7b123e35065285e742d1609bf060f8a8f41a2a0c3926afbf62617766f6edec4cf8d416122e314ac4822b559024315044e9841487f61f3ecac4c5a2c2f3a726cd2c4cfa5cecd62a9777507e6263f7a0d334784b522415fa08730639826cc1b66e1890b5fa46262d1683d0f0c4d33a42d16171d0f2482524152a16cf348a87ab43db6098b048e82eac1afe9c890fb185f4c14120a49131d82fec2ff6080704e4824a42d7609bb0fdd8c2ec3d920abb0b4b85e1c1466161534838819d68820945055c6722613de17d3068a830e414122bdb1aed9125ba913e4894a44c5a2cc511e4898fde834cd8e124ce96f8485a2dccc20c93054999f1c2e3a09cec444c3004152a1e95065285c7d9f420bef0fb19a41c15724447069277c2612920d337784c59943cca1f5f23a363c263ffe09ff0eff8317c3efec1110b06bec238e13c4717e84826fbf6131fff04ff877fc3efeb509065f6ac2619fe16ff623862c263ffe0c5f04af87d7d88e1930986008252419f61e07110960c26130a7018fe84c34cc3ffeb5090fd9879dc3f1e1dff045682c64d28db5098fffa77c5b21217a5061b877dc10beadb13e7d6e4261b4a9bb0ec84c7ffd121216770bc7bd6c42bfd89098fffb04243f6e1e8f65d887bfbc213558704bb68426101ec8d0e084c2614500a0c0104a4b682411220c910f4085a952c12c40905dd833ec18619609861887dec19f616bb05dd8285d8fe28ff0ed04c7ffde7e2940904478323c3d5e0c5f0befa2fc417761e07052b85a94af72e4710491897ec484e8c090667878b5ede18c09a0e38592414925cc72963650261292c4710414ae02388130b870f538785cd16db809858c85a2c1b4a1fbd141b8e9b417761fe7052b8f7841b7a09231a7485e343f1a372d04cb836e4177216bb066182a0c96298ff1a53d87ef43e4e1ea7141e87e3415061f74e3f8c7ef4170e1ea70f0b929ec2f1a1f8d06dc859d4d4f58bf186ddaf7c3e7e31fff046b820dc136ea14156d89c4149a8e0ac370986f7c63d4e1e177c38677c63ffe162d62f8822b4191d8df18f038241d6be30bbb0fdd8785c507a4a7b1a8b717c63ffeb9f10456836db73e31fff74f8822b418bde9f1845687ffc3dfe15ff04db8223c3d5e085f0bef83695fde1c1f184f8834754361fef18fff85cb42f7e280547788333c1232ad10c778c2c25ede30a95069987ffdc2e2092304c2b3444a3669cf139db95ee4418e0bbb067dacbc4194ac7c1048f6cbc61a661fff4cb8941956ee2091f2557878cc2c660c5315d3673c6152a1fff06aa836543f2a2e3129c687b2c2f96098b052587b6c1a76b0f1056a82754af724273052bb25c417764d5f0b776c3c61a661fff12138831c17760cfb052bb25c42dde58070b19a3dc414164b4f2d1e63dc61266739706996ddc6152afd710685821546eaa24271063828ec3c760bbb04c587e2c19f61e6b0b35a65c43d8a5bd7197e9c6043c661e93233982113fae31fff46b895ee414ae0bbb26afb52442ddd8d7192138831c17760cfb052ba65c4a0ca71810f19858cc492e0c251793665c612ca17552c579323b92e31ecb04e58262c17161edb0bd59493bc2e30a95606882a947d2edc715248894341ab6175b04c587e2c11961eab067587b6c16760dcb0555878ec5c62d4910f2482a54126617b90fd1be5050a821e130b4a87b2416c61e691f3085acc17120d5d05d687dcbb8e33755051d878ec13161f8b0b9587b6c2eb6250d280c822e3c8e31fff3d9b85efb88e3c87151d8822fbf0e34a7b689887e341baa7dfb0f3a89edb90e3f07175d887a7be0e3c0710456a41c3a0e30ba57248641c61632168b0b52a114380e30b1967d8601c610ae0a570b5d82eec130e0dbb0f0b95a5b9f63168b364a63ec618021fbd0fff85cd43e6a0a9f05ef87f7c163278fafdd8c5a2d43a1)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x165d055782f7c3efe16ff058ca41642c1a66b30f0e85a2d70b31ebd05f387f9c2d760bbb055d8285c170e0b9706d29829b20b3a3a9045f78166152a1fff7f4cbb2642e4a0a550bcab5e64185e1eaf0637a53a41a5e0b195dcc75e6787320b194dcc820dc14ee6b05059baee662d16179d446866e674732eda9507487875d45209490699bbc242d16f3197a4868e662c1ae4e8e1ccc7ffc3bfe09b7062f87f7d8222160d054a87ffdec921e1d062e82a74199e1e7f055283294123e09850b088248c97aef4e965f4a37c5cfd20bbb067db06642f7e55373427828d383331e2d3218a2923fd331fff0b169351d113217257e4ca9a643bfe0c5f0fefb04442e5a92e90bdf69a66163208ad0f96a8a6541d21e1d7514b2a643ebeba28e54cc5a2da53217d1598ca8f83a533e299053fbd343c53309856a4468a662e7e8c813218ac8a3f9331fff0f57a53a4115a0d2ef64ce3264185e0baf4b8c63267a9320a9f0b1fa5c63a9330d330fffa2265d1d20c7304ff82c659132098506d285c75513358bd0b6772267d75216bec44cee4651a32e0990b8c87b5de5d1e09984a4834cc3ffe97190b3287994185e0c9f054f8317c3ebee8e9058c85a2c3c3a5a3ccb8cc7ffd6c320b196d8c858d43c5e0b3f628c76c6726320c6f049fba3a42d161e1d798cda51d66330da57db48e1f3263317bd768c835f42d16a1d10f0e821742f3a63ed04a77b467d5d2c1417354beec31a3308010fff87c04110215f7044782e3d8a33e8e90b45be4663c3aa1d0dc8cc20043ffe162d26a3a44643e0217770afb8223c115aa018c88ce84642e32f2e8d08cc7ffd9c320c2f064f82a7c18be1f5f7474878757451ce19fb0c82c65f431f6198fffad8663bfe1eaf0bef87f7d8222e8e90b06b53a3f43308010bde822b43e5ac141460cba3a42c6a1e35049a834d4166a093f046f87c342d160beb04c283694e356098b2f5c8afc4129d8c198f0eb5064127efbb0ea0cc5a2dd4529819700c87ef41a660c930549b2744139d9819f00c826fc14fe0b1d04c283695c9126ec54a488e1f3c033f491483868066100208810ffb82e3db552dfe98b4587875d921efe98f8e9749dfa11cfe9b4eb820031fd35bf3061ca7c04547a0d157ec479fa6144e1e27049385aec17761fbb055d82e1c15f623fd0f1872fa63ffeb3e9058c877fb67d31fff71f482c643efde3e98fffbd7a416320c5ec1f4c2a543ffe0a9d5574879fd83e209f1040ab05a5bcd1f5e9bc57946cb6bd31fbd055d821ec2d760c7b04c38345c17720db904ac8d94b33d30d330fffa47a41a661fff05d982d7d3dd21dfec8f4ffba410e6165f04ff87e756391fee9ef7487e7d59d1dee9862ebf4233dd3f6e90fcebeba5cdd29ae97e847dba6139e0d4f056b835ddef91e6e984a4858a415ae1f9d7e847eba61a6e0c0f059facba335d316ff56747aba62c1ab2c8d574e8ea51ed21e1d5a847cba6125ec1d0d974e3ec43f3a0d4ec974e3204c86284c8d174c5a1415ca3cbd25eb82eec148e0d470f13909bb59d31fff0f87aa7243efdf4e9841a91f5caf71d4e98f0ebd92329d3160d37df793a63f7a168b0bceb63a413fa956914a9763a70452f7c8cc74c78441aede8e98fffa3da42c1aaf69687499acc191dd0e98fffa83a4cd66088ed074c7ffd83a266b304ff877fc18be1fdf0fbfb04435ed31fff3359826db1ed31fff43b487b5c3c6e16b704db85edd65920b36c3b4c5ce576d1fb69ca488a54b76d31fff59b4824c42eee15f70ffb85c3d5852088ed9b4c7ef41a661fff60e8bb6a54ad209fd064982a4c176617b30fc7877fc12460da50b4585e7418669569fe84920dc132da569860087ffd3352e96905208323c131eb2c8f4b4c7ffde2d21fdf0b1fa08a3e2d3eba95d346c5a6163208ad0f8e85844130aa4b0e0b4c28ece4f6098b04658ce5bbcd31e49054a824cc10e25f8f04c485d9416ca08cb0b598262c2ea617630f6587cecea6dba698fff8248c1b4af6496724a0ea42f3a0a9d062f879fc2c2209854434837a45c621ecb04c587b6d2b5216ef1c50858b497ae666f05dd833ec14aea5a92bdc82aec10f6578f0b5d831ec146a098704cb8345c90e98869a055946ccbd961fff25eb999bc17760cfb77d4828d4aa6e17bf0f16a2123df53584f4cb86bea6152a0b552fc7833ac3f625046ebd4c7cec11760cbb04c582e2c3f1608cb06c5829ac11d68cb0f5d4c34cc3ffe0c7304ff85a2c2f3a0da5058c8261507a1a3a98fffbdf243efd83a98fffbd9259c92179d0667676a71f62c470f6d4c7ffc197e0cdf0b5f822fc2c1e09bf5754656a7ab620bbb42d4696a63ffe7f375cd4616a63ffe62775cd4da4542f7dd9a9843ba34a333531fff0f8782f7c3efe0cff0b7fa86a4eeb6f7c8c8d4c295d6be21656d0d4c2a54cd660cdf0b5f822fc165e0b370f82abaa790e2e6a90b1687cb42e7e8c813218be0a3cd531e1d7d548297ccd66169efd54c2a543e0a9aa8ed54ddd6c141d9aa9bbad8283c19be1e9f059782afc166e3e35058c87ab50552089d0f9f60aa6152a08ed525487dbc150a168b31e685c94194a0c1f2fcf8345418726a197ec4692a613f20949054a834cc2d1663cd0b9283294183e09852fcf82eec3c0e1e2706f387f9c192e0a570fabb3ca4139216e5051a85c5445260a72e794c25243f7a0d330b71878a4162a0a350f72829cc1a7a09d3048582b8c2efa1e430ba18e18418661e4506a29309c3c499329854a824cc17620ce504c48232c13160c6b0bb5828ec1b0a60871130634a6180209490fff87e041082091104488324414520cd7061b836dc3f6e16770f3ba44a43c3ad1290b0699acba253179d0b9b644a6152a1f056f14858b4125a17370b08a2423bc53ce295714822dbdc53dec90b9b6b8a63e5ab908e714c2935190264317c14933a42d160b190b8e82b5c174a7d46fd14c3044ae11ba2984a4834cda762fbb0f514c34dc181e0a9f05efbc8a6167efbb0d914ff0a41a6e0c0f0b1f82cfc19be82298bcea3ec3f853f82904988335c2bee170f5614c5a3c171e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd35059aa38e41586168b06d2a1415520a0c610b8682c6543a2098504ceb4c1415becc3906aa8b8c4f1b21ecb10c095863a60b1f2d2c48942b484c60b6f25da835443ec65add0416969b42e361f1b064d85aec13160b8b052587aac2c76086b1f92614163c3a0b0d058ea84243dbefe112fdf6a41743a2089d0f6f87924125a088d05f585fac13160b8b0f6587e6ceb320d9b329697663dc0b0a957a1c82b0c6eea0bc304e185b0c1ab60b5b0bad8236c13160b8b0fc58292c2c9608cb0fe5858ac3d560beb04cd87b6c2fb61e4b0515834ac2f56085b06e582aac3c760c4b17188dd54646298050b45a87443c3a089d4c98b180413bef805fba087a55b00b092d6002660162d16f0057c8c8200456621e48f802c2a542e4a1e950bca83294114ae7f8e002c20043c92abf9169ba9fe43f620bb105ec82a043d921ef5044685a841b5a26f4f3fcfe465fbf1a7f98400879245a6e1fb105d882a043d920b511f4a6afe6100208890f788add415020bb504c882234890e0aed0bc9829b3fbf30b1950e882614113af3c17cfc8587cccde5f9f5afcc2eec3c0e0c97052b87d5d027285f9f69c834cbf3f308015b7c822243de2790715ba82a0412520bb55f7c8c024132209c12243829e4abae092d0f096fbe63cde666f2fcf82eec3c0e0c97052b87d5d9e51b6f98400879245a6e1fb105d89b33b8df308010f24822041a620b310f9887fdde87237750b458356c16b6175b04c582e2c3f1608cb04cd8216c3c76b8f950e8824cc3c3a089d169b8343c121a0d0d0436827b43dda0a6d0ef9825cc7a81b8f9ac6ebb243b1f3c8f9050785a2c2f3aa1d0e47cfc3e5b1d20cdef87cf78e41586be39046fb21c43c3a3e35058485a942e720b19054aaf5e4172a165506aa8dd5417c61fe30b1d878ec113a0b8b0fc5826143e7e17ab0bc5a9284e4f60c6169bc8307d66f30871719874de610028fe90fb7a0de55a420a80c1bcc20041a4276c8debcc5a2c113a1f3f6d9ca15e35af30a270f138249c2d760bbb0fdd82aec142e0b871c3e972bb0af31fbd069987b158572bdb9603cb59e4130a6033255782eec3c4e0a57051a87b9414e609d306198594c3c8a0d4505dc8261c2d760dc7050b8d94def41d679860f821c578f20985301982eec19f61e0705438291c3e8e0c270f138325c14ae0a3504b2b61e4152a747f0fb787d8c3c2a9c78de3cfe6c4b68aa9b8ce3cc25241266e331639885acc2ce6c4790f18836a42fcab5e94984711e62c5a1f2d0f0982e8c2e7dd879854a82d5419d60aeb3f958262c1716e33106358356c3e76096b605c701e6152a0d950fca8b8c43d9609cb06e585f2c130a666f2fcf8262c17161f8b0525828d417761e6b045d859ac2eb60d3b067d8781c150e0a470fa38325c14ae1f57197e9d1fd02720c1f7edcc21c50171bdb98630be6c4b68aa9b9060f82614ccde5f9f74dc82eec19f61e0705438291c3e8e0c97052b87d5ce8fe8138f4dcd99bc1469a9b9840087924152a17bd0499821c52572169506ca8ce5c83f608cb06658262c17161ecb063587e6c1056096b197e9ab1c89de08452ecb8364c13060d830b59824542fe61ec906f685bb43de209ad054082304155192b9af7d82a543f2ab8b8e15cc25243fca08d5068a82c542e2a1f6f5b9c8307c10e25f9f05dd8781c3c520929054a83594f342ff395c5ccb8c43d9609cb06e585f2c13160b8b0fc58292c3cd608bb0b35834ed817332fd405cd1c241089ff39854a82d5419d616eb04c587e2c3d960acb211d8bc5b6e730d33539cb64e5f6726032d39cc34ccbf3ef5397d9cc2eec18a63234ed9cc2a541a660ca5060f82614ccde5f9f23b782eec3c0e0a470fa38325c14ae1f570fdc976cd0272ed398b8a829cc18a6d9397a9cc2b8470fa0abb0b5d8261c132e0c33061282f4c995616b8ec9cc7ef4955e0c33061282f4c104a0a2506dc8261c2d760dc7050b8cca4c7058139851a85b959e51be39d8b4b21c3bc73f439046f85e74115a0b193ac3638e611be168b50e887874113a085d0f6f8253c16329a39056f834b47b259a39854a87cb4ca3a17250b2a832943fde09852fcf82eec125a361d0f038291c3e8e1e2705b7976ccd4321fb8e61cc2b7c1a5a5eb8fa1cf10e4180209490bc0858a413aed9a8e21cc300412920a950fffaf5641a1608550b2a835546eaa0a3b0b1d878ec12760d3b04c582e2c3f16084b05258232c3d561edb051587c6c10b60c3b0bc585d6c2d5617cb5eec8290412620c29046b87ddc191e098f0fc782c6527b21e1d0bce9dd6ddb5193d9d1eca7b242c1da3d9bbad826141b4a171d58686f76739b2160d37df9dd6c3c3aced9058cb17641a660873063985edc2d1ec130e2ecfe764ddda4d46fcecc34cd93b2b1d90bd987ecc171ec130e4ecc7fdc153e0bdf55186c767c3b215f70b87bb243c3b309490699b7b6554620a5d0b2eae163bdb309490699859943cca4746e76cc7ffc13fe1dff04db8223c18be1fdf0fbfa0b6419aa1ed505ea87f54a36609193f398281c3c0e0ccf0b5d82eec163a09970f0b9c9443cfd82d98fff85c74199e0ba540a4673663ffe80d904ff877fc136e088f0f578317c3fbe1f7f065fa0ea41612173906d2826142c22092365f4b6d24ccde603305dd833ec3c0eefa9051a954dcb20980d9858cabd643c5e0aaf05d7bbd67d5d20d2ed7ace9d64106e1e370b5b85edc14ee0b370bce9361b4eb31fbd6dac85bf42d1ef4c90b5f76d6716b2ab590bcebb6a356b3a4c9059fa76a316b315f70ffb85c3c171e0a0f0bce822b53052efe9708494beb7ab308010fffb65643e0209310afb87fdc2e1e088f0b4782e3df2b20a0f62acc22b42f3ab908fcacc5835bfd2775aecacc300412921fff672c8290410520c290fbb8323c131e1f8f058cbcb242c1a66b30f0e85a2c2e3a0d7705d2be1439cb31fbd069987ffd78b216fd0439831cc2f6e0baf04ff82c659132160d3359878741b4a171d0b67b4964130aa898e92cc58b43e5a087f4640990c4130a0c117cc46f16612920d330fffb816414ba) (ReplayFast.packedGroup 6 0x8de58497829bd2cc9b5e58600825243ffec1e5052087f241052080f064785e3c3f1ed36506bb83465a3ca160f4c74bf423a3cb0da50b45bbb14160ab0d0e0f2c7ffde5ca15ff0eff836dc18be17df0fefb4d94199e091905d283044130acd11557282b5413aa831127db8592414920bbb186d6ab96484e25fb2a8f62b9726ca0a94f972c300412920b1966728210411220c910b3b879dd59ca098506d285a2df451ace5e3b282b5b99cb09854a7282a7c1a7ef228ea72c24fd09c994e584a4834cdde1216a57c72613963e0a8ec4fc72c7ef41a66d0e505898324c1526168b598c99f1d8eca09cee872ca0151d8990e5840082a543ffe170104888235c3dae08370f1b85adc136e17b7053ba3b14160a170505ebacd958a820b36e3b2c2a543ffed365049b8203c125e0ddf0bef830fc127e1f056e226cd962c1af648e9b2c5a9546c99365844282f0de871a365854a87c142f7a09330fffa59954aca9565069182c8c2e4608a30fdb87a3d18c99565fa1c82b0d8ac9a565867fa20938acb0c0104a487ffd22ca0a410458832c415621fc904148323c131e1f8f7292645963ffe816504ff85a2dccc98165869987ffdccca08350b458322c3e161dff06db8317c3fbe80710539659962f5ec1d0f332c300412921fff43d2858b544ca0a410458832c415621fc90414830a4191e1e8f04c787e3daa49a2658bde824cc3ffeb7a54412a919416461723045187edd18cb1e5f051f82ffc10fa0a7d7c2287bfb48cb09490fffbd0e41586a8650514836dc3ceeb908d432c7ffd1f4a1dff062f87f7db44a37750b868356c2eb608db04c587e2c149608cb06e58312c5c629e24c7d2e3b14125ae024dbd2c7ef41a6616fd0439821dc125ac898c3d2c7ef41a661fff5a5285bf41a460aa30439831cc10ee098f04ffbd0e415869da561d2cb8c41b961f8b0bad8ddd591319da5f5d485afc6eea09c30b6182f0c1ab60b5b0bad8236c13160b8b0fc58292c11961fcb05f58266c2fb61e4b0515834ac2f56085b06e58312c646292a5054a82c64130a1f2d043fb59841afe81e10f4a832941a3e17d30b198265c172e17970b5d82eec3f760abb050382d1c3c4e17871c3e976cc1b72674704f764a961632098524c4858cdb94ac1e10be9835fbb94b0a950f4a83294114a17d30b8eb00141afdb4a58fde834cc3ffe88256192827f4152616930fd9879dc3f1e0bff0eff8a54de87209970bcb85aec3f760abb05038371c2f0e34c15992abc942c1a61197e846bc96137e377506ad82d6c11b6098b05c58292c130a387d046582fac2f560c4b2aa38c8c414fed6610bbfa222503c1b32597188372c3f16175b1bbab8093864b0c0104a487ffd8a4a0a410458832c415621fc904148323c3d1ed525fa1c82b0dca4ba0257b248583b8a4b1fff751287bfc1b6e0c5f0fefbd0e41586da251bba8356c2eb608db04c587e2c149608cb06e58312c5c6232314f12c7ffc130a962560f0879fcb53617d31c3e91c7b2c4b0a950fff83294123e5a9b1c3e92abcd7f5da258fffbd924197dea258600825251d8a084104488324414521fb74694bb8a41002160d1bba8356c3eb608db5c848262c10960a4b7fa887cb417d6099b0f4d8312c3d2608b71918b5984155a171d0b5a82234b5ae0a6cc412c7ffc3d6e1f0f0fbf85bfd1d89e025f274826fb404b0a950b068270c2d860bc31bba8356c16b6175b0fad8236c2d160da504c582e2c3f16084b05258232c3f960beb04cd85f6c3c960a2b06958216c1b961e9b0625bbb1464622e3176e287874113ab9316300be014161dedc5fae2858b41632098542e27d7161632098542e297efc3e5a0b0f6b308243b0b8b0a9558e2832943dee80c538a982eec3c4e0a576a28ba343638b08010f24b0784155a0b0f39ab82ef412ba171d35d693f5ca149eec586bb8346410baf850c762c25241a668745052e859742d6e170f05578377c17be08ff057fbd0e520b209c30b6182f0c6eea0d5b05ad85d6c11b6168b06d28262c17161f8b05258232c3f960beb04cd85f6c3c960a2b06958216c1b960c4b0496ba314119e0d19042ebc3143d79e8c599188b8c51e8ac0c57862c2f9c3fce16bb05dd82aec142ebc10e062c2c643d7980c58fde82f9c3fce16bb05dd8285c172e7c3728fd63d16152a1e1d044eae4c58c02167f7ba087a55800987458400bad1419021e2f4da2e53a5deb1eb458bde824cdc28a1e7d0b8987c4c11260c7706c785d7c1a7e91450f5f85a2d9a8a1ecf068c82175a0e1cd458b9c83694152a0b1904c2bcf05e4221e1d044e9dd6c16fe0ac378a2915b4194a666f2fcfad7e4163df1459918824341a1aefe0c8a2c5e75eb61e145840087925b88a1701058885c443e2208370f1b82edc3c02f4396b22b1564166dd645854a858342d86377505e182d6c2d160b8b06d2834ac2f561f1b058cbd344130a089d48f0832ddf88a17e31b818a5c42ff1fc458fb1823d41059dc458bde824cd6b0a167d059185c8c11460a8f0f2f828fc10fa0a7d7c22a4214159df845cc2282afc2f3aebb0cc22c58342d16092d0b9ca8745eb0a1e1d044e825fd0f0a323157c28784c3db6491504c5824ac17567daad7c2c2a54172a165506aa9d9d4672e08cb04c589334176a5746c3c2c2a543d160d8b0bc58262c17161f8b0465858ac3d561edb069585eac1b9637f53ed58b8c4172a08553f0282fe59fd209f104c4821c4dad5f585ecd8a87836b0b09490699b26142cca1e65064f82a7de8720ac306d285a2c1632098574dc72617b1f2160d637ca8215a10af4391bba82b0c17860d5b05ad85d6c11b60da504c582e2c3f160a4b0f5582fac3db617ab0f8d8586c3c760c4b1baaa6a15210a0d4ecd42c5a2c125af9194642a8744130a089d042ebcf043e9e0a4f047a82004111a16b505da9031c15021f630fa8820b3190b0c61058ca8744130a099d042ebcf04149ef085063c9ed1c7e4a174f0b5d962d4976a5add2d367c2163e5a7b470ba774216129e90858b458217543a1a085840082a542f7aee050b1a878d4126a))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xb3b0fb5822ec2cd60d3b301982eec19f61e070f138295c969e0a355c6a8cbf50bf2fdb9048f6e356129217bd049987ffc13e2bbb14058b1d54bb2e16b30ffe859ccc5d221bb3c9b85efbfeab40ab7caabbd54ab1eefa8f7aac2a541266d355040a827c507d2d7a957d4a4ca462e2c7558f2485d8c2ea61ff3061e87b2413960dcb05c587e2c3ed6166b10a774d5612661fff2fcf999bcb7ae0bbb051a859cc19f60a570ff2a17e4aa6e16b3048f85efc2ec608710fd197bed8e621e2d0f097e5563ffe0a3b60b48262c11965f9f33378ce5c17760cfb052bbbea4146a85f959bc8247b02ab0801054a87ffc172a08550b2a835554942375505f1828ec2c761e3b60b48262c17161f8b0f3585eac2f16166b2fcf999bd06f232fd05dd82a04dcf60cfb052b83505df521f85051aa17e4123ddc55854a87ffc2dde4d5f05dd833ec3c0e0a470fa38789c14ae62772bdc85efc3c5a87950fdc87c143f4673b37a1cac1541aaac794d82ac2a542f7a8f952ecb8300d8f2a1f95171887b2c1796098b042587aac2d562e62c7cac5ef43d061e130f6d8262c3d962e3163cafbea45ab98795bce39facc112a5377051a66e56152a1fff0b0683694130af3c10b7785c15e8720ac31bba8356c16b6175b046d8262c17161f8b05258232c3f961edb059d87c6c1b96161b0f1d8312c6eaab2490f248252412660d330fffaca5418c20c111c3e8333c15760dbb1718b18042d760bbb048f8289c132e1e07052b95ee50bf20a3504b287b942dca0a730f14857cc13a608690b59830cc3d9217a30f498e9843ee61f2922436ca5612921fff4c4a879fc2d3a0ccf17188c8c58c0217d32fcf999bc123e0bbb25578781c14ae57b90619a17e4146a16e505a2879143c521e09266966257f26240c70496aa4c412658895854ab5394152ae095053ba1393c12b0a95404a87d7d09c98095854a82175b22a160d0b45822754e2a09cf0567a3b1515ca0b050b828369551a1a715854a85ef41266173906d2a4c5416461723045182ffc10fa0a7d7ac285c15f0899315854aa34555a2aee0550d482c142e0a377579e0bec0419ddad158bbfbec050a618d15854a87ef41a660c554762bd0e419260a930b4985dfc541a6426ec8aca0151d8a179d04df6a4563ffe0d230bdb830fc2ffe09ff042e82a542d9e1f05054abd0e5782a8ae504e185b0c6eeac3a506ad82d6c2eb608db044e8262c17161f8b0525835fc11961fcb05f58266c2fb61e4b0515834ac10b60dcb0625bec05442bb931191887a54194ad804de0ac5e742d7ddc158fde834cc3ffe90e559f285bf43dfa0d230439831cc10ee098f061f85ffc13fed3650b6783465602a16bf050882a543e0a99e8d80ae2b941b4a0985544c858b43e5a087f1402bd0e58262908104e18ddd41ab6175b04c587e2c2c561eab0f6d82cec15567b47054a824cc2f721fa30f0982d8c2d6608e52abd9b5ab67cb1fff66f287c3c2d5e0ddf0fbf82bfd104ad36505828233c163209a54a44737976bca) (ReplayFast.packedGroup 4 0xb9f0b278c8c5b66aff35579a85fbbfe6b080104388b4dc3f0a1ef11cb36bcd75af25f9f23b782eec3c0e0a470fa38325c14ae1f570fdca17e4bb668138ed9ac2a54194a17ef2fcf91dbcccde0bbb0f038291c3e8e6d6b0fdc87b8cbb667dab04b76f4d6c4dea1d0ee9ac58342f3a0da5376b6b4d7b82a1e1d5a9a87b5d1bc9b535860082524152a1fff651a85e0412221629049b836dc3f6e08770b3ba34a42f3a173745728270c2d86377506ad82d6c2eb608db042e8227413160b8b0fc58292c15ae0ab7046587f2c17d6099b0bed8792c14560d2b042d8372c1896fb011718a8853946b0c0104a487ffd306a0a410458832c41562082906148235c101e0c8f0f478263c2f1e1f8f0bce8583c10ba089d06bb82c3ccd660a950561a80946eea0c557d80660d6152a8835067f87c1510498835854a87ffd406a1fdf0b1f82cfd09c9a035854a87ffd522a9fd50589a13942bfd9fd58fffa22543dfe1dff04db8317c2fbe1fff0b9ca6e54197e0da504c287ffc153a0923062e879fc199e0a950b08b8fa5b8aa09f90b82bd0e5e9d21e4904a482a541a661fff0b71a05558daa1e950bca83294123ead792557a46a51be2a2e92fcfa17e417760a3504bd833ec192e1f572c2785b943dca1e29053987d8d92e208690af98274cfc5e1ec906198262cac1e0b450f2287aac8d8e4cd32ecb833a42d062dbae36ac2a543ffeff5506ca87e545c6217e93cd087b2c13960dcb0be58262c17161f8b0525879ac15b6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1e49054a87ffd1d6a093105648335c2eee088f0b4782e3d09c98eb58f2482a5412661fff569a85e943f4a0c65053287f5c186e1df7051787c7c113e1f9f042f8297c2cbe0d5f05afb74d42d3e168b0f82af4d4158609c30b6182f0c6eea0da506ad82d6c11b6098b05c58292c1196162b0f55879ac1a5617ab062582c6543a209850f0e8227410ba) (ReplayFast.packedGroup 0 0x8010fffb86d4190217190417878bc155e1eaf05d7a6d13c36b))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| neg 22 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 72 ||| neg 84 ||| neg 91 ||| neg 96 ||| pos 103 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 22 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 72 ||| neg 84 ||| neg 91 ||| neg 96 ||| pos 103 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 22 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 72 ||| neg 84 ||| neg 91 ||| neg 96 ||| pos 103 ||| neg 124)) (b8 : f 8 = false) (b22 : f 22 = true) (b39 : f 39 = true) (b42 : f 42 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = false) (b72 : f 72 = true) (b84 : f 84 = true) (b91 : f 91 = true) (b96 : f 96 = true) (b103 : f 103 = false) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 45, 79, 85, 90, 113, 120, 145, 169, 183, 193, 206, 249] := by
    by_contra hno
    have : (pos 8 ||| neg 22 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 72 ||| neg 84 ||| neg 91 ||| neg 96 ||| pos 103 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 45 ||| 2 ^ 79 ||| 2 ^ 85 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 120 ||| 2 ^ 145 ||| 2 ^ 169 ||| 2 ^ 183 ||| 2 ^ 193 ||| 2 ^ 206 ||| 2 ^ 249).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h45 : (2 ^ 45 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h183 : (2 ^ 183 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h45, h79, h85, h90, h113, h120, h145, h169, h183, h193, h206, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 183/2=91 by decide, show 183%2=1 by decide] at ek; simp [b91] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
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
theorem Packed33Bank.L0Proof : Packed33Bank.R0.H1 := by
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
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b91 : CertH5.Sinz.extAssign p w 91 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (91 : Nat) = CertH5.slot 26 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (26, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 26 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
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
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed33Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b8 b22 b39 b42 b45 b56 b60 b72 b84 b91 b96 b103 b124


namespace Packed33Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x1e783ffa0ffd03fe0dfe82ff60d3c03fd0efe837f01f770dee02fe80f741bb80bbb04ee00ee827f403f83abbc0ab83dfa0efd062e022e81e761b9c0b9d01ce836701bf7034e0d7e8747415f805fb050e020e83fb437d807dbe09ec06ed0576873f075b40cdb067e027e816b41358035b87ab06cb411fa00fc1fcd81f300f343d9a0acc1ccde1f4c0f4d05a6875307df60d4c054d04a680530793702260fc683df417183b1b02c604c6806343d180d1bf054601468723419181e1a070d874302434021a1e0c0e0dc0418181a077d02060406c00183fea0ff503fa05faf0efa02fa807d43de81dea1af5833d023d401ea0f740775c36e816ea1d7502ba04bac02e83cea1b7d0e3a023af801d07ed41f6a1bb403b50edac1b680b6a1eb5035a055ae02b41cb5065a86cd02cd603341d35069a814d024d7804d078d41c6a06341c35830d010d4106a00341fd5c1fa80faa1bd505ea06eac0ba813aa01d505be01befe0ad41cd5066a8135003541aab0f2a052a8095418a808ab8215001543f2a0f941b9580e5016543d2a0a940495e08941f150d8a82c5074541a2b048a008a878541c280c2b830501054002a1fe407e582f900f943bca05e401e5f0ebe0d7282b9419c809ca08e5803907d941eca1b640b65c3ac80aca01650f320732c0cc814ca02650e320432f07d206be81e943748174b04d200d280a943948364b82c9078941c4a057c0bc58771025f40b8a017c09c5f8071079f41cfa067c0a7d0462c01883e8a0f4504a200a2e1e440e450322801103e161b8403850ec283610161782610061404fa02841c850642c0908110a00850f820582e03041d050482838107016040400050ffc83fe06fe7c38f807f21df906fc02fc827e601f80ef9037c86be031f7027c047c87de41ef00ef3023e05bc80de410f81af3c1cf00cf2007d0ddc0fdec3d701d7206b9055c015ce1cb80cb9025c822e002e60f381b39059c80ce074e7f834e024e402721e380e39051cc047038720c39021c001ce07d803d90eec827603b660ad80cd9046c803607d6781d606d641f7a0b5803590eacc1ab00f7a1bbd05de01dee1b980b99074c81a602a661c980c99024c822600267c3e301e3207190d8c018c8346605180919070c8286076f70e0c020c820641fd00fd30df405f480fa43bd01bd3c0bd003d21ee9057406dec01d03ed20f6902de03b4e05681e690734819a029a602681c6904de821a006f7e0fa81ba905d480ea076a41b5302d404d481aa41550015387ca03ca436520b281d29824a018a4145202281c29e0c280429001487f203f241b9302e404e483b240d90159380b207324199208c800c987d203d240e920b480349f0ea406a48252402903c920649829206e243d7a03880d89c03101d120a8902440f84c1e1036120b090e84075ef06040404800243fe01fe305f80ef8837c40be013e3807c07bc41de206f002f1873c01af40ee21b700d71fc0ae012e2017107380138871c60c7004710438801c07ec703d805d880ec43b600b6304d800d887ac41d600d63c366016620abd015e0198874c60d3005310498804c078c70e5e0618810c419781063001801e88774415a005a3e0cd004d1046887d403d440ea30da806a8805441ca00ca382940094438a20c500451821403e440f221b900391e1d900a910148872406c460b1003110e8883440784707080e0883f843bc01bc302f004f0807843dc0097bf01700e708338411c03ec20f6181d806d8416c208bc0d61c0ac012c201610f300730c1f400f421ba10ed0005ef0f50075081a84054039430650045083c840e40364382c800c841a4201201e2183880188414421fc007c1f0de001e0877041b800b8201c187b003b0415821cc00cc1c118001820f4103a00da0c3e783a82014101200e20f02200420801043f001f0303c005c0836040b003d0381a002a04390204801f018740034040a0208000001ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb330a5c844a41dea13408eb2c1b1c1dce12008cb2c103c2e0218a48f32c18041e8604b3079a82eac2802064f0efc83f1c0932069902e182d5c171e15a88cd2c113c1e9e05c702538169c081e0fe70d4045296162e18e88c52c103c0a1e05c7059383b9c08ce14f88e92c103c0a851525828a85312324b063307c5444961f4e100502a883cc2344b0fbd07a54489616b20bc28e12c16a43cf20f308c12c79a40b15102585a483d540ad21bb08de2c7914174e17d107e383df40aa211048f62c3d4c17f116c5823387a44164e067d0ae84531609fa06ca8c62c2d240a36063b0eac81b22368b04750b4283f5c2e021945897081802228b1a5107eb479162b0a06008b22c3b9c0bce0be702e38189c164e0b17022b8123c1f2e0af90b8283d0a2b0b0b31079882f442b111e858804811ca2d0b0475021b8189c092e043907dc462161e8604970247865222e0b06590a1c46c1615a613058283819ca3a0b054f0a82c7b24242119058234811d2220b041703344781615b617410339468161e920b8b0234814542a520f828802c3d241f4e05e70e5446fe608ea04150325477e6089e054f07a78171c0c4e04a702d38109c1fce14f9830083d2416620f3105e883f443b911379830082cc41e620b2105a081a023cf3046709248150a34f306010324815240c1213008c3cc3d2417160ae905aa8192416ce04e702e38189c089e060f0325819f41f0512b9823181b0a397318e10361452e60d1a17d88c5cc10e40b0910b98228815b434e20f308d9cc3d2424a206270273819241dd20ae90321811d4161e04a7031b450e628620b7902828148c178517d98366852c4097513d987a183f340bc6052c8cecc3d240d8e042702e38189c16ce040f02f3815242e3205428facc15243da212108dacc10040cc21d988eacc3d5417e20695025244566088e12688f2cc2ccc1f651659823582dac15d6066b07b583bac0a0e044707fd849a43ca1139987e981b0a3b330fa10280456660bca05348cccc11ac0cd605ea8f4cc3d240d8e042702e38189c16ce05e70908815242e3305a907e446c660a420500898cc2d241df60bfb033583dac08360f1b090c468661ff606c2890cc1b242e620ff107c4460661dea0500880cc2d0c1e260b13036146fa616920f550eb082ecc0d92173102838165417fa06d107f887ca229d3059b07b4463a60c020f43078c812641f711b698ad883cea26d304fd0cb4475a62012051a8ab4c2e440cd11969878183e0a22d3062702a7479a61db60b870e8083e2a24d30f5502c581aac30c1186983358131a20d3058b02d382c5c33511ba982a283d52275304390342476a6171a05008ad4c3ccc0b0919a9859883cc40af20b7905a881a4430511ca987e483f44166118a987818110a21530551033647ca61ed2066b02cd46ca63f020fcd031383eda2a5306030325464a61da606728894c3fb40d1a04730283819ac0b76057b0a30460a617320fd90e80844041f151bc982a487b443f011dc9834082e441f9119c9823a847260aaa064a8f64c13f40c9516c987a483f4408aa0fc907f2811d231930b650c084432616ce05c7056b45d26171617f10a2482df40c9515498aa8819ca32930b790a188164c17851649879e810341f99124985938143a38930f7d0be8451260c02044f02a78171c0c4e05a7021383cc42b1304510340466260d260bc288c4c171c089d1e898202816cc2e820ada8944c3d2c1f151c89820087d840a01188983638109c0b8e062702078153c33811d098ad883e2a2a13056b02c3464260d26062c8884c107416a6160985e6865440ce5120982c5814cc20c218e107c5440260cd605068ff8c5cc4089117f18300848440c4e04270340811441e6205a702338171c164e044f02878504231e304270340443c61eaa0b950299816cc0a0e04870335813ac0a360b3b0b98814d234e31e1105d3449c60c4e04268e38c2d2416360f9b0364816c408b117b1856983e2a37630b69029a44ec60a0205f10364456c60cd60b868cd8c3e2408920bb10364817c408e205008e58c15441f9114b187b583c1c21630b3307f6811ca2e630b4907aa81864083206c88a98c1004174204610280478c61e8604a302d181b2a246305d9076c82c5228630f4305bc82f8c1f711fd1832d816e22fa304670f4882c9c16fa15d182878150a33a3062702f383f223da30627027345b4617160ee707f38171c094e0fd7020783d3c08ea0543032182df42c21155182e6865461e0e0f6b025d479460d860b530339469463a820fc88928c3d24171605e7021b8183c0a9e121107e48190c17d20b03023a8132c0c951e9187a482e2c0b4e046702e382c9c1dce044f028783f240c960b030321474460b9a05b9035d83bac0ab51e1187e382dda2c230b2b0325468461606064a8908c183c0a9e14118a008150a3023060107a183c64085e0baf05f78187c09de04c5020887e041f720627024b44b861ec205e10340453861eea05ac8c70c2fec1ed604468fb0c2d0c0b16046b0f3086e823ac30b4302c58146c31421e61833582e4c1f261b008930c19cc1daa04048a30c2cb415d9186182d583e2a20c30b4302c583e4c20411ba187aa82d0c0b16046b05b582bac0cd60f6b07758141c088e0ffb0d10462861eaa0b4302c58146c1e36049b033583dac1dd6050705fd8151c34431ac107c5816ac238204730810c10cc0d851fc185b38139c0b8e062702278183c338314010321447061eaa05ab02a9819ca35830f550355814cc08e514c183248152409121f41857881a022e83056b058346d061da60bb289a0c13440a011d4182e383b9a2a8306c3028083fec1dd60aea8b20c16a40a851a4182e38189c0d8e04e70c20c1a04091206488fc0c153c280211808dc0c1804084e04e7034083c240c91118187d38179c0c1e1a81879882cc41e92064302a1817a41f520fc88b80c171c0d8d1b01828382eca260304f10340474061eaa0b9502998121222030f5505698179408091a01859c81a0224030fc902e881a0228030b8b05d583eac0c95) (ReplayFast.packedGroup 6 0x69d024483b722ad70f0f024781a3c0b8e0627025382d9c0bce0f2709fe461ae2cb20b428835c18040a4e06970340812e40af11dab82c582dac38ea102c88d5c44ac0a9204e70313810dc08ea049f07ff82dbc0bbe05ff027f818fc3d6605ed0dd4868ca22570f4907ff812c40ae20b7102d4813fc16de05df02ff82bfc093e06af031f8117c3d9605ed080a47b2e1eaa05450be18100416921ff307e1813cc25160b5305fa8682c375a0673028382c1c0cd6056b028d815ec1ef604fb020381b241f3a0b9d031183ef4093a055d05ae83e643ce60eed07a8814022517060107a1848cc3e6619d90908811d40d0206270f5983edc091e064905e18128432111a0b87aa82d4c35e60673057285bcc3fa51ff387aa8774c34e612330d7982b9409a61fd3033985bce2e820f468d79c2d240b161e7302398141c0cd6051b05c38131c0d92143307c5455ce08e617d30e848141a3ce71fd502c5459ce0b2619888d39c3d243e661133023a87acc0a92064902d48150c2422040f03138171c1dce17128f59c2e2c16ce04e70fe08171c0c4e0b2b0227854123e670f49021b818dc0c4e04a7027382c3c3429113387a481aa408d21f588d19c3c742f8512338be1818740cfd143387aa83e5420670ffd021547f4e1ee61a248be9c11cc0856186902834774e1fe60b65093e83bfc36a51ed387a48192416ce05c7077383ddc15ee0fc9034e8140c15b91b538b7183cd417fe1f7d05bf818041e860fff0dc9812640b32051f0a008193c1f8e0ed702d246e4e3a261b130a008113c0a9e0f4f02e38189c094e0b6707f3815242e2606488849c69e416e20fc88b89c4c4c1e911b1387ff813fa2627157d0dc04744e1ffe04ff05a18162c280206bd034181abc177e18e3020082d0c08c60b630f01861d40d9a050105ba82f042892067e8b71c2ffc2ac60b7f07ff8758c09fd18e38361857f41df613bd033586c141f151d63835e85f0a2ac70b7f030083d0c2646049902cc8162c17160b250b9181a24083e15fd020583e2c0a9612a302d2815543d47064b02278171c294912a3856b8175c0b8e062705b38550c0a9117238324843241749132387ff813fc1686058b0ee181b0c1df6066b0283819cc21ba04728c11c189c086e054f0ce445f0e32ba0bbe8de1c2e2c089613688ee1c3e8c338515c3856c81a023387058b0cae82efc34860549032481a240a12057f020583e2c0a96154303138790c3701154385c58179c086e11828f21c18043b060f488d21c18041e860b6705738171c164e06c7078781a5c31060bc28ec1c3d040ae219d10c424460e0a9e064b07a4814240aaa0fc90354811d23107059305bc815e415b21a008d81c2e2c086e060f02a7811d42c220f828f01c10041686046305b1861d40d9a0f8102e64400e0802066105e681504177113fd82a4865f40c9115fd85a18162c0d860efb02fd819ac0ad6050702c3811cc17960f0a8fbec2d0c15d6102d07758118c3431157d8284854f232fb060107a4812242679167d859583c0a34fb04cb057e449f616860b870223819ac1ed6050705fd84ae408e513bd82858182c327915bd878e87e02337b060107a48113c0a9e0f4f02e38189c094e0b67021383f9c0a920649099ec1a041612153d82b883f22327b0b4302c581b0c387a0efb05e587a12387b0b43036182c2c2a1205fa8feec3d240d8e042702e38189c16ce05e702a4819241ee20b0907e444b760b8e0f0e8e6ec18cc2cb914dd83358141c20a910dd85e585ec23ebb05cb07c545d760ce616090783815841ed60bea8caec2f7c0d5e053f0f4e4597609a60f8a8d2ec111c1f15125d820082d0c30ea102d023982f340b9a050705c6819ac0a020efb02fa81b0a3d3b0aff0b4ec10041eaa0b43034f83bfc17fe1f2d026182bd43d5a0bcd0366818841ea61bad02808160417021fed05c3819ac09b60507093047fb60b16126903398141c160e066b02b58146c0b360b5b03438131c15b60407031182dcc1f16176d85a483d543d8a040507bc82b5409aa0ee5029981b241ffa042b034681b4409160f69079286092375b046b05b5819ac1ed6050708ac819ca3d5b0f3b025d861d40cd60f6b077d82e1c1e0e14948f96c2d0c3e1a182d036183bec17f6066b07b58141c088e126902398162c15a619248c16c16342f99102d8235879d416d517cd88e6819fc339a05cd07e9861d2339b104d09664473609a60b75036687cd430e912cd858e83f4c0802058b0c3a811cc0d9a0507077a819ac08d6060705c3854c40a020eef056982f0408421cf507c54413608021269035983e1c088e06470c3a815ac1ed604eb036682dec16d60fbb05ba83bd4165a1ed48f86c2d0c341a126905c38111c0cd60f6b028382fec27320bb28d06c2d0c0ce605070783819ac1ed6046b02dd83bec097606c30dba816340d9a0b75077a82cb41fa61bd48e7ac172c17a61749027182cf40816057e8dbac10042a92160907c68606232eb058d0361445d60bea1da88f3ac19ac1ed605070223876d238eb0f6b02238649230eb0f3b025d819ac1ed60b870783876d624d204728adac100416a60f7505d981b3416da062102d6816040a0118b588c087b440c911f3585a18162c0cc60bd3036686da41f1519358a98811ac16d60aeb033583dac1dd60507022383fec39291fd587e9818cc38a91bd58200811cc0a0e066b0235815ec3dab050107e082bb235ab060107a18152416ce0f6702738171c1f8e0627036383c3c0d4e0bd7021b81a041786047509188170238ab1f9507c5451560d860bd307c5441561fa604728fcac2d0c170e0447033583dac0a0e0bfb0f28446561e860bc305ec850c2352b06c305e9811ca392b04730a4ac2d0c0b16063307e983e2c238206c2898ac1804084e04e70324815240c121f408b0ac77941f151a158b2081522242b0b650777470561716044b027e862a2202b0f490254870922fcb05fd07c546f960b8e05a709bc4779609a606728af2c3d2437920649035484de435cb0b8b023387a44164e04cb0ae8443960802)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb870783819cc16a604d30a2a4ff060b1a154097e0c3d0c33fe059305d1814b257833dc107c54cf061fa6058d05764f7061eaa05e50d3f82b4c3c0939c183138109c418131c183008153c3bf2062705f08138431e13ac185a18f3040cc605630e884f306168604730c3a83c1c0b9a0f6b07b187f424183060105b083b840d013741820083bec1ff6066b07758116c1e760aeb02dc8173420061b1894a0c13e43171314187aa86f3c470204730243813ac167615989520c3c741fbd32419a008122a4483147f02bc4f1060d860b530a704d10616920f5502c58191435821d610d798141c0d920fcb033582fc40da214e891c0c3d541faa17310eb4811ca4b030ffb098c8a6061dd631818575854c243030ed307d94fa060c7205390bdf4da063a0a0b8a9340c405437913a818eed8500255030f43024b8123c244a0fb89640c673c61013481828d880040cd60b5309824c2060c020f49026286efc2802044f02a783d3c0b8e062702538169c0cce0b67021383f9c0a92064907e48c804440204e9077882d040c613201884983d2244030f49098a83dc41f91340185a183ff4206606d105b183bb240030b43028d83c6c0cd60f6b028382fec352919ff830083d0c084e049707db8123c178613d90349818b4089a0613034081b040cf11d7f87a4845fc1715197f822681a0222ff0f7d05be868441f911a7f856983fe224ff04e105f081a0228ff060107a183ce4167217bf8ae182f0a377f1d6f099f817b424a2062702138139c0a9206490f9f83d242bca04750d9c845123e7f0f4905748427c1f91133f87a482dbc0bbe05ff024f818fc2fbe15df0c1f83f243e3e0ee68c1fc2c240c92189f05b345f7e1eaa178702a285f0a3bbf0b330da04577e0c020f4905c5855ac3bb61fdd0a4f82d9c09ce05c7031383b9c0c2e0af702e78183c24a20fc905848140c30f20f8307f4819f40c96139f02e8810c40d020af108cf44e7e1e86068b079583f8c0bb9119f87a182f0c0a1a1ad48d4fc19cc08e604d30f394527e298206008c4fc171c263d109f8df283b9a3e3f05c705b381a240c91131f87a483b9c0c2e0fc9030083d0c16120503032487b4c16ce05c7025b83ddc15ee069d026e8104c23de0f2102a6447be0caa0fe88f77c3d241e3a15bd0de4862d40c4e0427027384de42bca05a70d9c869423adf0f1d09288189c084e0567027383cdc0b6e0fb702a481924255e060107a482bc4262a068107e4812841dce0fcd02e3811743a4912af830083d242a5e1a2f034083bc40c120fc90b68810943109152f8d17818041e860681025086fea345f060105808130427b20fcd034482d323f9f167d05c545f3e34fa0b8a8de7c162c1f160b870a6e87e52339f0f4907aa8162c0b92042909d381aac0b560ed505ea810d420ce1b1305b78177c0bfe0aff024f81abc0c7e0f8b05c38111c0cd60f6b021d82dac1fb60bfb0ffb82efc391e04e70313810dc1e3a11330f59811d2391f060107a483d0c0a92064902b8816a41ee20f1d0f4c848440d020627025083edc091e1407031683f341fea19888ffbc18041e9a169d0c7b844cc3e661e99023a87acc0a92064902b881a04091217868c7bc5e1c2ad61ddb087d8167439ae04750eeb8117c16e2054905b383d9c09ce0ae702e383f1c0c4e0b27036383d5c082e0517026b82cdc09ee0f8f036783e9c0d2e0f430d1b85cdc164604d905bc45cde0c020f4305f982f0c3af6106b034083b8c0912149a8d1bc180417160625029283d640d1206a502aa81a042936064a8eebc2d0c1e86181702b9813cc0d860fa30fab82f0a39af0f490354811a4175211668fabc2e2c08ea129705b383d9c09ce0ae702e383f1c0c4e0b27025b83ddc15ee06cf034b81a74352e15250d818192c0906062b056e83d740912054c8d4bc705c1e851297830083d241e8605490324815c40b5204890b6d81a040d8e042702e38189c162e1b030a928705e0a4606a305bc4605e3fce04b10ab347f9e0802060105c58152416ce0f6702738171c1f8e062703638105c0c1e1a05023a8559c0ce2050105e081a043af611c88ab3c3f14164a05c488b3c15241ece04e707e38189c082e060f0d02819a220cf0fff02f6813fc22661d0689d3c3d241eaa0b8b0a2383d940d520fe5028a82ea40a920b6702738171c0c4e044f07d38183c0c9605cb086381514344e05ed07984689e0bfe05df0c1383c742265182787ff83dfc1f3e0fff0ae3811fc3b8f051d07984571e0b160ed303398141c160e066b02b582e1c1e8e1fd307c54431e1ffe1b470d02813fa368f1b1307aa844cc0bda178702a2818fc0bbe05ff024f82dbc2f85144788d5873ec362613870bc3c15fc1fba0bbe89c3c3d24290e05a902a482d9c09ce05c703138113c086e16068a43c3c743e660543023a8103c0b8e044f0d034741e0bda1f33023a87acc202a05488b03c11d4340f1a9b02a4815c42bf5140787a1848440c4e0f3707db86fee0c5a0fcd0791812322bf70b8b0dc0815540c4e064b07fb8183c37851cfb8ab58776c0d12157a887dc10dc25d6062702b88139c0a911d7b827e855a22af70b8b032482d9c1ece04e702e383f1c0c4e0f77057b8105c086e060f023a83c5436261eb302f686cec3976064b0fad813f434751cbb85c58112c16561b03056e815f40d391b3b85c583fcc0c56064b02a5813f41f060efd091d468ee0ae21568891dc177c15fe05ff07aa81154173e06450599855cc0b151ddb8227866f40b8e04890f6dc2d9c0c9116db83008133c0d9e05c707e381b1c1ece18408fadc180417160689032482d9c1ece04e705738171c1f8e0627059381b1c1eae044f020b8145c09ae0b37027b81b3c1f4e069703408192c25361b128d4dc3c743d65129b8f5983c7429370601027e8746c0cd20f710c7583c840c611d1b830083d241e8604a9032884fac31d6064d035082f0c2e460bc5077981b2c0d46052489f5c5bac232a05f3032e81b2c08da0b0c8b75c78c415e6065c8975c18041fae1a41021b463ae0c0206c707bb82bdc0d02) (ReplayFast.packedGroup 6 0xf1d14ecc13140c22207090ecc3d340bfe36d8976cc2c74224936d9857f8ab624db305f918848116255b32f590d894cb660c020f59032c81a0417a23d88926cc189c71b30427024b8123c41b305791e6882de25eb30b1916cc817b4163a06af10d88a664087e066f026f83efc1ebe0f2f07aa8e1640a8a1ead11cc8f6845cd2040105a181734179a3b4902c6819046511385987aa8175417aa1ead02628d88448922e6902e6816345362125c91ccc2bbc098a362096ccc86640d5e2389033f4e66608aa13a894ccc2f3c4712056e90ccc3d54095a366907d28175417aa06af07b782f7c1dfe0bff148c82ed417560fab029f818041e920b8b05bf8192c0a9e062702138d4640a220b111cc44d4667232069f0ca24e4667d5223a8948cc2dfc0c020f4905c58b5a466d20481028882c441e22049107e7814bc1e020bc90262810440a6205a705d383e9c08ce05c707e38189c164e055702fb8113c166e0b7702738143c69d230f1032181a241e061fcf025783fb40a5620a905c2843940c5d34e985c582cf4097a04af1b2482df40c96055507f6882a421ca13a903174cda60bbe04c502088b9225ad30eef02ef82dbc1fda1ead0c9a8ed241dea0bcc9734c82a42a6136698357816bc1ede0f5502a282dfc0bbe34689634c8ea4280134699854812ac0b6a0bb505d583eac5d5205a105ef8faa46752053f11d44cea61dfe21a891d4c3d24089e0f4f0a248171c094e05a707f38f42243530bff0a004faa6163e2f709754c2dbc17be053f195481044719132a9877f83fb43d5a05cd02c6880a4173e0bff0f324c2a674922f289054c76ac15a61bac9794c2dbc6792058905ef8af240a7e2d29058f8f9225a530fed0f568d7c40b9a058d1014813141dfe04110cd2846044a92062703218150c084e0b7d05ff82e2c4de2064b03018167a40530b43059987d8424ba39a10e5c849a257930b3d1bc44cf26168638c9093482e1c088e066b07b583cec16d60bfb07f681734734219749364c2d0c0b160f530202843c4084612889664c18540c0934c9879887124411138c987f687ab40b9a058d092e82db41eda256107774ed2608020b4307f687ab46b123da11fe0817324a93040f02878171c164e04671c244f9261e3e21f09724c2dbc6891364987a18ea240cd93a4982d08177c16de0f6f05bf8131468930fed0cae4912647120aee9c24c2cc41e6230498228815440c021d6507a44de266be2057e93c4c3d540c6a17310eb4886224713041d10d84f6260b2e055718f84d6261fda1ead1c844e626176a140113a8814c243130bed0d4f4fa2632ca0bd102a18b8c416613a8987868128c0ad93289836188a261df60bfb033583dac08360f1b0ff84a2261fda149511c0482261e9205430bf88103c0a1e05c7059383b9c08ce3d09859883cc40ba21cb09284c189c6b21390987f682e340b993109820083fe4088205f89704c100416920f55031a849a4170e044702a3819ac1ed60eeb020d82dac093619b09004c3d241716044302818180c1e5a0fc90325842a40a2a1e3107864d7c61fda068d0f568173253e3061107f74c7c609f2068490f8c18041e8604990c644dbc662e237b09378c8bc4314a1e451fb886b9245e31e450de2840542fa134f182a881144240138f1859883c840d0130f1828c82d940c913f7187be8150a5ee30b8b05f78187c1e3e1ea295b8c3bec17f60ffb033583dac1dd6041b078d82bac76a131718213862240c4e05e702a7875fc24213a718cbf82f0a54e333b103004c9c61e3a26810f774f1c60b16057b05bd819ac0ad6050707c38eec240e31f81031383edc4f6137b1893f818024f632fc10c424eec608e61cdd03394cec615c20fe103404f6c66d02125096d8c18041e8622311b1881a0253630f6d05b689642436306b902ef8dac25d6311690a004dac616de375107aa8b0c4086a1269195082e1c1f0e04470a98819ac0ad60f6b079d811ec0a0e0b7b05fd81004168615b50361816341fa606cd05d9813d40d5a28d107e08cf025c63057d0b624d8c60c720bd11540815e415c60f849118c15641f220b049618c10041eaa0b4302c58d34416ea05450769898840ce606cd028382c1c0c42066b02b58a3440a36059b05ad83bec0d0e0b87026382b6c0b020b81088083e2c0b1a176d03614f3460c023e8107a14d3461eaa153102a28ca8251a3040102b0866640a013f51825986a5c0ba537518dd48e5424ea3118902d34ed461f123d5102244cd461dde041116404f54608020b4902d883ec427613951820082d0c65422851093482e1c088e066b07b583cec17f60bcd02e683dd409ea06c307c68140250a3040105a189884179a05cd07ba813d40a020f8d036183bec0cd605070c944d646084e194492c8c3d5416860b1d1388810d424d20b8707c38111c0cd6056b07b583cec08f6050705bd82dac17f633c1036182dbc7b4239a10ada8db824e2326e105b782d0c0b163a1110d0819ac0a0e1ba90339811cc1fa60633036182fec1ed604470bd84e8461eaa33e113f082d4c1eea0545020087ab45b42110913508f6840d9a058105c685d724fc3056f0dd487ab45ac133e1820083d540baa1ead16d08f68473420581028082e340d9a0f751b70c15bc6ac126e19190819bc0ade1ba90f568d3847b4235609a70c2d0c0b1621a103358141c08e610b107e9818cc0d860bfb07b583d6c088e0f7915e04b5864ac235619b1082bba4ac30b4905a18162c7b4221a103358106c0a7605070339811cc1fa60633036182fec1ff60f6b077583c6c088e0aeb0b9883e2c2a62044907c482d2c204a0bb103644f6864b422da18ed58154c375925a18a988e68608020bcd08ba8173243430b4302bd83bec678206c29350cbc8436b20f751e504ca86375a04d312504f28616863ac11ba081b0a4943058b05b5861ac205a0f6b05e9869725e430b4305e681b3436b2186b0331840b246431ba905a186a7c0a0e0b070335815ac0af60efb033d8cf0478813621820887a724c430b4302c583cec09761875033583dac1df6))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6110fc08189c084e0fb71832819fc0c020f430fc08189c084e0497079b816dc1f6e048f13ec8777c0c5a052d05cf8f0e4174631f91ae64b0b60bda0b1902628ff34405a3fa5137c480b61fda0bbe9fe6c3fb4177e15bd03138109c1f6e3065137c48f362a62063d17044b736716a10189ae6c1b04091925cd952681a7c0bbe0f55031f8127c0d5e0b6f029f82bfc0bfe38cd032282d14173e0611177a82efa719b364d05df8f9340bda0b1d033f8ed3408220eee9da6c9a94092610191bda83bec17f60b9f033583dac1666050702238ecd27c9b250915dc4b9360d723c0c9b26c3c746f62127115dc4a9360d3e049f1686814fc0c7e344d835782dbc15fe05ff02ef82efc1fda1ba9134683bbc6e4a0513080c8a6941df60bfb058e819ac1ed6067f02838111c24d22f251e8682e7a4d1b370d11868144c092610191bda83bec173e066b0283882345e4a36a49046caee40c4e04271f524dc3624d2044707b582fec2032230d831e8c6e27a1b3e0d07774b4361e9a060107a18e2940cea0575152086ca27c1b049f05ff818fc0d3e06b9029f8c9c4177e3c0d977a83e940aca121505b781abc0bfe0aff1ffac117c7dea0f55031a83f542e62051b078d8126c0cd60f6b07758141c17f60547080c8a2227deb063d1a7a4bbd61ffe0b6f0357817fc15fe04ff058c83fb4375230f49a7ac876420320ffb14c08adc261eb37b50777810445aea14010f328153c0d0606271a528144c71b12d7595728144c1e2610191c6c83bec17f60627033583dac086e2ed905cd8136c0a0e0b4707ad8111c0cfe0f790934811540b16047507b28fcd26f6b063d10ec8144c20320efb05fd83fec0cd60f6b07758106c1e360447057585cc424d21531185a8117c4a6a0f350a0082eac574a054f0ca289362716b22a505d889602616b0f5502328ed427e6b0ed307d989b643fa619249d9ac49a443012b3582628651458d22ff89e9ac50047ff239c102a7494d60a260f13080c83bec0bf60bfb0335815ac1ed60b9b026d8141c0bb60f5b02238d054712a31551aea8651464aa0bc7021382e7c1f8e062705ab8179c172e16c9027c8e6626bab2ed505cf8115471b20475031383f9420092ed587a48855420d2041502e382ccc08ea06c70773811dc0bee0f0f022783ecc0caa0f2d16fc8194c1da60fc9078b819fc09fa0fc712a4842e4166e0b7703678d65262ab37e51b52485560b160b8b08348171c1666044f1dec83eca64ab058b0ca2817840d8e0bc702138171c1f8e0627029b815dc081e04cf05fb8179c0cee054f1aca82cd45cca2ba49acac3d2417160475032a815541f92064b02a5813f424120fb3032983b4c0d96067f1b52817cc40121c149c4ac3d2417ca065917f2811d40caa31150ca281b1c084e05c703138115c0bce0b9707e482be40ca22cc8988ac3d2416f21645058b83c5c1f9205c707e3819440b2e0657057c8b322682b0fd7021b8171c0c4e06c707878125c65492fe5822a86d126fcb0f5502c583b4c1f660b3305cf83de408720455136c83d940bca04750da283e2c1fae05cb02e38ae9465b12ae599a882f745eb122e5878e8e2940c220b3102e883cc408860f3d029e85f3c74ca346507d682f1c1e4e05c707e38129c162e0bb7035b81a3c4fb2042d02bc83ce416992e6582e583e2c15a61e589d32c3e9c0bce060107a482cc469e21dc69a32c2cc460921dc69c32c2e0c1f6a05829832c8ea428023e389fd2c2c646de12fa585c58608c4f4b042715388d7e2574b0b8b03638109c0b8e062707eb8153c28021bf894d2caee45df206271f52c125c091e2df89b52c2c740cfd26a598dc818f4098a33509952c65145bf122a587fd83bac630222889a52cdc947ff231b89c52c2c6473b128a585a18162c08a60b2c9f92c2e7c5e4b0b3310c04dc9616ca04c516404ec961e6a04b502da82ed428020bab07d58ffe416de044f03278153c169e05c707e38189c164e05a7058b8115c0b1e0b5705c78109c091e0f9718c283bbc16920f5502c58177c087a05ff057f82c747ea2067f123c89e2447f221891e38854c40a0e0b0707838121c0cd6056b07b5813ac1fd60edb05ed81a1c170e04c7034d82b6c1e8e061b059d8f91409aa2df91cc289614173e0b3302ca82e540d920f8b023e8134c6ef13e4587aa814d4608a3df905cf883645b623985027c8161409ca0ee507ec81b143189304585a48b7e4730a258505cf82ccc700a04d1036887224081206c9035882e224b0b2db114a04e6161e8604b31d7c4c6163cca23a9059883cc416a20691077782d241eaa058b07ff8177c087a05ff057f819fc173e2789085888fe478e20b33028382c1c090e066b02b5813ac1db60afb034382e1c098e067b059d8f7e4700a059505ca81b241f160403023e8134c1dda04cd05d64e0161eaa0f05029a83be476f13ff99f7c85e1a5ff30b8b0cd2895244112064305be854a247f32af902c54f7e61666297896fcc890416f135f9824b8123c310a27d911204c7e61e8a31c1139c4fbe60b6a3a80977cc109c5d6238f8937cc2fb40cfd3af9857183cca55f3051b024d8d2040cd60eeb02838151c2c2938f987a481b1c33b2188902e383ba43db5377982c8899e41e513b7985a483d5409aa0ee502f281b2437d21af319208c50252f30f55024a814d41dca05e51a208c5024cf30b490264814a40c520b29035889b2438e21e88923cc11ac16d60aeb0816819ac1ed60eeb02838111c1ff6149495dcc10dc0c1e1211032183d2417163db1092882cac320931b990ec8b2e41fde29f10262856f40c4e04970332863a245730f1d03328a7625973060107a18dce40cea0575152083f7c098a06110d944dce60cca25d8939cc1804171619651f448150c0c860681033e810342c92064b09ec8180c16993e3983008d32467b22088931cc14b40c5a3c39036082e8c74e13c3983008e0e408f206a103404e0e61e8627d90296818b408f2060d030982f0a4fb3167307a14ef660c960ad30fae4cf661efa0fad022885f4471e20fcc92ecc2efc73b3) (ReplayFast.packedGroup 4 0xbff029f83bfc5a3936dd87a4819944f4a062707d38179c086e0ef707fb8183c0a9e0b3107988500476ba05c905d4870545f493b5d87a483f240caa05e91172811d25abb0bbf058c8b97424d2044707b582fec20322f58972ecdb6409261019026283bec0bf60bfb07fd819ac0ad60f6b07758106c0a0e0b7b078d82eec088e0aeb1e8e88e74083a2f2491cec19fc514a0b1d07f688a740b4204110ca283bbc084e173103138c2d40a9e045f0a008c272453b23a90a00882742e621531185a8117c613b0565129a482760b160eef059e815fc0d1a0b3307d9813b415a617e49e8ecb934173d2d1d858c88ae4177e25ed1a368c874098a194502138189c0a9e1401033289732643b04c507f68fbb43f02062702138125c091e2fed07d2883b468992fed93f68edb40cfd27ed959a88ea40afe14011a2684854087a2dcd18dc497b61eaa0445032282d14781a0b9e9f76cd1b4163a067f1db683e94098a344d0a008113c0a9e05c7031382c5c084e048f1076cbdb40a262df897b6cc6e47a6a063d07774edb60d7204c51ab68c6e4764a06651a264d5b60a261019077d819ac0a0e2a6d02da850040a9e06271c6c8fc9254db344d090a815947fe93c6d83008cab41e85346d830083d541e8604ab05ea849a4170e0447033583dac0a0e0b6b05fd83bfc17fe053f161682c64595a0513080c82efc098a0f1d030887e040c4e04271956c125c1f6e048f131c4b2b6615a0bbf026289734479a12149856c3c74098a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x53f131e82c6417ba2e5c973ec2dbc0a7e0bbf031f8f2f45479327d82d783dbc16fe06af05b781a7c1ffe27bd02f78197c15be2dbd05ee8d8f24f7b1b13024f88ef40c7e2dbc91dec2f740c7e21dc96dec96f41e9a2ad892dec1abc16de069f145e82ffc16fe0f6f029f83ffc1dfe04ff05ef88774797b0b19078e814f40c2204c51b6e4a2f61ffe0f3f07ef81afc167e046f02df8a8f417ba2d3d076f8bd640abd2d3d87aa8151443b20faf07ef82d7c1fde04bf05978b5726c7b0bdf131ec16bc16de21dc951ec877416be383d1a1e82f7c7149343d835a82f7c4571383d87a482e2c0b7a0bbd058c83c7467ba0b83020784b744fb133dd830883c74098a386502078183c0b8e062703638f1b243bb) (ReplayFast.packedGroup 1 0x5df034f816bc1ede0eff0d8986ea417fe0b7f024f817fc0d5e0aff05ef8b9f41e9a0b6f031f8c9f420320bfb07b58111c24d2))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| neg 22 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 72 ||| neg 84 ||| neg 91 ||| neg 96 ||| pos 103 ||| pos 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 22 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 72 ||| neg 84 ||| neg 91 ||| neg 96 ||| pos 103 ||| pos 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 22 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 72 ||| neg 84 ||| neg 91 ||| neg 96 ||| pos 103 ||| pos 124)) (b8 : f 8 = false) (b22 : f 22 = true) (b39 : f 39 = true) (b42 : f 42 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = false) (b72 : f 72 = true) (b84 : f 84 = true) (b91 : f 91 = true) (b96 : f 96 = true) (b103 : f 103 = false) (b124 : f 124 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 45, 79, 85, 90, 113, 120, 145, 169, 183, 193, 206, 248] := by
    by_contra hno
    have : (pos 8 ||| neg 22 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 72 ||| neg 84 ||| neg 91 ||| neg 96 ||| pos 103 ||| pos 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 45 ||| 2 ^ 79 ||| 2 ^ 85 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 120 ||| 2 ^ 145 ||| 2 ^ 169 ||| 2 ^ 183 ||| 2 ^ 193 ||| 2 ^ 206 ||| 2 ^ 248).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h45 : (2 ^ 45 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h183 : (2 ^ 183 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h248 : (2 ^ 248 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h45, h79, h85, h90, h113, h120, h145, h169, h183, h193, h206, h248]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 183/2=91 by decide, show 183%2=1 by decide] at ek; simp [b91] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 248/2=124 by decide, show 248%2=0 by decide] at ek; simp [b124] at ek

end Packed33Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L1Proof : Packed33Bank.R0.H2 := by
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
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b91 : CertH5.Sinz.extAssign p w 91 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (91 : Nat) = CertH5.slot 26 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (26, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 26 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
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
  have b124 : CertH5.Sinz.extAssign p w 124 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, false, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b8 b22 b39 b42 b45 b56 b60 b72 b84 b91 b96 b103 b124


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 :=
  (Packed33Bank.R0.main Packed33Bank.L0Proof Packed33Bank.L1Proof)
