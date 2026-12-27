import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  (∀ z ∈ ([(7,true,true),(45,true,false),(7,false,false),(21,false,true),(31,false,true),(31,true,true),(43,true,false),(55,true,true),(47,true,true),(52,true,false),(41,true,true),(42,true,true),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(7,true,false),(45,true,false),(7,false,false),(21,false,true),(31,false,true),(31,true,true),(43,true,false),(55,true,true),(47,true,true),(52,true,false),(41,true,true),(42,true,true),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ (s i == s 0) = true
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed34Bank.R0

namespace Packed34Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (.fork (leaf 1275125763) (leaf 2348867587))) (.fork (leaf 4496351235) (.fork (leaf 2348900355) (leaf 4496384003))))) (.fork (.fork (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611))) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9866092675)))) (.fork (.fork (leaf 13087334531) (.fork (leaf 9866141827) (leaf 10939883651))) (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 13087563907)))))) (.fork (.fork (.fork (.fork (leaf 955748349207967563039883952259) (leaf 1089541)) (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 20341569134595)))) (.fork (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20341837570051))) (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379))))) (.fork (.fork (.fork (leaf 37935634227203) (.fork (leaf 77524764762243) (leaf 90718904295555))) (.fork (leaf 81923079708803) (.fork (leaf 90719709601923) (leaf 108311895646339)))) (.fork (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443))) (.fork (leaf 12644987756547) (.fork (leaf 39033266823171) (leaf 12645390409731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091)))) (.fork (.fork (leaf 78624276406403) (.fork (leaf 83022322917507) (leaf 83022725570691))) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227))))) (.fork (.fork (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 1122313))) (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 40133315338247)))) (.fork (.fork (leaf 22541666164743) (.fork (leaf 13745036271621) (leaf 22541129293829))) (.fork (leaf 40133315338245) (.fork (leaf 22541666164741) (leaf 22541666230281)))))) (.fork (.fork (.fork (.fork (leaf 40133852274697) (.fork (leaf 40134926016521) (leaf 40134926082057))) (.fork (leaf 79791760605869319544422404) (.fork (leaf 92919001325703) (leaf 110511187370119)))) (.fork (.fork (leaf 110512261111943) (.fork (leaf 92919001325701) (leaf 110511187370117))) (.fork (leaf 110512261111941) (.fork (leaf 110512261243017) (leaf 118482109704489460334379140))))) (.fork (.fork (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051))) (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 94018647187587)))) (.fork (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 24740152582149))) (.fork (leaf 42332338626565) (.fork (leaf 24740957921293) (leaf 42333143965709)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42334217707533) (leaf 81000834017453136196747268)) (.fork (leaf 95118293049477) (.fork (leaf 112710479093893) (leaf 112711552835717)))) (.fork (.fork (leaf 112711552966797) (.fork (leaf 119691183116071077963448452) (leaf 1171471))) (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 43431850270727))))) (.fork (.fork (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863553039))) (.fork (leaf 43432789794823) (.fork (leaf 43433863667727) (leaf 81605370723245044522893318)))) (.fork (.fork (leaf 96217938911367) (.fork (leaf 113810124955783) (leaf 113811198697607))) (.fork (leaf 113811198828687) (.fork (leaf 120294539230241169366663302) (leaf 120295719821861886777966726)))))) (.fork (.fork (.fork (.fork (leaf 9346855575561) (leaf 82209907429036952849072140)) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 1204243)))) (.fork (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 45631544647683))) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227))))) (.fork (.fork (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941))) (.fork (leaf 46731190542357) (.fork (leaf 46730922074117) (leaf 46732801155093)))) (.fork (.fork (leaf 46731190509573) (.fork (leaf 46732801187861) (leaf 46732801122309))) (.fork (leaf 83417800140907063963435012) (.fork (leaf 86321931657349) (leaf 99516339658901))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (.fork (leaf 99516339626117) (leaf 117110136283269)))) (.fork (.fork (leaf 122109329903209914249134212) (.fork (leaf 122109330011298504329281668) (leaf 1237015))) (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863))))) (.fork (.fork (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 47830836371463))) (.fork (leaf 47832447049751) (.fork (leaf 47832446984199) (leaf 84022336846697872777953286)))) (.fork (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823))) (.fork (leaf 100615582834823) (.fork (leaf 118209782161559) (leaf 122713866609000723063652486)))))) (.fork (.fork (.fork (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 31337759301653))) (.fork (leaf 31337759285257) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)))) (.fork (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))) (.fork (leaf 119307280507029) (.fork (leaf 119307817394313) (leaf 123317222723171364021371016))))) (.fork (.fork (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536))) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154)))) (.fork (.fork (leaf 2080612379) (.fork (leaf 1946378259) (leaf 3959660571))) (.fork (leaf 6107144219) (.fork (leaf 6107160603) (leaf 1812094987))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3959644179) (leaf 6107127827)) (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 698225385127853240133640929290)))) (.fork (.fork (leaf 10671595675) (.fork (leaf 10537361555) (leaf 12550643867))) (.fork (leaf 10671579283) (.fork (leaf 10403078283) (leaf 12550627475))))) (.fork (.fork (.fork (leaf 14698111123) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173))) (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 33537051025421)))) (.fork (.fork (leaf 85837127663781805736230924) (.fork (leaf 88521223397525) (leaf 88521223397517))) (.fork (leaf 86322065875085) (.fork (leaf 121506572230805) (leaf 103914386186381)))))) (.fork (.fork (.fork (.fork (leaf 124527476834463938610626700) (leaf 1302559)) (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351)))) (.fork (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 52231030431771))) (.fork (leaf 86441664369572614550765582) (.fork (leaf 88521357615255) (leaf 88521357615247))))) (.fork (.fork (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311))) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945)))) (.fork (.fork (leaf 53330676293663) (.fork (leaf 53330676293661) (leaf 53330676293657))) (.fork (leaf 53330676293649) (.fork (leaf 106113677910169) (leaf 106113677893785))))))) (.fork (.fork (.fork (.fork (.fork (leaf 125736550106432867944038544) (leaf 1335331)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787)))) (.fork (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (leaf 1351717) (.fork (leaf 55528894308389) (leaf 88255274378863047984037892))))) (.fork (.fork (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413531813) (leaf 95119098552453))) (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349)))) (.fork (.fork (leaf 125905424130181) (.fork (leaf 99517413499013) (leaf 125906229502117))) (.fork (leaf 1368103) (.fork (leaf 56628540153895) (leaf 88859811084653856798556166)))))) (.fork (.fork (.fork (.fork (leaf 88859811120682653817520134) (.fork (leaf 88859811120685952352403462) (leaf 100617059377319))) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719)))) (.fork (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 127550160291368085226799238))) (.fork (leaf 1384489) (.fork (leaf 22542605918217) (leaf 57728185999369))))) (.fork (.fork (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120))) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 92919941079177)))) (.fork (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978084) (leaf 128154696997156145060937864))) (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 90068884532267569981440010) (leaf 128759233702949702855835786)) (.fork (leaf 1417261) (.fork (leaf 59927477723179) (leaf 59927477723173)))) (.fork (.fork (leaf 59926403915789) (.fork (leaf 59927477723149) (leaf 90671650296583557193433100))) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 129361999467265690067828876))))) (.fork (.fork (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372))) (.fork (leaf 129363770408739961713229964) (.fork (leaf 129363770408741611181998220) (leaf 1433647)))) (.fork (.fork (leaf 61027123585063) (.fork (leaf 61026049777679) (leaf 91276186993368266130636814))) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))))) (.fork (.fork (.fork (.fork (leaf 105015105904783) (.fork (leaf 131404458746027) (leaf 129968307114532419996565670))) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)))) (.fork (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446957))) (.fork (leaf 62126769446953) (.fork (leaf 62126769446929) (leaf 106114751783085))))) (.fork (.fork (.fork (leaf 106114751783081) (.fork (leaf 106114751766697) (leaf 92487031319405306755432466))) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)))) (.fork (.fork (leaf 1482805) (.fork (leaf 64324987412501) (leaf 64325524299797))) (.fork (leaf 64324987297813) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))))))) (.fork (.fork (.fork (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025196665124454420) (.fork (leaf 103915996995733) (leaf 134702859460787)))) (.fork (.fork (leaf 99517816152213) (.fork (leaf 134702859460757) (leaf 134702322458773))) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140))))) (.fork (.fork (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195880447467618452) (leaf 1499191))) (.fork (leaf 65424767508503) (.fork (leaf 34638307680279) (leaf 65425170161687)))) (.fork (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)))))) (.fork (.fork (.fork (.fork (leaf 105015642841239) (.fork (leaf 135802505322675) (leaf 100617327796375))) (.fork (leaf 135801968418983) (.fork (leaf 135802505322663) (leaf 135802505322647)))) (.fork (.fork (leaf 135801968320663) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430))) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110))))) (.fork (.fork (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558569))) (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 35737953542185)))) (.fork (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 35737953443865))) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 94300641405253634983526424)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115288719529) (leaf 106115288719513)) (.fork (leaf 136902151184567) (.fork (leaf 106115288703145) (leaf 106115288703129)))) (.fork (.fork (leaf 136902151184565) (.fork (leaf 106115288604825) (leaf 136902151184553))) (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67624059232283))))) (.fork (.fork (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483))) (.fork (leaf 138001394393243) (.fork (leaf 138001260044443) (leaf 1548349)))) (.fork (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925))) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901)))))) (.fork (.fork (.fork (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053)))) (.fork (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 1564735))) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087))))) (.fork (.fork (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063))) (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703)))) (.fork (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039))) (.fork (leaf 140200686117023) (.fork (leaf 4362592317) (leaf 4362592313))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4362592305) (leaf 4362575929)) (.fork (leaf 4362575905) (.fork (leaf 4362543153) (leaf 4362543137)))) (.fork (.fork (leaf 4362477601) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))) (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295))))) (.fork (.fork (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 12953526449))) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265)))) (.fork (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395))) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491)))))) (.fork (.fork (.fork (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 1613893))) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 55531042054213)))) (.fork (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 55531042086981))) (.fork (leaf 46734412128261) (.fork (leaf 55530505150469) (leaf 97926681079912863791333380))))) (.fork (.fork (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661))) (.fork (leaf 125907571875973) (.fork (leaf 1630279) (leaf 47834058006599)))) (.fork (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967))) (.fork (leaf 56630687948871) (.fork (leaf 47834057990151) (leaf 56630151012359)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 98531217785703672605851654) (leaf 127007486189767)) (.fork (leaf 113812943986823) (.fork (leaf 118210990497927) (leaf 127007083520135)))) (.fork (.fork (leaf 127007486173319) (.fork (leaf 137221566992417901034094726) (leaf 1646665))) (.fork (leaf 57729259987013) (.fork (leaf 57729259986953) (leaf 57729259970569))))) (.fork (.fork (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754527527676485877768))) (.fork (leaf 99135754527527676485861384) (.fork (leaf 119310502125765) (leaf 110514274869385)))) (.fork (.fork (leaf 119310502125705) (.fork (leaf 119311039013001) (leaf 137825513366366805143617672))) (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)))))) (.fork (.fork (.fork (.fork (leaf 137826103698209809360257160) (.fork (leaf 50033081294923) (leaf 99740291233316286277107722))) (.fork (leaf 99740291233317385788735498) (.fork (leaf 138430640403998419151503498) (leaf 1679437)))) (.fork (.fork (leaf 42336231399437) (.fork (leaf 59928551710733) (leaf 59928551661581))) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827939109294114947084))))) (.fork (.fork (.fork (leaf 100344827939109294114897932) (.fork (leaf 121509793849541) (leaf 121510062301325))) (.fork (leaf 130306155323533) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860)))) (.fork (.fork (leaf 1695823) (.fork (leaf 61028197556295) (leaf 61029271330891))) (.fork (leaf 52232104534031) (.fork (leaf 61028197556239) (leaf 61029271330887))))))) (.fork (.fork (.fork (.fork (.fork (leaf 61028197523471) (leaf 61029271330831)) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)))) (.fork (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 139639713752531290929283214))) (.fork (leaf 139639713815582235803861134) (.fork (leaf 139639713815582235803828366) (leaf 1712209))))) (.fork (.fork (.fork (leaf 62128917192783) (.fork (leaf 62128917192781) (leaf 62128917192777))) (.fork (leaf 62128917192721) (.fork (leaf 114912858317001) (leaf 140244250521373594172883088)))) (.fork (.fork (leaf 140244250521373594038632592) (.fork (leaf 140848787191137255437123730) (leaf 1744981))) (.fork (leaf 64327135158341) (.fork (leaf 46734814781461) (leaf 64327135158293)))))) (.fork (.fork (.fork (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164)))) (.fork (.fork (leaf 134705007239381) (.fork (leaf 121510599237781) (leaf 1761367))) (.fork (leaf 52232641470535) (.fork (leaf 65427317907539) (leaf 52232641470487))))) (.fork (.fork (.fork (leaf 47834326425623) (.fork (leaf 65426781003799) (leaf 103367511432038939215151174))) (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638)))) (.fork (.fork (leaf 103367511432038939215052822) (.fork (leaf 103367511432038389123694614) (leaf 135804653084887))) (.fork (leaf 122610110881943) (.fork (leaf 136903762043081) (leaf 119311441666201))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (.fork (leaf 136903761928345) (leaf 142662397308512430458568904)))) (.fork (.fork (leaf 142661511833270045606740120) (.fork (leaf 142662397308512430458568856) (leaf 1794139))) (.fork (leaf 67626341195803) (.fork (leaf 67626072694811) (leaf 67626072629275))))) (.fork (.fork (.fork (leaf 143871470702081848601379020) (.fork (leaf 143871470702081848601378972) (leaf 53332690001999))) (.fork (leaf 69825498701911) (.fork (leaf 53332690001951) (leaf 69825498701903)))) (.fork (.fork (leaf 53332689936415) (.fork (leaf 69825498701855) (leaf 144476007398866557538582734))) (.fork (leaf 144476007398866557538582686) (.fork (leaf 1843297) (leaf 106390194929471084095537232)))))) (.fork (.fork (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 98)))) (.fork (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7718346851))) (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7718363235))))) (.fork (.fork (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7718330435))) (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)))) (.fork (.fork (leaf 15772475619) (.fork (leaf 15504007363) (leaf 15772442819))) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 57731139264581)))) (.fork (.fork (leaf 57731139264549) (.fork (leaf 64328745918563) (leaf 59930162520133))) (.fork (leaf 59930162520101) (.fork (leaf 64328209031237) (leaf 55531981545509))))) (.fork (.fork (.fork (leaf 134706081079523) (.fork (leaf 134705544192197) (leaf 134705544192165))) (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 61029942616163)))) (.fork (.fork (leaf 65427989127267) (.fork (leaf 57731273482311) (leaf 57731273482279))) (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607)))))) (.fork (.fork (.fork (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 146893563953245979992965286))) (.fork (leaf 1908841) (.fork (leaf 66528037642343) (leaf 62129454243913)))) (.fork (.fork (leaf 62129454243881) (.fork (leaf 66528037642341) (leaf 62129454227529))) (.fork (leaf 62129454227497) (.fork (leaf 66528037642313) (leaf 66528037642281))))) (.fork (.fork (.fork (leaf 62129453998121) (.fork (leaf 108807751456828358694338600) (leaf 136904835915977))) (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 136904835899593)))) (.fork (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136904835670185))) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138004481728683) (leaf 1941613)) (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 62129722662957)))) (.fork (.fork (leaf 68727060930637) (.fork (leaf 68727060930605) (leaf 62129722466349))) (.fork (leaf 110016824868412175078228012) (.fork (leaf 139104127590573) (leaf 130307497500845))))) (.fork (.fork (.fork (leaf 139104127393965) (.fork (leaf 1957999) (leaf 69826572574823))) (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 69826572574799)))) (.fork (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 110621361574202983892762670))) (.fork (leaf 140203773452463) (.fork (leaf 131407143362735) (leaf 1974385)))))) (.fork (.fork (.fork (.fork (leaf 62129856946281) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944))) (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)))) (.fork (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451))))) (.fork (.fork (.fork (leaf 138005287166179) (.fork (leaf 2007157) (leaf 68727597867109))) (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013)))) (.fork (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329300565))) (.fork (leaf 68727329300533) (.fork (leaf 68727329169461) (leaf 64328208916533))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112434676557187077582389300) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973)))) (.fork (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461493))) (.fork (leaf 139104664330421) (.fork (leaf 151125025727869210456785108) (leaf 151125025714356761367576756))))) (.fork (.fork (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255))) (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 66528440148023)))) (.fork (.fork (leaf 69826975031351) (.fork (leaf 113039213253971786519593014) (leaf 140204444672231))) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087)))))) (.fork (.fork (.fork (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310323383))) (.fork (leaf 151729562424653919393857718) (.fork (leaf 2039929) (leaf 66528440393833)))) (.fork (.fork (leaf 66528306077753) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))))) (.fork (.fork (.fork (leaf 136905775554777) (.fork (leaf 136905775456473) (leaf 136905641238745))) (.fork (leaf 141303956185305) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)))) (.fork (.fork (leaf 152333840858011647692439736) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8389615731) (leaf 8389615675)) (.fork (leaf 8523833459) (.fork (leaf 8523833435) (leaf 8523833403)))) (.fork (.fork (leaf 8255332443) (.fork (leaf 8255332411) (leaf 8255135803))) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 16980599019) (leaf 16980598971))))) (.fork (.fork (.fork (leaf 17114816747) (.fork (leaf 16846315739) (leaf 16846315707))) (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938)))) (.fork (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084797))) (.fork (leaf 68727732019261) (.fork (leaf 114852675792886373586534460) (leaf 141304224768237)))))) (.fork (.fork (.fork (.fork (leaf 139105067245789) (leaf 139105067180221)) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007)))) (.fork (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243663455))) (.fork (leaf 69827243663423) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430))))) (.fork (.fork (.fork (leaf 141304358985975) (.fork (leaf 140204578889951) (leaf 140204578889919))) (.fork (leaf 140204578824383) (.fork (leaf 154147487882384119948886206) (leaf 141304358969537)))) (.fork (.fork (leaf 141304224751809) (.fork (leaf 154751987681179281534091488) (leaf 4210947))) (.fork (leaf 4235779) (.fork (leaf 4268551) (leaf 4276483))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4276489)))) (.fork (.fork (leaf 4243725) (.fork (leaf 4210959) (leaf 4260111))) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881))))) (.fork (.fork (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4227349))) (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4260119)))) (.fork (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505))) (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739)))))) (.fork (.fork (.fork (.fork (leaf 4292891) (.fork (leaf 4342043) (leaf 4243741))) (.fork (leaf 4210975) (.fork (leaf 4243749) (leaf 4210983)))) (.fork (.fork (leaf 4227369) (.fork (leaf 4276521) (leaf 4309289))) (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4243757))))) (.fork (.fork (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4210995))) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4210999)))) (.fork (.fork (leaf 4260151) (.fork (leaf 4227385) (leaf 4276537))) (.fork (leaf 4243773) (.fork (leaf 4211007) (leaf 4227393)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4227397)))) (.fork (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4260167))) (.fork (leaf 4227401) (.fork (leaf 4276553) (leaf 4211019))))) (.fork (.fork (.fork (leaf 4292939) (.fork (leaf 4227405) (leaf 4243789))) (.fork (leaf 4309325) (.fork (leaf 4211023) (leaf 4227413)))) (.fork (.fork (leaf 4243797) (.fork (leaf 4211031) (leaf 4260183))) (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961)))))) (.fork (.fork (.fork (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4211043))) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4358499)))) (.fork (.fork (leaf 4227433) (.fork (leaf 4276585) (leaf 4227437))) (.fork (leaf 4243821) (.fork (leaf 4211055) (leaf 4260207))))) (.fork (.fork (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977))) (.fork (leaf 4309361) (.fork (leaf 4358513) (leaf 4227445)))) (.fork (.fork (leaf 4243829) (.fork (leaf 4211063) (leaf 4227449))) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4358521) (leaf 4211067)) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4358523)))) (.fork (.fork (leaf 4243837) (.fork (leaf 4325757) (leaf 4211071))) (.fork (leaf 4260223) (.fork (leaf 4407683) (leaf 4432411))))) (.fork (.fork (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219))) (.fork (leaf 4497955) (.fork (leaf 4530727) (leaf 4538755)))) (.fork (.fork (leaf 4563499) (.fork (leaf 4440453) (leaf 4407687))) (.fork (leaf 4424073) (.fork (leaf 4440461) (leaf 4489613)))))) (.fork (.fork (.fork (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4440469))) (.fork (leaf 4473237) (.fork (leaf 4407703) (leaf 4424089)))) (.fork (.fork (leaf 4456857) (.fork (leaf 4522393) (leaf 4538777))) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))))) (.fork (.fork (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477))) (.fork (leaf 4407711) (.fork (leaf 4456865) (leaf 4489633)))) (.fork (.fork (leaf 4407719) (.fork (leaf 4424105) (leaf 4456873))) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407723) (leaf 4489643)) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645)))) (.fork (.fork (leaf 4506029) (.fork (leaf 4555181) (leaf 4407727))) (.fork (leaf 4456879) (.fork (leaf 4407731) (leaf 4522419))))) (.fork (.fork (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269))) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4424129)))) (.fork (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4456903))) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4506057)))))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 4407755)) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677)))) (.fork (.fork (leaf 4538829) (.fork (leaf 4407759) (leaf 4456911))) (.fork (leaf 4489681) (.fork (leaf 4522451) (leaf 4424153))))) (.fork (.fork (.fork (leaf 4456921) (.fork (leaf 4522457) (leaf 4424157))) (.fork (leaf 4440541) (.fork (leaf 4489693) (leaf 4522461)))) (.fork (.fork (leaf 4407775) (.fork (leaf 4456927) (leaf 4407779))) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4555235) (leaf 4440549)) (.fork (leaf 4407783) (.fork (leaf 4456935) (leaf 4424181)))) (.fork (.fork (leaf 4440565) (.fork (leaf 4407799) (leaf 4424185))) (.fork (leaf 4456953) (.fork (leaf 4522489) (leaf 4555257))))) (.fork (.fork (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723))) (.fork (leaf 4555259) (.fork (leaf 4440573) (leaf 4407807)))) (.fork (.fork (leaf 4424193) (.fork (leaf 1204235) (leaf 1138707))) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731)))))) (.fork (.fork (.fork (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435))) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 12080021515)))) (.fork (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 483339))) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043))))) (.fork (.fork (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755))) (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560)))) (.fork (.fork (leaf 13690830859) (.fork (leaf 13825064971) (leaf 745483))) (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 1925131)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1925259) (leaf 942091)) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 16643981323)))) (.fork (.fork (leaf 16644137080) (.fork (leaf 10200743955) (leaf 10201751576))) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259))))) (.fork (.fork (.fork (leaf 1335443) (.fork (leaf 11274616851) (leaf 11275493416))) (.fork (leaf 11678146606) (.fork (leaf 12080021523) (leaf 12080799796)))) (.fork (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 483347))) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051)))))) (.fork (.fork (.fork (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291))) (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096)))) (.fork (.fork (leaf 13690830867) (.fork (leaf 745491) (leaf 1794067))) (.fork (leaf 1204315) (.fork (leaf 1925139) (leaf 1925267))))) (.fork (.fork (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339))) (.fork (leaf 1990803) (.fork (leaf 16643981331) (leaf 16644202616)))) (.fork (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 92369177608216))) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10201030680) (leaf 12550602776)) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776)))) (.fork (.fork (leaf 112160387203096) (.fork (leaf 113259898847256) (leaf 10201292824))) (.fork (leaf 14698086424) (.fork (leaf 15771828248) (leaf 10201489432))))) (.fork (.fork (.fork (leaf 16308699160) (.fork (leaf 136349643374616) (leaf 11274616867))) (.fork (leaf 11275624488) (.fork (leaf 11677319203) (leaf 12080021539)))) (.fork (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 483363))) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067)))))) (.fork (.fork (.fork (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659))) (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 13825064995)))) (.fork (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387))) (.fork (leaf 1794211) (.fork (leaf 1925155) (leaf 1925283))))) (.fork (.fork (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411))) (.fork (leaf 1990819) (.fork (leaf 16643981347) (leaf 16644333688)))) (.fork (.fork (leaf 98967321215016) (.fork (leaf 100066832859176) (leaf 11274772520))) (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 109962437656616) (leaf 112161460944936)) (.fork (leaf 11275034664) (.fork (leaf 14698217512) (leaf 15771959336)))) (.fork (.fork (leaf 11275231272) (.fork (leaf 16308830248) (leaf 136350717116456))) (.fork (leaf 98967723868206) (.fork (leaf 11677425710) (leaf 11677491246))))) (.fork (.fork (.fork (leaf 109962840309806) (.fork (leaf 15772008494) (leaf 11677884462))) (.fork (leaf 136351119769646) (.fork (leaf 100067638165556) (leaf 12080078900)))) (.fork (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 13087703092))) (.fork (leaf 109963242962996) (.fork (leaf 112162266251316) (leaf 113261777895476)))))) (.fork (.fork (.fork (.fork (leaf 12080341044) (leaf 14698315828)) (.fork (leaf 15772057652) (.fork (leaf 12080537652) (leaf 16308928564)))) (.fork (.fork (leaf 136351522422836) (.fork (leaf 12214296630) (leaf 12214362166))) (.fork (leaf 109963377180726) (.fork (leaf 12214558774) (leaf 15772074038))))) (.fork (.fork (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 136351656640566))) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971)))) (.fork (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776))) (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 13825065019))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13825957966) (leaf 1794107)) (.fork (leaf 1531995) (.fork (leaf 1925179) (leaf 1925307)))) (.fork (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019))) (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296))))) (.fork (.fork (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915))) (.fork (leaf 13825065027) (.fork (leaf 745539) (leaf 1794115)))) (.fork (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 1925187))) (.fork (leaf 1925315) (.fork (leaf 1990723) (leaf 1597555)))))) (.fork (.fork (.fork (.fork (leaf 1990851) (.fork (leaf 16643981379) (leaf 16644595832))) (.fork (leaf 112163608428616) (.fork (leaf 113263120072776) (leaf 13422518344)))) (.fork (.fork (leaf 14698479688) (.fork (leaf 15772221512) (leaf 13422714952))) (.fork (leaf 16309092424) (.fork (leaf 136352864600136) (leaf 113263388508236))))) (.fork (.fork (.fork (leaf 13690953804) (.fork (leaf 14698512460) (leaf 15772254284))) (.fork (leaf 13691150412) (.fork (leaf 136353133035596) (leaf 13825171534)))) (.fork (.fork (leaf 14698528846) (.fork (leaf 15772270670) (leaf 13825368142))) (.fork (leaf 136353267253326) (.fork (leaf 1925211) (leaf 1925339)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 942171) (leaf 1990747)) (.fork (leaf 1794163) (.fork (leaf 16643981403) (leaf 16644792440)))) (.fork (.fork (leaf 1925235) (.fork (leaf 16644923512) (leaf 16643981427))) (.fork (leaf 16644989048) (.fork (leaf 37716295688) (leaf 37850546188))))) (.fork (.fork (.fork (leaf 38790381618) (.fork (leaf 39327498320) (leaf 39461732434))) (.fork (leaf 39730249820) (.fork (leaf 40401535092) (leaf 40535769206)))) (.fork (.fork (leaf 4964915) (.fork (leaf 5046879) (leaf 41478251061))) (.fork (leaf 5128809) (.fork (leaf 5145195) (leaf 5210739)))))) (.fork (.fork (.fork (.fork (leaf 5227125) (.fork (leaf 5292669) (leaf 5309055))) (.fork (leaf 5374599) (.fork (leaf 5390985) (leaf 5456529)))) (.fork (.fork (leaf 5472915) (.fork (leaf 5538459) (leaf 5554845))) (.fork (leaf 46176444995) (.fork (leaf 46310679107) (leaf 5718705))))) (.fork (.fork (.fork (leaf 5735091) (.fork (leaf 5800635) (leaf 5817021))) (.fork (leaf 5882565) (.fork (leaf 5898951) (leaf 5964495)))) (.fork (.fork (leaf 48995361355) (.fork (leaf 5980881) (leaf 49666531917))) (.fork (leaf 49800766029) (.fork (leaf 6144741) (leaf 6161127))))))) (.fork (.fork (.fork (.fork (.fork (leaf 51143107153) (leaf 6243057)) (.fork (leaf 6324987) (.fork (leaf 6406917) (leaf 6488847)))) (.fork (.fork (leaf 6570777) (.fork (leaf 54633194075) (leaf 6677085))) (.fork (leaf 78582687194285503361908741) (.fork (leaf 90719172731011) (leaf 21441080778755))))) (.fork (.fork (.fork (leaf 79187223900077411688054791) (.fork (leaf 40133852209159) (leaf 40134925950983))) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 79790579942186610048679940)))) (.fork (.fork (leaf 79791760533807327459983364) (.fork (leaf 79791760605864921497911300) (leaf 79791760605869320014209030))) (.fork (leaf 79791760605869320014209028) (.fork (leaf 24740957888517) (leaf 80999653353768227677749252)))))) (.fork (.fork (.fork (.fork (leaf 81000833945388945089052676) (.fork (leaf 81000834017446539126980612) (leaf 81000834017453136398098442))) (.fork (leaf 25840603750407) (.fork (leaf 81604190059559036492267526) (leaf 81605370651179753903570950)))) (.fork (.fork (leaf 81605370723237347941498886) (.fork (leaf 81605370723245044590043146) (leaf 28039358603267))) (.fork (leaf 29138736029701) (.fork (leaf 122108149311589196837830788) (leaf 122109330011298504530632850))))) (.fork (.fork (.fork (leaf 118207768879239) (.fork (leaf 100615985488007) (leaf 118209782210711))) (.fork (leaf 118209782145159) (.fork (leaf 122713866717090412722577554) (leaf 13745439023113)))) (.fork (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477))) (.fork (leaf 29139809902597) (.fork (leaf 55528894275589) (leaf 88255274414891845003001860))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 126945623585573977877397636) (leaf 30239724216359)) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759)))) (.fork (.fork (leaf 30239724199943) (.fork (leaf 56628003266567) (leaf 56628540137479))) (.fork (leaf 127550160291364786691915910) (.fork (leaf 97318121824421) (leaf 128104447402149))))) (.fork (.fork (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 105015105904807))) (.fork (leaf 131403384971431) (.fork (leaf 33538661834773) (leaf 29140480991253)))) (.fork (.fork (leaf 64324987412517) (.fork (leaf 93091568025198314593222676) (leaf 134702322573477))) (.fork (leaf 134702322573461) (.fork (leaf 34638307680295) (leaf 65424633258007)))))) (.fork (.fork (.fork (.fork (leaf 135801968418967) (leaf 4362592289)) (.fork (leaf 4362575921) (.fork (leaf 17248559293) (leaf 55531042021381)))) (.fork (.fork (leaf 117111478853765) (.fork (leaf 125907840311429) (leaf 136617030286625992707948676))) (.fork (leaf 56630687883271) (.fork (leaf 118211393167559) (leaf 127008023060679))))) (.fork (.fork (.fork (leaf 40136939708425) (.fork (leaf 119310502109321) (leaf 137826103698209809360273604))) (.fork (leaf 130305886871749) (.fork (leaf 112713566560397) (leaf 130305886871693)))) (.fork (.fork (leaf 130305886822541) (.fork (leaf 130306960629901) (leaf 139035177109791426989342916))) (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177109789777520525452) (leaf 139035177109791426989293708))))))) (.fork (.fork (.fork (.fork (.fork (leaf 122609439695047) (leaf 131405532717255)) (.fork (leaf 131406606491791) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502)))) (.fork (.fork (leaf 140848787191138354948751506) (.fork (leaf 141453323896928613806145684) (leaf 65426781003847))) (.fork (leaf 52232641372183) (.fork (leaf 135804250415255) (leaf 135804653068439))))) (.fork (.fork (.fork (leaf 142057860602720521998090390) (.fork (leaf 119311441764553) (leaf 136903762043033))) (.fork (leaf 139103053717709) (.fork (leaf 139103053652125) (leaf 1826911)))) (.fork (.fork (leaf 140202699514015) (.fork (leaf 15504023779) (leaf 64328209031205))) (.fork (leaf 134705812644067) (.fork (leaf 128108474425509) (leaf 65427854876711)))))) (.fork (.fork (.fork (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 135805726941411))) (.fork (leaf 139104127590605) (.fork (leaf 140203773452495) (leaf 140203773255855)))) (.fork (.fork (leaf 149311710749391465442230446) (.fork (leaf 62129856946257) (leaf 62129856946225))) (.fork (leaf 62129722695761) (.fork (leaf 62129722499121) (leaf 62129454063665))))) (.fork (.fork (.fork (leaf 139104664461525) (.fork (leaf 134705544077493) (leaf 151124878140404171691163828))) (.fork (leaf 65427854778423) (.fork (leaf 140204310192311) (leaf 135805189939383)))) (.fork (.fork (leaf 151729562424653919393988822) (.fork (leaf 151729341059218685667492022) (leaf 151729562420147570182111414))) (.fork (leaf 17114833147) (.fork (leaf 141304224768245) (leaf 139105067245805)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204578889967) (leaf 4243715)) (.fork (leaf 4243717) (.fork (leaf 4210951) (leaf 4227337)))) (.fork (.fork (leaf 4309257) (.fork (leaf 4227341) (leaf 4292877))) (.fork (leaf 4292879) (.fork (leaf 4325657) (leaf 4325659))))) (.fork (.fork (.fork (leaf 4227357) (.fork (leaf 4292893) (leaf 4292895))) (.fork (leaf 4227365) (.fork (leaf 4260135) (leaf 4260137)))) (.fork (.fork (leaf 4243755) (.fork (leaf 4227373) (leaf 4292909))) (.fork (leaf 4292911) (.fork (leaf 4276531) (leaf 4276533)))))) (.fork (.fork (.fork (.fork (leaf 4276535) (.fork (leaf 4358455) (leaf 4292925))) (.fork (leaf 4292927) (.fork (leaf 4276549) (leaf 4309321)))) (.fork (.fork (leaf 4309323) (.fork (leaf 4276565) (leaf 4342103))) (.fork (leaf 4211047) (.fork (leaf 4292975) (leaf 4227453))))) (.fork (.fork (.fork (leaf 4292989) (.fork (leaf 4505987) (leaf 4424069))) (.fork (leaf 4505989) (.fork (leaf 4456839) (leaf 4505991)))) (.fork (.fork (leaf 4424085) (.fork (leaf 4456855) (leaf 4538781))) (.fork (leaf 4456863) (.fork (leaf 4424101) (leaf 4440485))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456871) (leaf 4522421)) (.fork (leaf 4555189) (.fork (leaf 4522423) (leaf 4555191)))) (.fork (.fork (leaf 4440517) (.fork (leaf 4473289) (leaf 4407763))) (.fork (leaf 4440531) (.fork (leaf 4424149) (leaf 4440533))))) (.fork (.fork (.fork (leaf 4538837) (.fork (leaf 4407767) (leaf 4538839))) (.fork (leaf 4424165) (.fork (leaf 4506085) (leaf 4506087)))) (.fork (.fork (leaf 4456943) (.fork (leaf 4456951) (leaf 4424189))) (.fork (leaf 4555261) (.fork (leaf 4456959) (leaf 9663807499)))))) (.fork (.fork (.fork (.fork (leaf 9664815120) (.fork (leaf 9663832080) (leaf 9866182672))) (.fork (leaf 83572547584016) (.fork (leaf 9663963152) (leaf 10939924496)))) (.fork (.fork (leaf 92368640737296) (.fork (leaf 95667175669776) (leaf 98965710602256))) (.fork (leaf 100065222246416) (.fork (leaf 9664159760) (leaf 12550537232))))) (.fork (.fork (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 109960827043856))) (.fork (leaf 112159850332176) (.fork (leaf 113259361976336) (leaf 9664421904)))) (.fork (.fork (leaf 14698020880) (.fork (leaf 15771762704) (leaf 9664618512))) (.fork (leaf 16308633616) (.fork (leaf 136349106503696) (leaf 16308879406))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.upC 19 0 [27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [27, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 43] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 36 0 [37, 38, 44] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 38 (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 46, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [43, 46, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 27 0 0 (by decide))), (sz.lift (by decide) (m.bitC 27 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 1 1 (by decide))), (sz.lift (by decide) (m.bitC 15 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 43 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 43 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 3 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 63 1 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 38 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 38 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨(sz.holeEC 0 (by decide)), (sz.holeEC 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.holeEC 8 (by decide)), ⟨(sz.holeEC 12 (by decide)), (sz.holeEC 13 (by decide))⟩⟩, ⟨(sz.holeEC 15 (by decide)), ⟨(sz.holeEC 20 (by decide)), (sz.holeEC 21 (by decide))⟩⟩⟩, ⟨⟨(sz.scInitC), ⟨(sz.scPropC 1 0 (by decide)), (sz.scIncC 1 1 (by decide))⟩⟩, ⟨(sz.scPropC 2 0 (by decide)), ⟨(sz.scPropC 2 1 (by decide)), (sz.scPropC 3 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 3 1 (by decide)), ⟨(sz.scPropC 4 0 (by decide)), (sz.scPropC 4 1 (by decide))⟩⟩, ⟨(sz.scPropC 5 0 (by decide)), ⟨(sz.scPropC 5 1 (by decide)), (sz.scPropC 6 0 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 6 1 (by decide)), ⟨(sz.scPropC 7 0 (by decide)), (sz.scPropC 7 1 (by decide))⟩⟩, ⟨(sz.scIncC 8 1 (by decide)), ⟨(sz.scIncC 8 2 (by decide)), (sz.scPropC 9 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 9 2 (by decide)), ⟨(sz.scPropC 10 1 (by decide)), (sz.scPropC 10 2 (by decide))⟩⟩, ⟨(sz.scPropC 11 1 (by decide)), ⟨(sz.scPropC 11 2 (by decide)), (sz.scPropC 12 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 12 2 (by decide)), ⟨(sz.scPropC 12 2 (by decide)), (sz.scIncC 13 2 (by decide))⟩⟩, ⟨(sz.scIncC 13 3 (by decide)), ⟨(sz.scPropC 14 2 (by decide)), (sz.scPropC 14 3 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.scIncC 15 3 (by decide)), (sz.scPropC 15 3 (by decide))⟩, ⟨(sz.scPropC 16 3 (by decide)), ⟨(sz.scPropC 17 3 (by decide)), (sz.scPropC 18 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 19 3 (by decide)), ⟨(sz.scIncC 20 4 (by decide)), (sz.scCapC 21 (by decide))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 23] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 39, 23] (by decide))), (sz.lift (by decide) (m.upC 55 0 [51, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 57] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), (sz.lift (by decide) (m.bitC 14 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 4 (by decide))), (sz.lift (by decide) (m.bitC 29 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 42 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 3 (by decide))), (sz.lift (by decide) (m.bitC 26 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 3 (by decide))), (sz.lift (by decide) (m.bitC 50 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 7 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed34Bank.Shared0


namespace Packed34Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed34Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0xd360536809b438d818db02360436801b43f581f5b81eb06eb4175a03ac1dad836b016b4335a09ac01ade1eac0ead035686ab02ab602ac1cad0656812b062b70456005687cb41e580e5b0d96059680cb43a581a5be052c192d0496804b078b60e2c062d0d16828b008b70e160616810b41058005b0fe607e681f343798179bc07983b9a0dcd02e60ce6c1398039a1ecd07660366e1acc0acd016687330333604cc18cd0466803307d37e0f4c074d0da682d300d361d4c0d4d02a686530253700a60f26839340c98349b05260126871341898089bc1098009a1f8d07c603c6c3718171a038d0ec606c6e058c198d04c6806307a360e8c068d0d4682a300a37c3918191a048d04460046c3e181e1a070d0d860586e030c1d0d0686814306436090c010d0f06838301837868302834041a1c0c0c0d810302034001a1ff40ff5c0fe837ea0bf501fa0efac1be80bea19f409f5fc03e83dea0ef5037a0d7ac15e805ea1cf5067a027ae18f408f5007a87dd03dd607741b7505ba80dd075d7835d015d432ea09740175879d039d40cea1a740a75c04e838ea0c75023a043ac00e83f6a0fb503da0ddaf82ed00ed43b6a0db405b5866d026d4036a1eb40eb5c0d68356a0ab5015a0e5ac1968096a18b5045a005af0f9a079a81cd43668166b019a0e9a834d40a68326b824d004d43c6a0e340635868d028d4046a1c340c35f810d020d4006a1fd40fd581f506f5417aa03d41dd5c1ba80baa19d504ea00eac3da81daa06d50d6a056af016a0e6a8335409a831ab046a006a87d541ea80eab86d502d5406aa1d540d5581550655412aa01541e55f072a032a8695414a804ab0e2a062a8115410a800ab87e503e540f2a1b940b9580e5076541b2a05941995e099401950f4a83a501a561a940a95014a872503257024a044a802543e281e2b038a0d8a82c500c57f8745034540a2a191409158045078541c2a06141a15c1428042a1c15060a020ac1028002a1fe507f203f2f0df205f280f943bc81bcb02f20cf28279403c83dcb83b901b9435ca0ae402e587390339409ca18e408e5f00720fb283d940ec836cb05b201b2875941ac80acb86590259402ca1e640e6581990699414ca02641c65e0c6404650432801907e960fa407a50dd282e900e970ed206d2816943348134b00d20f5283a940d48354bf05520152872941948094b0c520452802943e481e4b81c906c94164a03241d25834901494324a09240125e1e240e25031286890289602241c25061281090209700120fe283f140f88378b05e201e2877141b880b8be19c409c500e287b103b1606c41ac5056280b10731706620262863141188018b0fa207a281d143688168bc06883a8a0d4502a20ca2c1288028a1e4507220322e1a440a4501228711031160444084500220fc2fe0f8407850dc282e100e161d840d8502c286610261700c20f4283a140d08350b05420142872141908090bc1108010a1f0507820382c3608160a03050e820682e0504190504828041078160e0406050d02828100817c3808180a040504020002c3ff01ff207f90dfc05fce03f81df906fc817e067e609f801f90f7c83be01be786be02be405f21cf80cf9813e063e411f200f81f79c1ef00ef21b7905bc01bcc3af01af205781979f825e005e43cf20e780679869e029e404f21c780c79c08f010f200790fdc07dcc0f7037720bb901dc0edcf06dc02dc866e4137003730f5c075c81ae43570157380ae072e4197204b818b9822e002e43e720f380739f0d9c059c80ce43a701a73029c0c9c824e402703c73838e018e434720a380239870e030e4087208380039e1fd80fd903ec86f602f6603d81dd906ec81760676704ec00ec87b641db00db30d6c056c80b607367fc19b009b218d9046c006cc3eb01eb207590dac05ace03581d5906ac815606566095801590f2c83960196786960296404b21c580c5981160216400b21f980f99c0f3037320b9901cc0eccc1b300b32199904cc00ccf87a603a640d321a980a9980a607264193204980899c01303e320f19038c0d8cc163006321d19068c028cf0c8c048c804643c301c33030c0d0c8286404303833830601064103200181fe983fa01fa437d20be803e9f877a037a40bd219e809e9807a07ba41dd206e81ae9c15d005d21ce906740274c31d011d200e90fb407b4f03b40db482da406d03ad306b402b4865a412d002d3879a039a40cd21a680a69809a071a418d204680869f00340fd483ea40f50375305d401d4876a41b500b53866a026a403521ea80ea981aa06aa4155202a81ca9e0ca804a90c54822a002a61f280f29039486ca02ca701940e94834a40a50325304940094878a038a7f03140d14828a40450385306140214820a400503f9383f201f2437920bc803c98772037240b9219c809c9e01c81ec9076481b206b260ac802c90e648332013270c640464803243e901e9303a40da482d2406903a93e0d4805490ca48252005261e480e49032486920292701240e24831240890109300240fc483e240f103713c171007121d8906c402c4c3310131201890f440744e06881a89054480a2072260c88048904440044fc3e101e1207090d840584c06103a120d0902840c84e090801090f048382018261a080a09010487020302781020202400121ff00ff181fc06fc417e203f01df1c1be00be219f104f800f8c3de01de206f10d780578f80bc073c419e204f018f1823c003c43ee20f700771c36e016e203710eb806b8c0ae032e2097100b80f38f07380338869c414e004e30e380638811c410e000e387ec03ec40f621bb00bb180ec076c41b600b63fc3360136201b10f580758c0d6035620ab101580e58e0cb004b10c58822c002c61f300f31039886cc02cc780cc074c41a6205301931824c004c43c620e300631c3460146202310e180618c0860106200310fe807e8f81f406f4417a203d01dd183740174433a209d001d1c3da01da206d10d680568c05a039a20cd102680c68f0468006887d441ea00ea30da805a880d443aa01aa381540654412a201501e5183940194434a20a500251f87140314408a20850005187e403e440f221b900b91c07203b220d9102c80cc8c132003221e9107480348f0d48054880a443920192302480448802443e201e2381c406c44162203101d11834401444322209100111f0f080708818443420142301080e088304408201023800407f841fc207e01be182f800f843bc20de005e1e19e009e100f087b803b8606e01ae1057080b807387067002708638411c001c30fb007b081d806d87f05b001b0875841ac00ac30cb004b0805843cc01cc381980698414c202601c6183180118410c200601fa1e0fa007a10dd082e800e861da00da102d086680268700d00f5083a840d403543055001508728419400943e08a000a10f9083c801c861b200b21019087480348702900c908248402403c43071003108688414400443c38401842042104100010c3f801f8207c10de005e0e03c01dc106e081700670609c001c10f600760fc0d8035820ac101600e60c1980098218c104600060e1f400f4103a086d002d0603401d4106a08150065078250005043c820e40064186900290404821c400c41c0880108200410fc007c0c0f0037020b8101c00ec0f83600160433020980018187a003a040d021a800a81c050039020c8102400440c01003e020f0103800d80f05800180874041a000a030c800480804043c001c03818006804140202001c0183000100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd7b06ad85d6c2e76093b061487ba47f9129a986fc8793c1aa208309f54c249479520d8f1354c2b7475531f6b0bf987bac452239309e54c5994174a16b7049782b7411e20ceb1054c2a247e530c0b06254bca615ba3729840087dac15d617f3050582fcc2d1624d09694c90442d0d35298fb582bac2fe60a0b0f7582e6c163635909714c7c1c110e0c8705438356c2eb608db0b6d8256c2e7608fb0b43824ec14761f7b18e44ff262d4a08a50b5b82f3c3e3a087104244cf2618ea08990f38830825b930c01041c87f64113216590f204c726180236910b0c8d6242d6e244906c78ed24124a08a5059287a94179e092f066f85a64182a1f1d0f20826e4181217d50fc44ed26189237f1114887b6470620ccb0565820c4186217f30605829446662164b045585b2412520891046a8f1442e2a1e4f06fc87de248930c01052485fe4163217190b32826e454221e4106ea830a42fe21f8906c482c7416e1358986008292448120d8f0bfc82c642e3209b9150882f3c3c8216e5066a830a4194a0a210b548ec242fe6088b04188822614a21f790f2785d446ca2085e9d84c200418920bf30b2587f2c130216c904588224418620c8b054585a2c3fe60c0b0505830ac18960cab0b8287c2411aa09450402490262d4a37f1114887b64199617f30b2589cc26fe30801062487bac1bd60beb0bf98302c1216088b06658252c1c16083106188236466620b211378c5b24112209809578c218415d21e3914788b3c62fe63f509a78c30042fc209e10f204a3c618020c4905248592c3d960bcb0f75830e45ba20d8f114889cc42d6e17e104f08790412b60b5b0fad8356c2eb608db0f1d825ec3e0e0847041d87a1c11763eb10f888214418620c2906458e0c42d5216e90ff98249412aa0b250f5285b241696092f066f87fc43e3a0b890f98834a27d630c49052482d74199a0acd196887ed42e1a0df90bce8793c3d920a2906e885b241a5a0d51054a8960410bd27318b528e0c44c6208309998c29242d520d5106148793c1bf22a109c98c5b7419d60aeb06058282c15960b1b13e8498c618920add06758302c18961689054482ac43d5216c89c18c5b7415161e8b06058242c1596171b13e8c5b643db21723059187bf410fa093c96e8c30041bc21fe10bfc8790412b60d5b04bd87c1c108e32d10f888ab465f220c309968c2d74199a0acd150887ed42f3924d18418830c42ca230d186488260241a31e5d0b194fd463ed60adc97a8c7a2c52a137518400831243dd60deb05f585fcc1816090b04458252c1c1629518418830c41922169111884b946452235909b28c5bd41a59265184c08e94615e20a889528c28a4185132518b8c820e244a30b7504864f14610020ccb056585fcc18160bf30545826043ca2083097c8c5a2c6f233611056e49e46127a163306f58302c3f352391862487da411d216c89ac8c5b7415a6172305918790c1a863e91849e85b0c2c6536918f5c827541b713a919a1085caa55230dcb0ff98322a452316dd06018fd82592308390bec82fe41ab138918ff9829aa51231f6b047585fcc3fe61fab053585e341a993b118fe8830c42c4209809188c5b242ca209809688c85843dd535118f48825324a231f6b1f3082baa52230a1505544c44619d60c531f08c302c3d352e1185ca8c2826c230a0b0575498463d363a118605833aa5423091504dc4c84616360a0b0fce82bac19b9341184c6890461ab60e069c08c25043c81281185f982602602316d305ae82e5416d21e2504798257277c316d310508334c11a6176316f0c7c4c196535e185f58978612160e0a9cf0c236c2c4e20a098f0c7b7415b62ae10b6d8231c157926e18438831c464012ae18b698256c3eb629a106ad8236c3e260bc70b13832cc2ec60cd29fb0c240c12792f61852487e2410921ff10fd8830a266c316d918b0833627ac317f30f0d4b5863f8a08d29ab0c2824123a1f889cb0c79842ec2098098b0c5d04130121618bf987daa7cc317f3050587bac163622c09d30c2af412b217190f204898619320899055e825643c812461865585c8c14160b1a9830c5b7419d208d50b95822ac195617f306058282c3dd61e9b058d824f418a60afd05914a68612b61f5b06ad8236c178e16271350c828411a53aa190508334a554316dd05e587bac127a177d067e829e249430d210ff64e286180e20a1061a4c286182a0c349050c5b4c13e61ef306594dc863fe6169a9390c2264193221209590c236c2e8d33218b6e828ac3dd617450509824f24a430c010f6e85c643e3221218f208f886157a2e21856d85b6c118d262186ad8351a74431f9506144a886179625809910c2a9418c638209e10c302c2f552c21849e8d0862fe61eea9210c298c70430a530f8285a6c40431ff306154ff061c260c5297e0c3494168937c18bdd87f624f830d5b0bdd4ef061172172306e588f063fe6091a9ee0c5c8c2f7a0a529ae0c5fcc153525c18631824f273830d4706ad878ea6383093d04e182c8c14f21e1b0bf982f2a75830a59055e4ab063f1232c18bf8830a2458323810b6e4f3063fb21fc106d087902498323410b6e4e3061a1a16b504c04c3062dba0a5306298218c1826093c93a0c256415793b418f6e8260c15060abc91a0c3434121a1eb51aa0c35d412792541840085b741a1a090d132085bf413021eb5049e499062dba0bf3070585fcc12160bab0f0d82fac121a0b230b9185bf43f7a093c9fc0cde0416452f818f0d82c8a6f0316dd068682434156a16fd049e48e06164617230f618590c127925818be1859e273030c590fec4a6062dba1ffd0501824f27d03175b0f6d830826d030c49056987a7411b92a818b6e824f43dfa0ad90b6c822941a312481862482b4c10660c330b644820618920d1f0b5785b226e031edd0b418220c15792b018f418320c157923018604859643f120dd91280c34ec72030cdb063d4a4063dba095b056d8356c2db617bb0463820e43d060abc9900c790444030c290fad8236c1175340184008312417e6164b04c085bbc2d91) (ReplayFast.packedGroup 6 0x1fab0f3587bac17360b4b0b4582c6c171a0d230f5e824f411fa0c2d052e8597412a23e150b1985b2413020c3114bac26cc16820d2890bac5b742f861ec304168793c17f20cdd0fb585fcc3dd62981049e8337c1c061e650b8f8254416a22b1506f08a0524f6b1f7d0bb94eed614aa0d2895dac21641b2a1fd913f282de25b6b16dd056987af41286093d0b19823f414ba092c975acb554756a26b597c887f42756b2fd51a5a82b72656b1fab0f3587bac171a3b149a5ac2004189216dd056987dac11d60ceb057585fcc3fe60c0b050582fcc2c961fab0f3587bac17360c5b0ff585a2c16360b8d14c0820c4762a0d410f618370c2c4609810f81858cc124209bd0516859742d92092906d94bf5610020c490b6e82b4c50aa0a910f4887dac11d60ceb057585fcc3fe60c0b050582fcc2c96174b0f3587bac17360c5b0ff585a2c130216c914c0820c43c4209210b2e821a4145a092d052a835cc149a1ec30b19884541b652d55840085b7410060e03049e87bac17d617f304858222c1c161fd104188350444ab166104c04f1562dba1ec30b11824f41b7a0b4c942ac31243d2236950f618588c672a17f30b2589c542d9133958635823747b2b0c490b6e85974139a16c904a58302c1bd63e95849e8ba561b7a1e4c9b4ac312415a608dd052e859742d92164b06a585fcc12161e1b042d8c2561a4609430b194fc5611720d90978ac5f94117137158fce823724e2b165d046e4ec5677ca16dc958ac200418020c49052482fcc2c9609810b648250414523a14908ac26f43e053e1584008312412a20b5113784e8563c820b5b0fad85d6c11b60cfb045d8e88475c93815841682372502b0a510ba88793c18b217790fec89f964f8208fa9df2c58b41a4608fd0f5e824f27bcb088b0f4585fcc12160b9b0b8d8c7962dba0ad3059185c8c3d860dc31efc4eb9614a217510fbc8793a45cb2af11c8287c4441ca09251872892142d6d30e585748db6241cb24850b5b82ba410020add0fb5823ac19d60aeb0bf987fcc18160a0b05f987eac3cd61eeb05cd835ac3d36168b058d82e3478ca09411d884f19618020a4913128790412b60b5b0fad8356c2eb608db0f1d87fec1c0e0b27050387a1c117639a50b9485ba4185139a5852485b744e4a1f89042487cc43e520c290b348202412d20b2d042f82fd4191a1e8d0f9a85ff42e460b230f6182db42f7a093c9392c292414460b5d0f8e8337c1be626190f5287c94154a085106c7824bc179e0c290bfc8b8424c4b08010510826047a8a23c50f8e8337c4c321ea50f9282a941b1e092f05e785fe42cb20c15058c85ae4678b35e906ec48f1610a20c0105248e914498a167504d082e842dea1f89042f878ec3f3a0d5b061685cec608a17c3061487e543c9d24c58f46830c41ac20d8f0bfc8360c19be26190f9282a94125e0bcf058c88c027a8b0a490b9485b542faa16e9061487f443e76175b067d87a1c411126458bf9879aa748b0c0105248381c1a0e0d5b066d8256c2e760d3b156087902608b0c01052482d7412b6173b0f5d8791c3c820c2905d087bd42dea095d05b4496164af20bf304058382c2fe60c0b04858786c3f360beb1ac84aa1618ba085d118248a16131a084906838336c1a75248586748a212710b16db05834a21669722ad09842c27941a5120858fce833727e0b1f6b057585fcc14161eeb05cd82c6c607123058b64858cc1a96090b042d4941672c208009c82c2ba461b22839105c8d7e4740a17f906c7498161a8209809d02cc8144af12a05977c85b22640b16dd056982fcc10160e0b0bf98302c12161e1b0fcd82fac452217230591837e43c9e33f984e182f0c7bf3093d0521858ca6bf334b90b5b8bde47df20d8f10fccc2e44af13ef9917c82b725df30c5d066e4dbe618920ad30b2582e6c41a216c8917cc7dac19d60aeb0bf98302c14161eeb05cd87a6c1636317897bcc292416ba16e90f74830a42e760d5b0f838211c2f3a0acc92bcc200414c20d6104c04c5e664f20ccd063a8e9e419be3969130c4e9e61b061f1d1ddc4c9e63e0e0887064382a1c1ab6175b046d85b6c12b6173b049d828ec3ef624491b484eee6180233990fc4821246d720acd0f838221c1ab6175b04ad8241c3c820ba10f464dae618020a49142c822a41ab6095b0b9d8b2e665821e409a5ccc2e44973080104b083184130130b9967882fca417308010fda833343e0e088706ad85d6c12b6173b049d8241c5c7216b7056e87dac12c20c610bf98a0425c730a49058e8323444722a398b7487ba418512239860087e2410920ba105388790270730d73046a4a0e6124a2038981cca6046b21203984008db642d6e0add0fb5833ac15d617f306058282c17e61eeb05cd87a6c16362619066f8799472c20d8e9b6cc599418ca096506c782f3c19be0b0305318294c49b31e9b1c6cc302c19d60adc986cc312416ba2e29066682b343e6a0c750fda8da6415ba1f6b0bf98592c2d920a290bce8211c188e0a470b238356c2eb608db066d8256c2e7608fb0b43824ec1476177b18e44a16614920b5d0f1d8de627f3316c9055885a226f3308470bce87ba41152084899ccc30043c760d3b06ad8336c12b60c7b0683879043fb217a10f464ba662eb6093a9b4cc31242d52164917948faa415ba1f6b0475833ac15d617f30ff98302c14160bf305b587bac17360b0b06b58312c3d36168b058d8a6a448d20d8f1ff4890642d6e2619066f8360c73d1261985698a6042e460b2305298314c2d660a730b194906610021689054485ac43ee209809ff4ce5a419be0d831cf485adc194a0bcf058c87ae4107235e986bd85d6c3f7539e984008300418921f1d0418830c414a217a90f5482d441b22085f04608eda42cea16f50f208256c16da081d06ad8368c2fc60bc70fa94eda63d1a2d2906964cda62dba0b6d04de824f46ad308fd0fbe8207272d30c010f9282a94125e0bcf058c87ae412f60d7b06ad85d6c12b61fbb0f20859641bb1246985248eaa42d4a08a50f5285adc179e0cdf060a826e412f6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaab155e8b6f41a4629bd1b618240c1b7a09bd0f2682d341b1a0bcd175182004733a0831058085b825d4708011b51c230416d926a384008249412aa292306808bc8c7e460bb51b8a823ac3fe60a6b054882d327e4736c31b8a4bc8e100216dd05698228c15460db50fce8237411d61ff30535835ac4d7929239bc18f88c69062dbc9f11c31242dba0ad31be182b242fce2abd0635829ac2cd62e7d0bf987fcc141609bd05cd8246c14b623429be1cbb0c100216dd05698328c15460ad71b8a87dac2fe60bf305b58c70e130221c38fce87dd41bd92ec394868b50a6d8716dd0fb582bac2fe60a0b0f7582c6c78f92cc392618d20c3c9924c38569836345d1a37150bf9823ac15d60b9b0ff98282c18b60b1b11a1c36cc7a87223d06914b50e189216dd056982b743ed608eb057585fcc3fe60a0b0f7582e6c1ad60c5b058d88a441a460dc30f61883741b7a09bd12a6829b4133a16329bc1c20041aca0c670b338365c2f2e09770f97822bc3f5e0c6f0b37879bc2d5e1e371dbe8260459061f1d056e82dbc3ed63c839a108a602590728831a41c29ac3fe608eb1b8a4a20e2dba27fd0f268ba342fe60b6b0f7588a445302170f05b7820443f3a1f75046e823ac15d61ff30505835ac16360d230be187b0c189e20dd05fc85af4137a283d1cee82db468fa1f3111ae85e242fc61771040e49ff62dba0dbd157e83134521a16dd12be88374127a1f590f7585fcc11161f6b0f0d823741a46082d04184abf62dba0d4d174685fcc3dd6093d0f618348c1636171b05058242c15d61e8b165e8237276fb0bf3070585fcc12160c6b0f0d82fac4f99257d8f61823d41a4609510f0d899142c592e7d8b6e831ac14d617f30ff987bac12363c7d849e87b0c1a45347d8400830043c9a2e8d0bf982fcc13020a210f2085fe464a13bbd8b918aef616360a0b05758dc527b7b0ac506d24b6f6100216dd0b1a824d43c9929bd862482b4c16ca1765046a4baf6781a1f529b5ec36d44d7b0b4d0460835b2557b08010624838441a220d4c965ecc8f43fa134bd848187fcc12361722945ec2d44106130bd8b698256c3eb60d5b046d82f1c2c4e0cb310508cd72467b0c9318f04f4f6182a0b19041c82914727b263d0fdd4a4f617f23ddc989ec300417c21ee10f204b8f610b2363d858c82f624c7b175b04fd4e8f63fb22a3d8bf188d72647b0dcd06a6488f61b8616329e1ec300414920d31059885e243c2d283d8f6e878ec1a760d5b066d8351c18f60abd15eec29643fb133dd866d834ec3f113ddd842c87f625bbb0801044a85c9449b939dd8f6e8256c15b629a106ad85b6c2f7608c70fec8ab761bfa0abc996ec2004124a1fa505878225449bb08f10662821a416420b98906ec5b74127a1f030f7585fcc2fd53b5d841c8d7a41571335d8fb18334a46bb17bb14e6831ea5abb0bbd065c4d5762d520c2892aec2004189216dd0fb5823ac15d62c0d0bf987fcc14160a5d05f98592c3cd61eeb05cd8596c1696168b058d8348c3d7a2db5049e8254416a23e150fbe826042d920c310bb982d047769399d8400831242dba0ad306e187b0c2c460add0fb5823ac15d617f30ff98282c17e6164b0ba587bac17360a6b062d85a2c1636093d0b198f15415223e150f4889534130208310b648f65414aa1e2104344f876109a35ad05748b0724c3b2981114887e3a543b08c30f8c820e46bd216b8960ecfdb4455a0801062482b4c16a209511b8a87dac11d60aeb0bf987fcc14160bf30b2587bac17360b4b060d85a2c163609810b648f85418620d2314ba8eb3255db22911a5687bac1bd60beb0bf98302c1216088b04a58382c71593f6d86e187b0c2c46256d11488d2b43dd617f3044587dac702a083092b6c5b7415a63bf5049e826f4775a0c491a1685fcc2c963715047582bac3fe60a0b062d85a2c40da0b511b6685b2240db34b50fe84feb6196620a105898234a4f5b324d06914eeb62c662c2d05cd4ceb63dba0abd1cc68c8b41a8d35ad8b6e8380c1006093d0f75837ac2fe60c0b0fb58252c472237149556c380c1006093c9156cd0b42fe62ecd195a4d2b6452235e112bc4e2b6545a08309456cb0b43dd530ad8f12893342f753f2d8b698351c2e8e0d5b046d82f1c2c4e20a1065985c4c11a5352d8f6e85cec11763b4d06ad8236c2f761747041c87f643e3227409516cf8541861322d86ad831646f813c2d867182af2585b17f31a16c7dac6e29242d8b6987f642f760d5b047d8309c11f237cd842a832ca4f9b16dd17468348c3c9a1ec306de824f25b9b3d0d05e885eec1ab61fda94e6c356c19b60c270fe389a825d9b3791058d4db363fca0db29366c984419b93acd8b6e8c794659b0d230f5e85d0a799b175b06bd82ee2699b0c430b91493361ab60bfa9c66c21641bb128cd8bad85aea619b0a5d0b194833619e208689fa6c2f0c2d2a16789ba6c3124550a0ad29da6c30042e7608bb06ad8236c2f761f5b1886495362dba0a43154685c8a629b2391066e485362fe63e4d8fb58bbe25c9b164317c64d9363f8616330b0d87fcc2f35324d8f0d82c6c2fe60a0b0b2582bac709b2391056e4a1361b7a17229826c590c136a1e4c9fc6cf0342e752f8d870185c8a6f1b1f5511c88ce3416452b8d8bf987e2a671b3d610b2548e362fe61f6b10424b63618e60cb29ac6c78841301258d99088348a731b1edd129082af4107227c106a34ba363ed61e1b046e827341a452a8d84de836ca651b17f3184648a3615a61ecb05e582e6c1872163305e1829e2611b1f6b066e482362dba1f6b047585fcc3fe61eeb0535824f42c860d4c9e86c20e43fb20a591290494361a9a390d9c48823aa521b3bf514c04c43664a21e409086c356c11b617bb0fad85d1c10722a0d8f2082a641579220d86a382af2781b0d5b05e34b03615a61f6b057585fcc14160b9b058d8c2527feb16dd04018380c4feb093d1dfacb3c43dd52bf590ba8e7d415b923f58400825447c2a098105b0830c273eb0801062485b7415a61f6b047582bac2fe61ff3050582fcc2c96) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3cfb8b788322259f70cb10b824d3ee6e3628fb15958821251f70c490b6e82b4c6af60d9d0b7b8da044a2208eb1b6187fcc1b7a0a6b0f264d5ee10020c490b6e8caec17d217e90553859dc2fba0c3d1b8a87dac11d60ceb05758d22c2fe61ff306058282c2c96174b062d82b2c3fd6168b058d85b242e46165d1d5d8faec1c1e17a306d98295419e20b5104344faee13261f0304708a2f24d77172516d54eaee2d4a1f61046c4caee18920ad31a2d8359416ca17650b3385e5c12ee08af0fd7831bc3cde2e5b05b78b4ec2e1e16a514568f0aa5a77213b0b92823541556090b0b758821242770c2f131d8a8ec471a1eea931dc5ff44a222084951dcf0ec189e17c312c64f0ee1b2a0bf9042c8d76c2d5e258d0b6e87b0c127a0e031726832d44a220d1b066e8302c2f9a17ab05064d76e18020a490f6e8821415d616eb1b618282c121616bd058d82aac1a4629bd0561832942e9e0b19060a82f642f76087b06ad8236c12b608fb05fd8351c184e0c071cc5823e4157a20a1061a8324c14d21e250f508b7325cb709a5046a8d0b4195617f3050587bac163629810b914d16e189216dd05698ea6c6e2a1f6b04758db0c4a22348b0bf987fcc13ba0dbd04de87b4c2c96174b05358b30c581a16c90f26829547b2a0bcd10664ea6e10020c4907088344441362084964dc2b4c3cd60b9b0b198370c14ba1e2c904dc5b746d8609dd10464dc6e10020925108d822041902391b06d387994182e368b056e4e46e557a0a6b1a5e8b9f242373f6b1ef98d0b42fe6164b0ba58232c14561eeb064d8806c6fd6167706178f0ac174a170e900dc5bdc3c5e1fa51b354dfae189216c90b2e8dc5411d60aeb0ff98282c18b60b1b0b918348c2f860dc30f618d22c65d60a770fd282e94582532eb9b618a6044522254d06898379461d61e65196e4c3ae4c3a086504174fdae4d563df31a1685fcc17e6164b0ba58232c3f960a2b0f758b6ac4456366b153582dbc537a298112304d9ae2ebe368114868944254d70c490b6485974112a08f10434823443ea237150b6e85bac6d86090b04ee82aac1732348b046a82d141bca1ff896d5c2004189216dd0bf4820642cee16f70b648225411e20b449355c31243cca0a651d95859dc2dee08771a168dc542fe616eb1a458592c12160de50b6482aac63c53b2b9ef98f4aa565708eb0ff9829ac5b793d2b8b6e8d0b42fe60bf3111587a3c2e1e0d0f1b8a8d22c6d86251106f28798c1b7a2cc29115c941468553c2b94de88a4448c1342b9d548dc52485716dd0569828f42c7a08a3065182a8c10660c330bf382b5c1bba1fdd05e98862c4e1629ca92e5c23ac6a960a6c94e5c31245f16164911654fb2e18021edd05fc820e43fb20a59062c8a83245971f9d10428c9343ed60ceb0b9185fcc18160b6b0ff585fb43e0616f10b528a52c1a5d334b855888d2e15ba1e6d04758d52e3fe60d6a92a5c7dac7a1617ec94a5c591418922085192687dac19d616eb069185fcc1816090b0be182fcc16560c4b0555826544a0a08d50f1485a225f1720850fb585fcc2c960b6b12408597419e217ec96c5c2bec17f60c0506124e62e18021fe106f087902431709a51f45c936410a52e8b951c829226d1736c3050189442751716d304138789c7f59228b8548830c2791716db04638dc026917250b05694922e15a61f9d104287dac2fe63f0b8f3582e6c447a0c2c9385c7e7476171e751042837b446171f6b1e85c5fcc16d52d0b869287b9411a9250b8fb582bac2fe60a0b05cd82c6c7a852e0b8f6e8256c3eb60adb06ad8236c2db60bc70b138231c414238f304698c2f419a60b131e164bfce67a616dd11f9828f42c7a17e71d7948fce73e63df396de829ac6be71ff3047582b7273e731f305538aeca63e7080106248ebcc1c222abd17d98b9f275e7307314798aef42dba172317268fd4410062c209c79cac043db928f38b6e82b4c19460aa3056b87e74100208dd0fb5833ac2fe60c0b05f98592c2e961e6b05b585eac1522098104ba8e9cc3d2224809d39c312444e609a9060e489ce100209750fa8828b410d20c4d0f108383260e708b5056e8e43416992fb39726832d41236389105a64aece100216dd05698245c2cee16f70ffb82404187a37150fb5823ac19d60aeb0b7585fcc3fe60c0b05058242c2c96174b0f3582dac19360b9b06c5829ac1ad60c5b049585a2c16360aab0b918348c1a06170306e1858cc7c6608b505a6484ce73023d0c9f19c31243d2216c90b2e8a2f416a2080d18198595412aa086906d98258c13e20da49819c312415a625130f5982354112a09a906898207267a70801062485b7415a6241305f485fa4154e09170b3b85bdc3fee09010b8085f74187a37150fb5823ac19d60aeb0b7585fcc3fe60c0b05058242c2c96174b0f3582dac19360b9b06c5829ac1ad60c5b068582b2c3fd61e9b0b4582c6c1556172306918370c2c662d930b7087c0c45260c4906a682f34139a17a306d98255414aa1fe506f28214c2d9217b10434827b43cd92d9385818b24c12aa0b250fac836cc1a26329306a682d343d9a09cd1549c7eb41bd93293862488a4e517a1e910b644b24e18920ad3046c8e84c3d2217d10b64859744a261eb3046a8225413520d131a89879343d9a081c9a89c7eb42fd9251386d9829541bca08690bd882db4189a1e6d0f76828b274270d4d05e687f4264270991065c4884e12ca16651609c383c16060bb69209ceef42ffa26a31df14c04e12ca1665050f82c0c111d37e38f5b8259415bd3be38b6e82b4c4ac60a3d04518328c154617e7056b8ab8a53c721e304244c78e112a08d490f1c78ec16760d5b0b6d8309c104e3aa09571cd20c100237150fb5823ac2fe61ff305f982dac1ad62f6318e14fd8e4af2083097b1cdaf41001376386d88c2124ec70c711f404ed8e1492352d1e86830a418f616e904048cf724ac72e631b8a4e58e5d3209fa94b1c229c10220da690b1c585c10221f169731c5b7411d60ceb057585bac3fe60c0b05058242c14d60d6b068585a2c1636) (ReplayFast.packedGroup 6 0x1fbb0bed82dec17b21e59042c82af42c720ab90b5c8230c18a12d6f8f8e8c23c12ad256f9b178785c64de17d50bfc82e24112e1ea5059282f5c4cce09969937c20042dba308f056e8255c3ed608eb067582bac5eee17f30ff98302c14160bd7046587d2c1596168b058d820c418621723059187c441886292f044b82294164a0997133382e242daa2f2f06ad825ec17721619056c87bf4164208790fcc4bcbe10021edd05fd8351c144a0825064982664157a0ad90b5e833041a31292f84088f0f467ee2667058c8803a6c5f0b5d068485c94194a16a504d28265c2d2e089705eb82c642ff217850f7d827ec1ab6175b0613826ec3f7608070be38828413d20bd9046982f14186929cf862487a444a8e16c89f67c5ea410612ecf840087dac19d60aeb0bf98302c14160bf3062585a2c2d123a5106188c33e118209809067cc23c12ae3a4f056e87dac19d60aeb0bf98302c14160bf30b2587bac17360c4b0f4d82c6c491e26190f0b87c7417ad3a4f8f6e8d4dc112e17f9056e87dac19d60aeb0bf98302c14160bf30b2587bac17360c4b0f4d85a2c16362619061885c8c17ae1f1106218923c3c2e08111e1e8cfdc3c76093b10f1825f41ab6175b141e859ec1af639d69247c312448323f989447c238c7e59308f856e8823e3ed60ceb057585fcc18160a0b0f7585eac16363f809e87c25f455b92d0f8400831246ea2220f1ac882e6c3f36085b0bf98302c1216088b04058352c52a1220f8400831243c36171b0bf98242c17e6164b17a84803e132e0d250b4b4bfde2dba0b230b7e8c4dc12192bf785b08895267ef3c3d1280820e27bef0ad30b9182c8c5c9a0943177b85b0c43ef16331f7bc975c7ea12ef78b6e82b4c127a3a370f75825cc651922f78400831243c36171b0bf98242c17e6164b0f45895da7eef1639055c4bdde3d4a0aa5044b85a5c10220b191e1e8e58c2f092d778b218250c7d21257786188d9dc10612977840083124695a3f6306188d9de45161e9111884e9de18622a778f758c9de2fe6088a913bc5b4c12b61f5b06ad8236c12f61e7b0b13858e419660cc304dc4dede2cba0b5105164eede18aa0cb295dbc2b4c2c66174305cd85fcc103535b78600837542faa2e8b0b9d822ec1ab608db04bd87d6c3c821f9105dc4cade2db21efd05914f2de4bae1632965bc23ac5d0e0aea925bc2b74649a08eb0b9187fcc18361742979bc37b417da0d4506894ecde649a1722959bcf84414a53337860a831942d321784969bc5ea42d913537856e894de3ed62e371d544a4de1bf2164e989bce3642f552137845282c94169d2e378bf982fcc4af126378f5688b92746f16dd13c882b4a646f0a8912fd83372786f08010624858c43c621f090b0b4a0de3f122f610604879027faf16dd056987bac1736163314de8f0ac1156087d060582b2c3db125d78bf982e6a73af163904dc4a75e568e0d9f1d0b85ff46dad2ed7844a87d126daf38d70fce89c2c3e3e370106a38356c3c761f89126bc5dc47cad38d7972b87c7c6e020d4706ad878ec3f12177110ab8fc9c4902164b0f2585fcc3fe616ab04b5836ac2ed622a690abc31747caf254b066e4b95e10020c49134b8317419ba1f6b047582bac2dd617f30ff98282c121608cb05e582dac14360c1b058d82aac2fda0ded0b9182c8c135209f1045087aa42e861fc3046a88a1c12721799063c49a5e10020c0105248d85c171e38f306a385d1c118e0d5b046d85b6c3c7608bb056d821243f121f310bb88939c2fe60bf30b2582dac49021fed051482dd4185209810bf88e0426c2f0add19e38ab1a742f3d27062f8f05c6fce20669e0bc317419ba1f6b0bf982dac2fda177104f887e244cce0d2e9bf3ca71c14aa216711b3834bc3e2a094f1573878ec1a760d5b066d8256c1a8e0c7b1f6582e3c2e062ac7056e4ab9e10921f890f9885dc471ce17f31273c25ac3cd938e78465828ac16d60a1b046287fb43f860b75192682e642e060b2291b3c999c10921f890f98830243fe208851f3385f3a42cf35f306154f99e180226e105244d99e16ea09809333c7b743c760b3b06ad85b6c1a8e0c2704138828411a63be1064982af240cf1edd0f8f87ab47e4e24810b258792c2fe61ff30b55825ac1b56176b1153878ec1a760d5b066d8351c1a0e1e8d04c682bd410ea0abc9153c200410921f890f9885dc412da1fed0bda8280419e93f27856e823ac3fe61eab06b58ac9e3cda0a6d04d885ed27a4f3a270b2e83124410a1f6b057585fcc14160b6b0b4585fb43d5208309d13c2004410a1f6b047585fcc3fe60bf30b2582dac1ad6248110e1879b4136209809be3c2b8c157927c7861582212778f0c35068a832ca678f21c7062448f1e10020c3104188254461a125c78fb58ec1c15d529c7862489b1c438f3d471240878a4469536c78ff98f81a4d8f2c47046a4eb1e75160abc9563c5bac598e090b055582352598f1f6b067582bac2fe60c0b05058286c15960b1b0b6c82c8c3f721fc295a3cb51c7a8e204712404f51e59e2164a96a3cbe444a8d35478575823724a8f0801062488a2c106217a90b288237413021f6b0bf982fca548f1f1d0f8f8891e116a3c4792e582b72588f0aab048585bac15b938478b7a87902508f080104e083462408f1e9115684fe1e1416168a97c3c22ec11b61f5b0ba38c4f471e6352c91c3c20043ed60aeb0bf98282c2e96168b043487f443c4226049743c7fcc14160c1b058d85d0c2e45328793668214a450f0ceb057585bac18160a0b048582b2c16360aab0f6c85c8c1a7208d49383c7c8413013b078bf98282c2c96168b12408b41e3d220c309a83c2ba44c0d25078bf98592a720f1f1d186082dba620f08130bb94841e2f460db29f03c35ac3cd92e07955685b726c0f08b50b364981e10020c4917f9890ac73f60a810b40858c43c621f4904648b7ec12aa16dd056e823ac6d86348b128887fcc137a0c5b06d94b7ee191235fb856e897ee74220c4a9cfdc312469f6094906a48dc5411d6348b0ff987f94169632fb855887a441a51)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc0128608ceb42f760a7b06118296415ea0d5b0b6d8256c11f60ac706e382c1c17fa0a8d0f49831d41b2a1e410f68823e28e234d11051c92c42b62316170f8e8375a962316dd31f09d484478e206d049e85f443d7a2d5ca688c5b74b8220ad2aa88c7f5c3e3a090ea288c7d9c11de1f6f0b8f823dc163e08e70b9b87abc3eee1e57044f8255cde4217fd057491846649a6ea1056e87dac2fe61eeb114882a3c2cca09f929f057046f0220d2306a187af42c66093d0b4a89ed2f02316dd05698588c2efa0bc3049e858cc137a17e506d957f86189216dd05698317410ba16c90b1987f941a86254d069185df4127953e18bfc97d82c7c30801062485b7415a64461056e87dac11d60aeb0bf987fcc14160bf305c58592c2e961ecb05b582e6c2cb60dcb0b45858cc10ba6ce10b1185df417860a7306b9824f414720bbd065c832442d226440b670c2004189216dd069187af4127a1f7d3cd085dccb3420c950b6482fc42d221e21061857d862dba0ad30f1c8efd44522298105478327c5f0e2e8b223082b743ed608eb057585fcc3fe60a0b0b2585d2c13560b6b05cd8306c2d161633063982174659a16dd0f6e82b4c1586177d05e1829cc1ae6093d0b2799d042d7a60c1286082184627a083105ad82b6c14a2175b0b6d833ec118e3ac1047c51186189216dd056987b4c15ba1f6b047582bac2fe61ff3050582fcc2c96174b05b58286c16961eab06b58316c2d1669a10b6483174b34279a1049e87af44a9a0d23052a87f0c1aa20868bcd0cd5a42db959a1b31083122d34316dd056987f944a9a093d2d1085df42d660d22b750c20042dba20850fce87dac11d60aeb0bf987fcc14161fab0f3587bac1b160d6b062d85a2c171a7521049e87af4137a0dbd04fc8d22c4a9a0b6d0ff2837942f627f2185a08230418616f21b1108c93415d20add0fb5823ac15d617f30ff98282c17e6164b05b587bac16961eab06b585a2cca4175218f6185dd418596521862485b7415a609f9059185c8c13660a430b59824f415fa16fd2d1085b2418ba081d3310c7aa41352238704185688610020c492300858a413623b10b110c2ba415a6324d056e87dac11d60ceb057585fcc3fe60c0b050582fcc2c96174b0465826ac16d61eeb05cd82c2c1ad60acb0b45858cc18e6085d04fc85b7415a616d30b9182c8c6a522cb738a08c7941ae60bc3053985b0c526e16bd0bde87ef410fa0c9f0b2782594a5820a8f17c3973045d16674106a98e3cc1a8e174706ad8236c3ff616271de354b0610023f6312bc89a7c4a6d5cc18400831245f0e2e8b33a098304a1820861061882db4118270c18b1483642a1832bdd19d6583062da617bb043d8356c11b60c27060388284778d67418624829241b2a1f950b17830a4145216c912ff827c444fd7d418b6e82b4c2e460b23052185acc15ba093d067582bf418167a40a4a0c250c766d71418b6e82b4c3dd60b9b056e8d6442c660ceb165b829cc181617bd3d20c7a6c2f255a418400831242dba0ad3042e829cc2d86093d0fde85ef416da0bb106d899106130225ff0b645e10615ba324d0fb5833ac164617f3060587bac2f56207eafc0c31242dba0ad3056e8c9343ed608eb06758d4a4411e1723059185fcc3fe60c0b05f98592c2e9608cb0fe5828ac13560b6b0f7582e6c16961f4b0f55835ac18b60acb049585eac3ff231e510ff9520410ba0c5d0b7682bb42c6616c912a68250c2d66093d230087bf413620ac5154083692a9030c490b6e928042d9253013040824f42dfa0afd040e58206100216dd0569895343f7a087d0bde858cc16da0a7304d88207413020ca1056c8f6f2a60308010b6e82b4ca20216330b61824f43f7a087d0bde82db4136209810f90837c415b20da4a880c200415a6254d04a185acc8c0209b104c08aa041be20da4a300c200416da0d29056085ed2940308010b6e82b4cc002163312a685acc127a1efd0b7e82bf4103a25ff04f8826041b4a0ad9142385b0416d960018b6e82b4c14e616c305e1897fc127a0cf5043e8207413e20da50fcc82b624bff08010f78821a463ff1721040e487fe100216dd05698de046f7e093d0b61858cc128616b30536879b43d8217b49c7fc2004189208910b14826041a4208889bbfc200418922d0f056e87dac11d60ceb057585fcc3fe60c0b05058592c16160c4b0b4585b24186208310f548f1fc1b21227f867a8207278ff08c104444b1fe10020c490448858a413020af10444481fe44a225409fdfc93046cce090c9bdfc5b743f7a17bd05364aefe127a33bf8b7e82bf41bd93dbf8400831242dba0ad3125f858cc14e616c3177b87ef42f7a0b6d058482ac42d62081d0b64826042e420868925fc2004189216dd0569895342d66093d0b7e82bf4103a0b09067882bc416da16c904c082b041a51393f8b6982fec184e2de105124f8fe18020a490620829041a620b310b9885f243f920829066b8275c170209c905e48cf7c15b93fdf868687ef42e4537df8f6e8878c77bf08e305718eb1a67bf08010b6e82b4c3ed608eb067582bac6a5217f30ff98302c141608cb0f7582e6c3e960acb0bd587a6c2d160b1b0b9182c8c4cbe0a430b59824f413861efd057e8bfdc192e179304ab837e417ae3b9f124f8785c1862329f06c18225c15b20cc115404997e2dba0ad30b1982f0c14e616c3064b8bbdc1bf2087d0fde85ef41a1a179304ab82f5c733e3b9f96b78785c194a16a50b4b8225c182a0d831e8f4e67e1002249f0f0b820c4653e0d83044b89a7e15b20b25059087e62653f3d1f149783054112e08a50b4b4927e194a16a50b4b8225c182a0d831b174bc7e1896248e9b8fc302c189616889d8fc2b4c1736228d0b4a858ca7a3f1edd05ae8b43c419e256f1cf782f5c5ade1e170b92832942d4a09970b4b8225c2ff20b190bc287bec13f60d5b0bad8351c184e09bb0fdd8201c2f8e20a104f482f64186a1e5905e282af415c60b529cf7c7b743d4a0aa50f928225c2d2e09970bfc82c642f0a1efb04fd837ec1ab6175b046d859ec1a8e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc1706d385e9c91a208113f34dfb24fe915e698600829243dba5ba9060c82864134e171706bb837dc2fee0a0f0bdb823dc121e0c772a88820442fb217bb043d831ec1ab608db066d85cec184e0c07069d87f1c5d1620a10fc48212419a6087106c2830a43cd217f9061a56ea63dba16d30476997c482927d493e14946a4e3521ea304d185e3c3f9e16df0fa985fe416321fc71c80820e2e35350893354546a618020a49058885c44174e1fa70bfc82c64182a3b5cb354c7b74e6521e5f0f4f82c7c3ebe098f06e785fe4163208390bdd831ec14f60d5b066d85b6c12b60d47069d87f1c160e4f29041a8234c19a60ae3055e827f4b6514f29860087e2410920c710f2082e84b6531e8d0f568f8743f3d73298600829243dba16d32164948a419ca0ae50537836bc3d5e1f4f0bfc82c64543a08391dae85eec3f760a7b0fc88356c2eb616db04ad8351c1af60b070f2082af42d7209f5046687a32a45370292814970a4105d7c29a72495622b85317f91a9682c64e51208390bdd831ec1ab60cdb04ad834ecda11702985749fa22a0537ec93fa482b3c2d9e16dd056982ba4649a3bf5056e87dac11d617f30ff982e6c183654d13f0485fe47c3a44610f67858cca5221ead0b5e87af41a460bc304278ceb4a1820af5053d8e2143d197ec98f6e820d42faa2e8b0b9d822ec1ab608db0bdd82f1c2e8e08390fec8234c7a1e0cd2a164c7b743e1e0ba70fc78363c1a1e54c9bfa4820d45d16173b045d832ec1ab608db0b6d82f1c2e8e4108bfa4d5c2441427909318487b743c760bc736848334c11760cbb05718238c11b616db0ba38eb1afa93718934c49e624cb120ae93f4498524102234f10f8787e3c1a1e71498fad8e784f21161498f5791842829308ef060f8323c10226248a724c2ba4649a3bf5056e87dac11d617f30ff98592c17360c5b2ff05892618020a490f6e82cd42e6a17670b2b82abc11de0def0bf78587c2f020b3d06478333cd9a2168d07038341c160e0d5b066d85b6c2e760bbb0613834ec3f8e0a7b1745882843f1208490669821c4170a0c290ff88b242ab130ae93f0459626163e081104c75e62611ce081105d35a626112e081104ab5c6262f1e0811044f5862619a6288f38445fa263dba16d305c185e0c3f0608430459834f43c660d3304cf9fc241b1d7289860087b743f1e0cdf050b87d7c2ede082f174585cec11760d5b046d85eec3eb6174734045c22698121edca844c29243f92082929f85fc262e3e22e50f568217c57ea2eb4ab84c309c2c4e1e2706ad8236c2db61e3b0fad832ecda11630986ad85cec1a8e70093684c300414921f890424831c410e22cb8bc84c7b7412b60adb06ad85b6c178e08c72084cef7c19a57e0999269f3c477ea0cdd0fb5823ac15d617f30ff98282c17e61ecb0fd5879ac1736165b062d85a2c171a4710a604c234c19a608931be3590261ab60cdb06a3831ecd0130839113087f62e0130b3b0b6d8df7ac0131eeb06f585fcc18161f6b04a58c532efe31f6b047585fcc3fe61ecb05cd8596c18b64d11051c54fc619ae169705eb8f0f43c760b3b06ad85b6c1a8e37deb2f8df1c48a2145f1862485b7415a61ee53978824f42efa0d2306a1858ccd5e216550f4a832542d92080506d885c1416720d28b578c5b742efa27b4b978c5b743d7a0bbd045c50bc62f62166cbe78cd7cc1b955cf1860085eec3f760d5b0bad8256c5b161edb0b2c830843c8148f185f285a443e7150f18400831242dba0a810b40858c43c62093d064499dc6571a1eeaa3b8c2f942d220c31154887ce296e33f05056e5cdc63fe23e66a9b8c7fc4185163718524836243fe2697106ad8256c2e762dc9061487eec142a28cd05545a5c614920abb0bdd8a44444022dc8a0b8c78ec1a765e7186ad8336c12b60c7b16e4559c610ba0813062985fb4b4e33d0b054d5a9c615fa16fd0ff65c9c6100216dd0f1a834d41bd97c71840085b742ffa6f310b1a878d41a6a1e3d04b38215c1a021f01069b87c74143e7db1056e87da411d2175511c88d0043c9617f30ff9825ac1536176b28d8837b410a617a31ba65f6c615a61f6b047585fcc3fe60b6b05cd835aca3620ded042e858cc2f460a6ca8d8c364c14d961b1862482ba415ba1f6b067582bac2fe60c0b050582dac1a16168b0b70820c4186216911a00831743d520becae58c312415d20add0475833ac15d61ff306058282c16160d6b068585a2c2dc20c3106c8858a42cd96f318400831242dba0ad323e882fa43fd20aa7048b824042e0217dd061e85f5c3e3a0e0f0581827e415d20add192687dac11d60ceb057585bac2fe61ff306058282c1216164b04d582dac17360b0b06e587aac1ad60c1b068585a2c155617b50b70820c41862703106c8824a42c520b6d0bd182e4c2c661743046a835cc1a457031862482b4c2d2267d10b64858cc6e9a1ea905a88204c44fd67d186a18bc528fa30ae91dfa88a44530255112d889234415ba324d0fb5823ac15d617f30ff98282c17e6164b0f6587eac3cd60b9b0b2d8372c18360c5b0b4596344d9a209f92a689cb44136e16b70f0b836dc194e1e653a685cb463e3a1665066f85b7c17ae0a173a685b3462c3e1f1d059b5d3462ff250d0aa68c2b4c3f3a085d2230858cab1a308370f8e87e3a91a308a70f8e8305aa1a30a490b6e82b4c2da60b5d05c691c44e3220db7049b82adc3e6e425104308e62c111a1f0d0418830c412b60b5b0fad829443e223e1506ad85d6c11b608b72230825ec19f61e8704a38589c2c665291063987af419660d23068a8330c15860bb9113b85cb413b20d5d06b4823e284a30c010b6e82b4c2da63e1d045b911843d5a16332948831cc2d7a1ebd069182b0c17860c3728608ceb42f761fbb053d8296415ea0d5b0bad85b6c12b6168705638309c124e0b0705fe832cc41420a8d0b298345419860c750439879042e9a1ed11b285c6462dba0ad30f8e82044173e3e1d052f911843d5a1633063994a442d7a1ebd2e488348c17860d4ea948c5b74127a17430bbe8348ab923) (ReplayFast.packedGroup 6 0x1fe5046a85c54858a1723059192504188616b30561833dc3e0a0a53043b8383c10ca0b19060a8360c6a5a0839061485eec3f76087b06ad85d6c11b6095b0b3d8309c1af60c07105082ee42d720c350fc8858e414d21e413162c3164485942c58bfe87c0c420e0ad3062185acc3e0a0853043b8384c10ca0b19060a82654107217b90bdd87eecbe8b0d5b0bad859ec1af657458b1c85ae2ce8b0add0fb59f514b68b17f305f9892e2968b080106189241411220d2104c05f51610020c490fb5833ac15d617f306058282c17e60c4b0b45830c4920a08910b14826041a421f08af22d71142d5a080106249091412220da71cc59c524920a17a7054587ac4194a371ea122d1614f88b30b927025711610020c490b6e85ab477ea296322c29cc14649a1f6b047582bac2fe61ff3050582fcc2c960b6b05cd835ac1836168b2482830c47c2a08910b4887a442c5209812a68911841a42529106de8cda2eb0b16ad1dfa556162c2e16a51e1b5161610020c49398287dac19d60aeb0bf98302c14160bf30b2585d2c13560b6b0f758312c2d1616c9114885ab4920a0c311f0a85ea43d52165104c082304b10a64850444820dac90b34f114d085f8cf871588584088e62c3eb629a1046d85f8c2c4e20a1119e82224a4721636bb82c20041512168906908c33af60b1ebd069156c16920a0a891f9482a2ae60b16ad056e54c1615d271050b8187c7c2d5e1f6f068f87ddc3cae229106f58302c129616ad270c524162d5a0830b882db0e42d5a70050fb387dbc3eee1e573d02538165f2276058418830c46bf638fea302c33d417d97a0584008312461720add0fb5833ac15d617f306058282c2c960c4b0b45820c418622c7f1040960163d521651186782222e00b080106248340c100657f90440832041c2217e7266c55fe610020c49339c93ce4fbf20a810b40858c43c62088933b88b81afbf35f392b3c9d7e42cee3ff4bafcc2004189216dd1ffa837a417d21fe90f3b82fdc12020bb7070782b74f9e21e650fb5823ac19d60aeb0bf987fcc18160a0b0b25828ac3f560b6b050d82e6c2cb60b0b05358312c2d1616c9135d820c418620c5d05a887aa41aa20ba9053b8c8dc2f1a08890fdb82554194a0bf906ca8216410ee71493f3c935e42fc617ed0bb9821b42c461e4d1f8a535e61802235d05ec82f043c8216a10f1282fec2ff60d5b0bad82f1c144e26a0bf3cc2b4c2c661fc333e88b0341b2156798400831242dba164904a482b7415622f911ffa87dac11d60ceb0418830c41bd217e90ff4879dc17ee170105db8383c2fe61ff3060587c443d2209290f3285c2c17961fab0f3582dac19360b9b06b58316c189617ab05c6822242d1217f90b7885954194a0a77043b83054163240b90ffa9d2e43f3a16ed0668879b42f720da3315c87d4c19a61f130f6a820d4414260c1061382f641ab60dc50f7d97862c5730bc70be38356c2eb6167b06bd8fddae97350b90b11962e489730dc305e183342b1730ad30b198344c55260db2a85cc29e4185a0cd0a05cc38343dda166caf9cc2004833216dca79cc5bdcb73177398b668d41aae733ecf066e59ce62dba0ad3051e858f419460aa3056b9a4e2a67308eb05758dca43fe60a0b060d85a2c1636174304188348c47ea0d510fe15a4e615ba4939862487dac19d60aeb0bf98302c14160bf30b2582dac1896168b0418830c471fe2481067885ea42fd95239862e822544bfe7c39840e9e68419e96c39bc1c82a3c171e0bb73b4c82ab477e97839862485b7415a64ad90b1e8228c194616a30bf382b5c181e096f046f837743d6e1f1f0b328c4f4155a0d030fad82b7c11b6714914d08589c2f9e20a1119e834bc1a4a0add0fb5823ac15d617f30ff98282c2c960a2b0fa5830ac2d16083106189eb6449021ea9176b5eb662d220891048c9896295b30801062485ab4e9b208810640838443ece4cd99d3b8b81ae9b378d90beb834dc7fea1736bc6cc20042cca60d9054085a047fea1e56b06cc2004189216dd2e2c837a417d217e9040c859dc3cee16f705fb87ddc627a0d0304ad87d6c1c1e0d5b046d9c52453420bc70b13821dc2fc620a1056e8334c3ed608eb05758368c2fe61ff305058592c14560c2b0b45820c4186262590b6482ea43d520ac5119e829dac4b30c490b14824a415095c59adcc94e641aca09770f97831bc2d5e313d06818b81c3eb60b6f0f758236ce29229a10bf98589c2e9e172b10508a6f41a4a233d061756e662dde0d1f1b408b4445c0d5399becc85ddc7fea08f6beccdc6643ede171f30a49d66615ba1f6b057585fcc1416164b0b458a73c18617199840085b747fea41998b1a878d415ba0e0d1e10833aaed330a8f04478b81acd330c493f8c8227c2e060d03170385e3c2dbe1eeb06f582fac3ea617f306058242c178e088b0fc58252c1c160d5b04ad8c4f4136e6009308c8b552fe3317f5278c9ec64136d4f19b8c48d3c41606095b175e85b7af6330c493f0c85e3c7316095b06ad82f1c3ea616df14c0980243dd60deb05f585fcc1816090b044587e2c12960e0b041898466186238ff169b5f86677ea2290af0cc305416321f84a70cc7d9cd4317619857187a6411860d7ca30ccba2cda117a198f7385d5cd43323911dfa52866a9921edcb90cd406414621f27068b82e5c18ae1757046b85b5c1bae1f170b0b8795c152e21630f3287c74fcd15019b1b48229c1b6e1fd704db85adc166e0ab70b9b820dc3c2e0937065387cdc146e1e653ef4907a4e292398abef4c78748fa15de9860087b7493d261891050827cc184e3f2d06ad85eecd01149e9860087b74178e64090fe3507a6d1d21769041a85f54649a3bf5056e87dac2fe60b9b257493924fc114ae9856985b4c163208390bdd831ec1ab60cdb1f0e8309c3f8e44610669858cc11c62d8cb474c5b4c2ff20b19060a820e42f76087b063d88d741ab608db066d8309c180e1fc710508334c186a08e30679832cac6d35d6921b4c25942cca1f8eaeb4d79a4142217270b538299c1ace1ee706f387f9c3ece))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x36810b528eaa2a21b16a513545843615ba3aa90b2a82554cc196e0d93548595412aa16a53306c2294bf01460d86a38309c6e023aa0b506c20d45d163f8d0ba954836796e1f6ab106c5b7419d60aeb06058282c2f560b1b1fef550362dba2ef7049e82c8c7ac21eeab406c5fcc12e62f80b806c5b7415a60a3d0b1e87c8c11460ca3055185a8c10660c33040b82b5c3dae0c0f04b78207c16be08df06ee87f7413a60bd32e7a887e4e3ea0c49336a82b7415d625c7249a8b2dae3eb2ef905758dca414162cb70b458951addeb0801062582b2c2d120a890f6c85b642d822706b57ac7a942d4a08a5056f87adc943217cebe7ac28a4aca95cf585c79bb543d6e1665387a8218410221f1f1123994d49daa0adcb87ad6ed492ea47b53fba503d6154a3820bfbac93642f260adf2cba85fe4aeeb7b75042487cc446957b758f1d898843dba1e3b069d82cec43c60d5b066d85b6c184e0c7b04138828410721fd91e878234ab2eb1f1d2a9a87c7a92eb47b5393a986d410023c170f8e87c7c18ba0cdd1f2b87dac19d61ef10bf98302c17e617ab1c605c9d649b21793056f99ed4943229d70be7825541a4a216706978999c3f1208490f9882a142c3277b506ad85eec178e08390bec87f545ac177b584ad85ceca66967b59523994d28f6b17d51a968ba2ab76b0c492c5a90ad4f36a2e8b045d8236c2e8e38f3056f85e4c3d360c0b0545833acae7179b59f2685fcc17e6164b050d9fad4c36b0adf325a85e4afd6b0d831c7987c7c1a8e174704638356c11b616db0f1d822ec15b65335152394ce45df142b5b25a85e4c15be0d830f8f90754429a0bf2b25ac7a6c18160ceb177c562d6e16a0adf126c85e4ae16b0d831c7987c7c1a8e17470fa38231c1ab608db066d85b6c3c7608bb0b7d8361c15b62e8b2e9a54cd6da1261d514eb9d0d42f9d5d35b09a9b424548e65352a9acc2e483a96535856e8f51c496e0aeb1240924d62d220a0b0b45830c2c26b17cf06028377c617241d50f6f828fc2c7e093f059f87cfc197e16bf04df82efc3f7e0c7f0b3f825fca86a29d730ea9d0d61a4a0d2eaa1ac5c743ca60953152382eb4187e083f06cf85f7c3ffe17ff0bbf82ffc11fe0dff04ff87bfc2dfe0aff067f87dfc16fe0d7f0f3f82f7c14fe087f0bdf836fc3d7e0abf045f85cfc1a7e1e3f1ea3892dc3fbe24810b4887d3413bd61d5941b8300283ab2bf704005fb563c3a71492ef45bb56eeaa76d4a76acdca4596d76d586248cd2ccdab3d470b6451b5618924cd50b648592c129617f306058222c3f16080b2e6ac30c4ee0a4904a66ac312491aa0cdd191b82bac3d520a0b0b459241291ab0c4906d485ea4b60960d58fb5833ac2fe60c0b05f98592c5e3d7755862e833c47cad67558b52833628eab089706c182f5ab6ab0a1706c182e9a96ab0e0f0f3282edaa6ab1f191d3058d5616060cd8a1aac21742c657d558bc682532baab0ad30fb5833ac15d617f306058282c3dd61e9b058d8a60418a60a73059158556fa821632a0aac7f643cb2165915065b956178e5e710fe35d956404208eaab2ac20042dba0ad330d28249412aa09a50b5285c94194a731505e987b4c8b2a08e135ca8380c7fea7cf1192682b7417d21fe90b8087dac11d60ab117c8923c42fe61ff3278a924142e160c1b3dcac5d0c89720d22b5cac20042dba7cf1056e9e10415d60be90ff485f74141648f1165b85a2c5a0d4595a4ca93a52f32b0b1f0faf8360c131d4995bf4a906541b060e0f2f4a506563eee5e94bf4ac2edcbd2b085d2cb2833729d2b08010b6e8c93410ba0cdd0fb5823ac19d60aeb2cb285fcc3fe60c0b050585c042fba0c3d05db821dc2e160b4b0ff585a2c3e060b230b91830542ff20b19225c8310cfb4a4904a78ac7a44ee2b0c3106948322c3fe60b4abd8ac7b742e7a1f3d05f393592e62b631506f49e592c62b7d650bfa8238486ca08ed250a85ff4aa2b16dd05698be44f2ca6e151926830c43fee17dd0b9185a443d2216b315db5b85615620add19a5833ac181631370625824343dda0888a50ac5b7415a60b5d0bd682ac415ba2f913cb28c9343ed608eb0675830c43d4e0b1705bb87bdc17ee1ff70407830f41c1e0bb7053b821dc2fe61ff3060587c443d22313705cd835ac18960cf70b1982224182a17f9058c82acc2ee240b90f9a98794b6ca0c930f2c83274a9ca0d5b05c3587963dba16d32fb282f6410720859315c98b941ab60d47061382af441420cb3057187c4c16a562e585ae825ec170e0bb9064e8310caff21722aa72c29242e760bfb061482e543c4968e58bdd831ec1ab60cdb061387f1c41420b52afb2c7b742f761fbb06ad85d6c1a8e0cc73b0c82af2b6cb1ef7053b821dc19261e59058c9d59286cb1e773cb25f5962dba7e65061e9e5929acb0cd738145d59646ba0bd8aab2c5b741a46177d0b915e59615ba59658fb582bac2fe60a0b05f985a2c49727604bf32c5b7415a665a5192682b743ed608eb067582bac2fe61ff306058282c3dd60b9b05a58316c3fd6168b0b1989534127a1f030f5382c5c16ee0e0f05db829dc10ee1f770b918360c188617f9058c83054fb4a0c310f8882ee412f60d7b06ad85d6c12b61fbb1cc58b722fb4b08610b84820e41a521fbb0f888f332cb4b16dd0569858f419460aa3056e87dacb68a4938b0d2c20042dba674506f482fa42fd21fe9040c87a9c162e1e7705bb87bdc17ee1ff7040785c042fba0c3d2a5287d8411b274a59c6c82b2aa94b572505db592962fd61e1b3b925e29611d60aeb0b7587fcc1416090b05a58372c18360b1b0555923c4904977258f8182c8aae4b0c493e788c93491e217f93a9282b7419d60aeb06058282cfa4b0c4b0b4585a249a4b162906185d49618920ad30430823843eee0add0fb5823ac19d60aeb0b7585fcc3fe60c0b05058242c2e160b2b05cd8596c16960c2b060d8316c3fd61e9b0b4582aacff8a1ed3042e9209414aa09290fe8912e416461773040987c0a904b0ad3046a835cc1a4632fb0ba15ff1618020a490569858cc1566) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x51dd351e9b774f7ba0b6f3e1e9fb54b97b0a490f6e82c64a17a0abd064996cf43c4a1639063482ae42e520c28a85ec3004149216d3057182d4c148a1f130594832cc1ae21f430be082ee2b67b0c01052485b4c19261e253472831a41c1208e30f50832cc1046242caa9eca6f4bbda5b450b955e4f62d5a44dd0bdd87eec10f60d5b0bad8236c12b60bfb06a38309c13f60cc70603827e4a3ba443d351ec5d3c194a29bd0b9585fcc17e65c3cbe1ec8284d8795c3d925c9c7b2d87b0d1d1df08334c46ba1f633166510f63dba16d336ee9ef7416de20a12f7692f742ca61f130649832cc157a77dd870a832643f0a1ec5061a5ef76134a29811d488a6f297bb16d334728238c19661795061a87a1418496ddd9a5c99fb29bbb16dd04d28a6f460c208ab06558302c14161e9b058d8f702a3bb0c010f6e826642cb21e59042c87904157a0c4f0b5e82a6414ea459d0bf985cac3c3629bd04d28329416de174f0571835f4188617232ab28837289bb08390fec859643cb22520a46ecba2c2d5a50dd84fc95d7412b60d5b0bdd9fc742e9e0ae9282e55d762dba789d05b79f1742f761fbb063d8356c2eb60cdb04ed827ec1a76356130ea82ba4d33a174f344e826bc15ba1f6b067582bac2fe60c0b050587bac3d360b1b14c085c8c164625110b2182ebc127a0c15058c9a87415fa0a4506d185e4af8bb2dc90ba782ba4d3394c5d860087b742e7608bb06ad8236c2f761f5b0ba3905541071505d8f6e9a67412b61f5b056d8356c11b616db0bdd82f1c2c4e08c7149e87f64189e09990f2c82af42d7a459d0bf985cac537a0aa505b787c7477c1459d8b6e87bac554231c0b4cec5b74f13a0b6f05528a6f42e561f2b0455832ac2fe61ff306058282c3dd60c2b0f4d82c6c53020b231c83987541a760cdb063d820e4527a1619062787c14138625c0bc4ec7c74b13b266730ea5a27682e27f1d0bdd8356c2e762e8b338e5fc763dba08390fec8b72419321e591f1059c7618020a4904ad8276c2e761ebb05fd8791c5b9261d50fdd85d6c3db64e1d06c4831c410e26a1d0f20830a4175e165910428c0443ed60a51056885fcc54420c4ea70ec300414921ff10604830a43c82179119e45a87618020a49063887a2410e21e410614859642da252cca60ec20043c420bf0aa0ec5fcc18161eeb0f4d8c302b03b09a50552878dc2e9e2e8b060082c641bb216590f20831c4666e09c506c459fb6919a4aed0b875efb67f7e0800adf6c5c943e4a0d250f1b82dbc2e9e08113ef6c7c7494315ded84008a6f42e5608ab0bf98302c17e60c4b0b448e9442d620980b8f6c32943d6229bd0b448fca411555eedbf868e62c5b926e550bdd88d741ab61f13064991b348c194aed852485b7416ba0add0fb5823ac19d60aeb0b758823c2fe61ff306058282c121616af0f7582c2c1ad61e9b0b4582c6c15560b230b918a6f415860c430492909b43c6e09a50b928329416de0c2f0ba78360cf55a16431288824f4175e17f9060a82c6413860c4f042c8365417b217bb0fdd821ec1ab6175b046d823ec184e0d7b06dd8301c11f220a105dc830d413a2172904f4509b62dba081135d682dbc3e3a0d83250c9fb242e9e0d2506178999c109274cd0f98882849f5a6aad0bde87ef416d94fad8b6e8590c127a17f917c382df463c261d4b5d6c3004149216dd0f9282a94185e174f3d56821342c86093d0bfc83054163209c3057e8313c2f26085906d1837643f76175b05ed835ec13f60bb9052287ca42f820c50bd56c30c4955a6aad8f1c8b2da955b08010b6e8790c2f7a1fbd1b5183642b95b6e2d19269e104164617233c168efd415ba1f6b047582bac2dd635290bf987fcc1416090b05f98592c2e960b6b05cd82d2c1a561eab06b58316c2d160aab29e6904b4e79a16dd0569858cc1ae616c32d20824f42f7a1fbd05b6944b4bf0208d4a896c31243c520814a096d83542caa09551edf5b8b618920ad30f4e826746d021f6b047582bac2fe61ff3050582dac3dd60d6b058d970b61646742d0b91530b6134a0c52ba16d10b42db9542d84d28294ac85b33bf0b6e510b66f7e2bbebc16c2b4c649a3bf5056e821743ed608eb05758c2e42fe61ff305058592c16d60b9b05a587aac1ad6168b0b199cf3692826520a9e6c2b4cfa8271410b198590c2d86540ca6e6c7dac15d617f3050582c6c164671410b915a73614c60a52a4e6c5b7467f20ad2a8e6c2d44920a088b1a108f792bd9b16c30ff185dca9d9b0dc305915db3616a24904ab66c300464020a48a366c7b742da60d47061382af43dc60cb2a966c5bd43f4162cd8f6e85b4c1a8e0c27055e85a4c196574cd8b138789c11b616db0fad832ec811968cd9c1c858ca919b08010b6e97d3417d217e93a5282b62be9b0ad32aa69b5341a124b4d31a68374c3fa60b6f0f529bc32969b36810baf87a947551634d93548595412aa1ea533065b5364d521ea50b52836daaa9b09933ca6824944d51794dafc697934fa1a0d090f8e90534e91a610ca0a6cda04411e0d1eaf26dc934ec9a0def3a265d9361802464d0b209d1328c9b6a4d3bc682abce8996a4d8f6e822f4e899724da6269b134b89a778d2886826dab89b510d0feb5b136a21a0936a626d4434156d744d86849e1342d3a1faf30865e136909a1e6f06af98432909b604d04bb827dcc219604da3c68359410de610cafc6c5e5c3eae3e3f13545de368f1a08af04f79b8328f1b7d0d068497a3413ce165f1b4087dac19d60aeb1d5485fcc18160a0b045282c943dd60acb0bd582c6c139e1e2f0591952341a3e0d0d374682432bd1b5a8d30865ba36100216dd12a085bf41942093d053e82b62b51b0ad30b33831bc1ba61fd3378682294164a174f061795234e91b308f0b5755236fe1a34f1250c8dc041a8e174706ad8236c3c7608bb2046cba2cc3a97f0d856d8f22ce2916f0d8b6e8a6f42e5608ab065585fcc18160a0b0f758ff5c15960b1b195b824f2861b0d6b04b65f436d21a6e0d0f1b85a94537a172b045585fcc18160bf3377a5a436196e) (ReplayFast.packedGroup 6 0xca50b9285c8c10ee0a7706218305416320d95042c82ee41bb208f906e082a841821585385699fe4cf52609a5052985acc13f21722bfc9c27e42e460c432ec982694194a0e0f043b8e3cc182a0b1906a38356c12f60bb90f888238418615d9384709778adb2709f905915364e2df267d0bac9c2b4c3da60a7305918788c2df21742b4c9c20042dba16350f1a82832c3277de3049282d542caa09550b5282694194a1725254982b72f5270e0f06c187ddad5275f390fb752a4e2dba1f6b0475833ac15d617f30ff98302c1416164b05e582dac3dd60a1b05cd8596c16160b4b06e587aac1ad617ab0ff585a2c16360b23069185ff43d7a4b13041e92d8c3e054b138400831242dba0b5d2c09837a417d217e90ff487a9c162e1e7705bb87bdc17ee080f0480830f4176e0e0f053b821dc14f21f030fdb85fd410b20bf92482830c411da17ad320983274e00a56793f8e85b2446ba0b51062e85f8c2ee67e78b209c7e1c19b60c7b1b1e5604e2dba3ff5049e87df411fa0c49056990f8c2c662c0d0b5991f8c2d9267e38558918028fc70cf1062e82072b7c7080106249d814920a0c312c0285b2287c7085d35785f78eabc65de38624827e499aa7cf5336a5578e10020c490b6e878f41a021f0104fc93354a3c70add0fb5833ac15d617f306058282cfa4a3400ab71c7dac11d617f30ff98d0041ad60ab10b365cb8e100216dd05f485fa4176e1ef9046c5b38e16860d22a671c24f43fc61632aa71c2b4c3ed60ceb0bf98302c17361e9b0b19859cc18a560e3856982b741286520cafb1c7be44d516f6384fc9c08a9ec7298106295dd8e3df22291246659d8e3df25562a3b1c27e4f9e97b6386ca82164615a293ca5b1c20042dba16350f1a8383286c70d95061a5f58e1176352d046d85d1c7681756385569558e2e0648ccb2b1c7dacc1aa17f305f989412d2c708010b258252cecc617f3060585ac43f16080b128289942ecc7164b04a585fcc18161f8b0405894142d114a6386ad8351c71e5526386a083642c4c70801062485b7419020e110488824f454ee1fd0b231c5b742dde36811688824f2d0c7080506425218e10020c490b6e82b4c17d217e90ff482064154e1ea7048b85bdc3fee09010b8085f74187a0bb70707821dc1a060aa5259195c8ce9460cdd0fb5823ac2dd617f30ff98242c2c960bcb05cd830ac155616c93e51829541bca163323518298c650d46a3856985f8c14e60a790fdb8365410b2293d13e08b62af9470ad3046a87c143d2a4f22ba51c312415a60c5d0b648592c1a9617f30485820ac2e56085b3b91823543e0a0b732791c7e8c2c65772386f28dd32ae470c490b24828a4a94a16e11c6c8342a96470c4932918279415ba08eb057587fcc14160c2b0b45934942e09652386248f51c2d9258230bf98286c1736165b056e823ac15d61ff3050582c2c1b96168b061892414517a0a5106a885ea417521fb73f3c8365410b2293d0bdd8356c11f62d8b047c85f8c15861772ac11c312411161f6b2b9c5c08ef88a46d4a811c287c1a061f6ea011c5ab4df857fc392829bbd2bf871e1919105bf0e15d229bd24668b8dc2e5567c386749a9f28f873b4117108e62ab78741d53df65af0e18021edd262e98ef42d5e0aad2641826642cb21e59042c8313c15f268c33a61878dc19d26a7d226e82dbc2f761fbb063d8356c2eb60cdb04ad8351c13f61f870fe387904157a16bd054c916742fe61e2b0b958a6f4194a46830ba75d30e5d160ae930c185d3cc186758305b75a30e18021edd0613884342c4d60c38f6e85b4c414263830b8e9b50c4a4208390bdd821ec1ab608db06a38301c157a0c350bca82f141966176334725b50e18020cd522a1879044a422900a2a1c29243dba52430fe287fc418520b15332182a64157a0d4706ad87b1c178e0be305a95990e3dba08390bdd90e0cd1ca0d5b0f3e88832a48716d32c21820e42f760d5b057d82fec180a0a251c9f8594c3f664042ac21c30043dba0a990fe082af473820d88a021c30043dba08390bdd87eec18f60d5b0bad8336c1a8e0cc7069d82af41afa082106c458e0e63c2589ca1c1c29243f8a1e890ff899a0cb9e17583868182a94537a172b045585fcc1816459d0f4d8318c14a561838f6e9fc742f760d5b06a382af42d7a2cf122ce59a0e19520c28a341c2d74132620a11df082b8c1b4a0b5306848371415260c9d04b88311299071edd0b6987f642f761fbb043d831ec1ab6175b046d8336c12b6163b0f5d859ec15f60bfb06a38309c1a4e0c3b0b5d835ec13f609270603834ec3f0e1fc73cbe82ba413f259fd38818828497ba1f130649832cc157a46cd3bee5c40e14920b6f353e878dcc3aa4bfd3d018285418521ff1041285a141b117a038600829242da60b5d061a9800c3c4a082506c487dcc2ce209850638821c41966089d0f20830a417660a1d05b482b44ae89600386008292416ba1e89050487fc41812089d06148790411320a450bb6913f297fb0a490b6982d7419aa179505ca832cc1852087106c485b141412084504f182272b3fb174f06029cdf43c6e61d5337e82dbc154a0d0314de822ac18161e9b34e659bf618020a490b6988284f1fa2d8b0b129a39419aa179505ca87a2418120cb30614879042f6644fd85c882aa2f1fb0a490f6e85b4c3e260c930b29832cc157a7b7d066a85f14172a0d890614822a43e860872bdbec2924186a0825058a94dc2e6fb08e106528a6f42e5608ab065585fcc18160a0b05f98312c2d165cd4bcbec5da4106a16d506ea8ba2c3c6e09f904709a9f416de4a7d0ba783014194a082514de85dc4415208aab53edef749bb94a7d8f6e85b4c1632687d054987c4c19265cbd065982af48d9a1f431df0829143eda0872b43ec29243dba16d305ae8234c3c4a68e5063485b8c15c608e3061483274157a0cb30b94858742de60ab90411858e2c77b17f5246e878dc19d2793d041a85b541baa09f90b56913742f761fbb063d8356c2eb60cdb04ad858ec2cf60bfb06a38309c18760d7b04fd8331c3f8e))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x90b05f98592c2e961fcb051582cac16d61eeb050d82e6c16960d2b0f55835ac155649cd357587b4c148616b304d987f0c3dfa16fd057e9a7ac8c025aeb0b6499bac11a969eb840083124b5d608d5337585b24132a09b106d8826043ff20df1046259bae18921fa904d482072b5d716552e755abae15a64aab0b19835ccb482512d046a973ae10020c490b6e82b4ca8d658cb056e8c9343ed608eb0675997cc2e460b230bf987fcc18160a430b5982fcc2c96174b046587f2c145609ab05b587bac17360b4b0fa5830ac3d560d6b062d82b2c1256093d0b7e82bf4acd6460105b685b242f6a09c1062e87d04103a4a0104f8820141509566bbc16999ae10020c49040e971ac2d9225ff04f882604100a0b4105d895202b8d7080104d8836c46b1a5300aa35c200415a60add0fb5823ac15d64dcd0bf987fcc14160bf30b2585d2c16d61eeb05cd835ac163616330b9182c8c10ba0a73255596904bf020b4104c0824843c42081ca6d5c31242dba0ad30fb582baccbe62cb70bf98282c13ba0bf30b2585d2c13560b6b1b7c85a2c163616c905919668414e6081d12ff833d2955716dd056e8c934496e08eb0b9187ef42f7a1ff306b582db2a9571fd12931820c2895708013f9082602b15708010624858c412620e01057499b2cf6557f2b8b6e85c8c15ba08eb165b87fcc3f7a17bd21865ecae2dba0add047587fcc3d560d6b0b36879b418fa17b4ae95c2b4c12d61e1b2f1585c8c2d661e6ca295c2b4c12e60a730bf65a4ae2dba172305918c794939a6a710fe15f8ae6e420d6aaf15c5b7412d6081b0f0d85c8c2e8617bd0fde825b2b45730b93cb2892e46efd722baa9a9e102a45716dd16bb82b4a84571e3b25319edd2b85769cb043092334f082171f044f82a3c2cca313d056d85b6c118e78cb05698e3cce2920acf056e8efd4649a1f6b047582bac8d961723059185fcc3fe60a0b05f98592c2e960b6b05cd82d2c3d560d6b0b45994842c660d732d205a72effe6171f044f9b32c151e21f924665fb2e2da60ab905dc830d42c720cc31be659b2e15ba46cb8b6e82b4c3ed60aeb0bf98282c3dd60b9b058d85c8c5aee0b22b665c59942ff244cb17458be1cf19544cbafa59e32e193e58cb856e8c9343ed61723059185fcc3dd60b9b29e657d2e2dba0ad317c38efd415ba324d0fb5997cc2e460b230bf982e6cfa9649410b218fa42fa971e1f052482b4c123e758b1c798351c2e8e08c706ad8236c2db61e3b0ffd8589c15b63bf5056e8c934da1220a130ea87dac11d60aeb0b7582c8c159e162f0bf987fcc1416090b23f98349417e6164b0ba5826ac16d60b9b05a587aac1ad6168b05558593caf160c290b548820413ca6521346655e2e189216dd0569828a4122a16c9061a8225418ba08d506f28b2dc2c6609dd053999d02eb174a193dba82b3c3f120849056e91fcc2c9e5e8b109995fcc3f76175b061d57a2e1802164f109985eec3f76087b063d88d741ab6175b046d8336c2fc6095b0b1d823ec1a8e0c27061d835ec138e0c070fe39875441420cd306d19242c8a160d810fd88ed8c121216a90fca82b7461720c350fb5823ac15d616e5068a85fcc3fe60a0b05f18592c16961eab06b585a2c2d7a5a2110405142e16e2091505dc8c9346999490b860085b743dba17190f8c8790416e20abd05f1831643d420a2905be82c4c18460ab3047c9503415ba324d1ba685c543ed608eb057585c8c2fe61ff3050587ef42c96174b04d582dac16160d6b0b4597302ffe70add0fb58823c2fe60bf320ea55fce10a21f9105b851fce3ed608eb05759d3cc2fe61ff305058258c1bca1eeb05cd8316c16360db324e682c8acbe71f6b057585fcc14161eeb05cd82c6c63c951f38fc78efd415ba324d3ea093732dde717fd298253bce2dba0ad30fb582bac2fe60a0b0f7582e6c763e0b1b0b19833f417867b05049e573ce17860d22b679cf51cc1e60adcba79c2b4c3ed60aeb0bf98282c17360b1b2fe9858cae1e71f6f04709aa4ac1e71f6b067582bac2fe60c0b050582fcc1896168b125c96f8af6e734b937b156dce100216dd0f4082fa42fd21fe9040c87a9c101e09010b8085f74187a6b533e199f9cc8ce60cf905fc9b2cc3f6e6173854a8354418f17e73849282e9410ca0a77043b89aec13ca2cfaa339c2b4c99661ed30559827e4d0e6095504d285c943e060d13365982384c3260cf10bf68588c11120c6d06d95a1ce18020c49052487b7414460b5d2ec99778c3eee1f0304308264c6a5a6cb30b5485924185226bb048a829dc90c67f1d0476833c4163217bb0fdd821ec18f60a7b06448356c2eb608db066d85b6c3e62095b06bd827ec138e09870fc382c1c148a17ad054e8378c2cfa1e7d05dc826342d1a085105c88e11c13596cb3ada98312299670ad30b199c4ccbb265de304fc87c0c10c2099337998c41c18920a550f4a9e2942d916f33852482b4c15860a7306b98370c17861745046a82bdc3f6e0a7706ca8216498ba293d243185eec1c0a0d5b047d823e43c7209d115288205292671695053c5c4ce16aa095504d287c0c18920ad30470830c410626193225c829cc1b8616230b2491f8c2f1a08b90ffa879341b217c33862482b4c2ff273d327e9858ccbb260b550591829cc11c208310686912e43d527755043682222bfa70af905e182c8a9fa70ad30f699364cbb260b5524a0823841862551506c85cf4e15a66d93056193d4c2c660ab326c99974c134a17a305295974e15a64b55276982d5412aa172324a085acc2f6a67e305b6836442e120c30a769d9b4c19ee09f924a059b4e18020ad32ef1827e410c21723062185acc13661f05043b83054163208390bdd87eec1ab6175b04ad859ec1af60bb90b5c87c443f2216390fe88790414a262c4a7a9c312415a60a7306e1833d48fc65b53a3b185b22d6a70ad30bfe85fe4b0a6163326a99ea4c134a081306295354e2fea655304709864acaa70c01056982b0c14e60bc3261687edc1c1e4b551c798351c168e0d5b0bad8376c2f76097b067d9764c16aa) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5f27bb9382ba42d5a779abb93c32b4cd965d2711c851c9e17361f9b0bf98302c15360deb186054c9e2c661e950b6450c9e3ed6541d06755749e2c96094b06a585fcc1816090b0f0d837ac10b677c6b493c30044e421edcb893c796417f9512792bc92332c24f0c010f6e85b4c182a0c353f6585a643d321e41055e837d4a84e6827043882814108a0d8904718254c2ca60da1065982bcc17f954278524830a4cf8e1f9506618e75ad04f16d3048a830d41b2a17950b1c832cc19862a10b7e3cc934b08d4fc7865699b2aef8f0cad25e38de32cf8f0a490b6985cec184e3bb7061452f1ea4561722b9e3c8a442d4a5f6305f5897844a095dc7866e82174d2554dc7855682b84cec555c78f8f82ab4e01945c79f8582b4af38f66c706749271ad38f1f61266a5271e15ba1f6b04759871e2fe61ff305b5835ac2cda0ab11a0095b1e18ba6c46b363c34dc60260ae939638287cfb620adcb963c7c74a98e0835174585cec1ab60bc706698368c788d54c7856e823ac3fe60d6b2c63c59b414da1f3106d18a78aa18f1f033063ce3643fd540c7856985fd42e06502304478799415d25e4704fc85fe4e1e60add0fb5823ac19d617f30ff98302c171608cb05e582dac17360d6b0bd592d8cdc8e16330b36829b43e620da304b18f4f4119d5e47843097ce2dc8f0c490569821741bda0bed0bf1829cc12261e730bb893074145e17990f54879e4f6c60a4eb623c33c417d94c4785698bb342e460b2306a18370c43ed58478b918790c2e460b2306a18370c3d863a36bfc3c2b746a525c2ab7c3c2b746a5246cb3bcd55e1e2dba0ad3049e8e8dcd01a1eeab5c3c2fcc10160e0b0bf98302c1216599abec3c351c14f60c010f6e87f64a6aa0838b2c3ddfec1891458786c8830c2f30f0bf304058382c2fe60c0b04858786c3f360beb2f43c5c8ca4560b22a743d9b2cb45576879a9482b72ad0f5b55047359a1ef50e1ea727835ea1e100216dd2f8382f542ff24f0705f485fa43cee1ef705fb8203c176e0cd933aa9233419c21ea50592822942fae1f770707829dca8b60876af83d8becba0e4f07ad159de6aee0f0c4904928799410ca0ba5046a85cbc105e09e516ee85b22c60f65f3056e50c1e3ed6250730795741e100216dd05f485fa43cee1ef705fb85f5cceaa4ffb05db5241e15ba0c490fb5823ac19d60aeb0b7585fcc3fe60c0b05058242c2e16164b05e5828ac13561fab05b58326c1736165b058582d2c1b960c2b069587aac14d60d6b062d8312c2f561feb0f4d85a2c16360aab36598fb3cb6e54ffbabfd82b72eff716493e7a55fee18921f6b0475833ac15d616eb0bf987fcc18160a0b048585c2c2c960bcb0515826ac3f560b6b064d82e6c2cb60b0b05a58372c18560d2b0f55829ac1ad60c5b062585eac3fd61e9b0b4582c6c15565b73365985924a5f717a9224d58bee100216dd06849de6c17d217e9040c879dc3dee0bf70407824042e0217dd061e833dcc8b66a5b05ac911ec10c20811189e87ddc12b61f5b06ad8236c12f61e7b2b3d85ee42c720add062487dac11d60aeb165b85fcc3fe60a0b0b2582c2c2d160b1b26ad830c42e4616290f888310cbcb63691058c821daacf70ad3056e87dac19d60aeb165b85fcc18160a0b0f698286c2f56168b058d82434920a0b230fe687f0a88f74bdb070796aecc7760add0569833ac15d62cb706058282c3d360b1b0b91826cc2d6640f50529821dc3e4a0b19053b9c66c719963bb8fdb8bb3415a617232fe98310c576e09b30b5982b7481ea0ceb043b8302c182a0b190f4d8294c3e4a0a7738cd837642cb235b733cd87e24e6e20848ad5dc312415a60b5d269d85ee42f5a2ecd0b9197f4c18862bb704d985acc15ba40f50fb5823ac19d60aeb043b85fcc3fe60c0b0505830541632164b058582d2c3d560d6b068585a2c9ab608ed2e9d822742fea16e1269291802ba770b872fa285e1a9a771fb7062482b4c2f5a2ecd0b9182c8cd8762bb7321d826cc2d6617f5056e903d411d60ceb057587fcc18160a0b06c587aac1ad60d0b0b4585ed42dc20b6d0618858a42f616c3b856987b4c12e62cb7066e590ee15a60b5d15db826cc2d660add207a833ac10ee0c0b058c87a6c14a61f25053b8216411da0dd9044e831ec19b61f86a5edc312415a6099317c38ba2ccab61f1d0fbb8bb3415ba1723059187dac11d60ceb057585bac596e0c430bf987fcc18160a0b048587b4c1366164b0fd5879ac16d60a1b064d82c2c169617ab0b4582aac171a4f5b0bdc87f0c3f3a1e75051682834121a17d105a885b241a52086d1d8582fb45e6e0d130f22823529eb71fb726ad9b56c10ee0c15058c9616c2d7216390b3d879ec1ab608db0bdd85d1c80b56d5b86d89796a9ab70c490b64835448935655ba115821243e62324d0b919996c10ee5e5b165b8aedc10ba0cdcaf2dc2b4c136616b3056e9d9541509665b858c92864da120c8314805a96e176e48cd066c82294164a1ea5043b829dc1c1e0ce10fbb9516e3e3a548cb22dc24942cca0cd905db5616e12f60d7b06ad85d6c1a8e1fbb202dce3cc10717f9b976685c8c1646722b384d5de6e5d9a722b210d59e6e18021e3b049d8356c2eb6095b0b3d835ec3c8216390fc882ae2bb372f8717455b66e3dba16d30bc187e0c10860d3d0f1993a6ab3371e1b0fcd82fac63c9719b8bdd831ec1ab60cdb04ad85cec1a76408ca74dc267c4c6e085eab4dcb3c42e15669b840087f441862162106685aa6e189216c9224d966842ca20b993a4d82354198a6863040a5d26e12aa789b244d82a12893754ab04005e26e3ff23dbcac4dc20043c424b44a44dc34941009709b856e87dac11d60ceb057585baccbe617f30ff98302c1416090b05f98592c2e9608cb0fe5828ac13560b6b0f7582e6c16961f4b069587aac1ad60c5b0565824ac2d160aab32908200418920ad32555858cc12e60a7306b9969049b56512d04d8858a411aa0981061882484ccd5621b8b28912aa84370c490b6e82b4c2e460b23056e87dac11d616eb32f985fcc3fe6) (ReplayFast.packedGroup 6 0x8c733f6954f4e3da20a12df685d3c185e79090f8685fe45c7a0c4f167885b743dba08cb05e58aa8413ba16bd224b82af415860c93389355a3e2d5e668f9ffa9ebda8d1f67c30f1b820442d5e4a8f86819ebdae51f5a0f364785abac51f16650f32878dccf860b6eb647d923c2ffa0d83361b82dbac91f770f05b785fe4daae0c2f0f928384c11aa172b045585fcc18161eeb0f4d93d8aee1f6b0f0f1b954f4b7da0c2f0bfc9b55ad61f1f1d250c9fb242e9e17f9388750c3e3d5a650f057a8324c3cb21e8d12088b62aca1f0c0118f098e0c3c82173b063a8d042e21f6d572115830bc3f120d250bb8823542e5617f3051582d143e8a09991d1e5683e10027af70bfe8340c5c0e0e0316aa82dbc3dd609eb05f5829443cca17f30ff98242c1116172b05d5825ac3ed61f1b0b158382c11aa2085066e91bdc83aa0baf0f8885fe4daae0c2f0b92834943c6e174f05b19bbdc13020a210690879442e420b2105628313c1c1a17e30f9a975dc14b20c23121687f6411c668e4b77bc20042d6a08c10706833b412d946f7a0ea830c2f5ef5a7705aa85d54de6e0801062497ddc2c621e31049887d24119266cb287b8bb34164616dd1dfa824f415fa2cf1319b543de5d9a17230f218290cfe555f77862482b4cd2ee7d770f4e826746d0264630fb582bac2fe60a0b05b582c6cc85a0b22bebbd54d48aed5d7786009a49c520208390f2089d8c3f754577862482b4ce2ee7840b4bbd54d4c41a0adcb8bbc35942cce179704bb822bc3f5e0c6f0f37825241ba667ecb33bc22bc649946778b338279c9e0d5a77862482b4ca86e0c490569901dc16ca176506338365c15d26476ba3bc78641ac61f04b23bc27e411aa172b045585fcc18160bf30f7585eacb785407784fc9cedaff6f0add0fb5823ac2fe61ff30fd5829ac2f1a1e4cbddbc250c4a1a0adcb5dbc2b4c10ba21f6b9dbd82dcbe6e080106249dadc2c620931057485b7415a62ecd0b9182c8c7bee0a73057e986dc148627f4b0dbc2b4c2c663a3705cd8790c2fe65e2abb5bdf2dc649a16dd0b9182c8c7bee0afd27838d4a43c860d432bc383372f96f16dd056988e446f1a094b06a5829cc15fa0c0b04858c9341bd6085b1efc85c8ac16f4f372f9b82ba48f2d5f3785749bcde5f224896a79bc2004189216310f18824c4ea6e6d37399b85fccc66d733784b58d81cba5563378b6e82dac3dd635410ff65b4de6a520ae9056e5d4de156a76370569978dc2e460b2317268790cba5617f305b582e6c8a561632af1bc246c3fe60d6b0b365d8de2cc60a430f3685c8c47820d6aad1bc5b7415a61fa306319338aa46f08010624858c43c620c890b0b5b0de18920ad327eb950de3d3a099d0bae87dac11d60aeb0bf987fcc14160b6b0f75835ac163609f92e1653f5e15d20c4905699355c1aca0b650bb287d9418ce166706cb85e5c12ee08af0fd7831bc3cde094906e99675c3c6e09f9353e5675ea3ae72d70430827e4cfd951d784928599418ca17a50b8785d3c185e1ef9246697f0c484229bd0bac85cac2fe63320b96bc2b743ed60ceb057585bac2fe60c0b05058242c17e61eeb0bd582c6c1556516714de82c8c3e4a1ea5061785c3c2ff25f1733ab85abc83aa3780b3abced041a8e174704638356c11b616db0f1d85eec3df608bb056d96072daaf16452f8b5355e13f266cb056e87dac15d64dcd0bf98282c3dd60b1b3ea05455e2dba0ad337cb8bb3498ae4fc7056e8795416aa1f6b06759538c2fe60c0b300482e6c2cb61e9b0b198294cbd9a0863049e5315e15ba1f6b0475833ac9b9a17f30ff98302c16aa1eeb202b5415e2da60d3336cd5015e17360c1b0f4d9ee5adf2f17a32c6582b7416aa6596b3cbc5e8c2c65479784fc9c8aaf72f0ad327b18294c2f4608633ac9858cac72f0add045a87dac11d617f30ff987eac14d67d54b2cbcacdc19d545978fc58312c2fe60c0b0f7582e6c1a365e86b0cbc3124a5f616c8bf4bc2b7415a61f6b0575975542fe60a0b0f7582e6c16366154b54bc7a6c14a54a97a94b9ca5e77ea261ca94bdd25c77ea66cb204b87a941b4e1f1728f95d25e6d021e8f0f5290c9a892f0801053c859e416421798a44bc200418920e11048887f42812f2981219382b72be2f0c49056987d9411ca0d9738f359c5e2eaa2391042996c5e6b82164ab58bc3004109222850f1d834ec18ea0d5b066d8256c1a0e1e410b7a87a32ca2f0801062485b7415a6084d06569205c147a163d04518328c154617e7056b82ba413f20add0fb5823ac15d617f30ff98282c17e60b6b06c5835ac2d160a6d0f36836d4130217b12c4d859244b8e09210ff65205e15d241e734f397f9c16de0dd73a7357f9e18920ad326f382d942eca1f650472859dc15ba16eb048582aac13f229bd0f5285c3c2ff2352d286e5379e10020c493a7382a042e9209f925b89f29ad3cf08570f979d39ae3cf094906e99af0c2e1d41e7862482b4c3d3a099d0b7b85bbc6d02175f0fb582bac2fe60a0b05b587bac1636298104fc85c8c1646164332169918ae9cf0c01052485b4c16ba796707078287c13f20c15336582b743ed617f30f7589874163217f91a9694e9cfe3a0d890bdd87eec3fe20c0906ad85d6c1852095b04fd8311c3c820a4505c898dc42f660b9cbcb3c2004fb4e09f930b382204874d516785aa90c9ac2cf0801062485b7413f243a705f485fa43fd209010b80830f415ba1f6b0475833ac15d617f30ff98302c1416164b04d582dac14360b9b05858372c1a160acb0b459ce9c176e16e129d3820c418620d890f4885dc42d920c5d06a88a2f419ea7e79040982072e74f1ea531aa54e9e2ff24170b1d3c2d0c642543a7a5b89069afb4f08010b6e858d4126a0d3506809969e15ba08eb0ff98362c14d60d6b04a6859b43d2217b0a0d3c200418927ca707088244419ce0cad057487f4411161e8b0bf98242c3dd60b9b0b8d8a604bd0d7ca7a8538a6043dd60deb0bf98302c3ed6094b345388e44e60968a786ab832b4e14f0ae91dfa5429ebe4e0d57065682ba4cd95))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1739066887a5411a9407f862485e8c15ba08eb067582bac3fe60c0b050582c2c1b961eab06b58342c2d164d930bda85b8416da70c10618536fefd7e0ad2badfc2b4c1a1209a530638be44588e658710b39eafc10ee0865235f9fafe2e460b233a5299a1c1a86639f2fe9887da8d7f17fd355f5eafe14c61eb106425aafee97e0ab3056e87dac19d617f306058592c14560c4b34395d2fe59e2170b0b25828ac3f560b6b05cd8596c15ba36f9047587fcc16160dcb0695829ac9965773f94869455aae7f1f6b067582bac2fe60c0b050587bac17361e9b058d9f07a867f0e0f050f82dbc1bae175f060b8587c19be16df310f824942cca086505d2836dc105e172f067487ac42d5a714f17668b11c847e0de504b182b745bf608d50475825143fe627c6a11fc5b7415a66fdf106e87af41a465fdf0bf98592c2e9608cb051582e6c2c660c95042e829cc17867706afefc7e2c8fdd6fdf967882b4c1736165b0b1982174192a6af0adefc312415a6164b05cd8596c6df216c93097858cabbbf5e5f2dcf91e7cdf3e679f3cef8383cff3d79df8b6e93b7ca0460d030ffe8280c3eee46df3ac2824f2bdbf17f30fb59cc129dbf4cdf0fbb87dbccdbf16ad361b51b7e2eaa23910b258252c1a9617f306058242c3c360a9b06f58216cd0bd4cdf840085b74155a615f0f4082fa43fd20b77061e8c9342e460b23062182ba415a674a535af99d7caebf09b3282f59d7ee0be6687262396d7e873e639eb5afc249412aa1f2505529417c14ee087726af9b57e3c726686a6afc2b74fb3e74f30bfc98e5c3f6e0b19060a87c4410b233c505dc5857ec53e699305748c4dabcbf16dd0569828f42c7a1f2304518328c154616a30419830cc2fce0ad7040f8237c1bba1fdd04e982f4c15be1f1f05568340cb9ea4e4f0bc95a17e3eee1f6f3e0f5c17efb3e4b9ea82fd2504cd0e0d431de05fe7e193e0aad34cf5be7e2dee16ef068f98a7c2ebd679f84579d93a8f3f080105409967ab73f080104409367a973f439f31cf8c9341645639fa4cf82b4a873f74f3056e5f67e2d9a324d2f4f82c8a9b3f0c810fb398a7c182d659f840085a043cae629f06eb5a67e143e5a1ea4cfd067c12e60a73188883372833f364d05695fa7e43ee0ad2af4fc2bdc1b8660e313035da7e2c96094b06a585fcc1816090b0f0d82a6c1bd6085b3e0f58a7e155a4a8ea14fd7c7c10c26a1f064f8795c15d216ad2d8f83424627a0adb0b6d8231c71e67f1f361c8b82cff0d7f1fbacc9e87abe3f0ae90b569287c193e1e57270f85ff4d63e5b1fb67985cdad63f0d09298f85f54bb35531f8b6e82b4c15ba3bf530a48c9343ed617f330b782e6c2cb6796f0b1987af418e6726f149b824f42c9e213321f185c54c1814e1fa7439be1aec3f2e8b3f64822ec564238f2bd0fd287c8a215a1fa50f8327ad43f0aad250fd487c155a7af6a90fdc29c5c0d621f8bfa85ab485dd7c1f8b6e82b4c9ec6298105299207c2c661fe30539824f42f7a0922a40fc5b7415a60ba30b59824f415fa0922aff7c7b7415ea16f5055e937bc68220d46a3f7c7ac479f57bef8fc58292c2fe6090b0f7582e6c1b3629812a16968dc18a56def8bfc820e29bdf0c01377787b72abdf17bb0fdd831ece3360d5b0bad8336c12b609db0b9d87b6c1a762e8b3b775bbbe18ea087510905dbbed43a4e1d06c459bbe180217bb053d8356c2db6095b0583879042dea0a8ca177de53c15d264ef38d75b3be733a255ca677c7eac14d6178d35b7593be15a666cb31379b3ccc2de2ecd056e87dac15d617f3050582fcc1716164b05b587bac1736165b0b459cdbc2c656b6f8b6e87af45d29736f862485b74d76e796f0b21824f487c6612f3cd0832542d924c1d25a25e5be2dba556506918bfcc5dee0dbd3fdb585be2dba0943192682b74aaca2ff30fb5823ac2fe61ff30fd587bac14d6178d1f4a5c9be9de60bc33671589be10020c490b6e858c43c620931255799ebc9d5e0add35578b7ec11d60aeb0f36832943fe60a0b04de8226c163620dd05b18250caac967af85698585c935e290d06eb92864fd920a97056e9aabc3ed658c70f3685fcc136a096305b582e6c41ba1633042e9e682935f1f1d33575c6be10020c493657858c412620e013d955babe134a7e96a757c269414061ffd287859abe1bae46af94869b0daf55f16dd0fbe8344ad55f35f306b552abe10c221631afd82222c55f09a50b449fa5c79061f8ab657d7f3c915d4caf8600820e43fb217190f8c8368473ba1e40b457dbf1c9e0d48afbb4393c1ae15f0c490fb582bac2dd617f305058242c2e16164b0b4582aac5a1608950f8a85b242d22669ab997dc66c4cce74cd0fc4882841812752f056a90c3aea5f4c5d0fec87964c705452f8f1d834ec1ab60cdb04ad8351c18f63ecab097c7a54d5e1412fb36a83122fc5f0801062482b743ed608eb057585fcc3fe60a0b05f98592c16d60b0b05a587aac1ad60c1b062d85a2c805e16c930cb9126cb342165104c0912ac66d2702f840087d0415820c30a017d433cd3425290afe7db3cce79d6fcf8fb5823ac15d617f30ff98282c17e6164b05a585a2cc19d73cf862485b7415a60add1dfa87dac11d60ceb14c08c934588e7cf117c885fcc3fe60c0b390c82fcc2c9608cb0fe5828ac1736165b058582d2c18560d2b06b58306c12565f4f2a689833c88c21633277994a4413ba1ebd05de826f44f5a0d7305399433c2d926a9b310d9126aa19f0db127a75833e869e206d1f0a8dd8abe9f4e493bf8917c29e9f16dd06de826f416d9674f86249961c497276cd0b645ad3e1c0e0b0706ad85b6c12b67d86a1a7c31243ed60aeb0bf98282c2c96168b0b6482d4440d9794f8bfe8360c829e6c3738a7c36dc1bae0ce927435053e1a126c3706eb82ba4df0d4e4fad8b88e42ec9f0c4905698359416ca17650fb2823942cce0d970b3b825dc3e5e0c6f0b37879bc12920dd3057485ab4c51e728f043091a3c16de568f040891f0c73161e3704ad82d6c3eb60adb06ad85d6c11b616db0bdd85b1c2c4e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e91334d6e687a342169d0f7385d5c3dee1faf0f7782d7d53821f5ee8d0c312415a6f6c1599087a74133a0a330b7382d5c2dee16ef04af8352416921e8f0baf9be7c3df20b030f5285fd59542faa18674bfb0474221f5ccd50c2ba42d5a2537046e72a878142432718609b0dc3eba0a9b0b4d822b41aaa17f30ff982e2c3f9609ab05b58362c18560d6b42508384c2fda0ded06f8afb041b320cf4c250c20042dba080568508304c127af32104319d1dc140217b10f3674286100217ed06f68228417e1c0a18f75827ac2fe61ff304c585aac12d61f6b054d85e2c1b56176b4220821347f82080106298294c2eba08ad06098298c10c6f321050085ed485e1f32185f8918136643ed2106338365c2cee1f2f0b3785c3c16de1ef9058187a948045ed21c8908383c143e0adf06eb8305c3f1e1ef90574bc4834a431eeb06f582fac2fe60c0b04858222c12960e0b14bb72486919a798712bc7c4862d5a7297270f74486e78e4e86c890c5b7415a6fc21051e8228c19460aa30bf382b5c1bba1fdd05c787be416061ea50fc982a6c2d3617f30ff98592c13560b6b0f55835ac472255c7380685fd4115a0cad411083175c44317ed06f687bc419e98221959389203f84308010b6eadf042c6a0d350f1e8259c10ae0d010f808223c16061ea54c10690866a22390d046e610861aa23f4cfc10c2b4c173630cd22e36608740421f69047488e4468020d4b0bf98242c1536085b5c60680877f8217a305299f8ac14d9bfc18569abf042c665edf05cd6bf061026085d3938969c418a5b7c1840085b7567820be90bf482edc3df20b030f529ce9c199616cb0bf98282c1736099b5c606cf07db820da7058199b7bc783088b0f4585fcc12161eeb05cd85c6cbd0d9dc186329b423db8308010624aa7042c621e31049887c5c16061ea50569959c48e4e16335c6085e8c6d8e169af4e0c33a41911a9c1f960a0b0393831f8b06258292c2fe60c0b048587bac17360d1b06cd9f07bfd83080b3fe16fb0610020a9b04cd85fcc14160bf30b658cd83ed830c01052482d6589820a31069885cc42e4e0b170bcb8295c3eae1ed705eb85fe525818ac18b569edcbe58317550faa9da7c472192c1fe60859943c2e0ce94160c5ab48d5dfcc1f260bd3042d2e0aa504fc9da7c472216ad3b9f7d30616320c150bc28e4f41071e4c18bfe85ab49fadc4c184fcaa30309831eb11afd8f3eb71830ad306298294c10266796d460c5b7415a65ddf0bfabd9043e4608a3065182a8c10660c330bf382b5c103e08df056f85ab59c820d090b3299c5ce01a17fd1f4587c941a5e17f975a09317418be2e8b5ca07ad0618020a490f9282a941a5e17cf262e905c4fe3a2e8b0bdd9c66c1ab6095b04ed82b74d43a08eb06c487fcc3fe20c0906c5835ac18521e410f36828a4128217b0dca0c292449b208530f9282a941a5e17cf262e905c4410a1f9d0fb58f95c2fe6177105c582dac1b1221c304388d57417e1ce418f5b833a44315f641840090cfda882f4415920a290574820c810b56a49037483080133cfa21042d0216d75e209887b14830aa7048ba210364830d67062ba210324830ae9235778906114e0ce9375787ff414066262de20c24942cca08650b0b82a5c19d27bef291b7d1061bce08d744207510618920ad30f4e85bdc2ddeb840c220c5a7c195ad840dc20c5ab5b083175d0fb585fcc3dd6c84194c09b0db1083679f057485ab54f01d041862482b4c3da6094319268348c15ba1f6b144885fcc3d22164b05e58286c2d9261730fe175e063dba16d305c19415b4f03830151c0820042dba324d49c0858d41a6abb0105918370c15a63ef73fbf858cb2703870114869a2bb470308010b6e87a0417d21fe905bb82fdc120217010beebfa041892a18144c08dc543ed60ceb057585fcc18160a0b0b258342c2d1616e11149830c31303208504758d22c3fe60c1b0f1c85d0b43030ad30f69a720480fdfe8186848c934c18e2f9116238859c15ba24d91f7b87dac11d60ceb0bf987fcc1816170b0b2582f2c145609ab0fd582dac1936165b058582d2c1b960d2b0f55829ac1ad60c5b062585eac3f3a5b72ce40d838cee71ec818fb5823ac19d60aeb0b7585fcc3fe60c0b05058242c2e16164b05e5828ac13561fab05b58326c1736165b1b7c82c2c16960dcb0615834ac3d560a6b06b58316c189617ab0ff587a6c2d160aab2db97dc0615a60add1926833ac2e460c0b0b599aa5b0e0366cb1486aec06100216dd0b1a878d41a6a0bef0ff7834043e0240fee980c2bace9e60a0b31cf82c6c16458301840085b742f5a2ecd257f82b743ed608eb067582bac2dd617f30ff98302c1416090b0b858592c17960a2b04d587eac16d61eeb050d8326c1736165b058582d2c1b960c2b069587aac14d60d6b062d8342c189617ab0ff587a6c2d160aab620083424134ae2012b9f858d43c6a0d3505f787fbc1a021f01041e903fcfefe0b233a7998e7bc40308010b6e87a0417d2081905bb82fdc101e17dd061e9f9ccb6e6a4010559925042ffa17f934396900686aa0ad2e200c20042dba4eff377f82fa42fd21fe9040c82ddc17ee080f048085c04187a17d70b70833d42cca0c49052482b4cc74e0c31248287a442ff27d630b648ba2c2d5217a906a887aa417520c293f3c87b4c8bfe17fd0591829cc103945ffa8ff82354168a0815053b83814ca4551ff8f9282a9414ee087704389945addff2981336553bfe100216dd0b1a824d41a6a0d0105368298ccb4d4aff840085b74befe16350f1a834d43c7a0bef0ff7834043e020bdd041e9fdfc81fe0b23307f9fa7cc3626c3ab07fc2694b6bd40ff8bfe9e71afeff17a31e2357dfe100216dd3b9f82fa42fd21fe9040c82ddc17ee080f048085c042fba0c3d067b82bdc2ff275bf0beb8599480fe7e9f3f3f87c94154a0a77043b957bcfe3a17fd3a529b57afcff4dbf0bfe82b743ed608eb067582bac2dd617f30ff98302c1416090b0b8582f2c14560d2b060d8342c2d160aab0b709bccc186249050691924cc2e86) (ReplayFast.packedGroup 6 0x16c9781885dcc2e8a162306e1829dc19eae2211333820742ee21ea90bc49126c3e627fb70fd683213e06317e304898a68414ee26673a668828411a60bc706ad85cec5d16789cf7e8ddce416a21fd105268b26befa30c490569823543e0a170504b1836c4a64d87d18bfeaef43f7a31f612ef16ef46e94a0cd8ede8c7e2c189617f3060587bac17360d1b17286cf4694327f0d1b808351c2e8e0d5b046d878ec11764618eee8c30bc3c6e545b0ba76b74691a208a70433952342f4db5d1bf0c9be1baba31617054b87a5cb622548ce2e8c34dc119e545b05176e7462e5608ab0bf98302c3dd622917f6062746131a1e8d043a97fbba3a3342111486474618920ad30f4e85b9c16ae16f70b778257c3d1e1ef9596885ff46e020d470ba38231c1ab608db0b6d878ec11760adb7968832dc3e3a2e8b4ee098754426e9aa0f968c5a95f541b2d1d168a6a83a5a3faa10fae8b4444521a2d18b5282294196e7ded04e76f34618920ad305ac879941b06e8616a288213586a21e9d04ce828cc2dce0b570b7b85bbc12be17d30b56827e42eba1f6b0475833ac15d617f30ff98302c14160bf305b58326c3d560d6b062585a2c16360ae90b6ebed4545221f1d3b0f9631ce05e17b51bdf8a133f6a30801125c92414186277050b92972b4f55e0ded0bf685c84161209810560859b386a316ad6ea882ba413f26f36eea8c5b7413f2764f0574b55441bba1fdd28639c033aaa308010b6eb6945a2a242ef0b1a878d41a6a0857068087c05e2a20d0930d8972c3e2a39c5176306c5462fe6f820e8a8c20042dba1e81048b85f74187a2ecd7d289d87c94320877056e833ac18160acb0ff587c0ccd0e4c473857bd144e65e0a76fd28fb184cb0ea250ed28c20042dba1f1d7630a71443d0209170bee830f4cb0e324d5128d831c3e060add764085c8c1a864fface28c20042dba42ef0f1a83405b8c1f451857b82bbcc43dd4518bfcb3c443e5a09f97d489edd52322bb910684833a580a216e705ab85bdc2ddea5e11b4087dac2fe60bf34af07014610020c497f88838441a220cc9067382b4cf76ec791066e821742c660b9b0bf98222c912dc79185758282c2d164896ddc8e8a44ec3e1f89042485dc43e620ae962308312415a6c3910f4e8267573c1c391bb27a764419de0d57067b9b2bb3b2308010b6ea264485de17e90ff48245c2e020c3d7e8885b3415ba1f6b682085fccd76e09ab05b5932bc19ea8760c4c8c20042dba1635069ab2d83232316dd05698228c19460aa30419830cc2fce0ad7537087adcec3e08490f98879b412d60d6b0bf987fcc2c9608eb1c267ea462dba0ad30f8ea4a4411460ca3055185f9c15ae1eb70674afc432523a2910674bf243452308a7065b878ddd8c1fc918624bb24419920ac975707b24610020c490569bfc443d3a0d9d05ab85bdc2dde169f1b4087dac11d60aeb0bf987fcc14160bf305b5829ac2d1624b911459b8b413026b6f106e82bc4f341ff11bb27b6b837e230add19a59dd543ed62507124073c476e220c6704fc99e7b6e23cfe1410882ba52222b11104fcbf4451222e911040085b74ee720943698890bbc3c6a0935124574c4610020c49048883444912e3277164d7f4462dba0ad30bee830f415ee0cf71b8a9dce43ed60ceb05758250c2fe60c0b050582e6c3fd60b1b0b1987c0c9d99e91186778339c1aae6caec488c2bbc15ce42eed888c22b4195a0a9ec888c5b7415a60a3d0b1e8228c19460aa30b5185f9c15ae0ddd0fee8274c17a60c5f06cf822b5a4221eb704fc973d4ee7216230f81992943fd617f3060582fcc2c960a8b33a7748463e3a761f3dba87e243f3a24d6c108c312415a61e9d06ce85bdc12be179f0b4f822b5a0220ae9046e87dac11d617f30ff9879ac14d66b4f04c687a343e6a16750f26830b42c861ec33231740463e3a175d065b87dac11d60ce90bf987fcc3cd60a6b3a908c134c8c5cfe184008312415a616cd60f087a74133a16e705ab85bdc2dde095f0be985a7c195ab9e1065b833a411ba1f6b057585fcc14160bf305b58326c2d1609f9125ca5784920a228b2e5685c9413027aaf05788c7fb2bc309f9125c8bb3b4bc317250652878bcbdda09cedcf0c30043e3a761f3dba87e2410920ae90bb88f95c2fc629a111ae8f3041071c1e18b6e82b4d8dc208a3065182a8c2fce0ad706cf832b54dc21eb70f8e9d87c15d25774d370c33a4dda9c6e18574b4b841a1209f9757076b8610028ae10b6e7ab86100216dd6230a2b87c6c28b610f1a9887ba5c309f96230bb1843e3a761f3dba821243e6208010b6ebed84c43e1701061e833dc195a0add0fb585fccd69e09ab0f46833d415ea16f57b309edd413f2c461040085b7516c2ec613f6487e24109217710f98bed84c43e17e90ff48245c187a0cf70656b410415ba6bb70fb585fcc16d64caf43b0ca8f41039fb61840085b742c6a0d350677832b596c36aaf0b3662d8610020d0971b09887c1a028260f1b0c5b74122e17dd061e833dc195a0add192689364f9e22c470fb5823ac19d60aeb0bf987fcc18160a0b0b858592c17960a2b04d587eac16d60c9b05cd8596c16160b4b0615834ac3d560a6b06b58316c189617ab0ff585a2cb6e61f0324a09aedbecc308010b6e87c74161a09f91290820e4cdde09416230bb18504c21e810bf487fa4122e0c3d067b85ab415ba324d32c3b4105d9018261b10f833bc195adc61856e88c2d98c1ec61869b85f5cc43dcc61840085b74c43e1635069a8215c3e0256c72b717118610020c4907088244419ce0cad135a7a1862d3a1ee70bab87bdc3f5e1eef05afb3e84156ea061867485ab500c309f936797fe861892164b0fd5879ac2d920b8d1bdb73e861a120ae904fcb5e836f436cef1b8a75e862d5aa7a0cbd0d392517427e08d3d0e2e85d7423bf537c38c934bad263e13f177ae86d15e5d6965d0dbf3c15b98ba1862482b4c15ba324d336587dac11d60aeb30b785fcc3fe60a0b0b8587eac17360a6b0b45858cce4de6cef0bc69adbc41ba5bdf42d0c5925f343)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x88f0f7ca11243edefb490f5282c0dee020add0fb5ac545a601fb49850fb15256e6209651a7887c7412b61f5b056d8356c11b616db355782f1c2c4e08c710508dc0419a60da305367b526cd1e09f97aa48264c952df549f0a4a65258a928331054779527fa6225853fcd715278f6209250532825943f4a9a70cca4c218502920a8f270f85ff4d9e608372c6882594bc89e149e8d087e3c10c28149bf0c92333fc930b5904fcb0925a342086153249287cee7e7f9f217782044124a8ac106db69926100216dd0b1a878d41a6a0d010f80820f4143ef2495c249857be4931f6f0408834dc134a4cd528f183123849309930f32b31242fea42ef6c248204538a20d36e624c20042dba429f0b1a878d41a6a1f01041e87dbd0893b849189b9a64b709317fd2063761262feabcd0cc24c20042dba1e8106f482fa42fd21fe9040c87a9c122e0b170f3b82ddc3dee0bf70407824042e0217dd061e827e5ef13c57105dbadc2410c29d890707b6e2410221f770bfcbae23b71317d704d29778bd7130d033a528c9342e460add067582bac18160a0b0bd585a2c3c720d0d061885934be0d9d8984c98799413f217f93e788b11c649aaa8962c485f5d6ee20adce2c4cc4f43dc20be104ad87d6c1ab608db0ffd822ec2c4e2e8b105082b74189216d30fb5823ac15d617f30ff98282c2c960a2b050d82e6c1616168b0b64830c4106216a905a882ea41aa256cd3f3cba7c43f6e0c7358846aa26189216d30b24828a48ee20add0fb5823ac19d60aeb0bf987fcc18160a0b0b8582e6c18560c1b056587fac2d160c31041887a4412525f070f8185fd4dde68f09189e87b8417c2098904ad87d6cad9a0d5b046d87fec2c4e20a1578482acd7fe20cb3043b831546141af0985699ee542c658f09be7a85f5bee13233d14d06dc27734209930f32a95c42fea09f97bb885f5c2ff208ed3e788c934bb360c49052482b4c2da6ae090bfe8e3cce94a0b230b91b95c41a8e174706ad8236c3ff608bb0b1388285c2120add0fb59d3cc2fe61fb70b25828ac173616c90b1985aa43d2a0c730614ba7c562130cb3053b82c5486c5e10986248592491e22f912b4d98bec3d227e9f225c87f435c130c49052482b4cd55e2f91056e87dac11d60ceb0bf987fcc1816170b0b2582f2c14561fab05b58286c17360b0b0615829ac18360acb4df885924145248f117c3830a5d012163306398217588120dc3249987edc42661f953060710262f1ab809045aa908370135f070ba1973cd3fe1e809855987f957fe20877060a82c64107217bb043d8356c11b60c2733e38e2837fe30db104b182a133fe30c49056987edccd360cd1109987e542c52490530608303418e60b6d0b1987f0c2d6627accdf8c312414920ad30b6985b242d520c5d6178833dd45e20af764f89364c2c660c73421087a543f6ee9f1053b8a4f498ba0d950bdd821ec18520d5b046d8309c180e20a1065982c541869e9f18489827c41589c9f18624829249ab6449b2f83836445f0e1fb705d487aa418620c292297884cc101a08510bdd87eec10f6081d06ad85d6c11b617e304ad859ec15f60d4705638309c1af609fb060388d74414268273093829dc5f820876d178c79d5ff41c2f1852482b4c109a08b517c3830a519e2efd10f69a720319e30ad3051182d7415ee178d3fdbb4104129a0c430b1987c4418e684210fdb884cc2f761fbb043d983041ab6175b046d85c1c2d0e1e4706bd8261c3f1a0d5d1508836b412f20d7905967ddc61a129570dbb8c31243ed608eb067582bac2fe61ff306058282c2e16164b05e5828ac13561fab05b58326c1736165b058582d2c18560d2b0f55829ac1ad60c5b062585eac3fd61e9b0b4585b2418ba5b72cab8c2384920de571abaf82b4b4ae3bcd10fbb715c616b21ef90b56ab9c42faec171049287a94164a08a50707829dc10ee545b0fbb83384eac5c171dde882c0c44261703070787dddcce2c7b0d738d371c2d4a1f775de882c0c1c1ec6717338c2184e94a72e2e338e26c414ca1fa5043ba130414ed9a71c938820dc6fc61617069b8229c3df216ad1a9b649c618920ad36638ae1c43d3a16e705ab85bbc12be1e8f0f7cb4b4398e30c6706cb87cbc2cde170f0f7cae7445379a471ede8aa2c43f16d1d122cb6e1c6100216dd7fd8858d43c6a0d3504b38215c1a021f010467828bc8fde1f8b30e38212bff6309f90b56bdec410020c493db9858c43c622dfafbd8c369c912e08670fb082a2c2de220a8e3d8e47451362088f05db8369c3e2e170f05c7bcec540c258d0f9d8c2ba42d5a09f9056e8efd4f9e2324d0fb5823ac2fe61ff30b2587f2c1736165b05a5830adb3628061041b9be1d67a20d0f5cd882134fc5db9b1c5d085a3bb36335912fa785ff485928061041b626c62dba0ad30f7cb52c4147a163d04518328c15460c330bf382b5c3fba16ad5758e1ac43e3a1eb7067485a946696a6b0cb58c2bac7f0e59a0d358da58ceeaa2480c358c2ba4e01a17fd357ab2ac43d6e6563056e72ac61002b3d10be782b7461721f6b047585fcc3fe6164b04d582dac1ad61e6d06d882ec449020981062e8870dc441d4b18b56878e552620ae90400b94c5da62c0b10b40a62c677ea22912c556a2c62c2e1f612ac28212c18961ff3060582c2c15164586e058dbcdc100216dd4198858d43c6a0d35068087c05ae621f1d5b98d271c1a6dd731e398834dc15ba69c72b7171cc767a208cf056e9aabc3ed608eb1623859b414da17f30ff9824141a0a0b050b2582e6c1856f7d0c198f44856ba1fd31e490a94844521dd3195769ae1ca24ded3186338365c3e5e29bd0b9585fcc3dd622912011794c62d4a0b250452b17455ba2d5d15ae8878dd9c62174ed498c20042dba1e8105f485fa410320aa7048b859dc2e020c3d0574a38c42d4a08a50beb821dd9c631f1d59e8638c76c620d097de86d8c62fae1f1d59e8821dd0fa20c4905698be4415babbd1162387dac11d617f30ff98592c145609ab05b582e6c2cb60b0b0615bdf4414aa0de504f28dbe42c66) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xadd2365997ccdb359099b5c39e61daf01a099f28cb5c6414621757778cb246411c28518f78cc2d643ec20ce10b0b8795c12cac7b0eb8ce546416b21f610670895e417e60e0b0bf98242c2e560beb598c85e5c3dae229137c36cc662dba0ad3768c8228c19460aa3061982d7c3fba1f1f1bf1abac3da332291468c87ebdca918d19b7c385abc537a092563d865466aa6ac918f28cc315c115e081f6c946146618925535051887d242eae0ad747348585b9233e1197f0c87b5c103e1f1f6c2482e3bc2330a31062b8795db0921f16ff0cf7864115ed928ef0cc2925e43208290bcb8255c112e1e65630c8785c3e3a3c3d0bfc908ab8c330c4906849961c49720bf3040585fcc18161f6b04a58a813e433d2190fd7ab5a3a433c1c90f32af344163eab28e10cc312416ae1f5704f78597c1abe0d4905a48da043ed617f305f98592c83aa25791040af3443d1d8419862482b4d07d21e9d04ce828cc2dce09e705ab87d5c2dee09f7043785bbc13de165f04af8357c1a920b490be98da043ed608eb067582bac2fe61ff306058282c17e6164b05b587bac19360d6b062585a2ceec61e8f61f48264df6a20cb751f4b3da44101a3e997039ebdb87d3c8410baf60fa6be6e16dd0569a3da4147a163d0f918228c19460aa306198205c15ae1ed70607825bc103e0b5f046f83774e01a17fd5d7485c0c16061f1f056fb1ba412ca1f1d44d88d3c43eb67f0d046d85f3c2c4e20a17b84834bd2dd2412f062e827c47cad96e99f93836c413ca4f14e374c7adccb0e16a5236a6eba6171eb2e9056fae684bcbe08110f5b82694dec5b2e984c9b8ba4d9e61eb6f174ebda46172dce9062e833752d623e56ee74c2005b1d209816a7485fcc2c96248119e3be3a3a9d3088b05d5825ac3ed60c31377b83373f1d3089104d89dc53b1d30b7550748920415ba1f6b057585fcc14160b6b0b4592d143fd9a0e984008592c3c9617f30ff98222c2ed624a104186bda63e3ecf698408af3431ed308010b6eacda43d020de905f485fa43fd208190f538245c162e16770f3b82ddc3dee0bf779b4c203d2651b369f4b4835942cce0d970bcb825dc3e5e08af0fd7831bc3cdecd6956b4d9e7c2e1dcd69bab19dd8c919a16af0f7582c0c2fe60b6f0b958a6f4124a16a5059282295bba1e969840083125b4d216810518858c43e4e0d1705cb8315c2eae08d70b6b838043c92e6690b0ba39a5499298b0c734c7c5c2cca621f55948264c8f3de669868498abc1baeba69759487c5b74d3a4712ac2769a7d7528ba97134b772524d2fbc904b2a018561520836c934c7995f791e2698600a71a41082b0a97de48264c943ece28ce34e61a5bb92a5297de48264da452b869250fa27243e3afba973d4b432500c21e16dc34c5b4c166685a8cc34c7b742da695a97834a21a61aeec9a8f834f77254a52fba95854bef241326dfa9066b8225c943ef2a8efd4c7b742da6d0c905c1834cc1b1e4a1f4a948360d4f52c7a8f3d4e01842d6da7a99023904bb8f537b1531839b66bf753b0a97de48264c943eeec8f5d4c31242c9283a945d4c28d416ce0a570bbb832bc3dde0bef61d4c7fbda19183a98600bd6a41082fbc904c99287d1b520d094054636a700c20ca6fad4c7b742da699a94ad4c22f4197a0b330b99a16a613aed9a90684b78a3b353806104db666a7bb92a52978d4b26a7f792099369147c6a7dd52fbc92c118264c2fe61eeb3bb1a68a4943e89c90f8eb0aa5a391eea9cb548249577920993266a9287d6e5282a8cb54eef2413264a1f5b94baaa5b552814904c776aa7de528149044b7aaa616b2eec979548335d5e51f2a9d15483425c552d0a904ab78aa6c43e8328d154e0185fb91c2a9a1838bbe305531edd0b69a94a519520b830f99822cc19aef728c654f48a5c95289c904769f1c4df0de4a9f45482adc12caeec93bb1837ac1816094b3d0c7a2a7de521e1704ab82595a152b0a99dfa9dd8ba153089723aa9a624787a17f93dba602a6180208410653a052412cace28f794f43255e531edd0b6982e0dee530d3343946dca7fa6222f712a3b2ca5c782b7a15e9461ca62e3e6d9b28e6b74c42ffa7028f594c79955653621f214f72ca61116168b0bf98282c6df23546c994c24042e0217dd061ebde2306530a8f0f32a54a37a5309432ab28951c41ba088b064585fcc3fe64ceeda94c5ab415d2d0c8ca94c5c7c853e0a8ed294c28d42ece0c57055782ba5b253fbc904c9ae8a416b21e65250f823bc1b0680617ee4999dc82926f8745d0a18a3fc536cf36bd0b4723bc531edd0b6987a8c1346aec8e714d5a1d00c20ca7731499b2ced0e4676f314e2e84649a5ba94314cefd52f427e2edd14d387cfc329a29a50f82e9c2f1e0c8f06c78225c131ef548e914c29242da61e670fcb82abc14de0d6f06e4824cd585283310f876b0a616b21e65250f87abc1b06a4290408a0184126da429c030824dc3e3a6f870f6e85eb517420daf280c83815974217af0f56a1f24120e0d07058385d6c19b616db061d8271c3f8e0a7b4be4820d42faa0cd3041c825f417c597c986009ac5c16e21fc136f761f263d5a89d0fde4f7b257793b3c96de4d2a5c142e16df05eb8337c3ebe161f76a46cf277b9246af0b6f82f5c19be1f5f0b0fbf923fb930b3768e46f7268d5e0a16eee4ee72416b24a1f047ba0185f392099306c19be1c649a8ba14bd08efd4fc5e5018fce4ddcfc121db9c98bdbb4485fa627e193bcd89614919989c984ab85c7c113e9ec8e8e4c26dc3c2e16b7055bbf9238393178f06c78225c131eed48ef64d1abc2edd9ec9858fb4323dd93799574306bb275192099304b2b13250662178f250f8227c3e3a0d830fa99a834178e082706ad85b6c12b6173b059da7704c3aa1fcf05979387c5d9a0add0fb5823ac15d617f30ff98282c17e6164b0f7582d2c2d168ba130679c2bcfc5da4c98b819ebdb89930861586499d8c919a089f0bfe87c74cd31a8c9e8d085b7c952e0b595864d287ce311d0c9840085b75fc92ed490b1a878d4126a0d35068087c04107a) (ReplayFast.packedGroup 5 0x86104fc82ba42d5a8418c41cc5b4c1326096557ec82ccc3fce16d70407879bc3fde0d5f04fc82ba42d5ade28d7ecc27e5afb216f7057485ab535b1d7d9d9ecaf76577b20ae90b56a106410c28ad8ddecc5ab5e7b20ae9420c8218553b24a1f0fb37cf6615d283d8d9ecc5a743dce1eef04fc82ba42d5a83d9d9b48218555b1bdd9cbcc8259c10ae1f2f0b77ad4a39bb30aad472c6376610c2fad8faece5e642d5aa52959b4b4b6410c209b76b8c617661bd216a7068b825dc2eee16ad6ee46a7672f3217f56c24b1ec3e3b3aed97b6c9a87c11ce089f058fae68413269528ff6cc7be53db2dad90fb367b671db2dad90f2b6bb6611de0aad529463b67cdb2f6d98f5782ab4c53e8cd90bb779b662d5af25904738227df5b3b9a104c9aab63b5b30aad526466b66154e16774c246ab672f32a09959b462b662dce16f70b77b0863a5b30d09416cb736559b20d77466c60b671cb2c6590657a3363b9b30a350bbb832bdc6b1acd9fa6c827e5bb918cd984fcb48a3e9b308016fac832041422172706b387b9c3fce08a70fb3827e52f32d0d906d3ac3657342e2416c246c36610c28418e86cc2d642d4ac0d9254b8305b81b3979904c9b152410c226a8efacc20041892bd5905ac87be54a52e35969ac878c4126216170b52948dc3f160c4b0bf98302c16d61eeb050d82e6c19d60d1b11489771ba6b3dbc904c9ae8a3c6b3979905b38215c14ae1eef61d46f5672f32d559051a82d9c10ae0a570f7787fbdfc92088eeaacc27e54a52ae594cac87c9c174ebbc949348264d9c5199598400831252f32ee594f2c828c42c621e310bab85b5c2c2e42ef049287995d382c9c106eb67966d9e6fdc8f72cc7c5d8391ae5984738795d13918e598bfabd96730b2fa59632cb6164111e0bb73347719661bd21777250f7e9663df2f25906f485a9c1a2e09770bbbb44843fadf259840085b7538b216350f1a834d43c7a08570f9787c04107a8448ce2cc20042dba9799526482fa42fd21fe9040c82a9c3d4e0917058b859dc16eeb8598f7bbcda3b0b30b59542c661662dee16ef6bcc6a1677f3216dd4bccb3e64146a1e3d04b382d9c10ae0a570f7787fbd6a51bf99863385e5c115e1faf04fc9d93b9f3308015bcc82204943db799cc249287baf335b993d7b65e663dba16d30b9e87cf417061783042187ccc11660de705f38235c19ae0bf7063782fbc2cbe08df069985ab413f20ae9250f85c7d779209934acc93a1c2ffaba290f3282d65fc5195998b5b82595b4d208616ccc895e4695a9098ecccc363c1b06f0993d8aade8505321eeb04f5837ac2fe61ff306058222c18d61e1b0f8585f2c3cb6094b04e5821ac3f36178d6c4c831242dba0ad30b1182d0c12861643061c858cc41ba17f9067e87df492661e4f15da824bc192a17730f2ebe6842d9182998b6e82b743ed608eb057585fcc3fe60a0b0fd5829ac2d160b1b0bc6b6264168609430b21824f419fae898ec4cd5594d6de20dcf44cc31242e165bdf1d8fa1683e133))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4368dd9cc5fd5e6720ca77de48264c12cab33967147cce61a12f4d8d99cc2d657451d339ff6cbc76326739d3906b382ddc115e09ef040f827e42d5aa528ce9cc5b7415a697994c9c828f42c7a1f23041985f9c13f20ae90b56a106410c2b9a104c9a82633273cc3904fc85ab415d2cdd9671c820042dba97990f4082fa42fd21fe9040c82a9c122e0b170b3b85bdd70b1ce39c20c821857342fa3904c98259c10ae1f2f0b77b4b641a6dfa39dcd08264d7872ca39511ca2b650831ca39cbcc87f9c114e1f67420cb61243ec20da6d11ce08e43cdeaad8c11cfd7642daef3d8de1cc28c42e4e17970fabb4b643c2dcc398684ae0e42e4e0b17052b87d5c13ae09f9057485ab51bb28f68dc1ce20e57342) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xae90b56a21a31173e0b904fb8303c13f20ae942ec782e6180293390fc0828443e4e1ea70b3382d9c13ce081704fc82ba42d5a84190430aece411cef659699c98a7c19c2) (ReplayFast.packedGroup 0 0x13f288b906b28299c172e1e770657821bc12de))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 32 ||| neg 42 ||| neg 43 ||| pos 44 ||| pos 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| pos 72 ||| neg 86 ||| neg 96 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 32 ||| neg 42 ||| neg 43 ||| pos 44 ||| pos 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| pos 72 ||| neg 86 ||| neg 96) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed34Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 32 ||| neg 42 ||| neg 43 ||| pos 44 ||| pos 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| pos 72 ||| neg 86 ||| neg 96)) (b8 : f 8 = true) (b32 : f 32 = true) (b42 : f 42 = true) (b43 : f 43 = true) (b44 : f 44 = false) (b46 : f 46 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b64 : f 64 = false) (b72 : f 72 = false) (b86 : f 86 = true) (b96 : f 96 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 65, 85, 87, 88, 92, 97, 106, 113, 128, 144, 173, 193] := by
    by_contra hno
    have : (neg 8 ||| neg 32 ||| neg 42 ||| neg 43 ||| pos 44 ||| pos 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| pos 72 ||| neg 86 ||| neg 96).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 65 ||| 2 ^ 85 ||| 2 ^ 87 ||| 2 ^ 88 ||| 2 ^ 92 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 128 ||| 2 ^ 144 ||| 2 ^ 173 ||| 2 ^ 193).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h88 : (2 ^ 88 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h92 : (2 ^ 92 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h144 : (2 ^ 144 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h173 : (2 ^ 173 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h65, h85, h87, h88, h92, h97, h106, h113, h128, h144, h173, h193]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 88/2=44 by decide, show 88%2=0 by decide] at ek; simp [b44] at ek
  · rw [show 92/2=46 by decide, show 92%2=0 by decide] at ek; simp [b46] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 173/2=86 by decide, show 173%2=1 by decide] at ek; simp [b86] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek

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
theorem Packed34Bank.L0Proof : Packed34Bank.R0.H1 := by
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
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b44 : CertH5.Sinz.extAssign p w 44 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (44 : Nat) = CertH5.slot 43 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (43, true, false) (by decide)).mp ⟨i, (coord (q i) 43 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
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
  have b86 : CertH5.Sinz.extAssign p w 86 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (86 : Nat) = CertH5.slot 21 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed34Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b8 b32 b42 b43 b44 b46 b48 b53 b56 b64 b72 b86 b96


namespace Packed34Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed34Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x18b028b4385a0c2c082d800b03f3403983d9b83b301b34159a02cc1ccd86330233401981e9bc0e98169a034d0ea606a6c0a98329a094c014dc3c981c9a064d05260126c3898189a044c084df07c60dc682e3407181b1b02c6074686a302a3701460e46802343618161b01860e8683430143787ff06834141a1c0c0c0d8103000343fe81feb81fd06fd407ea1df40df5817d07bd40de835ebf017a0e7a833d409e831eb047a007a87dd03dd705ba01ba875d41ae80aeb0cba04ba805d079d7839d019d434ea1c740c75811d021d400e8376b82ed00ed43b6a0db405b5826d006d43d681d6be1ab40ab5015a872d032d604b418b5045a005ae1f341b35019a874d034d619340935009a031af0d1a051a83ff40ff837fb05fe01fe877f037f702fe0cfe827f007f61efc0efd037e0d7efe0afc02fd0e7e833f013f618fc08fd011a0e1ae08341fd507ea86f502f5603d41dd506ea02eaf0cea04ea807541da835ab016a066a813506357006a0faa83d540ea836ab05aa007e87df03df7c3aa80efa0d550dbe02aac32a812aa01541e55c1ca80caa1a5505be052ac04a838aa037c1d7de0c54045506be8215015f600541f9507ca03cae1b940b9501ca02cac13283d2a197c097df805f079f41cfa0e94067d869f01a543528152b832501254012a1f140a7d83c501c5404f8162bc3a2838fa0c7d068a028ac08f810fa09140115c3c281c2a06150d0a060ac0828102a00141fe5f07f203f286f9417c800fb01f20fde83ef01ef702f20dde8679413c803cb0f72037286b902b97873902ef419ca18e403bd8239076f41b7836cb816f02d94337806cb0eb206b2826f01597f86590259402ca1e640e65869902994037804cb87af0719418ca04640865801907e941f480f4bc3748074a05a50cd204d2c03481d7a1ea40ea5c0d48354a0aa50152035ec3948194a04a418a5f0452005287c941e480e4b0d5e0d9282c902af701920e92834940a48324b0492015e8789072f7838901894344a0a240cbd8089070941848084b8209000943f8a04bc0fc5862f01f143788117bf005e01e2877143e781b8b02e2079e867101cf700e20d9e87b1416781d8b019e036286b102b17874f00b141a7a1cc40cc5814f064f40988127b8631004f4118a1e3c00c587d103d140e881c7be1b440b4501a287510351605441945031e0522e1a3c0245051e808f071161c3c0c3d021e0622f02220422801143f081f0b041e03c286e100e170ec206c28261000f61e840e8503420d42fe02841c850642812107f760fdc0f0503820582e03041d0503ee8181068160a0402050e020402f0ffc07fc81fe437f017f301fc0efc837e017e70cfc04fc807e43df01df3037c057c873e033e7c37b817ba04f901ee0eeec1bb831f208f800f9c3ef01ef207790dbc02eec06f03af205781979e097801790f3c8677039e609dc1a7900ee013ce1c780c79023c043cc00f03f720fb81bb9f82ee00ee43b720db805b9866e026e403703d7381ae06ae415721cb80cb9812e062e411703dbbc1db80dba1add056e005cc3e7005ba1cdc0f39c19b8367203390e9c069cc0a70327209380139f0f1c026e818e434701473011c0e1c830e010e7041c0dec82f6407b03bb306ec02ec867602767807607b641db206d81ad982b600b6439b019b381360636411b001b30c6e046e803707d77fc3eb01eb207590dac05acc06b03ab20d580559c32b012b2015907ae03aec3cb036ba0e580659e1a580a59012c87160316604580859002c07cce0b980b5d0ecc83660666609980199074c034cf82a600a6439320c9804998226002643e301e3381c600d7416321d180d198146064643ab81233c1ab80aba1e19070c030cc343014320c180819c003032ba095d00ae0f2ec1cb80fd203e81de9f837a017a433d2065c1a5d87ba03ba40dd035d38297073a419d204e818e9823a003a41ed036d3c04b816d21d6906b40cb4c12d002d21e680e69c34d038ba0c5d022e042ec00b804d204680069f0dd401d487e741f380f3b0dce05ce80e7016a70ece06ce81674135003530f54075481aa072a7812a062a4115200a81f2983ca01ca43650333b826700ca41a500a530c940494804a00677f0d140114870a43d3808530414074e800a01a7707e403e486f2417903b9306e40d4e82a700a7786720272403921ec81c9d83b201b243590159380b207324099218c808c9803207d241e900e93e1b480b4901a487520352605480c9d00a40f24e0e4806490d248292009261c480c490224024ef0424044e801243f101f130dc405c480e20762706c402c486620262601881e8907440344fc351005121c8906440244c111001121f080f09c0e1036120b0901840e84c1a100a1201081e09e0e0806090d048282008261c080c0902040004e1ff00ff103f886fc02fc603f01df106f802f8f867c027c403e21ef00ef181bc06bc415e0013b813c063c43ee20f70077186dc02dc406e03e3bc1ae01e3a197104b800b8c1ce00ce21a700a71c0e38363a02700b1d811c001c43f601f63fc06383a3a0d1d01d80ed8c1b600b6219b009b1c03603d6206b10d580558c0560396200b0051de191c1f31079881cc06cc60d3005310c980498e01301e31048e8047018c61a3002310e180218f820c000c43fa20fd007d186f402f4407a03c3b8387037440ba219d009d183b401b4435a00c3bc15a005a21cd106680268c31a011a21f501a1dc1438043a0f510e0e060ec0838103a0750001df86d400d443aa20d50055186540254402a03fdb879403fb41ca207ec1bed82fb00fb40ca034a3c14a038a20c5102280fc8c1f2037220b900391c3b201b22199104c800c8c1d200d221a900a91f064802488224401200e230588018883440644704880088878443820182302080408800407f8783f801f8417c203e01de183780178433c013c387b801b8435c015c301700e70833806387f0ef60470803841bd83ec302f60cf6827b007b703b00db082d8406c03ac306b002b08658025878058079841cc206601a61829807bb404c01ddb87180318410c200601fa183e801e8437401743e03a01da106d081bb0168619a009a100d00750e06a01aa10d7682a800a861ca00f2103900d90f0590057680bb439d819db027601108708030870c760476803b07db60f6c03c10ee006e0fc0b8013820ec103600d60c158005821cc00cc1c0ed836da0b6d01b60eb6c1ad80ada0f40196de096c03410ca08250079060e401a4100b60e20e0c4004410420801003e061e6c07810dc005c0f80e0076041b020e6c0581819b006043d001d0381a006a04150202801c8183200120411000103c3e0006020d0102800c80c120002021e000e01c0c00340202001c0183000100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3ac986fd82664778132c986d983c4c19793cc985f282172599317b304ec8371c1bf60d27066b829e47e930e950bb94bd261bf60a07066b87d5c51412b499c4882eea6693179d06f948d2610260af29ea4ccd4419b12d499ae082f0a6a930b23048a82ee272930e891d9882eca62930c0105238391c1bf6080706e387fec4ae12a4985ee8230c70120d629e24c22a419520aa91a0082a2c1c96179b04b0828327f132b1104ee4be2619863f089bc4c5c8c1ae60cbb04c5835ea67130ebb05dd82a2c2f160a2b0bed8e62656220ddc94c4c2f741cb609db06ee825545622092b069582e2c2f160a3b052d82cf43f1a0cc30626836f41ac530898fcd88226166a0c0c9f84c260c1ac52f0984aa8ac44561209629d84c2a2c17952b0993d0828aa66130bdd04aa8ac441cc60963049583af417160a3b059e4842614420d809f04c2a2c14d61f6b1804498262fba2521065e8376457820f169e04c276c1d760edd0fe68398a701309bd05794a026151633f09804c2f641b71200985d9829ac3ed6097b05ec8efc61ae60b2306dc4cfc613b609dc91f8c376413b20d9912904d7c613f61ffb0703837ec100e090705ab83b5c1d2e3af09378c8ec457013af18bee85ecc454237210fa982d4c1b660cbd048985dca51e30db3050387d5a41e30c010bee85ecc11c60ce3075982d5c3eae0dfb0503827ec3f8e257196488210272e30dfb04038371c3ff60c9706ec8d9c6108217e9065e4e9c6161e2a7185f0827da64e30bb304ed85f6c1516178b04bd82eec6361287185ee82d6c107636b106164bec63f2a099506a249ec617ba0c8304c182cf447632791041d4f6c61dfa0e0a96d8c7d841402176092d8c2654159139b1859e836f4189931b1873183b0c1ae53eb18472824e25d630a5d076e4dac613fa0b3c9358c2f741766096306b18388c1a4638309658cad4419b134b186008262414ce0d6706fd8281c13f60a4704238db0410813b3184ae839747461333186c682a241ace0a0704234d4c6120e0b669298c5ef417853931852e82772526309db0bed82a2c2f16083b04bd82eec5da13a3186a4835cc64630b2b042585dea78633ba104004b0c614820d809a18c248c16463831859e8230c1ae53031874482ecc1456097b1d48835224fa326c104204ef464f220c8a95e8c5d0c58a133d184c482274191a39d11ae8c3aa413521f489ce8c300419120a8904d082cc410812ed195c08b8426da30b8b05bd835ca75a30b8b05ed8377265a30d4904e88342279a30bb315c08358c12c60d330499823cc2fe60d729fa8c20041a12090905e8836c41b012b5184938cd462ff60bc691a8c2f742eda09bd059e8954613fa0efd060e4a5461bba315184ed82a2c10762be111c84d94613b617db054585e2c1076097b05dd8b84258a30bb50f8e8363248a31fb506f485cc43f81305186008376413b20de905cc821024f230a8b15484ee46180209e106708210247230bdd05ed85f6c1716178b043582eec16b2175906b18258c3ffa2691843e82cf275230b5d06b94aa4613b60ddc9948c27d43e59229186c08f2463f6209089648c3ba41bb1349185ba8383249233a2107064e2466dc20ddc9448c2f741766092305918bc46167a0d73051d82e2c16f52b118744822a419520d489e88c28ac12560b2b054582e2c10960ebb051d85dec5c230bdd05d98358c12c60ac304e188846167a3c118511835ca58230d6505348a0441aa938119df0822e250230b1b0f8d82a2c1716083b04358af8412b13be1866a82ae257c30bdd05418918247c30dd9076c87de418b135e18610836024bc323a1041d4e78613b63da10bed4c78613ca0dc890f0c2f6c12662ee185c5831ea6dc3178b0bed49b8617160bda9d70c25741a912ae184ac838842eb122e185f2832e279c30d8d1670c37ec14cd34e186458360249c317b31b90836cc136609130ba985dca5ec3080105ee82c641a320b3d06c0838ec7ac3084b0fc54b586100e0ed71b90495862fba0e071f308241c1d2e0cbc9f30c5ecc13f61ffb1150837ec100e175305ab83b5c2ee6091306d9491861b060b3c9c30c262419120a8905b8838c43e912fa185ac8ce8412b127a1854583aea774317a10630836026743094106c048e86151609da9ed0c2a2c2f16083b05dd8eb0273430cbd0fcc83ba4108121a185f4837a4197a1f99042049a8611360d630bc582eea654308411150c27ec3ff60dfb040382d5c1dae28a19b90826ca6143372106d94828617d20cbc9f90c7e8414c20d809b90c5ecc11160f0b0bb94ac863fc60a051610834ca7a430de905f4884826a430807064b49486180217dd0774827a4424308411f10c32f45c430e07048383a5a4c430dfb078b4e88617161f9a9510c2cf464430a8b041d488861a660c051610c21ec131609ea9210c20041b0209611810c322c15160e4a9fe0c38e412720dc3068849f0614a609329de0c371c13b12bc186fd8371a6783093906b182dac5b83098b04dd4d7062f7a0d3292e0c33f419a20cbd054483c5c1bf61f869760c3664197936c1864489b061ae21f489d60cfe0417b92ac19fa082f7265830bc3063148b0617ba0d33049982f8c18a60b3c9c60c7e64197928c18bee82d0c1c860cbc9fa0c24341c1a08b513a0c35d416793b41840082f74121a0e0d1ca085ff41b0208b5059e4e50617ba0c8b0fc582a2c1096179b075d838ec1c1a096306b185ff43f7a0b3c9620c910412c53441875d8258a48830bdd0486838342e6a17fd059e4fe0612c60d6307118330c16793b8184cc8276257030bdd044183a0c16793d81874482ecc133a0edc92c0c2f74167a1ffd06ac82d64144a0ce89740c3a2417660a73073983522550317dd04a18310c19793c8186a18290c19793481860087e1c1b8e0c8906ec8336414860ea11d80821024e030a070fe34ec062fba09fb0703837ec120e0dc7074b837641a860cbc9480c35d41c193101842087d243ff6080707234d8062fba0d850542825f413f20cbd0f938281c152d3401840083a2419160a2b06c0826fc1a91) (ReplayFast.packedGroup 6 0x3e65041d8202c50112915866183b0c4421211585d9835cc1786097b054585cea742b2c2104824a85618a21728990ac7f0c1979221596b488f12782b0b590ffe8258a682b0bdd15888bc2414561ffd16b248056534a0d729ff2c376c6b8a17da9bf2c377467120ddb06b18262c3e760bc29ef2cce241ac52de584868383411420ac106c04a796784a080098f2c2f742e760ebb0fdd8b5241ac526e585608243275cb2ee106994ab9611ba0c910fe1831d41d720dcd0bf28f32271cb0a2b049582cac15160b8b042583aec3f760a3b0bbd8f34266cb3ad10fcd48d96144a1fc5062f4b596151617ab05ac49596138e0b2710b24a5961d8e0d2710b2c216414f13e6585ee8bc441765366585c5828ea4ccb090916828277254cb0c891c3087dc410813c65840082f741d760dbb054582e2c1076086b059e836a42eb137a585ee82ecc1076097b06b988ba4580a1f1b043e82e2c10d6175894d2c2a2c12f531a5877c82712434b0c1507224fa9618020989078b8325c1d2e0dfb04038241c3f0e0e47070382a2419121771047888296424a1f489f92c2ed467a12f2591fc827726e4b0b7506c049c962fba1f870623837ec120e0f17066b8235c6e4209b312708234c197921258718821027c4b1fd106c04b89617aa17e50bb949896131620849d12cbbe419792a25870c83602644b0d2106c0488964f220a2a9e12c21847b512c25840082b0419d1242587238201c3ff60c9711348eee45b912fc58400825043ed127c585108b0c2778b0c050502823043ed123c5840082d64128209589ae2c262c2f161f3b05dd82f0c1ac521c58b90836027d8b098b0be54bb161b4208409b62cab84100126c5993c822a419520c5505078200417ba314506d485ea42e6e084f0ff78240456220a2b054582d2c1ad60e5b04ed83aec12720e630488839343f9a0cdc98a2c2004448a0bb70467834041e02340105458396c4dd12245962287ddc53092c4585ee82ecc530a0b630bb187d8c145e2e810515838ac12560a8b04c582e2c1cb6175b056d8362c4e7208009cc2c2a2c1455298585078fa12630b083b054587dea7d0b3c85074482f741766099d05ce8e41419b9228584f182bca790b0bdd17828297419ba0ddb1ecc8ec145ef120858fad825b27e0b23c905ee4bc1673c20a5d066e49c16166a0e6c9d82c262c137a08fb057948c161c123d0586ee8b4164dc21fca9a82c2d841a112505843883822720b39e106ed8f66413160dbd04ad831326c0b091104a64981617660b5b04bd835cc1a460d5d05164b01645d22be1135049016180217dd0fbc8376413b20d9904cc8d9c26ff309d106ee825b41bb6098b0fad48fe613b625790ff64b7e62f621fec9afcc5c9c134e0ef905624a7e618020de10570821027df335d104c44bbe62f6608d704eb890a275f317dd04fd8381c72d222a106fd8241c1e160d5305ab83a5c659120f9848383a5c55012f799f3c82eca6ef30bb3052e8e4c413b60a8b11bcc2d6c12f623a906164d5e613b6257985458336a72f30e6906b482b9262f317c506b2835527cf309db0bed82a2c2f16097b05dd8cc6264f333b91c3c89ba412b6347984c58376c1bb9387986fb8263c63d20bdd06b18be2455220c8315104eee6790217dc95dccee0447e133b986fb8a7a473b20bdd05d98ace4127a0b630bb187d8c3eee0a2f165c4dae6151226b98fc38311c1bf60907066b8235c61412cb997f4820045d6209db06ed82a2c13160c8b066d87d6c4e733b9912748200256733d3917584cce62f1e0be105274f4e617ba0bb304ed8376c2fb61fdb05458262c2f16084b04bd85d2c12b61f5b047d82eec19363f6913748398c45d23d990691836f4137a0c4d04a682e341ae62a490672823941222080105a085db24bb30be10bfb4e76610020bdd0fca89d641a0222d9196c83ad4137a0a0f114c4cb667b322eb0916cc200417ba0bb305b187d8c156a0a5d076e8376c1316095b0fad8e3a24eb30a0f19ac8bfa44dd13359874482f7417663c5904a487ddc7ed20e5b04ad8356c77d20a8b04c585e2c137a097b04dd82bec56313c5991cc8200417ba0bb30bb187d8c145e2eb104ed82a2c19160cdb1dccc360414ba1f7505f648e664de223189eccc2f7413b617db054585e2c10760bbb12f44866617660ebb04dd82a2c1316097b047d82bcc1ae52299964c8bfa418992c9985d982e3478122eb105458376c2fb6097b04c585e2c11f60bbb158cc2bcc663323a9073148c661d120bdd05d98377413b60ddb0bed82a2c1316178b041d825ec3eb608fb05dd8af841cc60d2307118f2a41b7a09bd1524829b41b3a0d729ff4cc88457012fe984ad8262c1bb62eb09df4c2f741cb6095b05458262c107609bb12f4c2cf41c460e6294f4c358c63d30bbb0bc585f6c5d612ee985a287c926dd30813059e49ba610020bdd0fea830d4189922e9874482ecc10ca0c6506aa493a6156a38e984a682d0416d930e9860985d9414093f69840083a242fc21fe107264eda62fba0f170bcb832f41bea0b0296b4c2c6412320b1492b4c5d94100939698bd9827ec3ff60dfb040382d5c1dae17731b90882a254d308d312b04c9a63ef23ea89134c30041dc208e104204d1a61d320ae9056c4e1a617660a2b059582a2c10960ebb0bbd8cea24f530a030f8c82264162933a984b188ea61a460d729ed4c39841b012da99e1885d626b530c0104c487d4411a208890fc7486a61b3209d89f54c3a6413b12ea984ec8b3243f8e088b06898a3c265531f5706d948aa61a060cbc9e54c2f74167a0843041d82a2c1a7528a986ec8ad442e7120a98689836ca7e530dc717a487f1a6e5317dd0bd98238c41e21f9f0759826643eae270104ec494a657022be10bcf4a4a63f8609e906ec8ad443e712e298bee85ecc14ce0d6706fd8281c1e2e0cd70fab832f4485317731b908354c13653029860085f7417ea090319504df2667120e6293e4c5f74197a26091d6483c5a47930983064182cf25b9317dd05238391c62920dfb04038371c192e0dd904ec827a47181)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17df072f823e415d2292906ec8a2a41b8e0bc70413832441bf617fb0483827ec1e2e092705b382104197a1f3905fa823341319248387478b40c3ebe08f916e482ba44a7a0dd906e387f1c1bf60a0704fd8211c4bb92d039f018fbf4101d250393e48f1341dea08271a98826327c0717dd06ea83b547df20a470723837ec100e0dc705ab8325c1bb209d904d98a2541b6520038bee87c7c156e179f06cf82c7c57fb3efd06ea8fbe4148e0e4704a3837ec100e090705ab8325c59b93efd981e8dc846dba23dd0bee87e1c16ae25dd06d98391c128e089305898201c120e0c971d124fdf65a7a233d159e89cf41d1e0b0f05f08ee443e3e179f058f895f63ff62d611b6e4a5f6197e0c7f064f82f8470f92e7d99ae8ce2447620ddd04ed8376c1516098b0515825ec11f63d4c9c3ec3004131217dd071a824d410ee0ecf06ef832fc2f7e1fbf073f85e043e7a0c9f06af8fab41d1a0a6706b382d9c1bf60a0704838291c1d8e0cd7042387d5c104e3ef91b908322415120db30498832143e920b7111f049cf61afe0be104cf4acf614ee0be1055b48cf61c9e0be106e74b4f6173e0be10bbf494f6180217dd0bcf85ffc19ee0bff0f9f87d7c7df20a470723837ec100e0dc70ffd8325c71b9243d84c482d242e922e5c981ec335c1dae09d706fd8201c120e1f870ffd8251c4bb923dd86fd8291c1e2e30dd12eec300413120c890544834c4126227d0976ec3a841db136dd8bee827ec1c0e0dfb048382d5c1d2e2cdd942a836ca69bb3a7112ec82a7a71bb0dd910d08276261bb0c470483891527ebb083b051d82a2c171609db04958fe2266bb2b1119188fa727abb09db06ed82a2c13160a6b04bd83bec11f6262d0bec4b976185e0d4f05978d6a43f0e0c4706fd8241c1e2e24549a2ecc3b4161d245d874482f7417660d651e8e82cf415fa0e6304e1835cc633a0d95068a828541a920af904188201414720ac898cec2f7415fa3db09f4ec2f7419520aa9062a8ac441456092b054582e2c16960acb06b58396c2eb609db069d83aec3ef60a3b100e894745c220cdd1f268e5227a3b0bdd075e82ef41271251d840082f743faa0835051a834041e02083d051e83374729209c306b189ba41a220b39180e829a478920842980ec28c41cd9201d840082f741b5217a904808ff0277db09c305794afb63f82084099f6c20041d120bdd054083a0412a20d51059e8382443db3b09041d4fbb6160a0ac49776c7e1c108e26ed86fd8281c13f61fc7182848bb61cba0853049987fb44af21fba9c76c2ff451db17fd040e4c3b610020bdd12d687f54106a0a35069e82edc119e0d01078083abc193a0a7f14368377411520ca9072a8ac4468020e2b05458262c2eb61fbb056d8d6b417da0e3304f18e52250db0bb304ed8376c1516098b066d825ec3eb635ad05f6839741ae609e305364d6b618660a6c92d6c37dc535939ad84e18fac2535b2a2d11d88ae0465993ead873f83274135d36ad8457832742f3d3aad8fda837cc10820d4d04288ca42595b0bdd059e82f0c15fa0e629456c3004789a27c906e38209c11460d99077a837ec120e09fb069385e5c12ae0b67058182a3417a61fb5078a8210410a20a789316c2f74799a0bb29516c20041d120e5504aa830dc7b9a09510ba8838042f1e0c9d06978ae041d06083b054582a6c2eb60db507364f73656220a2b049582cac15160b8b042583aec3f760a3b0bbd8f34465993acd8f97832741a3d32cd84fb88b36193a0b8e9e66c83341cc609c3075e835cc167a09151ed84833617ba0bb304d182bf416460b3d06b9826f411ca0af29ea6c3a2417ba0bb304ae839741a920d7306728f93613862a49073182bf416793a4d92a882f72549b08c311a44c9361c46177506164f136435227c89626c5ecc1b8e17c706fd8201c19ae08671b908b8925f1b0bdd05d98358c12c608c3047983774167a0bdb05fe82e2c5919398d87618f792531b0bdd05d9820ec12f60ddd1708835cc17b63fe50bf982e2c2f7a2c8d863d828ca691b0801074482f7417660e5d0bf98288c167a1fbd0bde85db41862083106c08e0d41a912d0d86ee8ce2413b60bdb04b182a2c1716083b0fcd8a7526c1b0e8905ee82ecc1bba338904ed8376c17b636511d4a8358c12c60a8b04c582e2c19160a2b0655836ac19d60beb06cd8336c1076097b0f95826ac1d361f5b047d821ac18361f9b067c89ac47faa3375072e825741dda0aed06b98352454920ec3047982cf4796a1ffd0fe882d144b021f2499bac3a2417ba38b506a48c1d442ea0b3d0bfe82ff418392175840082f7417662a490fde821f42f7a0d730bb685fcc3fa20c1d06c0822841ab22ee8983ac200417ba0bb318da835cc14460b3d0fde821f42f7a176d0fe8836042e420e7106ac87c92636b080105d98a9241d8608f31e5a87f441b022581073887c92796b08010bb682b243e820db49c5ac200417ba0bb3109a835cc549208f3059e87ff42ffa0bfd060e8e0d414e20d810f9283564584a08c10bb6484d617ba0bb30bf98288c16463835059e833d410fa0c1d053887c9415320d589c1ac200418e20a290590830727fab080105ee82ecc48823ed5059e8288c1ae60ec30479829b412da0cc106da4a75669223b4098eacab046e4a0e0c9f6ac2f743f7a17bd053649b56167a17fd05fe82fb265ab0801074482f7417662d5506b985fcc144623150fde85ef42eda080904e882f44183a0d4906c082c8414512d55840083a2417ba0bb31524823cc167a17fd05fe83074101217b10fd885db41a920d810fa082b2268ab3521076b491562fba26b9142ac2c4c11263a24902accd941bda0e0c97cac7f2c7d29379584008c65477a21fb106c082f447a0a0d0896cac2ecc12f62009048a835ca532b0ae905424c6567a0a090890cac28ac1a913e9587448fd4465a1369584e8835224d2b0ddd1d4ac276c17b617db054582e2c2f16083b0fcd82eec588128958fbe88aa2612b0bb306b18258c5f120ec3118a8288c562b0d73198aca6945521231585ee82ecc167a) (ReplayFast.packedGroup 6 0x329b928d82f724537172506994f26e1d120bdd05d98e46c133a0d9d1ec08276c1bb617db05458262c2f160cdb041d87d6c1776096306b18946e7daa26d49c8dcb43445d6311b840083a2417ba0bb3052e8ce2447620ddd072e8257412c60d6304ed8376c77a2336505458262c149608cb0515822ec12f61f2b074d87d6c1a920d7315358ff5419ca398d0461823cc2e4617910776833b4796a1ffd06508f89245d709dd1fae8276c2fb60a8b0bc5825ec1776096306b189dac6ed722cd058749dae17662f8d14c6835cc19860a231cf94b5ae13b617db054585e2c1776096314c68358a7cd70bb306ee8a4c463ca21b3100a4a9ae17ba343105d9489ae144609629e35c288c3f260e0a9a35c348c12c5246b86008c4041311286b8bac8c1ae16b20b6906b48bd825f5717dd0bd983c5c19ae0cbd054985dca475709f506d04f6ae2f56086b054582e2c1076097b06dd8b842435717fb06d34faae1dae09d704038241c3ff609471f854caae15660eb31b908d154550134ab858882b2249570bdd05e182cf46442173a9055c200417ba2b2b06d482ea444660d589595c2ecc5856322b0bf8884ac6c560873063985cfc164a270a9095cf6041bfe0b2518a84d8ae52a20d950fca82c9447e5322b94a882c941a4a0a6e9615c20cc70560bc514a84e0ae1dee2bcb170585fc4193a27cb15458802a4f973d811d4a825fa57973ecb1ee585efc79953dcb86008972c3f023cca92e5cc72c56960ddf1e654c72e2fba08bd1e654fb2e459632cb15658ad2c60160c6e9565cc02c3e5d32cb980582aba4597300b0bd74f32e2fe238cb074e820fc401538cb9065834fc13fe200a9065cdd2c11de081f10054dd2e7a961fa5061f8802a56973d4b04ef82efc4fe53d4b970585fc46f160b77057f8f60413b60bdb0bed8c54415160b8b0bc5828943f8a083b043587e6c17760b5f056f8258c6516097f048689e2c1c19378b9ac58802a4f17080105ee8ed042ffa08a1059e839f41ab1358b85d9836dc147e0873063989c2c144a1fc5052f8237c65162a8b934a82f7a65172f0b1dc88848c55020f17064b837ec100e1f8707238fc2e7df23a729785c381c41f2257c9385c2f7445d20b1b0f8d8226c15160b8b0bc5820ec6f4a086b05dd8f05416793e0b8fad835b25c17240b13f9832bc1a4a22e9058d87c6c15160b8b06458f3ca48170baf1ec08349462a1300b86928a54240170ddd18a8836543f2a23f293f9ca5441b2a1f95069288fce144a360c9ef9c3c5c19ae2a811850497ce402a09da9cf9c2f74462a0b3d04b189e8410752ef385458202c688126f3843587e6c2eb20b5916f28200279e708010fe5821ac1a1209090bac82d64118221c49fb9c7e1c4c4217dd0fc38211c188e26b906fd8281c120e0cd70fe38235c6e420dd904ec8a25413652e738600886842fb9267393c882faa74e72a6506004a9ce40e60e891bfc8f1ce444a0d489639c276c17b60a8b05c58322c14562f949039c25742f622f2497d9cfc84100137b385ff82e94133d3bb38bfb82e94171d33b384f48e6824767178304ac4f6ce16320b3c96d9c2a2c13160ceb04f5880ca536708f31d194c6ce3f1a0a4c90d9c2ecc13b60bdb0bed82a2c1716178b041d831ec17762b81049985fcc12c538b384ec85e64173236709059c2d5c4dda1f569799c30243f0a0d549399c5f0c66913b338551822b256670dc70fe3837ec140e0cd70fab8dc84196539338bee8371c178e0dfb0bfd83c5c1b2e3923065e4e8ce17ba0e63057e8358a44673ad104354f0ce1b8e0bc706fd85fec2e4e0ca704fc8828a40670af905024ff4e70c608ed1ea98998c13f60bfb0ffd88a844afa0dfb0bfd8201c14ce0b5706ab83b5c6e420db3153482b8c72c6271305ee827441a120bcb0be587f2c1516098b05c5825ec3e560e9b0fad823ec3e360bdb1d89836f42ed93d53861b88f8c77a209d106ee82f6c4cc60b8b0ffd88a844afa1fcb0403828246fc60ed70438838946e422a69062f4e14e1b062be1041d828ec1c760a8b05c58212c1796172b058d82a6c2eb609db0fbd82dec3f1638131f51827ec17f61ffb1af888a844afa0dfb0bfd8201c14ce0b5706ab83b5c6e420db3153482b8c46ca23b11d8989c4e186e23e29d89c200417660cad075685e8c5426176d069a836d4111a0c410fa08c0a415921fd3067282fcc1ae52a13874482ecc19920af306aa835cc14160adc9c09c34946fc52813865682ab41d5a088f145183c3a6fc70d09061b8200447c60ad1114848f8e1d122ce304ed82f6c15160b8b0515820ec3f960d4915f0897647b4626630bd8895f412120e2504074b38e1d122da31c318c58c1a920a2b054582f2c4cc61ffb1150895f4100e0ed71b908a9a45ac7080f0607838944a45396384128389418bd31639b3183894434626629731c3af41cc536639d318998e53f217f69d31c7fec454208070bc983b5c6e422a6914318e18e4bb23da29431c25742f6209dd048482ab417960a8b06558366c19b626a306074f68e74e208ae96d1c3a2457c20a3b05c5824ac63472ea306a44868e4afa080e9f51cee4413ed2ea384ae82b726d470cf50bf649a8e12ba0c151c1a83074749a0cf49e51c26fc12fe3d8112f08fc12714723b115f04a28e176a0af504464828e1dca0ae907424bc8e14a6087104998b48c12112b238ff185f441a660d091691c39ec10960c2a9291c21c412113923844987fa43f8608fc9091caff42fb93e23864e8a88a5c4709f719118988e2f4a0da50bcf4a88e7c063efc9911c3004131217dd186187ea410d208b70627833bc183e0a1f070f825bc1bde0d1f0bb78eb3417c20ed906e385f1c3f8e0dfb04038281c148e0cd704338211c3eae3ef91b908322415120db30498822143e920d29047c82f52618717dd0bd98d17452fa3f7d1f218850c11c60ce305cf85d7c3ffe0eb3047c82ba43eae270106ec4850e487a2c429f21c300413120811060882adc1d6e08f9057483b9451512c43854783004131217dd0bd98800c49060a650732838fc3fbe))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcbb06c5828ec2ef60d631e6889ac454d60b8f0bd28943c622e08f91e878363c1d1e350e9e87c2e8448823a709a87ca43c161d250f85ee8a4541765290f840082f74488235fb1d3b8c45c484a1ff7195b8d9dc19120a8904d88334467ee3bb915dc8371c7e520dfb0bc9827ec74e60c0f15ab8351267ef080105ee83c5c112e0c97074b837ec2ff6080704838371c3f4e17870593820dc1dae0e0715dc8dc8474e625dd06a18303c101e337705f88208412c2094106a082414454e253099bbc26242f660a95049482ca417aa0a790bf2830642ee60d450bc982c2a6cef1f871e3d8fdca74ef0bb307618f04453112277923b82e8441562d0d1a6e491de7e6e0b0e9c3bc5ecc2e720eb905ea87f6410463f489bdbc37744f6f0bdd05d98276c2fb60a8b0bc5820ec12f60bbb06b18a45412c531b786ee8ce2413b60d6304b182a2c1076097b13b54cade7d4a3bb91fb98322415120c0104c485dc411e235f110524fcde10020bdd104b8e25c1bba09db06ed85f6c3fb63f171d4a82a2c1316178b04258232c14560cab06d582fac1076097b0ba587cac13d60bbb064d8358c12c61f4306118a9ac4ed617f706d2823e41b1e1ff7074783c3c171e24251f7c8e55c42463f7315dc8203c19120a8906e387f1c7e5209b10668837ec140e179304fd8335c3eae3a731b90836cc181e0ae30be288d5c5f622b57871087ff41931235785ee8241410fa27fa9aabc2a4419220eb09cabceee414860f17044b83a5c1bf617fb04838261c3f0e0e2705938381c19120a891d398977413620cd106078203c2f8a2b971a40832444d2d2b97860083a241dd208d9129083ac410420aa1046482e4414f20d490ff28257414512697874483ae46902096506208355416220c15056483522712f3389184a4a25e180223170bee4825e77a22bfa9f8bc276c2fb60a8b0bc5820ec12f60bbb135848c5e1afa3d1785e0820625a2f179f1a8bc8ec41bba338917c68b5aa622f1f290bca831541caa2b110515838ac12560b2b05458262c1716084b072585eac1dd60a9b0bad85cec1d761fbb0bf58362c1476177b14b383c0c12c60d6318f382e84514e17f698f3c2f741b1e0e8f0bfb8a29c53ca0b0f1e6882e3c2f4a2a81078b8325c1d2e0dfb04038241c3f0e0e4707038e9cc191225dd0607826c4101e3ea7059e82ff43ffa0d449cb3cc59c176529679f3385fda62cf31e50479834ca7ccf2be104b18358c5c2228a705d08a7941d1e080105ee82ecc79a20d8f05c785e947dfa080f1f5382cf417860bfd0ffe823cc478a0d6106da828842eda0d4506688303c4e4a0a889f53c200417ba17bd043e8db14120a0c3106c048a9e2fba0bb30fd9823cc2e4625c10bb64a29e17ba17591a0a89a427e4f092b1793cd99457c1372786fd8281c3eae3df29593c8ec46f35332784728efb2464f0f1317144f49e17ba0bb304ed85f6c1516178b041d825ec5b2a0bbb06b9837f416462e63059e4c89e5f662cda9113cf0c441553c278ba182e3a584f08250b8c83512484f0c2106c84e09e17660a2b059582a2c10960ebb0bbd8d71a4f8f0bb304ed85f6c1516178b04bd82eec6b8f22c706b94971e180209fb04438bb12638f17b305338399c1bf617fb066b8eb1e17ae0df30bb94cb1e122a0db89163c25e4164609629663c35e4735934c785d987ecc2fe609630631835e417853f47840082f743faa083506064ed1e171e174305874cd1e590e0a5506ca87e541a4a172506ee82f7413b60ddb05ed85f6c1516098b05c585e2c14560cdb041d825ec1df61f2b074d87d6c3f360b3b05dd8258c1cc60ebd11c3828f4680e084291c3c37dc17ba27b1059e83bf413fa0e8905d98f21c1ae63271047989a1e650e3a8786a48aa1e13a23cb49943c5ec412ba0c1c9e43c397463392c878487837dc6f29248784ed8376c1516098b1a0087d6c13a20e6c9b83c370c1cc5270784078a36c181d2b07859e87e4c1ae523078bb982c4c19652d0785d98276c17b60a8b05c5825ec18f60d730ff9824ca6c0f0bb306ee83b0c4be52a07963983772640f0b7914a84881e570209329e03c5ec41a912c078be482642680f080105ee87f54106a0a0c9803c924417b5200787238b724100e0c97146049fee135609eb113d4afee53ca3dfa99fdc33e4188923fb8f8e8ebe27bf709ad0fc1882aa6bf71f8314f289bca73f70c9d1f7e4a7ee13b22e7306ec487ee13b62c7305458322c786126fb8400828ac125628fb054582e2c17a20bcb06c58f0c4452128fb8515824ac15160b8b05e58362c78620d089dbdc35ac16d60a8b04c58322c145617cb1b3d495ee1d760dbb054582e2c19160a2b0fe58d9ee78623e94933dc298c1d76233b06dd4c9ee2fa20e08913dcbf1412093c7b86fd83c5c7771347b9d7083a2248f708010fb48bf144dc9307b85d9835cc1bc63bed139d4deee10020e89057b830dc131e0df70bfb8323c101e090f05c78ae04124a0b83041d828ec1c763a71054582e2c10960bcb049587e2c155209090684837441da20d8106d8835225e770a7f05c1822fa4e773bc504004ecee1bf6172704d38c69246770a8b05c58322c6a773c311e79494ee51822e2114fc4a4ee3f3a0df2989dc30042fba0cd71cb883b5a6c772561181d498ee180217dd05238391c1bf6080706e387fec192e38b306ec4a0ee193a303b93928e9ca407717dd06ec8276460a20be90bcc8f88257b70c0104c482dc43ee21f4904208224448a139db8600826241a620b090498821043e920b990fc888eaa55b70a8b05c5820ec18f622c0966dcc754100134db873882d1249b70c9d10914e36e17a20d80946dcbc2c53f2305110598371c7e520dfb0ba98234c5f563df291adcf26c7736338916868258c1ac6311b11d88377413b60ddb05458262c19160a2b06558336c12f61f2b0fad823ec40b609f6942dc3a2419920ae4902dcb1cc1b2a1f95196a4de6e7cd6338917c64ee6e1d120bb304ce836747b0209db06ed85f6c1516098b0bc58336c10761f5b05dd8258c65360d62954dc5c941265) (ReplayFast.packedGroup 6 0x97b0ba587cac3eb61f1b05648355416221f41050a85db418260d72ac50c3ab46f6d68a198d183a2291430e8906a483b4416ca5b212190835a416d22f6105ac87eac1316174b0f958d2aab6433c3106308322c15160b4b0b958d2aa864317590fd5821ac18d6098b05c585e2c13d61f1b04158bccc10096921863585d6292430a2b049582a2c171617ab06c58b6a47862306aa710c305417620a28ab10cec2419156621840082ecc16b21759048482f2c15160c8b0655825ec1ae60d1506aa828a472f23224aa10c3ab496822f08a210c355411ca62c0ac10c2864a981682192bd91b04cb82080127e08f0c45b520b5907348a8929f830bdd05d98322c1b161f8b054582e2c10960b1b0fbd82dec1c760d55048a835cc13860a6305798248c6dd165c185ee82ecc11ca62c104ac8b6a412320d8b0fc582e2c10960b7b071d835cc167a0b230561899ea8d8317ab063582a2c2f160c8b0515820ac6cf562c184b4830e451220a62ae60dc50413e20cc4a660c2d64c88209b8aa60c28ac1c56092b05458262c171617ab0bf58362c15d60cf937a05fd0619d60beb19fd5bd0610020b5911e28311453ca0a2134205ed0615a20d48ada0c205414322c10a5a0c943c1ac5734195f083494640e0e3b3ea0cf58478615d4184ee839747a9d4d419de88becaea8309db05ed82a2c17160c8b041d87e6c644d4941bf20836cae2830cd305625450617b60adcb0a0c5c94171d414191bc82ecafc830d131193579061516098b066d87d6c1cda09d11a009e90612ba6240ad20c39b414da0cd105718dae2a483171d195b589062f6217eca120c2f0447c17c4185d98ad241ac6096304e18348c5629644192138200288831f7105b8891aab0832dc104b15a10610020d81181083582a08317c1053a5810617ba0bb3059e8f9945de6083aa7c0c308414517781878b8209c180217dd04ec8cecc1bb16b819bdb94e046ca20ddca9c0c2fdc1dee438186879f606146e7981047c85fdc1bee458132c0ccbfc13ed45819de88889af3030bdd1d7f837dce8021fdd055e827dc449e086d15a48ef441ac60963142787d0c11860c23074793004d8020a5906ee8383cac020a8f04ed89f1c151608bb0b9182fcc768e590106c782c3c91030c010bd98223c1e1e0b8f1dd987fdc1b5a27c91e26836641dea0dc705e38209c1bf617fb0483827ec11ce1797066b82f5c16ce0b031b9085dcc151a0b330bf28eab2b20330cf3f008223c1e1e3bb30ffb836b44a057e018bee85ecc19c61fff1dd98dca2ac030ba111ad82a3c619e3c2713318363c171e3bb312be8203c1bba0e2516395b006444e17f6a600cfc5c1bb9740186ee82f74176609db06ed82f6c2fb63fe505458262c1716178b0645828ac19b6083b0f9583a6c3eb61f9b05dd82cf41ac609630bfe82ff411e60cf30744827dc4d0e2fb307064ebfe2fe20df7197fcd57c79360ba1147f82f142f4a2b2705c74a3fe56920d6304b187d0c184635171bb58825c1bba09db06ed8fc5c1516098b0515820ec12f6174b0f958a9ac1dee0bf70687828dc2fee08f905c78363c151e0e0f074783c3c1d12098912128e97c111e1ff718ef8203c7c7e0dfb04fd8221c1e2e0cd71ddc8dc84480a0bc70be385fec100e0b4704938219c417e1f4905e483144152a0d49186f82d9410620c411a55482fe18020a9105f288b841d720bd50fdc831e413d20ee9166489f2410821f9d0bfa8368416120dc89f1fc26242f660dc70fd38375c57723bb90b9987ccc11660897064b85fec100e0837076b8cf7c17aa0a95074a87d245276177299efc26242f660b5505f285f943e9217730bae82c2a63bf0989077282ba44ebe0eb90548832443e920c51054a8c37c1bf60dc70fd38376411660bd4986fc300413f60d2704208266414f1275f87138249c1bf617fb078b82f1c77720dd89aafc3bdc146e295e9cafc5d141509295f870782a3c1a1e0bf711cf4b97e10821fd9064885ce274bf24251f7c4a97e1b8e1fc706fd8281c13f60a4704238fc2a70bf0c010bee827ec1e2e17970420832f451820bf50fcc82c0a673f17c5057c48e7e10da324f0ffa8ad246a2e0e8f1f7783a2417ba0bb306b18258c1bba09db06ed87f6c7e2e0a8b04c58212c19160a2b0655833ac17d6091b066d820ec1176097b0f958286c1d361f5b064d8a9ac5bde1fb30461823cc19e617230ffe85ff417fa2c1f1e5a8f7bc1a922bef06aa4b07e10020e891ef78355457de0d49058a87f4410620d81067c839c412892bef8744830a43f920c1c9ef7c36546ddd2def85d989f3c1ae60c0b1a468a16c6dde0d549f77c5e94171d2eef9c1a836026ddf0801074482f7417662f2f18db83774671209db06ed82f6c7e2e0d6304b182a2c13160b8b0461823cc19160a2b0655836ac19d60beb06cd8336c1076097b0f95826ac13d60e9b0fad823ec10d60c1b059e87ff42ffa0bfd11d78f2d42eda0d4906da82b0412ba0d41060e8e2d414e20af9070248ebe10020e891b578257462360d490720820c41b020cf91a6d880ba6d5f0801074483074515e0d491c1a829c41b020af90720830c466e928af840087f4410622109183a4bcbe10020bb306ee8276c1bb617db16b582a2c1316178b0645828ac19560cdb041d825ec3eb60bbb06b98358c12c60e5d0bf989f3c691a360d07208360412420a21060e480be171e0d8f06078ca2c101d27cf85ee83774671237e506ed8358c3f7a17bd04c587d6c2ed929cf85ee8358c1bba0ddb1ff28262c3f7a17bd1f054ab3e17ba0ddd06ed8262c1d361f5b0736825b418fa0db49867c2bdc649d20cf85d985d6c1d76314f06b1823cc12d92b4f85d98202c2fe61fec9ea7c2f741ac6096313588a9ac71da172298a7c2f742eb6173b075d8358c178617bd0fde835b2649f304f1e274893e2e4a2b269e27cd13c589f0aa904fb4d13e13ee0b0f1de88a13e5f662d0c9827c5fc444ee1f290bca831541caa2b111784828ac1c56092b05958308c1516098b05c58212c1c960eeb0bcd85d6c2e760ebb0fdd82eac2fd6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc372fc48377413b60bdb054582e2c10761f9b059e835d441115f89bdc482e848be266090bfb83bdc146e6208bdc4d8e24a71217f7051b83bdcdb115389a6a099822c7130e51049b8293ce2126d8984fb8988c15ee0801060082f741a1e0b8f05fb83a3c1b1e0f0f0ffb88ec41bba0b3d04ed82f6cc2127f09067e835d415160b8b0407833ac17d61f9b0574833e4181a3b01069a835044842082105108388410820c450648834c4181e1fc1074c8f524160d7f09840082f7413b60ddb05ed984241516098b05c58322c19d60beb041d826ac13d61f9b059e891ec1aea0c0d06a08304c1b020c0505108388415f2095306a25c426cc120af726a05842617ba09db05ed82a2c1716083b0fcd8a404167966098bf8967c4b62233ed0415835d42f16085b070658826131217b3068782a3c171e0bf707478363c3fee3bb304fb8223c484a3a5f1134827ec17f61ffb06fd85fec100e1fa7046382c9c106e0ed71b9085dcc1d2a0ca305ea82f9467be1f49068585d4c18a217290607826c44ce63376a2f8ce4c412ea3006acf8dd504632a205504ee5c7c6b5e20c37057b82f748de209dd1fae82f6c167a0b8b06ba8c2228de30bb3072e8ac52b5e370f13e7883aec17760a8b0bc585f6c89617cf185d98ac5489e20a8b04ed85cecce2209dca278c2f7410760efb059e8288c812170f185d99b5c4cee20c6305e1884543e761ff304c58376c13b9677185d983aec17760a8b0bc5825ec2fb60d730ff98277286e34e71061b82bdceae16d7185ee9fc4417657571b5c082f7417662b111784824ac165617f305fe82e2c10963389051d85dec70620d62a738c2f7410da5b513b5885cd4186e48e120d882e8467120d6304b187d0c118617bd0561821f4184651b1077b8383c146e0a8f04008343c171e0bf707478363c1e1e088f21c08c33c3e520aa9062a8ac4413ee0a2b04958e09c2f4a0a8b05c587fdc1dd6179b06c58d7ec2ef20c0d0bfb82484484a0d8118ef83904120a080ea8d8cfc5c70d23988a0d8cea54121a179b0545828ac731176b1840083a2417ba5f3130c8952c44f6e2089059a9238419ba17e10ff098104149a17fd2c208256aa9637f313858912c617ba0bb3041d825ec1df67b90b858c2a2c1d760d63041c96782fe6336511ff257cc617661fb323e8830dc6712398d06b18258c3e8609c3061182fdc1dee0bdd21c087ca4155217951588828ac1c56092b059582a2c13160b8b042583aac1dd6179b04ed85fac1b160aeb051d8d7ec2ef62441066e82cf44d622a6b123d82e841dda0ced0ffe830341a8a0c6d057c895a4146e0d0f070782a3c619e0e8f05c78eecc1b1e09f7044783c3c2fee080f0ffb823e4484a31deb3e8c351415f147d1b5e8838dc3e6e7ad0b5e8c2ecc67120d6304b1823cc9ba20a8b05158ac44d7014dd1840085e6c2eb62a9105368ac443e6a0e2b049582cac13160b8b042582b6c19760d8b051d85dec1b02244105108f53af5a3575121689cb44186e2b10b968c28ac7a220a8b3ca850b4610020c3717848ac4467120a2b0715824ac16560a8b04c582e2c1096179b056d832ec1b160a3b0bbd891047a9e0e41108455d461bba37b71b28830dc87015b51840083a241766095106a885d4410920e0105c496a44a0a21fb330a89e54415166950bca8c5d6c4e0a20ceb4a8c2f7419b6083b13a082072c2a30bdd04e18f6ac11ca0d63075d826ec43320a8b04c58304c14d60cdb041d824ec2e9609ab05b587d6c167a0e6d1382982441a220d39059c85f6411d2091905018203416b1505185ee82eccc7220ebb05dd82a2c2f16083b04bd83bec2fb67b91859e835cc14460e5d04ee85e541c15639185d98258ccb223e6506b9835ec13160adb30485964617ba0bb304058288c167a0c3b04c582b6c3fd9619185ee82ecc2f361f9b054582e2c1076097b06dd82cf444d60d72ad48c5cd4b1220bb332488358c12c62f8905618833c15160cdb04bd8ad3c1ae5649184dd8262c3eb60e6cac48c204c1186096d06b18b7043eb56091947682f7281230e5d07055fc462fe60bfd1f325bc4617ba0bb306f185f8c560d671185d987ecc101632c0ad88c20041d12095106a8838242f1d631186479544412aa0c37050782bdccbc1751196d882002aa230a0f057b9c4428a2317b3056b8eb1ab2230ea306738315c76657111861b9444617ba0bb33ff08ad24982258a106ee82e5414aa09db05ed8b41c15160b8b1fae825ec1df60c7b06b9834cc78d60be3059e530461bba09db06ed82f6c5ad60a8b04c582e2c14aa083b04bd87cec18f657e0bff0c278c636e0ddd052a95782efc309e306b955f861766220706998278c17c634c706b952f863ee61772b9f0ce8541a6553e186ee82cd413b60ddb05458262c18b6095b18d95578675ca0bdab2f0c22a419520e55397056786178624ab108a87cec14465840b0f0dfb8447622528bf70d1b84476237b7357082c94196e0a4f168b51b867b020e9f059293d82d5c32b8127b083772e5c30e891c7283522c5c30c0105448ccc43f0e08470fda837ec140e09fb06b38210413ea098cb470c2c94476548e19bdb9c386aec22b10a870c25ec16f60a8b05c587eec147622c0a7b0c276c55b60bdaabb0c28ac12560b2b054582e2c10960ebb051d85deca8416361877a8263286c30c011e9085f72bac3179905815b58672be0ed8a6b0c5f74197a28c10bcc83bd440760b0306e3837ec2f2d716184d682c3aa2c30e8905d98205414325821323082a2c19161f6b067582fac12f67f41067c9bd0410d60b8b0f8d835543eca08e506a4835cc2f920b230bdc591862f560b1b075d9108412b168618ba98308c16157061840083a2415ba09db06ed82a2c13160c8b051587cac1b020d49070882b22b7430e8906aa82d942eca0d491818828a287430bb3053496d0462f217d9050a8b31c1ae565a186518a5928b430c0104c485ecc152a0e950fa485dcc3f3a082306f98372412263d16a750c7c8c197976a1852082c42ad43080105d985eac3f56086b05458262c1716) (ReplayFast.packedGroup 6 0xdeb04cd8236c2eda715905609ebe61cfa0db4ad7cc27dc1d1209e3047c8b7247df270f915c0820ec14760a8b05c58276c3ef6092b3c7cc2b74450a095d067283522e1f30e8923bc88a143f2a0ce5069993d843f760add054582574432947798744826243ef608fb067d82a2c13160b8b05158376c10f608db056e828cc1a66095d05768294c124a0d4904b68303c101e08c906688bbb43e920b710784539e68d524ce939dc99b62ccf30c01293c8aee410824479043a83bd41d1952798bee8266410a209d91754911e41c063f28ba3cc2e642f322608b23cc7c8c70bd44798bee8371c3f8e0dfb050383c5c3eae0cbd07898f7caff7317dd15dc89f241b8e1fc70bbe8dc9acf730c010bee832f41dea5041074652ee63ef21ff6b9dcc2ecc6f6e78392f9c972e456920ddd04ed82a2c19b6083b04bd8ae041ae640b905ee91bc495720cc3047c82cf4749a09b115388801c659a09f71f7c83224a6b23f73042f52ae617ba3a3307318c9e4462a0dbd3324572e617ba0ec319c4837747466327904ed8376c1516098b062d820ec12b61f8d1cd8502e67a4e0b231b8357ce64de20801074482f7456920ddd1de88276c1bb60a8b04c5828ac19b6083b04bd83bec2e961f2b04ad87d6c11f64e3905e89886479520afd077e827f4668e3271194382904790e25b106a4538e610020bb306c09f0e41ae60e5d05ee87ec4749a0b3d075e836f45ef26648be1cc2f741d863a33059e8a9341b7a0ce504728d812f0730801074482f7412a20d510ba89d364fbb272d906ee93364460a0ddb0bed825b41c4a098b0bc5826f42f760bbb1e548384c1d863a32beecc2ecc2f1e56d91378834bc42463e0304a78377499b209db2d20825b415160cb506098336c12f63ca906b983974749956d9864e90b62cdb3080107449e36412a2175107008ab3ae5b3172507418220c67d942d986979f3664de26310ae6cce4c414ba7558a66ccd1e43eb574d985d08cce47a0a0a08a26ccffa4179578d9bfac9ae02b1b30a6705b3837ec120e09fb078b8209c48097f59ba4c85fc4fcb16f59952f89c947d560c891b9087dc4d6b217553a545ad664c7609d90bcc8d8eaa6b31f870423837ec140e09fb078b87f1c4809755985ee8276c5ef20a8b04d183af418b6178d14385c5661c0a339f0482585662f8a0d44a0accf1cc1d117e59874482ecc6712569911d88ae045c460ddd04ed8376c1516098b0645828ac19560ceb066d825ec3e5609eb074d87d6c3e7608fb2fcc825741cba0d4906b982d941062549906098f2d2bf330e8905ee916642eca0c1315248f2a41dfa09fd29cc8352410623cb4a9ccc200457de38351d268360414e20c31057c85db415820e04a2ccc20041d120bdd05d9835cc595a0ebd2a4c988641cc60d49061885fcc18162eeeab4cccc541bba09db06ed8a4c41516098b1711828ac19d6083b077d87cac16d609eb324c5d266f13209f6aa4cc20c4c4316499973e8f57448b97899840082f7456923bd1137883774476209db06ed82a2c131608cb0515832ac19b608bb04bd87cac1d361f5b0f9d823eca232095d0bd899064749a3ca9075e8bde4549262190fca8265417a22c731af0828a2a2330801074482f7417660d4904e8970641ae60e5d310c8f2a4595a0afd1d2687d94668e0a2138305886617ba0dbd04de85db2b8330bb306728a934550e29b31e545906610020bdd04ae85ec4749a3ca9075e836f46f9277e9070a828a41d2238db11a85dfa617661723060585fcc1452383505c85afa610020e892e748b1ccd3d20d4904ae85ec41c120bd10be883604101e0c21146d93884181d69e98400827441c120a21043883604181e0a41146d82b2416ca080eab74c299c16ce0dfb0483827ecef016ae985338359c1bf60a07066b87d5c6e424940ae74c3894104a2706a674c3a243e5208a9065482aa42f2a0c55072a8a9c484d20af706a4828ac1c56092b059582a2c13160b8b042583bac13b6173b075d85fac15d60a3b0bbd8ae0413ee4569066e8e52414ba0ec31d198a6228ad32a2d1911823e417ba0b8f1b3b82a2419123e9d0668826c48cd23a331e5482ef4ccd30a130482519a617ba09a3075e82f0c661230e9077e837f4cfa14269857b83a241a9270e11784828ac1c56092b05958f44418460a8b04c582e2c109608f9075d87eec2fd60a3b0bbd8358c4d622a6b1003827dc72ce32cd05c7949046cee088f0ffb83c3c19120dad15dc826c41b8e17c704138a97c1bf6080704838303c170e0d27066b87f5c10ce0b671b908cddc131a09f505f851aa61e061743315456aa615d20ee5066c83a6417322e5eb154d8c44171d42a986ee8dedc6ca26580b654c9ec48e514ca985c191ca2e9530dad245483bd411a6179904c68b3846bf148a98600895846c760841052387ed479c15f29874488ec411520ca9061b82bdc1a914729ae14829541caa0c37040083a24fc52095106a885d4418920a491bdb9c4a45692096305ee88ec4167a0bfd13c89a542e2532b4906b182b0c118629cebf14cad241ac609632b148283cd7015629874482ecc133a0d9d1ec08276c1bb60a8b04c58336c10761f5b194d570a6c6220c8f0507990a2e8530b69050983012c8530bdd21b8839e412f20d7905bc82554172a0855362487f74157a0e0f0bfb85f74c49217f1131182fdc1dee0a37068782a3c186e0b8f07478363c15ee1ff71d2f8ce24ed92226904fd8381c1bf6090706e383a5c197a3bb906cc82b642e6a0ae926a48203aed93080105d985cd447620ddd26a48276c1bb60bdb040782a2c13160b8b05748322c1b560ceb05f5825ec1df61f5b047d87e6c59b60cf91526830341ae6092105f98397448420c99072098d2418c617f305228303c1e2a0e99162683362c6930bdd05d185ef41c1609ed06b653526100223b106ee8284c13b60ddb05ed82a2c13160b8b0645827ac3f362cdb06068248448420941072082412cc930ddd04ed8376c1516098b062d8256c3f1a0c4cb124c2bdc186e09f726a0967c2d89371f10fb98383c17ba)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7c34a79ac32ccfe0a17532a9a83b6486c209f505469f4d4198a0aa1067887d74b2217d3584c483414118a0da10fc895752aa6b1f593482594d67dda0ed8a29ac5f748c6a0cd7056b837ec2ff60b5706d3998d4197a1799046983b64158a0b050659598d611264b04a31ac5f74d86a0a6707338359c1bf617fb050385e5cf86b0d970fab97d52d86b0c010bee85eccb3aa0cbd077a85e6411a60a8d076c87ed4108267d5058982c142ee60ac5206282e9c140e0856b3eac262419660b570bab837ec2ff60a4704d391094168e0bd70562837141a0a0cf12aeac7d243f3a0dc90666837cab3ab17b30bda8224c17d20ed93482837ec148e1fd7296a99e5411fa17570be185fec2ee673050fb38245c2ea64c84a96ac365c172e17fb050385d5c154e7104a66ac5f7413f60bfb0ffd8381c1bf617fb04038241c132e0b570fcb83b5c1d2e5f55bbaa832f42f6a6794bbaadde542f6557558bee85ecc17420be114fc8378415c22a7104fd82fec3ff60c070703837ec2ff6080705038241c130e0dc707138229c3f4e0a670bb382f9c132e0b5706d387e5c1c8e0a27076b87c9c1bce0e97212a83894104a1725040798154181d4255847c99652f8ab0a8b0fdd8aa6ad8ab0bb304388242417960a8b067582fac12f60cf906b9828541ca60e44b02ac2e3c6e42257d078699e54197a7795a0628234c460d67958bd98224c17d20cb335cac23f42ea617c30bb954e5610760a3b071d82a2c1716084b05e5824ac3f163e94b2cac26242f66689505da93d1447f61fad05c79dd14181e7b45077c8deec992a40c50bcc85dcc2fca08230bce82f3415221f490458822543eda0cc50779838a417a94c958bee832f44a420abd0fe19f39415c608fcb44acb1ccd62a08333f8a8203c6f762b22bf8aded141dca0ae904fc83a14532a0ae3066899b9489b20d08b58ac2624171e3721228a8203cf68a0ee50574827e4532a0cb107648272470ed451585d985f441a120bcb0545825eca22b0d73308ac397415b94115874482ecc2f661f732b1287d0c2f4608f304e18230c19e60da3047c83c3c111e60e505d08a7e454e209fb05fd87fec180e0e0706fd85fec100e0a0704838371c1c4e08a7041b8289c1dae1f27074b85dccd1ca2c73056e83174cdca0b8f1b9082574d3ca080f0be883424179617cb05458262c14561f2b074d87d6c796a0d48b4f2ded141dca0ae912be827e43e720e85056c82ccc3fb208790fdc82c2acdcb229b311287eec1cf60b8b05458212c12560c8b06158fa52f9cb23fb05c7993147922229b0684824243f7617b1054597312d1cb0e2504128203cf68a0c0eb072cb724add2526529b28371c3f8e756506fd8281c57a20bb504fd8211cc28233d104fb54d961bb209d90574827a4101e74790be28303aeacb0dc705e387f1c1bf617fb0503827ec110e0b07072b8211c3eae4e6504fb92294c2814e659f7c96694171e0c2504928303c101e3a732532ce76ce4cb2bdb0784549961d120bdd0bee82374b54a09f730d28371c178e1fc706fd85fec140e09fb078b87d9c122e0e57042387d5c7e4a59a505c7834cc3f760c7b054582e2c1456083b0f8d82f6c167a0d55056e833f418520cbd06a485ed411926025042e83244179959a5864e8f7cc42460d8d0bda82e4ac34b0dd904ec8aee413d20c190ffb9d1e4181e081506aa8f82416355aa58bf899494171e2bd124528376413b20c690574827a4101e74790be88303c120a087104f58fb141c1148a58bee85ecc1b8e0bc706fd85fec1e2e0cd705838361c124e1773299287ed42f6a0cbd0f918354c70bd53258546980941dea0ee906488e4cc1d721fc105f282ac2ca4b0e8906999889410f60b8b04c5824ac11561f1b05ed83a6c3eb60d55056e830a4750d5625b9fc975141d1209e3311282e2c12560bdb067d9e3e2c44b0a3b063d8ae0445355c25841398094120e1f3105b393d148f8944258bee85ecc1e2e1797066b832f4818a1772b012c30041b8e082706fd8241c13f60b670420827d4151947c58600927141b8e0bc70413837ec2ff6090704fd83b9c160e17e706cb82d9c3f5a1f6d047e82a34159a09f515f6527161802203b076c8335417320d85045382a9c1d4e0dfb05038241c13f60ee7078382e5c3fce08410fd687f0411fa0acd0fb65731610020e890645828acf6820d80b262c2f7417960c2b05458212c10760e7b059e8314c440d40c5877a87c8c2f320ad3058153d16163a2812bba2cbc8c10e22b8110f682422f68b17dd047c8d1a415d20ee50fec82b643e721799190a575162fba17b339c282e8453f209fb05fd87fec180e0e07044782e3c1bf617fb04038281c120e08a705ab87e5c1dae1f27074b85dcc6e42784504078bc2c161a4c450ba9832cc11264a05065e53116181e09f904129811458e60adcbc22c5d942fa20e2506098342497f20af2b022c3a2410e2095d048482f2c2f960a8b04c5828ac11f60d49067282bcc15c620a2b9c2c3c3c111e0b8f35428303c104a08713d428203c2fba17b3047c95ba415d20dd906e38f0cc1bf60893078b8335c197a1773077a87c8c1aa60a8d0fda8e17af50b176506099e012d50b0b85047c9c814101e17650be8838941826580505795321618020989046e82a3413ea08410b98827043e92085d0bae82734810b092d05855fc162fba17b305ab832cc11a617530bb983b5c100e0c97065e92c1617d25904b982c5f742f660cd70bb985d4c196617570bfd8329c1b0a0be906f4991e419795905876c9a416114e0b573882c3a143e8a0cb2b082c5f742f660dc706fd83c5c2f2e0cd70bb985d4c56660893065e83bd4940b1f232eb05c8162fba17b3101d8371c1bf60f17066b85dcc2ea62b33044993a849ac17805a00282bcab00b1f7b067d82a2c17160ceb06f5880ca800b0e890fbd823ec1516098b051585f2c2e360e0906aa82744d7f30c1506a452fe67d8a08fab9fcca9c4b5f209f7040082f741e1e088f05c78327442463e0331708203c19a21765060982bcc3ef60cfb054582e2c19d6) (ReplayFast.packedGroup 6 0xcd11282827dc4bba0b0904988971c3f221f48bf2ec30acc98a084b0741839ec1265565d8bee82374da5a7c1d2fce82e64801a4361265a9d2d41b8e1fc70413956d4c04a0dfb05038241c1e2e0e1705b3832f4151a0d8d057a82a743e620e9323e257e76bd3a44b51934827641db2086d076a827542eaa0cd521b0933548a6a09f5047683c5c112e0c9706fd85fec100e0d47053382d5c1bae0c8706d382c5c1c8e098d2a5a82cccca695e9d8bee85ecc11ba531d05f490d84bc3a0cbd04fa83c5c112e0c97074b837ec2ff60807048387e1c1a8e0dc704538299c142e0dd706438369c1c8e0ed7070382764151a098d076a827542eaa0cd505da83714198a7fb5054e83b4c160a7d350bb954c762fba08dd076c8371c3f8e08272ada837ec140e0907078b8385c16ce0cbd0bda82a341b1a0af5054e83a4cb8495e1d8bee8237417d24361065e827d41de21f71078b837ec14ce0a17054682634176a0a9cbe0ec3004131217dd046e85cf41dea17993f969f3b4151a0a67073382d9c1bf617fb0483827ec110e0a4704d38239c1a2e1797221282d1c104e40c506f2827641db20ed504ea85d541bd208413f7683bc415420cf10fae87d24115a172d0fce8380c158a6535068290bb2fddb09890bee823741b420dc5066287e4413a60e030582834143e921f5d059687e7485db75b518e35f3b61802098905da87ed4e75a0dfb04fd8221c148e09a7047383b9c102e0d17078b85e5c884a08410bd6903141bca6e6d06d087e443e921f9d2eb685d5453f655b532368274c815a3b68aeb6c5f7411ba0dc52956833141c061f5d059682d342e9a516d2ada991b2a2db09d9076c83b5413aa0b0523d65b9b6180209890bee823741de21f710550833c43eba1f49045685cb43f3a0e0305a685d34c8da09d90baa941b41589646d846e87f1c104e0a0704838385c16ce49f4a836c3b5413aa57ad05e385fec168e451107828c782af5b0ed9329a91eb61a0a0df306e485f5c120e1746b9d6c30041a8e0dc705338285c64d209d9076c826341daa1755066a92ab413a652ad077882bc4143a0841123582fec2ff60e8706d38339c14a20ac50b96834141a9a174d06e452ab611ba6075054e54ab6180209d306e28369c174e17a70bfd8281c120e0bfb04f382a1c10ae0c17042085eb41b420b032056c34b41a397f2da25a8276410da0ed504ea85d5419aa4cd5229a83c5c112e0c9706fd85fec100e0b570fcb83b5ceea96d2d840797bd413ee4bcd05c785f448f9a09b10fd8938b418825e2d0bcc8234c76766e74af16c5f74899a5a2ca716c20041b020c8b05458392c17963504ad16d8094819a0c010bee85ecc108209fb05fd87fec180e0e0706fd85fec100e0a0704838299c132e0da7076b87c9c1d2e0d8d077c832f44a420dd90baa83b1416666b94a3e6c2ecc1c120bcb397a87f2a979b17dd041996c34bc9a7ccd0b9e83bd42f327e4d060082624859a6e7506fd827ec148e172704d385e5c4b8e4425042083be4138a40c50fc88331413a61f4905aa85d5411aa1f9d04ec95dd4176a6024a166d333418017ccd86009f934a99a4ccd85c087ed4949954cd8bee94334899b17b52006832f417320f1706fd9b9d2a19b60253da69033613ea0b9905468276414ce175506fd85c9c134e7674bda6c30042fba084104fd82fec180e0e0706fd85fec140e090705338369c1aae1f27074b82a341df20cbd057a82af4be1a0ec50baa94032fc9b09b1193d5793617960c2b05458212c1076097b073d8ae0445366f110499529362fba08dd3cc6837ec1a8e0dc705338285c1b1a0a8d057a83bd4153a5b8d3b4682ecc112e0a970bfd8281c1b4e0d570f9383be41d8a5f0d06e985f8c17e636d1311256e36180209890bd982d542eaa0c95044a898ec1bb2313b0bb987d2417820dc10bce83722f31b172704d383c5c12ae0cd7077c91a349d1a179904ec85d5419894e8d8bee9da36197a17e9047c837628d1b17dd0bd982374178e1fc7041385fec140e090705eb8385c16ce0d8d054682bd41dea0a9d065e82af4be1a0ec505aa82354192a1773064989ccabe1b0bb30bc98374c17e60d731f32825ec11067c54ad86c5f7417661f55076a97fd418321799074c82e643fee400d28069a0341bf60b870b938269c1e2e0957077c832f4157a17e9144883764178e08270bfd8241c1b2e0b670546839d415ea480d076285e4c1ba67a7505f982b8c1ae63e65047e825ec11061f43054583aec14c5680d86e398032901b09890714827c2a01b60253006c94841bb1400d86009cad42fb95ff586008262411ba09d906e387f1c104e0dfb05038241c13f60b870b938269c6bf20e1705b383be4198a0e2938fa82ed43f6a084104fa83bc493eb0a9d04c65c7d61802602506c682e041c3a09f0af7addbd41daa263b1f7c5dbd61766567505c787f8cf9ea0e330fdd831ece5eb0a8b05c5825ec17b65114be7ac2ecc10a60c5306b98f9941d0650e0b27ac20041d120bb3071987eec15160c8b0515832ac19b6097b06c0835241ae60d151c1a55dd6180217dd0bd98237413f6172704738345c12ae0cd7042083be43eba177304fa82e6413b209c505e3980941ba617fb0bda8380c1cae0bd706c982cb4169a0df2b73ac371c9ceb08f904ec5d9d61df20cc4ab3ac3274deb166758fdd8b6cc10f57a7585ee838cc3f760a8b041d824ec57020a03059e5f1d6c56a09f7343a8203c124a17c505c78303c193a3e0337ac5a1d6c0ea0c0f06128936c171d6075aada9d2d280eb175d20425fed62fba57b5375a83c2441426d60abdac30042fba0d31049882104888209f505cc82a341db217b50682832f4198a21ab044b5d6d63e9a0dc8aadac371c178e1fc7152f837ec2ff60a0704fd8221c148e0b0704238fbe494c96eb5878b8325c1d2e0dfb04038241c1a0e1f8707238381ce4c972b58fda85ed4424162b5b0a083894104a080f0607932d6896a74b5847c880eaa96b0c01046e93cd2896b17dd06e382f1c3f8e610506fd85fec140e088b078b85e5c19ae)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4ee2a6f1c2f141b4a0aa50bc78253c15525e4d2d885a78e2eee082f27715c78e19fe0ead066e8276c1516083b15c098c429dc70a0f2d71839545622090f06fb9af0ab5c752e30487837dce5c726f1288854b8e195a0aad07568243c1d1e0df72a7182f14f1c554e3a5319e98cd78668e2bc71c343c1b1e6142b471d84541766576306b9825ec16f60a8b05c587eec14767cf5110355d8e10020e8905ee8278c15ba347b06c4833941aaa5663069987eec10f60a8b04c58322c1236083b049d87cac1d361f5b047d82bcc549a0da3059e8f2d418a61fd106c0823d44f5156638bd18ae04630a2284bd31c2c6c3e366263044d5298e13b60bdb0bed9898e15160b8b0bc5820ec12f60c7b05dd94d0aa8c7080105e887fc49f020b60ac31c263cf846622335118283cff46091f3d115fe8e17ba73a3179d82e0c11060e8304f79f68c167a083b05458276c8c4573a3b8d1827bc117e716131885f68e1caa2b110515824ac16560a8b05c58212c1d761fbb051d85decbc4571a3840082f74135a792304c0836a42f520aef048082c041c7a338906b18258c3e8670a3065482aa418aa0e551588828ac15160e4b05a5835ac2f361fbb04b088074121a0b351cb35c28e176677233f91833ccec457f23a7119f604f88264232a115dc8e178a1f95061282494ec461f6f05b794c8c10727d80a991c3774884627c7047c94f841ade0ae90772828441d322cb1075c5e48e10020bdd2ae187f54106a0d0107808fd1c78923364af11c27bc117e5342a711d108cd84576239cc69f604138633c0a311dc5841bb97a238fbf826b4bf856a238ff7826fc12fe55c306ff5888e10020a8128115f08e1002088134115b08ec846542319c48258aa8476fc305d95908e4f8e0ddca211c5f34671247c304b15a08e19020c772ae1823daa047080107408273cab860d2eafe1c29fcc3856fc3b3e18202c2fe621e104ee59f0e6f120bb2a3e1c5fbc1a463607193c5af0e1456092b059582a2c1716084b075d87eec1476177b29a15d70e14f65342aae1c26b4995165c386cc82c0a8b873ef91f018391c6a423bb8a4e1c2a54542971c3b8b09470e83860b0eb0e1c7dfc83875ec304d691ca2bd873f05051d82e2c12565f28ab61c7fd49cf20cad055683ab415ee61430f9482aa41caa2b111538828ac12560b2b054582e2c10960ebb0fdd828ec2ef6534304fb83c3c111e0b8f0ba18e7ecacea78fca7a1c2e3c3fee1743064e8fca457717b43840082c8c6a9232c7069083642a6870bdd05d98881c57020d333ca1835cc3f2617f3059e85ef414c5794385ee82ecc1dc608f3059e82ff414c56143a48183c0c2e860b431460894ec1e2e0897064b82a5c1d2e0dfb0bfd8201c140e09070fc38371c1c4e08a705338295c190e0ce707238289c1dae1f27070383c3c111e0b8f2bc1830942e4a09250607827dca706080eabc1d5a0c101e79030fb99f60c181e08f939c1d6aa4180153839f7c8e9cc73b66eb4bec1c2e1413f20a533f2e824cc3f760a8b067582fac19f2618304fb8fc94132620a2b0c1c200410e27745128288694128a0e212e6255a0e1d12098905d985eccf2061fb30fb985d941bc61773069987eec10f60c7b05458262c17160a2b0675825ec135609eb047d87c6c17b60d55268182054182a1ff706a48328c11923327056e82bcc3e920c5d04618368c18a20a53139d822b42f0a0e753d3a5340e17ba0af911108c1ec10fa0af2bc81c2ecc9ec250e1288a5240e822a0f0f044795d54f8ea565d0607901f4d006080ebb01c20041d121fe32f26838ccc44a0e09068487eec10f60b8b051082ec41516098b0495938b41a920ceb04f58250416ca7158b401db9f417ba0bb33f7e827dcf1fa0b8f0ff1838cc3f76087b063d829ec1516098b05c585e2c1076097b077d8312c2e961f1b06a5835ccea220a15072e8c5e41aaa3c6b05b282cf4c9ea0f110bb4826d418620ec0bf7ec200417ba0bb30438981f417961fcb054582e2c14560cab05f58366c19b6097b0f8d835cc142a0e5d2dd098564183a0d210601833d2f1fb0c01064e8f80cc5c25b7d077a827d4801a0d8d053382d9c1bf6090704fd83b1c104e4241042056df6180217dd04c68299c1ace0b6706fd8281c120e0f17066b8211c3eae08271b90832241b6609b320be85cf43efa2edd261e505f62fba0cbd0681939d2dcfb0bb30bc98294c12a60e5305c7835cc7cca097b055e82a2c1796607d04fb83274f0fa098d06b38b8a4140e088b0fab826caf0fb17dd077a827d4197a400d1e7083c5ac0fb17d11282501f610020e8905d9837e4b87a08ed1f11827dc10e26c5530de8394c1ae6097b06bd82dec2ef60a8b04c582e2c10960bcb2b1e85fac15d60b2b12828388419f209d135fc83112c37b6f3d0bf8821c4d8aa753d0ffb9aaf41dea09f521b09003472660dd8b55ec30042fba5f3d06e38209c1bf6090704fd82e1c1a4e0f1705b382a343f6a17b50420832f41332085104518971c14f20a9506f857cf6f67a0dd8b79ec3b54977239fb04fb821c4ea7a6c54bd9ec2fa4b47a0c9d04fb821c4d8aa753d0ffb92ee4847a09d904cc90d82ea7b0801040a9b8f415160bcb2b1e89414584e092104e88206c7292084b076d83072dc7b0ceb05f5833e41c89563d872582f2c16c20bd11282568f6131a0d6717148281c1626088b1954508f63fee4bb910d4570f6171e08ed241e530f6801a0a8d053382d9c1bf6090707638209c47c1483d8529821b4fcba54dd047c82ba4180217dd06ec8371c1bf60f17065e85ed4c04a0b810bee82374170e0a47076385c9c1e2e09570feb88f8413f20cbd0be982f1c3f8e08270bfd8281c120e0ca70fb38245c108e0e1705b382a341b1a0a9d06988fbe4150a0985078482b5416aa0de504f28beac16fa0bf1042e901d41d9954dd8bee85cf41dea0ae9047c837641b8e082706fd8241cdeba0b670fda82a32debb0c0104fd8291c2e4e084104fc87e641db20bc70fe3991b42ff60a071f7c8329c1cae084722ae82a14130a0de504c9515761312) (ReplayFast.packedGroup 6 0x17630fb187ddc145e086f05549032a82575e2b3f15c2aa4ec555e2b869b82ebc195e6ff2bb15c3a24f4560e4904a49722af4570c8f050790a2ad457080107518237412f20d7904aa82e5410aa0a5506478283c131e0c37048782bdc1e1e0df70ffb94d64b1b22bb906e382f1c2f8e1fc706fd85fec100e0a0704fd83c5c18ce0ae70fab82eb42f9a41cb064e827dc1bba3d0516398276c1bb60bdb05458262c17160a2b06558316c12b6094b27c55072e100266791ef982b8c1bba4cd904ed8376c17b60a8b04c582e2c19160a2b0655833ac3e5609ab04f587f2cd7d209f722e18848c1512080f066899ee4e2b2176d055e82b043ed140cb86ee8dfe440e609db1cc28ba02ee970a0f2dc58323ccf16098f2fc59452c12f20b95042a82954186e090f057b837dc111e1ff72c6c9e52ce22609f6bca5c5f74193a4f4304c68240cc215514bbd259012ce096080105ee89b141d860c37273c820d4186a3778bd25c2f7417660c3d071e85fbc17de2eb113628276c17b617db076182a2c1716178b04bd82cec17760d7304218d1aae0970abf073b82f3cf1b1404b875f825dc9cf15f8b855683ab411fd4f8b8fc69aa2cf5160b60b3c5c2554186e098f3c8556e2e2f9a0c8f04c794e2ae7170aa9153954e2e1002650b22459722c172a0a55061b8243c15ee0f0f06fb83ab41bba3bd11e828276c1bb62c7305458262c14560cab062d8256c3f1a6a8b06c09ea2e14820ab505265aa2e3f626c1311828257413a24158a145c2004e9160bdcae45c200417ba0c373a45c37dc841608352b615122eb1160c3720455622e12f2708b2445c327413ed708b8ffb9842cb1b26360a045dbfcc193a45c31fb982a2419a2080105ee9e82cad860b01071e82fbc1d5a0ddd04ed82a2cadd20d9b04c6833d41dea09f52c855942e12aa0c373c85c243c8c15590ba6058fdcca2160c372f055442e12f2610b8ffb95ba4ff720d8caf05d082cdfe63e03054483344f416460b86fb95b0af417080105ee87f54146a0abf07569882e99b20e6ca105c20041bee56c306809402a98170c9d06869cfcc4a420dd9301283104186e6ff306fb9402ead860abf07569ffce1bba35793bf95bfce1d5e172f2b615dfce10020bdd2b6187f54146a08cf07809e904490d73f385ca8295410020e89129083764c04a0c41048782bdc186e09f70787837dc1d5a0ddd1de88f41413b62c7306c082a2c3f620a2b065588c14d82609d11d705ebced7026419288c5abce14ba4cd906ee8276c15160cdb310c8e93479516cf3862d85e34828174f38547953ce1d120bb329e9976cc133a0d9d04b9835dc2f9e1fef04df83bfc2f121f89074f837fcd4460b790bc182c943fea637325b9c2aa4d46626e1056e58dcec8e64f61116098c4415ba1fbb043d82ab418aa0a8b04c58272c19d60d9b066d83b2c13d61f5b23398294c3fda0bed07389b0cc16320cf4a339c200417ba0af936398314c167a7db305f19d0a414020a3104b65b1ce10021fed05f687c8412e16473841d830ec1516098b056582a6c2eb609db0fdd8372c17360adb38f1821344f8208010499834cc19ba0aad062987f8c17c67db30500836d460397db384b88da8abb670a0f2b5982e3a9b67080105ee839641c420b1906b082cf41c826668a4d9dbd0412b223c50ffc85fe4e166176caf59c2004159276a106845dacee6826b80ab59c263cb56566b39e18928ccb98a0d08ad59c243c10020bdd3459836a417520e6f05bc85e0c164a68e10bd5831ac1516178b04bd829ecd02568b3861b942ca91670ea512ee5c2cef5f20bdca859c20041d12593304a8835442ea20a4f0bc182c94ba65673385ee836ec1716086b063d85d6416b20d330499829f410063c64ae99c2ecc45da50e106b99a04c13c62625043d5e4ce15520e08ac99df74ce465693385e587f2c18560a8b05c58212c1076097b06dd968ca9c670c8b0fc582a2c10961fbb071d94d0ab4670e7b29a15a8ce1b16353aa519c5e8479217233a01983ab4f9b16233b9e98205414320bd926605b0ce10021fbb053d82a2c2f160c8b06358be82b06717ab063582a2c2f16083b04bd9d70a80677cd904d685fdc16f2178305929298cf4c66bc328709845487a60bb2a5e9c2de42fed73d3ada094582a7a70a59077b9374a87a7576306b95f74e1caa095535e18ac429ba7080106009ff8c1cf2097906bc8255410aa0a553489832b4155a0ead04d68218c1a1e0b8f06fb8243c1d1e0c8f050782bdc1b1e098f0ffb82c3c186e0f0f0447821b4bb2609f706d28801c7df26653146083c5c1d2e0dfb04838341c1b8e0e0721a98210410420999066c831a415d250e104079a04c3fc61fbb39f082a2c186234e0a1a9c3a2413120c41077487ed419221fc10668834c41c62080f0fa487f8c17920d330fdd821ec1516098b051585d2c3e5634ab06a45994e131217dd15dc95ba41b8e0bc706fd85fec13f608870fa383c5c160e09270fb38245cef260ee90fda832443f820a8d06c682c241c620ef50fa4832f493860e2d15725de4e180217b30420980941332085104fa8368411e217b5145682dcc19462cc8aec9c30042fe26d13040782a9415d20ee53a498aee4add20dc70fe3837ec140e09fb04438239c1c2e7c930fda85ed4108227c904cc8214413ea0da10451991b4115a091d1c2f5f24e11ba0a8d06c682bd415397493860085ecc51820b43072183c5c192e0a97074b837ec100e0a0704838371c1c4e08a7052b8289c3e4e0e07066c9ce0c1332360104fc82104138220a3075c827cc13256d138be887f8cbc9a2b21069983824ccea08453b015a44e131e781305c75c44e1bba09db06ed82f6c1516098b05c58322c14560cab0f9587f2c540e0801074482974d8260d8105e88290415923c0707045b04e10020e890510830841c120a291b4a5e04e121e0df73e6c5a04e1766093306998214cefc1601386fb9570c161d7fe3ac3187fd4131e0b8f06479a78cbbc643e3061b82004141e4ee30740838bc9bc656c2a1f1c5cdc109e4ee2aef1c5edc199e))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xba5382387fd49cf2778705f0907ac1d5d704784879c70aa08f0a5525c3820ccaf0e7787048796e1c161d77878ffa937aaaf0f0ba104879ae1c3fea5b8793d8970a2d70f37951d3852e1e121e7cd905c754e1e54d222a0b1c3c27dc1d120bb334c397a1c133a0d770be7826fc1dfe0e9f05bc9f7aad30f09b70ba783b7c127e171f05bc94dec45d15e87840082f74f90e1fd5041a828d4176e08cf068083c0412be0cdf303e82f2cbc8217cabe43ceecc16f20bdd05d99a21c16c617630fb187ddc145e7efab443dc21c186e5d06b843c20041d120bb304a88354416a2175104a796c44169e0bcb0be582a2c13160cdb04bd827ac61d20d73072e8394c3fd95d07bb59887ec4df67bdb23608edec1d5a2be135198203c181e0b8b0be88a1ac12d61f1b05bd9a28487420b652d905581e1d1217d1303e82f2c2f961fcb1e8282a2c13160b8b075687e8c1456097b0ba587cac17b631a32203c200417660ac9056e82c441cba0a413c22835ca800f0c8f30fd85fdabff7095d0bd8957ea9ff7080135c097ce42f1a7af32e6c9446414ba324d0bd88f2a4d5e62a4905e887e54132a0d81360989992abf709db05ed8b1cc15160b8b06558252c3f9654633c99587ee16f2098f267d5fbee4df66afb04ae8b7e419b60adb05458262c17960e8b1b3d5abee5d0209d104b685d6c3eb60a8b04c58322c2f9666b2a67dd1dec1bee5f7b05548283c91160c370487903ec15ee2b111f939c38281f709f7057b8c45abef70a0f057b830dc121e577bbb598e28c8551477b865682ab41d5a0c3739ed8283c9af5537b858d87c6c15160b8b041d8af84d4654d7b841c837dc111e0f0f057b8243cd7b6527b0f9482aa41caa2b1104fb95f6c12560c9d05c5912ec14760a6715f0837eca03609fb05238a0ec181d527b85d99a2ec13ee57db064e8848c144a44bb05338399c12ce0d6705b3837ec2ff6080705038241c13f60a4706138335c1b0e0b4705638249c17ae0867042387d5c7df23721064498b84507609b304d88d55c181e1793235d87fdc102a0a1906a282fac2fd61feb05458262c17160b1b0735835ec11d60d5505ec85d9477e146bb8bbc92aec16aa45a11c3b52aee180209890bd982f5417ca17e51a5887d245df2177305c083144cb4144bb86c6826342f6a787cb45dc3494f276090f2360887ecf7b62be1351982e2c12560d1b0f8d82dec19f64b3b06aa9ce6cd1414b3b874482f741766099531cd83054142a0d4906b982744b6422a4d1ed982d62f2770e8905ee82ecc121e46c13ded8af84d46626fb361d82e2c132a0e15048a87d2c11560d1b05bd833ec1a920d7304e88a93415920b3d110a82c42d8770e89137d9ef6c57c26a3305c587d2c199608ab04b5823ac1c361f1b05bd9836c17b20d55224d83394d73557db84fb8936c101d47db86929a082f7b70e3b3ea094e52d7b71f1d35748b142e7b70f0304a18310c55020f17044b8325c1d2e0dfb0bfd8201c120e09870fc38331c1c4e1fa705338295c16ae083707238289c1dae0e071b90837dce136090f050782bdc13ee0aa906929d96cd4660b8b0fa5824ac1156096b0bb5823ac1c360d1b0f8d82f6c16f6495b34109836e10020e8905ec94d6c1aaa0e1506a483b44bd660ac9041582c442f160c610ba09a482a6b70e8905d985d9416ca0d7306a48d52416ba17c9236085f44cc4279332b108f0c292b75e5b20ad8355416ca68a0a0add8e6cfcb70c1524505796e1aca43a131cd83552ecb76a3305c587d2c1996092b0455825ac11d60e1b068d87c6c17b60dbb05bd91b049b360839040083a24af360c0f37cd82654182a0d4904e896c84159217592fcdc5d0416216f9b86aa9ce6cd7360e88abcdc3a24170a639b06aa9ce6cd7370d4904ae94502e7370bb3067294452c7370e8905d982b7414160c29058a5366e10020e89341082f648d360c0f374d826541c2a0d4904e882b2416220c610ba085d62dd3717b306aa94a6c89360c9525f051a6e1d120815050c9450413720829266054a6e176617b306aa9126c3ee60cf328a085dcc14c60c5d34305126e1d120bb306b982b941b127b42b84dc5fc4193a3ef924598322415123a73144b826c446ca090f04078303c111e0f0f057b8283c7e4a501b04c485ecc6aae411b0bbc8e1dc16aa0be50bf287d24172617730628835c46556090b12b25046e3fee1fd9040a828647022082305c98caac2f260d4505f585fac3fd6081b05458262c1716084b072585eac1cd60ccb0555823ac1db66233143588f1412ba383506b05406e2f2a0c551588828ac1c56092b05458262c17160e4b0bd583bac1536175b0bf58362c1476286b26d9926cafbd74b73056e8978457c14deb852c82e942e860a8f3b5582134191e706b047c830dc8dd60a0f3b75507ae10020bdd273c820d41a027ff2bb75c263c1bee090f273c51bae12f2095505ca8215414aa0af704c7837dc121e0a0f0ffb9636457720dc705e3837ec2ff61797066b82c1c1b0e092732358223c14ba4d6b064e8fd7413ba09f704ed8376c77a23d05150382a2c131608cb0515832ac18b60b5b047d85e34d4d54d6b85ee82ecc7e52179306ee88ec4662a09db06ed82a2c13160c5b05ad83bec11f6178d192682cf4549a26053679835cc105a0e0ab535c20041d120bdd052e8c934d8260b3d06c08a93417a2260516039e4cac8d717b30be6836b4e1162c513ca59d6aae0d717b3065682ab4131e0c372755839e412f2088f0ffb9c22c10da58d915dc832741b8e0bc706fd85fec2f2e0cd705838361c124e75aba4d582dcc104653250bda89f2411464880a4d5c5ecc2ee648a5065187f0c4f920d53077a9970a9d570a0f3c855daae11f2774b06569a8acea563f7320559f8acbc5645c3054483344c9560c8f061b8283c1bee090f2674592ae186e0c8f0507922ac1bee4e78a455c200417ba1fd5051a9882a81570bdd05d982d8c2ec61f630539839cc3eee0a2f39c5821bc8b860a890668825b42eb61f5b05458262c14560ddb1cc45d4ae17ba0bb3064e904ac16c6) (ReplayFast.packedGroup 5 0xc0ea00bc3a3c56467f1504075bf9e114a3bb33ba28303aafcf0e8f3a79820ccbbce0ba50bd28decc173e0c9f3373826b49e8e0a9eaef3c363c1a1e0e8f34f387f3c133e77873cf3c2c3c135a7126b4f3dc70c93cf0e8f0ffa9de1c800d61e7bc33829dc18ee09cf25935bb9ef7b62be0a773ddacc2faa0eef3bb359b9ec4ce0e0f05fb830dc10020e892db38296416f20d0f3bb39bd9c1aa217510bc783494b6220bcb0fe582a2c17160cdb041d822ec12f60bdb06dd8af84ba816f67a993820ccde4d7767874787edc119e0acf06df97e9ab6cf0e8f36b385f543f6e08cf0567836fc10fe4a47044f5b59e80ce0d0f3933828dc10020e8907479299cccce0e5104a8835443f9e0e2f0bc7939e4178a0ba53c999a4cc1a5d6667ba9382a3c1d1e0ef706c79d11a94cf0a4f3be35c99e14ee09cf35135899e3fea4466a133c2aa412aa0d3704d785cbc195e0baf0f9793e9a88cf686738335e19e121e0df732635a19e3fde09bf3fd35c19e141e090f06fb9070a80cf0af738935fe9e79465026afd3c21fcf18d6fa7ab619c70a9f4f0aa9072a8243cfd4e0a5905478383c15ee2b110515824ac15160b8b0bd583aec1b160a3b15f09c3841ac628a705d08a794146e74f3077b827dc622e0c9d05875fa9e15ee0e0f05479311cb14e34dd3d53828dce9e57aa7841985e941b1e0ef7051b9d29c109a70e107819c70c1d1e76ab20035d29e1d1e44a7064e9470a894f31173bc39c70ab14f0b370fc7831bc3f5e08af06d78f68cbc560ba53a795bc9ed70238a3262382adc173e0c9f06cf8393c133e40c6a593c373c197e4826a993d878419ee1fff059785ffc17fe0e7f34635d49e924e7cd90fff82cbc2ffe0bff073f9291a924f7cd9067b5c49e1cf2097905bc82e5410aa0a5505fb9bf1c1a1e0a3707079df1c918e4a2730135a89e1b9e4826a513c20041d123bd106ee97fec13b60ddb163982a2c13160a2b0f958352413a20ac913e288c12904f0b7f0bbf93b1aa04f1ff523945809e18de1f8f0fd785ebc948d6fc78bf89231cf78d77c785cf8367c1c9e099f34635ef1e69ba0a3730e385e94938e65c726e397b1c173e177f0ba198b1a9b8f17bf064f9a71c197d65c784c485d241c9e0dcf34e3c5d0cf58d49c78fa78377c167e7ec6b0e3dd3ccf9b21f3ebf63c383cbd8f76c705bf93b1e1afe78c6bb63c2a3cf58e78c70ba18367af58f74f30bd298b1c1a1e0ef707479e31ac58f17dd0bd9822f419c6092f05cf85dfc193a3728b263c7fd43f064728bc63d291c121e68c7b8639231e3fea6ca8b863d2f4c818e083330f05031e8c8e7b4727a395dec153d4f47a00382f14134a17a5065298e1af68f0ba1352382a7cd7020f033b238ad247a0a3bd106ee88ec499b209db06ed82a2c131608cb0515832ac18b60b5b066d822ec12f61f2b074d87cec11f64ffabb23c22bc6d5a17a51fe95191ea9e6179f05d09a91e714620aaa523c2964a08e744704879311ce5c67a231dd9939e2988f1ff520e15d11e1066)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x65d7b45982e3cd4ae59d787478343c1b1e0ef7267d82e84deae0c9d1dc887fec1c0e2f0b38638201c120e080f075683b5c1d2e3721154094e1c70a60c0f143585eac3f56086b05458262c17160a2b0535825ec16d61f1b05ed90e84d1420b65041895a82deaf09f7277382ab41d5a6ee7351982e2c3e96092b04558346c3e360bdb055d836ec16f67bdb236082d642eb27e5734509ce6ca2ae0d5520ab91f6cc735515784e89ce6c15914157afcd82002fcaf0bdd05d99e15cd8aa0a19058c87ecc2e460b3d043e8298ad4af17a504d2832941a1e0d8f077b8303c13ee080f277383ab4eb2e0ba137739e15e10024921143585eac3f56086b063582a2c13160b8b0bc58322c14d60beb04bd82dac3e36082b21d092284fcb60bb106aa830241ba20bf906c08346418897597874793d1aab2f080135199a4ccce66583305c58342412120b590bac82dec118217212719836029d2f0e7904bc835e416f20855052a82fdc1dee0a0f06fb8243c146e0c372bf382e8497a60a8f06878363c3fee0af73cf385f741d1e1ff51c31897644cc60ae1129d827ec17f61ffb06038381c1bf617fb04038281c120e0dc707138229c132e178706d38289c1dae1f27074b9bf9ce24e0ead0fd18218c1e1e401705c78dc8458e6681707869985c101e0ae91c918bb0415b166178744837e42fa20ef9068482f2c2f960a8b04c5828ac12f6174b0f959101c1a920bc92b038303c1e2a0e992e605a05e1d1e2f0b29c38203cac0e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x74b785e282e94cbae3bb2a25bc3a3cad8617f6ac5bd099c1bee0c8f050799b9aa16f17f1077b924dce9e65e3706fb8243c171e0c8f2e9b826b4e2c23a711a6e8283c15ee0c37054798f5cfba665d6ae9bc283c15ee0c37054798f5cc0264fa70ffa82f84cbae25d8a49bc20cc2f4a0d8f2f1b837dc151e6e36af1bc323c97ad6e3784878323c1d1e6fd70756826b4e2c20a0f057b830dc193a49e71dc88e9c469ba1ffb07038bc2c100e0907040783b5c1d2e0a251b908aa04b3ae538715888303c12562f27280d5bf5e186e0a0f33eb9cf5c2fed67d7a7d39879c93ce0ba1057b9a91a97af0955274b5cf5e1d1e0a0f37d358f5e10660b250b929d3ccebae1ff52ae15d75e69ba58a6aaebc5e0cab2d) (ReplayFast.packedGroup 2 0xe0f05fb828dc1a1e098f285b978dcb16e09ad06fb830dc191e0a0f057b8b13cb56e74f305d082a3c171e6eb705e28243c13ee55d7349985fdc114a0aa516b15bade121e56b7052c9eadaad6f0ef706c7912dc161d7ab7b45982e3ab56f083304878363c1dee09f7054782c3ce96e44b7052c83494b3ad))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| neg 32 ||| neg 42 ||| neg 43 ||| pos 44 ||| pos 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| pos 72 ||| neg 86 ||| neg 96 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 32 ||| neg 42 ||| neg 43 ||| pos 44 ||| pos 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| pos 72 ||| neg 86 ||| neg 96) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed34Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 32 ||| neg 42 ||| neg 43 ||| pos 44 ||| pos 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| pos 72 ||| neg 86 ||| neg 96)) (b8 : f 8 = false) (b32 : f 32 = true) (b42 : f 42 = true) (b43 : f 43 = true) (b44 : f 44 = false) (b46 : f 46 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b64 : f 64 = false) (b72 : f 72 = false) (b86 : f 86 = true) (b96 : f 96 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 65, 85, 87, 88, 92, 97, 106, 113, 128, 144, 173, 193] := by
    by_contra hno
    have : (pos 8 ||| neg 32 ||| neg 42 ||| neg 43 ||| pos 44 ||| pos 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| pos 72 ||| neg 86 ||| neg 96).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 65 ||| 2 ^ 85 ||| 2 ^ 87 ||| 2 ^ 88 ||| 2 ^ 92 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 128 ||| 2 ^ 144 ||| 2 ^ 173 ||| 2 ^ 193).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h88 : (2 ^ 88 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h92 : (2 ^ 92 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h144 : (2 ^ 144 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h173 : (2 ^ 173 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h65, h85, h87, h88, h92, h97, h106, h113, h128, h144, h173, h193]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 88/2=44 by decide, show 88%2=0 by decide] at ek; simp [b44] at ek
  · rw [show 92/2=46 by decide, show 92%2=0 by decide] at ek; simp [b46] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 173/2=86 by decide, show 173%2=1 by decide] at ek; simp [b86] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek

end Packed34Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed34Bank.L1Proof : Packed34Bank.R0.H2 := by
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
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b44 : CertH5.Sinz.extAssign p w 44 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (44 : Nat) = CertH5.slot 43 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (43, true, false) (by decide)).mp ⟨i, (coord (q i) 43 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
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
  have b86 : CertH5.Sinz.extAssign p w 86 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (86 : Nat) = CertH5.slot 21 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed34Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b8 b32 b42 b43 b44 b46 b48 b53 b56 b64 b72 b86 b96


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 :=
  (Packed34Bank.R0.main Packed34Bank.L0Proof Packed34Bank.L1Proof)
