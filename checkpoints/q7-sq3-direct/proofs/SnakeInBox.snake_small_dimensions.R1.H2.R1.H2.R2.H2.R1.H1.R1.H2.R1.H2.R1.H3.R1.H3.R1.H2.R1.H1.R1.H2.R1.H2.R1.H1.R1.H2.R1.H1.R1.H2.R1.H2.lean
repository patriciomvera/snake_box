import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
        Bool.false_eq_true,ite_false] <;> omega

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
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree 31 hp0)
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
  rw [hg]; split <;> simp

theorem prefCount_le_total (w : List Nat) (i : Nat) :
    prefCount w i ≤ badCols.countP (fun x => !w.contains x) := by
  unfold prefCount
  simpa only [List.countP_eq_length_filter] using
    (List.filter_sublist (l := badCols)).sublist.length_le.trans (by
      have := List.take_sublist (i + 1) badCols
      exact (this.filter _).length_le)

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

theorem lift {c : Nat} (hlt : c < 2 ^ 562) (hc : Valid (assign p) c) :
    Valid (extAssign p w) c := by
  obtain ⟨k, tk, ek⟩ := hc
  have hk : k < 562 := by
    by_contra hge
    have h1 : 2 ^ 562 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : c.testBit k = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt h1)
    rw [h2] at tk; contradiction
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
  · apply right; apply posOk; rw [ext_hole p w i hi]; simp [hw]

theorem scInitC : Valid (extAssign p w) (neg (holeVar 0) ||| pos (sVar 0 0)) := by
  by_cases h0 : !w.contains (badCols.getD 0 0) = true
  · apply right; apply posOk; rw [ext_s p w 0 0 (by decide)]
    have hp : prefCount w 0 = 1 := by simp [prefCount, badCols, h0]
    simp [hp]
  · apply left; apply negOk; rw [ext_hole p w 0 (by decide)]; exact h0

theorem scZeroC (j : Nat) (hj : 1 ≤ j ∧ j < 5) : Valid (extAssign p w) (neg (sVar 0 j)) := by
  apply negOk; rw [ext_s p w 0 j hj.2]
  have hp : prefCount w 0 ≤ 1 := by
    unfold prefCount; cases h : !w.contains (badCols.getD 0 0) <;> simp [badCols, h]
  simp; omega

theorem scStep1C (i : Nat) (hi : 1 ≤ i ∧ i < 21) :
    Valid (extAssign p w) (neg (holeVar i) ||| pos (sVar i 0)) := by
  by_cases hb : !w.contains (badCols.getD i 0) = true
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
  by_cases hb : !w.contains (badCols.getD i 0) = true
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
  by_cases hb : !w.contains (badCols.getD i 0) = true
  · apply right; apply negOk; rw [ext_s p w (i - 1) 4 (by decide)]
    have hsucc := prefCount_succ w (i - 1) (by simp [badCols]; omega)
    rw [show i - 1 + 1 = i by omega, hb, if_pos rfl] at hsucc
    have hle := (prefCount_le_total w i).trans sz.bound
    unfold kCap at hle; simp; omega
  · apply left; apply negOk; rw [ext_hole p w i (by omega)]; exact hb
end SinzModel
end CertH5.Sinz


namespace C5Leaf
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 738238467) (leaf 1275109379))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283)))))) (.fork (.fork (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 37933755179011) (.fork (leaf 20341837570051) (leaf 37934023614467)))) (.fork (.fork (leaf 20342374440963) (leaf 37934560485379)) (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 81923079708803))))) (.fork (.fork (.fork (leaf 90719172731011) (leaf 108311358775427)) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163)))) (.fork (.fork (leaf 117273036364967636236304517) (leaf 1105927)) (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 21441080778755))))))) (.fork (.fork (.fork (.fork (.fork (leaf 39033266823171) (leaf 12645390409731)) (.fork (leaf 21441483431939) (leaf 21442020302851))) (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 83022322917507) (.fork (leaf 83022725570691) (leaf 91818818592899))))) (.fork (.fork (.fork (leaf 109411004637315) (leaf 91819355463811)) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 1122313)))) (.fork (.fork (leaf 22541666164743) (leaf 40133852209159)) (.fork (leaf 40134925950983) (.fork (leaf 22541666164741) (leaf 40133852209157)))))) (.fork (.fork (.fork (.fork (leaf 40134925950981) (leaf 40134926082057)) (.fork (leaf 79790579942186610048679940) (.fork (leaf 79791760605864921497911300) (leaf 92919001325703)))) (.fork (.fork (leaf 110512261111943) (leaf 92919001325701)) (.fork (leaf 110512261111941) (.fork (leaf 110512261243017) (leaf 14844413698051))))) (.fork (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 42333143932933) (.fork (leaf 80999653353768227677749252) (leaf 81000834017446539126980612)))) (.fork (.fork (leaf 95118293049477) (leaf 112710479093893)) (.fork (leaf 112711552966797) (.fork (leaf 119691183116071077963448452) (leaf 119691183188135269272494218)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1171471) (leaf 25840603750407)) (.fork (leaf 43432789794823) (leaf 43433863536647))) (.fork (.fork (leaf 43433863667727) (leaf 81604190059559036492267526)) (.fork (leaf 96217938911367) (.fork (leaf 120295719821861886777966726) (leaf 120295719893919480815894662))))) (.fork (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683)))) (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941)))))) (.fork (.fork (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46732801187861)))) (.fork (.fork (leaf 86321931657349) (leaf 117108525703317)) (.fork (leaf 117108257235077) (.fork (leaf 122109330011298504329281668) (leaf 1237015))))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 30238650343447)) (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279)))) (.fork (.fork (leaf 47832447000599) (leaf 47832447049751)) (.fork (leaf 47832446984199) (.fork (leaf 84023517546408279781031942) (leaf 87421443301511))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559)))) (.fork (.fork (leaf 122713866609000723063652486) (leaf 122713866717090412655427718)) (.fork (leaf 1253401) (.fork (leaf 18143619768341) (leaf 13745439023113))))) (.fork (.fork (.fork (leaf 18143619768329) (leaf 18143619751945)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)))) (.fork (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536)))))) (.fork (.fork (.fork (.fork (leaf 123318403422882320981590152) (leaf 26)) (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378259)))) (.fork (.fork (leaf 1946378251) (leaf 3959660571)) (.fork (leaf 3959676955) (.fork (leaf 3959644179) (leaf 698225385127853240133640929290))))) (.fork (.fork (.fork (leaf 10671595675) (leaf 14698111115)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 33537051025429)))) (.fork (.fork (leaf 51129237069845) (leaf 33537051025421)) (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 86322065875085) (leaf 103914386186389)) (.fork (leaf 121506572230805) (leaf 121506572230797))) (.fork (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)) (.fork (leaf 1302559) (.fork (leaf 18144022454295) (leaf 17044242358287))))) (.fork (.fork (.fork (leaf 34636696870935) (leaf 52228882915351)) (.fork (leaf 52228882915343) (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)))) (.fork (.fork (leaf 105014032031895) (leaf 122606218076311)) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)))))) (.fork (.fork (.fork (.fork (leaf 1318945) (leaf 35736342749209)) (.fork (leaf 35736342732825) (.fork (leaf 87046200935750735069642768) (leaf 106113677910169)))) (.fork (.fork (leaf 123708011454623) (leaf 106113677893785)) (.fork (leaf 123708011454621) (.fork (leaf 123708011454617) (leaf 54428308889603))))) (.fork (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 54429248413699) (.fork (leaf 124805778268291) (leaf 124806583574659)))) (.fork (.fork (leaf 1351717) (leaf 29139809902597)) (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 55528894275589))))))) (.fork (.fork (.fork (.fork (.fork (leaf 88255274378863047984037892) (leaf 88255274414894044026257412)) (.fork (leaf 95119098552453) (leaf 125905692598437))) (.fork (.fork (leaf 125905424130181) (leaf 125905692565637)) (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 30239724216359))))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383)))) (.fork (.fork (leaf 30239724199943) (leaf 56628540203047)) (.fork (leaf 56628003266567) (.fork (leaf 56628540137479) (leaf 88858040197222780681601030)))))) (.fork (.fork (.fork (.fork (leaf 88859811120685952419553314) (leaf 88859811084653856798556166)) (.fork (leaf 88859811120682653817520134) (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)))) (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343))))) (.fork (.fork (.fork (leaf 127550160291368085226799238) (leaf 1384489)) (.fork (leaf 57727112241189) (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)))) (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978084) (leaf 128154696997156145060937864)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)) (.fork (leaf 90068884532266470469812234) (leaf 128759233702948603344208010))) (.fork (.fork (leaf 128759233702949702855835786) (leaf 103915460059301)) (.fork (leaf 130303739076749) (.fork (leaf 130304812884109) (leaf 129361999467265690067828876))))) (.fork (.fork (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 1433647)))) (.fork (.fork (leaf 61027123585063) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)))))) (.fork (.fork (.fork (.fork (leaf 91277957943850287122137102) (leaf 96218744414351)) (.fork (leaf 131403384971431) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)))) (.fork (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)) (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 62126769446959))))) (.fork (.fork (.fork (leaf 62126769446953) (leaf 106114751783081)) (.fork (leaf 106114751766697) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)))) (.fork (.fork (leaf 131177380490087439629828242) (leaf 33538661834773)) (.fork (leaf 64325524299827) (.fork (leaf 29140480991253) (leaf 64324987412501))))))) (.fork (.fork (.fork (.fork (.fork (leaf 64325524299813) (leaf 64325524299797)) (.fork (leaf 64324987297813) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))) (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025196665124454420) (.fork (leaf 93091568025198314593222676) (leaf 1499191))))) (.fork (.fork (.fork (leaf 34638307680295) (leaf 34638307680279)) (.fork (leaf 30239992635415) (.fork (leaf 65424633258007) (leaf 34638307581975)))) (.fork (.fork (leaf 65425170161703) (leaf 65425170161687)) (.fork (leaf 65424633159703) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)))))) (.fork (.fork (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)) (.fork (leaf 93696104730989123407757334) (.fork (leaf 93696104730988573316399126) (leaf 135802505322663)))) (.fork (.fork (leaf 135801968320663) (leaf 132384387839312852956790934)) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926))))) (.fork (.fork (.fork (leaf 132386453901671256282153110) (leaf 1515577)) (.fork (leaf 35737953558581) (.fork (leaf 35737953558569) (leaf 35737953558553)))) (.fork (.fork (leaf 66524816023607) (leaf 35737953542185)) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 35737953443865)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 106115288719529) (leaf 106115288604825))) (.fork (.fork (leaf 136902151184553) (leaf 136902151184537)) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011))))) (.fork (.fork (.fork (leaf 67623924949019) (leaf 1548349)) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 68723839311901)))) (.fork (.fork (leaf 95509714816837451367415836) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)))))) (.fork (.fork (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207)))) (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703))))) (.fork (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)))) (.fork (.fork (leaf 64) (leaf 192)) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592305))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4362592289) (leaf 8657575999)) (.fork (leaf 4362575921) (leaf 4362575905))) (.fork (.fork (leaf 8657575997) (leaf 4362543153)) (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 4362477601))))) (.fork (.fork (.fork (leaf 8657575985) (leaf 8657575969)) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609)))) (.fork (.fork (leaf 12953575585) (leaf 17248559295)) (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 12953526433)))))) (.fork (.fork (.fork (.fork (leaf 17248559289) (leaf 12953460897)) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)))) (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54431396159491) (.fork (leaf 46734412161093) (leaf 55530505183301))))) (.fork (.fork (.fork (leaf 42336097181701) (leaf 55531042054213)) (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 55530505150469)))) (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 125907571875973) (leaf 136617030286623793684693124)) (.fork (leaf 136617030286625992707948676) (leaf 47834058006599))) (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175))))) (.fork (.fork (.fork (leaf 47834057990151) (leaf 98531217821732469624815622)) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135)))) (.fork (.fork (leaf 127008023044231) (leaf 137221566956385805480247430)) (.fork (leaf 137221566992417901034094726) (.fork (leaf 1646665) (leaf 40136939708425)))))) (.fork (.fork (.fork (.fork (leaf 57729259986953) (leaf 44535120437257)) (.fork (leaf 57729259970569) (.fork (leaf 57730333745161) (leaf 99135754527527676485877828)))) (.fork (.fork (leaf 99135164195684672269221896) (leaf 99135754527523827993837576)) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 128107132035271))))) (.fork (.fork (.fork (leaf 128107132035269) (leaf 137826103698209809360273604)) (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)))) (.fork (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722)) (.fork (leaf 138430640403999518663131274) (.fork (leaf 1679437) (leaf 59928551710789))))))) (.fork (.fork (.fork (.fork (.fork (leaf 51132727140421) (leaf 59929625468997)) (.fork (leaf 59928551661581) (.fork (leaf 100344827939109294114947140) (leaf 100344827885064449117683724)))) (.fork (.fork (leaf 100344827939109294114897932) (leaf 139034586759936223286427788)) (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109789777520525452) (leaf 52232238784583))))) (.fork (.fork (.fork (leaf 52232238784527) (leaf 61028197556295)) (.fork (leaf 61029271330891) (.fork (leaf 61028197523471) (leaf 100949364644900102929465414)))) (.fork (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)) (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 100949364644899552838074382)))))) (.fork (.fork (.fork (.fork (leaf 1712209) (leaf 62127843434573)) (.fork (leaf 62127843434569) (.fork (leaf 62127843418185) (leaf 123709085556937)))) (.fork (.fork (leaf 140244250453817950360633488) (leaf 140244250521373594172883088)) (.fork (leaf 102158438020456222074355730) (.fork (leaf 140848787191137255437123730) (leaf 140848787191138354948751506))))) (.fork (.fork (.fork (leaf 1744981) (leaf 51132995625029)) (.fork (leaf 64327135158341) (.fork (leaf 46734814781461) (leaf 64327672078421)))) (.fork (.fork (leaf 64327135043605) (leaf 102762974726248130400632900)) (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 102762974726248130400518164) (leaf 121510330785989)) (.fork (leaf 134705007206597) (leaf 121510330671253))) (.fork (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)) (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940))))) (.fork (.fork (.fork (leaf 1761367) (leaf 52232775720983)) (.fork (leaf 48934106488855) (.fork (leaf 65426781003847) (leaf 103367511405016791359471638)))) (.fork (.fork (leaf 103367511432038939215052822) (leaf 122609976631447)) (.fork (leaf 135804653068487) (.fork (leaf 122609976533143) (leaf 135804653068439)))))) (.fork (.fork (.fork (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)) (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)))) (.fork (.fork (leaf 1777753) (leaf 48934106603593)) (.fork (leaf 66526426882133) (.fork (leaf 48934106603545) (leaf 66526426882121))))) (.fork (.fork (.fork (leaf 66526426882073) (leaf 66526426865737)) (.fork (leaf 48933972287513) (.fork (leaf 66526426865689) (leaf 66526426767385)))) (.fork (.fork (leaf 103972048137830297584074776) (leaf 123709622509769)) (.fork (leaf 136904298930391) (.fork (leaf 123709622509721) (leaf 119311441666201))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136904298930389) (leaf 136904298930377)) (.fork (leaf 123709622395033) (leaf 136904298930329))) (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 138003407855771) (.fork (leaf 1810525) (leaf 68725718556749))))) (.fork (.fork (.fork (leaf 51132995575837) (leaf 68725718556701)) (.fork (leaf 68725718491165) (.fork (leaf 105181121531399715726917660) (leaf 123709890928845)))) (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653)))))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 139103053652125)) (.fork (leaf 143871470688569400049107100) (.fork (leaf 1826911) (leaf 69825364418639)))) (.fork (.fork (leaf 52232641437727) (leaf 69825364418591)) (.fork (leaf 69825364353055) (.fork (leaf 105785658228184424664186910) (leaf 140202833862871))))) (.fork (.fork (.fork (leaf 123710025162911) (leaf 140202833862815)) (.fork (leaf 144476007398866557538517150) (.fork (leaf 144476007394360208863641758) (leaf 123710025212113)))) (.fork (.fork (leaf 141302345474265) (leaf 145080544100153216969933008)) (.fork (leaf 145079400388508748315492512) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)) (.fork (leaf 98) (leaf 226))) (.fork (.fork (leaf 6913040483) (leaf 7181475939)) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307))))) (.fork (.fork (.fork (leaf 7181492323) (leaf 6913024067)) (.fork (leaf 6913024035) (.fork (leaf 7181459523) (leaf 7718330435)))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954)))))) (.fork (.fork (.fork (.fork (leaf 1876069) (leaf 59930430972003)) (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 64328745918563)))) (.fork (.fork (leaf 59930162520133) (leaf 59930162520101)) (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509))))) (.fork (.fork (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)) (.fork (leaf 134705812644067) (.fork (leaf 128108474425509) (leaf 134706081079523)))) (.fork (.fork (leaf 130307497681093) (leaf 130307497681061)) (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469))))))) (.fork (.fork (.fork (.fork (.fork (leaf 146289027247455171178430628) (leaf 1892455)) (.fork (leaf 65427989127267) (.fork (leaf 57731273482279) (leaf 65428391780451)))) (.fork (.fork (leaf 61029808365639) (leaf 61029808365607)) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671))))) (.fork (.fork (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)) (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239)))) (.fork (.fork (leaf 135805726941411) (leaf 131407143526599)) (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671)))))) (.fork (.fork (.fork (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)) (.fork (leaf 1908841) (.fork (leaf 66528037642343) (leaf 62129454243913)))) (.fork (.fork (leaf 62129454243881) (leaf 66528037642341)) (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 66528037642313))))) (.fork (.fork (.fork (leaf 66528037642281) (leaf 62129453998121)) (.fork (leaf 108807751456828358694338600) (.fork (leaf 136904835915977) (leaf 136904835915945)))) (.fork (.fork (leaf 128108608430249) (leaf 136904835899593)) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136904835670185))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 147498100659037338362216648) (leaf 67627280851043)) (.fork (leaf 67627415068771) (leaf 67627146567755))) (.fork (.fork (leaf 67627146567723) (leaf 1941613)) (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 68727060930637))))) (.fork (.fork (.fork (leaf 110016824868412175078228012) (leaf 139104127590605)) (.fork (leaf 139104127590573) (.fork (leaf 130307497500845) (leaf 139104127393965)))) (.fork (.fork (leaf 148707174052606756505026764) (leaf 148706731317236538923385004)) (.fork (leaf 1957999) (.fork (leaf 69826572574823) (leaf 62129856897103)))))) (.fork (.fork (.fork (.fork (leaf 62129856897071) (leaf 69826572574799)) (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 140203773452463)))) (.fork (.fork (leaf 149311710749391465442230478) (leaf 149311194236051052899713198)) (.fork (leaf 1974385) (.fork (leaf 62129856946281) (leaf 62129856946225))))) (.fork (.fork (.fork (leaf 62129856913457) (leaf 70926084186217)) (.fork (leaf 62129722695761) (.fork (leaf 62129722695729) (leaf 62129722499121)))) (.fork (.fork (leaf 62129454063665) (leaf 111225898279995991999184976)) (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336))))))) (.fork (.fork (.fork (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 1990771) (leaf 67627817787491))) (.fork (.fork (leaf 67627952005219) (leaf 67627683438675)) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179))))) (.fork (.fork (.fork (leaf 138005018599603) (leaf 2007157)) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061)))) (.fork (.fork (leaf 66528306045013) (leaf 66528306044981)) (.fork (leaf 66528305913909) (.fork (leaf 68727329300533) (leaf 68727329169461)))))) (.fork (.fork (.fork (.fork (leaf 64328208916533) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 136905641205973) (leaf 139104664461525)))) (.fork (.fork (leaf 151125025727869210456785076) (leaf 151124878140404171691163828)) (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69827109511271))))) (.fork (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 66528440148023)))) (.fork (.fork (leaf 69826975162455) (leaf 69826975162423)) (.fork (leaf 69826975031351) (.fork (leaf 65427854778423) (leaf 113039213253971786519593046)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113039213253971786519593014) (leaf 113038991888536552793096246)) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231))) (.fork (.fork (leaf 140204444672215) (leaf 140204444672183)) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983))))) (.fork (.fork (.fork (leaf 140204310323415) (leaf 140204310192311)) (.fork (leaf 151729562424653919393988822) (.fork (leaf 151729562424653919393988790) (leaf 151729341059218685667492022)))) (.fork (.fork (leaf 151729562420147570182111414) (leaf 2039929)) (.fork (leaf 66528440393833) (.fork (leaf 66528440393817) (leaf 66528440295513)))))) (.fork (.fork (.fork (.fork (leaf 66528306077785) (leaf 66528305946681)) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)))) (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624))))) (.fork (.fork (.fork (leaf 152334099125939478508273848) (leaf 122)) (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615731)))) (.fork (.fork (leaf 8523833459) (leaf 8523833451)) (.fork (leaf 8523833403) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16846315755) (leaf 16846315739)) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845)))) (.fork (.fork (leaf 68727732084829) (leaf 68727732084797)) (.fork (leaf 68727732019293) (.fork (leaf 68727732019261) (leaf 68727731888189))))) (.fork (.fork (.fork (leaf 114852675792886373586534460) (leaf 139105067245805)) (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067180253)))) (.fork (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)) (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991)))))) (.fork (.fork (.fork (.fork (leaf 69827243663455) (leaf 69827243663423)) (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889967) (leaf 140204578889951)))) (.fork (.fork (leaf 140204578889919) (leaf 140204578824415)) (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473))))) (.fork (.fork (.fork (leaf 70927023743041) (leaf 70926889525313)) (.fork (leaf 70926621089857) (.fork (leaf 141304358969537) (leaf 141304358772929)))) (.fork (.fork (leaf 141304224751809) (leaf 141304224555201)) (.fork (leaf 141303956119745) (.fork (leaf 4210947) (leaf 4235779))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (leaf 4301323))) (.fork (.fork (leaf 4309251) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4227333))))) (.fork (.fork (.fork (leaf 4243717) (leaf 4227337)) (.fork (leaf 4309257) (.fork (leaf 4227341) (leaf 4243725)))) (.fork (.fork (leaf 4210959) (leaf 4260111)) (.fork (leaf 4260119) (.fork (leaf 4227353) (leaf 4260121)))))) (.fork (.fork (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739)))) (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741))))) (.fork (.fork (.fork (leaf 4210975) (leaf 4260127)) (.fork (leaf 4342047) (.fork (leaf 4292897) (leaf 4227365)))) (.fork (.fork (leaf 4243749) (leaf 4309285)) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (leaf 4210987))) (.fork (.fork (leaf 4243755) (leaf 4292907)) (.fork (leaf 4309291) (.fork (leaf 4210991) (leaf 4260143))))) (.fork (.fork (.fork (leaf 4292911) (leaf 4309295)) (.fork (leaf 4358447) (.fork (leaf 4210995) (leaf 4243763)))) (.fork (.fork (leaf 4276531) (leaf 4325683)) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4276533)))))) (.fork (.fork (.fork (.fork (leaf 4325685) (leaf 4358453)) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4276535)))) (.fork (.fork (leaf 4227389) (leaf 4243773)) (.fork (leaf 4260159) (.fork (leaf 4227393) (leaf 4292929))))) (.fork (.fork (.fork (leaf 4325697) (leaf 4211015)) (.fork (leaf 4260167) (.fork (leaf 4227401) (leaf 4260169)))) (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4342089) (.fork (leaf 4211019) (leaf 4243787)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292939) (leaf 4309323)) (.fork (leaf 4227405) (leaf 4243789))) (.fork (.fork (leaf 4211023) (leaf 4260175)) (.fork (leaf 4342095) (.fork (leaf 4211027) (leaf 4325715))))) (.fork (.fork (.fork (leaf 4227413) (leaf 4243797)) (.fork (leaf 4325717) (.fork (leaf 4342101) (leaf 4211031)))) (.fork (.fork (leaf 4260183) (leaf 4227417)) (.fork (leaf 4276569) (.fork (leaf 4243805) (leaf 4292957)))))) (.fork (.fork (.fork (.fork (leaf 4211039) (leaf 4260191)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))) (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4243813) (.fork (leaf 4309349) (leaf 4211047))))) (.fork (.fork (.fork (leaf 4227433) (leaf 4227437)) (.fork (leaf 4243821) (.fork (leaf 4227441) (leaf 4260209)))) (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4227449))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260217) (leaf 4276601)) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067)))) (.fork (.fork (leaf 4243835) (leaf 4292987)) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453))))) (.fork (.fork (.fork (leaf 4243837) (leaf 4211071)) (.fork (leaf 4260223) (.fork (leaf 4292991) (leaf 4325759)))) (.fork (.fork (leaf 4358527) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183)))))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755)))) (.fork (.fork (leaf 4563499) (leaf 4440453)) (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4489613))))) (.fork (.fork (.fork (leaf 4505997) (leaf 4407695)) (.fork (leaf 4456847) (.fork (leaf 4489615) (leaf 4424085)))) (.fork (.fork (leaf 4440469) (leaf 4473237)) (.fork (leaf 4456855) (.fork (leaf 4473239) (leaf 4424089)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4522393) (leaf 4538777))) (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779))))) (.fork (.fork (.fork (leaf 4424093) (leaf 4440477)) (.fork (leaf 4489629) (.fork (leaf 4407711) (leaf 4456863)))) (.fork (.fork (leaf 4489631) (leaf 4424101)) (.fork (leaf 4440485) (.fork (leaf 4473253) (leaf 4407719)))))) (.fork (.fork (.fork (.fork (leaf 4456871) (leaf 4473255)) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257)))) (.fork (.fork (leaf 4506025) (leaf 4407723)) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109))))) (.fork (.fork (.fork (leaf 4440493) (leaf 4489645)) (.fork (leaf 4506029) (.fork (leaf 4407727) (leaf 4456879)))) (.fork (.fork (leaf 4489647) (leaf 4407731)) (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4407735))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456887) (leaf 4473271)) (.fork (leaf 4424125) (leaf 4440509))) (.fork (.fork (leaf 4489661) (leaf 4555197)) (.fork (leaf 4407743) (.fork (leaf 4456895) (leaf 4489663))))) (.fork (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (.fork (leaf 4555201) (leaf 4424133)))) (.fork (.fork (leaf 4440517) (leaf 4473285)) (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4473287)))))) (.fork (.fork (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4407755)))) (.fork (.fork (leaf 4489675) (leaf 4506059)) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4424145))))) (.fork (.fork (.fork (leaf 4489681) (leaf 4506065)) (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 4522451)))) (.fork (.fork (leaf 4424149) (leaf 4440533)) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4424157)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440541) (leaf 4489693)) (.fork (leaf 4522461) (leaf 4538845))) (.fork (.fork (leaf 4407775) (leaf 4456927)) (.fork (leaf 4489695) (.fork (leaf 4522463) (leaf 4424161))))) (.fork (.fork (.fork (leaf 4456929) (leaf 4489697)) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4407779)))) (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4555235) (.fork (leaf 4440549) (leaf 4407783)))))) (.fork (.fork (.fork (.fork (leaf 4424169) (leaf 4424173)) (.fork (leaf 4440557) (.fork (leaf 4489709) (leaf 4506093)))) (.fork (.fork (leaf 4407791) (leaf 4456943)) (.fork (leaf 4489711) (.fork (leaf 4424181) (leaf 4440565))))) (.fork (.fork (.fork (leaf 4473333) (leaf 4407799)) (.fork (leaf 4456951) (.fork (leaf 4424185) (leaf 4456953)))) (.fork (.fork (leaf 4473337) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489723) (leaf 4522491)) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573)))) (.fork (.fork (leaf 4489725) (leaf 4407807)) (.fork (leaf 4456959) (.fork (leaf 4489727) (leaf 9663807499))))) (.fork (.fork (.fork (leaf 9664815120) (leaf 1204235)) (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307)))) (.fork (.fork (leaf 11543085067) (leaf 11677319179)) (.fork (leaf 12080021515) (.fork (leaf 12214255627) (leaf 548875)))))) (.fork (.fork (.fork (.fork (leaf 14362001419) (leaf 15033171979)) (.fork (leaf 876555) (.fork (leaf 942091) (leaf 1990667)))) (.fork (.fork (leaf 9663832080) (leaf 9866182672)) (.fork (leaf 83572547584016) (.fork (leaf 9663963152) (leaf 10939924496))))) (.fork (.fork (.fork (leaf 94567664025616) (leaf 95667175669776)) (.fork (leaf 98965710602256) (.fork (leaf 100065222246416) (leaf 9664159760)))) (.fork (.fork (leaf 12550537232) (leaf 9664225296)) (.fork (leaf 13087408144) (.fork (leaf 109960827043856) (leaf 112159850332176))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117657408552976) (leaf 14698020880)) (.fork (leaf 123154966773776) (leaf 9664552976))) (.fork (.fork (leaf 15771762704) (leaf 9664618512)) (.fork (leaf 16308633616) (.fork (leaf 136349106503696) (leaf 10200743955))))) (.fork (.fork (.fork (leaf 10201751576) (leaf 286739)) (.fork (leaf 1335315) (.fork (leaf 11543085075) (leaf 11677319187)))) (.fork (.fork (leaf 12080021523) (leaf 12080799796)) (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 1204283)))))) (.fork (.fork (.fork (.fork (leaf 548883) (leaf 1597459)) (.fork (leaf 1204291) (.fork (leaf 13422362643) (leaf 13422977096)))) (.fork (.fork (leaf 13690830867) (leaf 14362001427)) (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 876563))))) (.fork (.fork (.fork (leaf 1925139) (leaf 1204331)) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339)))) (.fork (.fork (leaf 1990803) (leaf 16643981331)) (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 10201030680))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10201096216) (leaf 13087473688)) (.fork (leaf 109961363914776) (leaf 117657945423896))) (.fork (.fork (leaf 14698086424) (leaf 123155503644696)) (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 10201489432))))) (.fork (.fork (.fork (leaf 16308699160) (leaf 136349643374616)) (.fork (leaf 11677319203) (.fork (leaf 12080021539) (leaf 12214255651)))) (.fork (.fork (leaf 12215148598) (leaf 483363)) (.fork (leaf 13422362659) (.fork (leaf 14362001443) (leaf 1794211)))))) (.fork (.fork (.fork (.fork (leaf 15033172003) (leaf 15033720928)) (.fork (leaf 876579) (.fork (leaf 1335403) (leaf 16644333688)))) (.fork (.fork (leaf 95669054717996) (leaf 98967589650476)) (.fork (leaf 100067101294636) (.fork (leaf 11543207980) (leaf 11543273516))))) (.fork (.fork (.fork (leaf 109962706092076) (leaf 112161729380396)) (.fork (leaf 117659287601196) (.fork (leaf 123156845821996) (leaf 11543601196)))) (.fork (.fork (leaf 11543666732) (leaf 136350985551916)) (.fork (leaf 100067235512366) (.fork (leaf 109962840309806) (leaf 112161863598126)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117659421818926) (leaf 123156980039726)) (.fork (leaf 11677818926) (leaf 11677884462))) (.fork (.fork (leaf 16308879406) (leaf 136351119769646)) (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180))))) (.fork (.fork (.fork (leaf 12080144436) (leaf 13087703092)) (.fork (leaf 109963242962996) (.fork (leaf 117659824472116) (leaf 14698315828)))) (.fork (.fork (leaf 123157382692916) (leaf 12080472116)) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 136351522422836)))))) (.fork (.fork (.fork (.fork (leaf 12214296630) (leaf 12214362166)) (.fork (leaf 109963377180726) (.fork (leaf 112162400469046) (leaf 117659958689846)))) (.fork (.fork (leaf 14698332214) (leaf 123157516910646)) (.fork (leaf 12214689846) (.fork (leaf 16308944950) (leaf 136351656640566))))) (.fork (.fork (.fork (leaf 548923) (leaf 1531971)) (.fork (leaf 13422362683) (.fork (leaf 13690830907) (leaf 14362001467)))) (.fork (.fork (leaf 15033172027) (leaf 15033917536)) (.fork (leaf 876603) (.fork (leaf 1532011) (leaf 1532019))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16643981371) (leaf 13422362691)) (.fork (leaf 13423370312) (.fork (leaf 14362001475) (leaf 1794115)))) (.fork (.fork (leaf 15033172035) (leaf 876611)) (.fork (leaf 942147) (.fork (leaf 16643981379) (leaf 112163608428616))))) (.fork (.fork (.fork (leaf 117661166649416) (leaf 14698479688)) (.fork (leaf 123158724870216) (.fork (leaf 13422649416) (leaf 15772221512)))) (.fork (.fork (leaf 13422714952) (leaf 16309092424)) (.fork (leaf 136352864600136) (.fork (leaf 117661435084876) (leaf 123158993305676)))))) (.fork (.fork (.fork (.fork (leaf 16309125196) (leaf 14698594390)) (.fork (leaf 123159664394326) (.fork (leaf 14362173526) (leaf 14362239062)))) (.fork (.fork (leaf 16309207126) (leaf 136353804124246)) (.fork (leaf 15034179680) (.fork (leaf 1794163) (leaf 1990875))))) (.fork (.fork (.fork (leaf 16644792440) (leaf 15033262176)) (.fork (leaf 15033327712) (.fork (leaf 16309289056) (leaf 136354475212896)))) (.fork (.fork (leaf 16643981419) (leaf 16643981427)) (.fork (leaf 16644989048) (.fork (leaf 112) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x3bb80ee80ef72a82a16501dde076803ba81e040efc051c42e1219651ffc8fff03c21559d172e06220311818900c4c0fbf02e301fe9a95e89ae04d7813600a500522029281f0daac807ec5f2e81684194e1ff6473a877d0767d562854f12dc25b241df00a38851d47ff3545caa688a9e25b8154210cfc059e2aa781ea00f4c54af6a7f026b8135e2073a0b7051d425c814100f06051c47ff355000f0c549b69b3226b8135e16dc669d92a203e0414710b86865a429281498a95ed45946270313c0c5007f44b7f46c7828e23ff9aa5854af43f6a1ea10b42543a0ffd051c47ff21360149e05280291014941dfc85a102ce81dd91e1c878043c195471a80e80a27b228dc6468701a48a6d0ce8e0a388ffe42330168c0b44550807eb03c39912887ed2a33a19e8a6cc85252a32a028a5b801ff8a10752be1d9e078403c083bbc0eea0fff2a7e0782828e353307ff41da00efa0786028e214751ffcd4af44d7026bc0a4a078503bf01df0a9d6892e2a7514f3477f553783bb41475153c4b702a7123c390a6005052a6ea073828eb2dc0a106867e9fd9077da995076803c208e750f020786028ea1df80ef8050428b03323196e0051c47ff352b9135e04d8a3e304d802fcd459828e23ff9a96c89af026c03bbc0f08078107ff81e090eea076803bf152e1153c4b7003be01e1a9a043bf90f0d483a1dde078403c301dd41ffe078243b401e041ddc0785076781e0c0ef8548a43ba152700efa4b70103983c390a3a867e2817014750eec85a3a471077d2a2ca5b710da48da7436aa33fc0d060d0e068f01a500d0c119708b80fec00b34040048f004718200211c5a8ce88170224811280f220403040703c99a8b2d47b0787a168891734b8a0a3a84b92a35a33fc0da4202803cea19f80b42050429712ee790de0b402037881c1a810c1a241a3c541942ca52ab83bf1519077f54ffc3e541df4a546d2e702ca01674a848d45c2a108f0e828e23ff90cf54b920ed00775077701e101ffe078243c081dd00a3ad43c0767950f5153c4b700787219f80f0c536643be014750efc059a03bb340b80a0a52e842b8126aa338c1e1a9cc416501d9f50e60cf55086a86e8a9ea78b051c69cba1684a8628a4e2a168f0ea9e4a14711ffc867aa857064d2a10d424832681df496e00784077f21dd4a843508ea7e95016a7e85405473b051c428081e040f060eee11cea12e41d9f506210cccfae0f0c077e2951a16509918840042e123ffca8168534029b01f910b3b4f8ea80ca39d42ce81e01a7fe1dea40514f320eec85a203bf14fa4a5c48fc7a7c906d246d3a1b5119fe06830342834dc0d5c0dbf037281ab63554f180a79453e529f514fb8a7db4f3a10dc1e820efc52a442d1077684370f4e8239211e40ed485a2a5c5086e0f510fefa7a30fc643e4222980c5c0aff436421b250d948d96467f81a040d0a0d0e06ab0371c0dc0069d0358c6aa87ff81e58a5cc1fda1fff3ff210dd4b8a0a388501a721086e0f1153c3454f01dd40ee8239d43c35366876783ffca76e844803c501e441e5c8798079b03c990f3a85a1a58f051d42e1a19691ffe0eef29cbb4e850b9c0c4e0627819800cc2079c07fb21ff917fe0504033f016840cacd2e2645e8eb683c081dd40efc07840787214750a0852e342d0a39d83bf52a487ff81fa90fc40fd703f483c9c0fdb4d520a388ffe433d12dc07e583d8c11ceb4e1c0fdb4d9a0f0c077e2951a16740a3a878043be1233091663d91645c236fd19fe0d56283183bd90a0434442444a4e5c0a3ac889437881ca80ec0100a29b381de5145c0a67428494d943bd4fa483bd54d4c77f422980c5c065546dfa1b811b8c8cff0340834381aac0d5e034901391139c88d74fbea22d9f4bd4cae951c147596e0077e078721df01dde0ecf03c201e040cfc533d42b814d0042be534103bb340b80b470ec27aa6f7da0a388ffe44d75335828e214751ffcd32b226e214c4a05cd33344d79347489cc1471a65e89ff0218bde1a9958147589b88a5fa4c10594077b814711ffcd31c44d7026bc09b0077e03be132310c9a0efe43bca3bbe5b243bf996e0078303ba03b3c1ffc8eef03bf03c390b3c05a303bb21df00f008572028e21475a6085301452f814c49a7616d81cac3dc8828e210c413ff1cea0a3a8f0e433f016780b460776428ea1e010a0852ec0b75a35d90d788cff034181b481b8e06dc08538faac965c1de622e096d848620d0ee57ac12e6930c168695241e910b454a92a12e1fd6a040078603ba814711ffc8fff295a14b2d135c09af026c014940f0a0ef703c121da01ddc077d076781dd00ef807832965147b03bb43bde96441475125d4b1a473a8768a557051d42819324120148ebe475fa1d810ec486ee06ef81bc40de80dff038901c400de0074d0707c4ba83b401df00a3aa39d433f01410a54c89ae22b483bb80efa0ecf03ba01e1695253fdd9ff641a60f02077c028e23bf9a52084f921d78147185c6851d4326819f8a52c892ea46f5263028ea1410a056851d4298d06ea946a12e4a50f40baa50a051d425c94a1c0eec8503a4710466293151f2828ea14c00a64100a475f23afd0ec0876143b121bb81bbe06f106f301bd01bfe0712038801bc00e9a0e0f29352119809723e951dcf0f8dca4bb483a7d2a3b9e2467013010982c6c8227b879ea9072265e92ec81cc0a3a8f0e433f505a83c281e040f06077c28ef94959a41e14761dfed233028ea1df0a48a85310834a1c191c1c86f106f301bc00e9a3b9e1f4a8647d8d901de20a38851d691f148dd0a0247194b9dcc20828eaee790de086f103b0040282e773fde0a3a8f0e433f05cee7ed4147509f20a5e052f814100a04077c028e23ff9a44e867a03fe51df828e23ff90f06077a477b3474d0a2208571dcf21bb50de0d101037701bc40e500e8f03b0144a10ae0466a46130f5b48ce6d0230dbb0ae79177051c428eb47c909f20525027f014040f9251fe47df83fb80f8687fd426c819f8a3ef3fde1f2e0f8f028ea3c390cfc51f71f554fda828ea14c420d287066450344b83bf01e140ef8515f03c181e040a3ad1ca28ee2297c0a621069438221c190ddc06f1038901bc00e9b11be0a388ffe433d507d9a1e1474c9fee87794677840298dac876042f93e39828e214751ffc8504028103c390cf4471968808ef6828e23ff9135c0a4f0294028fc0a44516b68b811b590be4061c030c030d80a3a8ffe611f81de50ef08eff644b1458140508be625dc21b491b4c8da7436a21b5514ae0502067f81a040d060685068701de91dec8689068f034dc0d5c06c206df8373c0d1a0d66035d01b140d2806e5035681a18a2e40659664401e01a31086f103a481d8099e20cbe4317018e64a2c1bc0672a84014238a11c9115e08b6022c8111410cc85490477a2b79103c3e80447b02d98081c8b4e05bf32271088c44420ca00c9f928b051d452f841a52272c89d0ef1051d43bca1de1912c5164452f92274834d1b59a2c0a0286894877aa897051d842b8d0f0773c86ed437821bb80de20728074781c180ec0512842b802b9ca26c078328a6a1e04834c1e040a38851d47ff240289fee8502028203c390cf40eff689fa3bd9a202f5b60ef48ef66880913717a76cb6f02cc036d924e12d8a0a38851d452781e0c0f0210690805144b01e1c85049fe5077a6894880a264542cd9dffc14710a3ad103288384e55358010e948050fae47f6c8502028214449149e052803c183bd91e1c878059be05edd2e5680a20f06051c47ff23c390cf4337c2131280a1a2023d13445307c68239219690b4805a59181051d45333c5fa87fa2cd87874100108e2851c4787280a10da48da646d3a1b510daa8cff034081a0c0d0a0d0e068f034b81adc06c806df8373c1acc06c5036881a500d8006e503568363c0d0c11972866222d808b804590206215d811de889e1e89a1048a1a850980a55051c432ca1478144c04ed0daca32f90cc8329e08008471428e219651ffc8fff0236a235d0820040c441f81078a15c851e051301448197c88ef444f811f0136c22b5463b8193816dc0668611601868185c468a0add17394238a14710cb2a0284369236991b4e8cff034081a0c1a3c0d6e06df835980d2806e50295240580a140cbe501308ef847f057e8200214710a480a4e029485abd9b948dc74372a33fc0d060d1e035701a080d58338f1f4a07df41f3e88a68341051c47ff226b8135e04d825b207c5828e233bc149c16af4372a1a0c0d040f0e43c201e18a0ded06d48b801669e66481ce81854198834c14750a0834442810a1df81dfcd020689707a243d093ffda25c100108b83fc2422902298081889b6041fbe99a69d8f3e83b4140bda05c8ef70767814751ffcd02f4248014c4a05490695e2fa1e0c1ddc077d03ba0383d9ff686f1037a0215ca000074d03ae01d881dfccd3b082b032bd0b34498e03bcace0c9b940780658431d9095f80ae60b6e06245e84540b80ed140b692da14760a3a973b9fe93fab9fef0472428ea297c092c049403b401dd5a23c1a140a14653e20d33fd210ae0768028ea19691ffe5014433f019f019ec07dd0331322803b048e7599c28eee03be03ff90efa4f6a1dcf31c480de0be7103c021bc41dec8706083493fdd0ef4b43c46134de0a450cffd8834b228038345d95dcf421b83d2c383d689686f403b13bbaa691219340f0a0eee03be814711ffccfda44d781df81dee4fe827f103bbc99ce3bfa157c4fe2077783bf90ef28bff9fa10a9e27ee93f711dae4b730edb0f669a630eef25bb0779877b81df81dde4dc027e9a15c07f7a3bfa1dfc8ecf03ba4fb38200a11c90cb4ce0114d78a4e97fac06f11e98a19610ec04d3026f6319a16e388644023c03a5d0cc4b42343770a3840b1c0712072b81cc0156c84c1441b8542a7d8214719c34e5669c3289972712b39940f064ce7428e217091ffc8abe05ff830989f22852902918465d09243545469321a556e120cff0342836d80d4c0c3f46070303c098405cc45e318be8200211c50a3885c247ff33b309ed044dc65b58ff8496de4f6a2321219e40a4205240b57a371d0dc886e6467f81a040d0a0db606a781a98187c8c0e0859a13080b9884ae04cfa1031088808ef444f010e80b511f968e240b2e0f01051c42e123ff99dde4f0746070303c90c68bc602f113c4c3ee08cff068f035b80a54850927aa21a5525fe62fa08e28472428e214750cb2cf300261013391a9e86a84354a1aa90d0206830342834381aae06e406b38375c0d8c0cbe5a1d019c911de8b67047b014280f0089b6238911c4013be3d2d423d228bc77b4100108e2851c432ca1a910d4a86a66620a1a040d0606850221811100d1c0d66037501a080d5806e60206223bd197c889e0285019c908d489b605b38277c45f414710cb2851e028a032f91b8e877a467f834dc0d5c0d6e06db4910828e23ff9187e8db646dba33fc0d020cfe069301a8c1a9c06d206e381a200dd004c2276da14400a224541477b218a47ce23b9e8bb1051c429085abd1b8e86e44372a1b991b9c8cff034081a0c0d0a0d0e06878353c0d040da7035301a58098404004238a1709133e967a02672111008188bc60477a22780b98843a05d3017484174100108e2851c47ff2215c5274b44b0378837bc0e2c0719072783a980ec004c4274ea14840a4816af46e3a1b910dca86e646e7233fc0d0206830342834380d5c06c206db0353c0d0406ac06d381a980d2c41e6430c81308133e967a02220103111de85a87d0104714239214710a3ac6d65f432121808f04e7b467f834980d3c06a306a7035581b8e08ef673fa36dd0dba86810342835780d7041ae077b228bc0ef4850a22ee1fe382e123ff9187ece1c993f0ffe469b81ab81adc0db6061fa1814181e077867370ee150a122ea14de5051c428eb06b81dec8a2f03bd266010a14066e91f107830b85139709cac0eff670a81e01918217149bc3051c42948148c09244de25b8497148200211c50a38865947ff230989c4816af270c25c510da48da646d3a1b5519fe06810341834381a1e0d1e06b7036d80d1c0d4f036281a940d0c0c3f460781308197c98b3428a0253c095004ba02952d67d0818847d0473023dc105c846a5e89a2afc117c858902c50ad7a70d077686e3a1b9519fe068306db0369c2e283b7421670bc606079f6f84373c0aa70787799ff092dac8e41193215ce33b119df0fee9672c06f19bcb3fbd45ff82b9c9c0229af149d2ffc00de23d31432c21d809a604dec638387788239214750cb4bb9e638901bb51bbc86f05d3288bf90ddc0ddf0378919a10e500e8f03a281d8008f02d54126510fe949d2a4dc535e06f103a301d240ec137220eb83fc5669622f4a334c8e1859744dc828e337710a523ea82d5f051c422e014442e8a4dd2467f834981b8e11971f21c26782002347867d6846d42288465d081884439863051c45273ccc8239214758cd0bfd6023c032bd5aa84b7214cf0a9e0c4801e0c1d9e077426c3a215c9b088659432d23ff90be405f90b6e21548154c06d246d3a1b5519fe0683068701b201b6c0dcf037281a182d5e117003bb2a4e968962937269d8a6bc51e246871e16a11c10de207794227126441c9e074103a301d240ec0077a66ac03bfd77ec0c260331230fd0cdc21c3197d04b9269d9360c9361137208008ffe42f905b710da48da646d3a1b5519fe06810341834381a3c0d7606e781b140d2806c0037281a182d5e4d425b8c3238c0de20706072781ca80e82074903b013540535e28f102382237d9362077943c0326440ef4cd5802aecd3f832ca2af87d3a231f065f2a8450cdc08bf8fb5051d432d2641910ce06ed46ef2379d7ce206ee06ef81bd00e240eb603884d3a83bb2465c936326d60a860c2602aa281802b6c265e596c1d38195e86585f1a8299d0ce80a374331219a9379534743e1419696f4086321dbcc6f182e1adc850c8c0ebe45cfa1bb80bbc0e8f02aca16382e05324110ae0eef077b93470787412e65b2414711ffc867a077701e140f064d1403becc8b828e333ad149e052503bf044e50ef0877403be83b3c10dc3b9e43bb237790de48ddf06f301c801c7c4c8a501421b491b4e86d5467f81a0c1a1c0d1e034a01a18994c0780667803bd9166d26d218af221e0a3a896705171223d0c9265460efc0ecf03ba133941dfe8ae77f7b051c455f133810a02086e0eed0ffe43be812e410dc3fbd5dcf21dd90ae006ed46ef21bc10ddc0ddf037881bd81c5e0728073f83a3c0ea20e4e038b01d808ce88be6101421b491b4c8da7436aa33fc0d0206830687034781adc0db606e7834f81a9e06b6037501a500d4a06e503430465c993e899703bc332980f00cca41d3622cd816de49b424478ef682cc0f2e0237419659924877a633c8f1e2644c14710a3a8659432d23ff90ef284c40613030fd181e0778465f2130a626c147598083bda1dde0eee264201df41e1ccb701dfd0b3689b94134197d0659501d832f916cf247e980e4c2f03bf03bdc0efa0f0e4767844e40f06051c47ff219e89888078503bb214710a3a8659432d23ff96ee885f205f3080a10ef2bbd50369236991b4ec6a343bc23bfd19fe06810341815c08d608db6069f0353c0d4a06e5061301bc4187e84c206f781c580e320e4f075301d80181e04c4065f219b8316685140331266012cf4050e24cc2273c259414711ffc850097fb065947ff21a8d0d4886a54353233fc0d0206830342836d81a9e0da70373030fd922e898e1a4ec67e0d2b0f0e428e23ff90cf40501076781df81dee077d236b217c877aa0785089c81e0c0a38865947ff280a10da48da7467f81a0c1adc0db6034a01b948d46877943ba03bfd0ae011970613030fd181e0cbe428a014a98354d67e132e0ef703ba4c038517453283bf01e0c97040785076792ff03bb417e238cc1df408e28472428e214750cb2865a47ff32f0c1e1c867a028091c65405085f20369236991b4ebbd5067f81a040d060d6e06e781ad80dd4069403728465c7c708eff437881c180e54076003bc32f4411de8486023d2143414ce8510972f04714239214710a3a88e6047b011e90ef485190285066010a54866e233c8516828e23ff9149e0528051f814880a4a46d642f9030d81e1c84714239214750cb2865a501421b491b4c8da7467f81a040d060d2e06e781ba80d2806e51f1c21de10de20706038b01c700e54074903ab01d80972408ef4243011e90a1a0a674517014681dec8662609a3e228239214750cb288f6023d21de90a3220b5044f8660116fc866e05a7032f911fe8c5721c104661bba217c877aa3e38437881c180e54074103a481de18d531c620a388ffe426c4af3825ccaf9828d0bfb5a11c2a7a4c6c1a598b028d0e06e716af83692369d19fe068306db01b942d5ef4ee0a3ac240965d3d3b59c61229877280db646dba1b7519fe0681034281a600d720d7e036901ba41a5e069c06af01b580dd006b8259c92d250a38cb310cb30471428e219650a54c22c42890289811dec7fb465f2227c0b5404e9062f023fd8d94271a0a3885c247ff2307c4e5e85cc450b0317a11641478142c347c197d0f0e428ea3ffc95f28a66029601e090a38851d47ff224b820d284940382a1c191bbe06f1039001c780e9a468f482b0215c933a077403c181e141d9e0776477b2166813ee4b0903c032a207a8c16dc40a1059e8e21051c43c181e141d9e0780477b2117013ee046d5e6612a202db8cfa20a3889f7027f07c6828ea8e750cfc0ecf03c181e140ee8051c65282293c0a500a3f0291014940ef0c9b107ff32b700eeccab603c02167889b8861c24400fee90de2074d03ae47b9832ca19691ffc85a31b8c313710de205f20b6e21860186c074903b0126840da48da646d3a32bd0cb08cff034081a0c18dc062906e781ba80dca4abc43370339c197c98b616fd0659432d2198969088cc605b31291820023ff994f2845c254312a20951a3cd50236af5181a3c8d1f4b75a33fc0d020c37034f035580d640d97254a2229895368539031801555928c9d0a0b8485cc42a308a357aec857a029d439f82e125cfd136c340f42e2014e42cfa12c622e08cfe467f8347871f2235e8f8a84506a310ffe42fb05b711b4c86d463e2ad4610d020685044f835980d5a09b6681f077a653a25b718f8a889f6a310ffe445311f1494c09170442f833f90d008682467f81a040d06057202a1835d80dd406e50553aea3c0a730e860b84846e468f2347d19fe068106ab01a701abc1f7d1a0b827190b9884a042a3014e9ebb43ff90ae404004238a11c90a38851d47ff326c493aa077642d1815e06e30c8e3226e21bc40f0085f205f385b710e0c074903b0126840da48da646d3a32bd0cb08cff034081a0c18dc0629068b034b81aec06c806e781a341a7c0d66036281b300d2806c0037285abc93c049f4077b3283091d08510028d0146408f4bb57447b02d980ef488ef427d0117409e4858c421284b18239219650cb48ffe4284833585aa806626334211e97734866e055f01218169c0cbe42ae819a10a860c2e02aa215b50a7449f3088b49a90a3b0471428e219651ffcbc64422f02d9c0b680b17465f223bd15ec0579050b819a1185c12d96337014824d5c215c0aa005521be28f0b508e088af0227016310b008b66771949c242cf01e01938c9170467f21a090d0c8cff0341834381b6c06e5036a85b71ea44f5e10a3896dc5cac3d40a26e25b710da48da7436aa33fc0d060d0e068f01a500d0c119708b8126b43bd4147113ee49727a27059402cd01dd991c6a7fe0a3884fe7531052609e5058891010a2e02d1926847ce20caf4c83019146b18d0c61d6c86ee037686419feb4100512ce04dc027aa1098b5dc11c90cb48cbf051ba11e04de485ae90c904015a18a1188c7441d3643fc14711ffc864d033d02fbc1ddc078503c1926040f020fff24b80782828e21404166e0774076783bdc7b2e851c47ff23ffc135e0a4f03c123bdc794af85a08da84522e9b051d477f325b1125c1dda0ef8051c47ff3249909b00a3f0291014940f08078624af01dd41d9e07688d1b0ffe42ca03b3c0ee80776477b82cf80f00bd91636a836fd0dc086e2467f81a040d0a0d5603590365c0da4069c06af01af40ae5250a127e5bb20800c1ef1d71040c8200217092dc2c93042e2018e80a8c0aa7429d010310940083e20f782c5d3efa077a457b015e8273410010b8485cc429c818b0154e8a8e0206210400822fd4e1d9e0ef7028e324818e3422817b251890655f065946d32369d0d020683037501b94238832fa0b848ffe43090404d187e8bc602e885cc828e217090cb28ffe4295230fd144e051402e88303c197cbb854372a37397d50889f0341834380d580696080727f8d8d940af72d3d0400428e217090cb28ffe4295230fd0ba20c0f1dc2a32f9113e06e5434181ab04042403a0a3a8706039501d808d3ef8a66e30c6cf8e4310bf08cb814710cb28ffe5f469230c0c42862048260184091a29050066711968258e14aa0cb28cbe6157ac74828ea1365f124465d0b300d26467f836fc0caa8654431c018e8d31c35b97cee35be165cce260a3a85be453305bd837701bb5dcf52290913cf0d210dc3c3e080084715e8e811b9250611b60b848d26434a233fc0d060db606df8369c0ca88655431606d447c9817321a3cc6840d21051d5ddb2299878be86f103783b9e8298bc38a44a8706823922df91d1e86ee038203859fecd162028ec1bc5913d22450b440b3e0fd107a242ce87a3828ea28b8911286f103b004028cc041bc0773d14da0cb48ffe46630303c0cc4866845a726fd83ba487e83ae3765a3e221bc40e0c0716038e01ce00e92076003b203b388fe08eb6437701bb40e5c073a039f11ff90be4077503be11c841dee344407679217c77f4335d750c17090b9885fa5dbd06d287ff217d817ce0785028e23ff90c2c484d4527844e50f06077d03bb21de17fe096dc442b920442ba41e0c0efa0776432ca19691ffc86160b6e21b491b4c8da7436aa33fc0d0206830687034780db20db6069f0353c0d8a0694035281b000dca068608cb85abc22e00574455f015749012077964088130c90408b5705bf22dbc7796866243028331a359419650cb48ffe45771202c0cc48cc602d7032f916fc861105b3015b908803e158ec9051d5c7b82bb89016198045174764a3f02309dbb1c19651ffc8c26061fa13080c10be5906670166808dc84506e130ecf03be01dd63f9c11c51b6c86dc467f81a0c1a4c069023f888ef83be91c9077f4227c23541dd41dfc877d076783bdc8fb085f2082b21d390de80de78e4b0659447facdc81a5c904c271b0401432202dbc0b2085924215054d823931a8823d432bd191e078503be11b388e42077663e321e0c2db88da7436aa1a0c1a1c069403430465c22e11d920b3513728f1e1b560a3886f0038081d340eb847aa44d70293c0efa077507678dc601dfc8ef703c281dd920ac293a4657a1df00f06085706478166889b8c7642db9475f42f9032bd0cb08c8f031481df40f0a07830200a11c90a38c78d4226011340ed20f1f0793a3c790f1abde30b6e213e80f1086d542cd022981a1c35157a270471428e219651dfc96dc43692369d0da886d5467f81a0c0d0a0d0e035701b200d280d8f0343015d88ee085060507014200fa08f8e6390813e81e7e88a609c94768442b82a980aa4476a08b8474a83b72d2963a543b3c8eca44848e951197028e23bd90ef489f702cd3bff876791d1910ae0efe63a9a1e480fb007d903f311a3c8d1816d80f41474d23a623cdc1f7e44dc6346472c83ccc72ba3a523bddea9c4158195e86461df887768200a11c98e5a844c022683c7c0f240799079b83c9d7bc647380f11059a1e6637c0828e2170d20ac0caf43230323c0b340b9f478f2174013eef89e0efb1c9a0b343d3e1f7c0fd6626e31c840b341e9a1dfc877c226e216680eec99068d190d3f467f8371c2d5e0d3f634206a082cc8f26a2c7c4dca38a011c1752c469a74fd0dff635b070285ff8ffd5dcf41c110e0c8e0f437701bc40de80eb603a681d89b90c11c90a3a865a45ff814106ee446a91feb0c89d20d23d314378919a10c880760023c0d08d0cc4b72142c70a3846b6a3a5e0802851d474ba1d310e9a86ee06ef81bc40e600e8f075b0385c1cbc07601e98a1961779e46815dc5a2df9146c064302c102ad90a9c842a0214091fa32944dc867f21a1919fe0d0e06df81b559ca45ac80dda8de7437701bd1d04c1001104c12828968170e0a3885f20b6e219590da486d54b95a3ad919fe0d0e04fb81bb81a3c068607d721bb41c7ef8420ddc0de6074b81c52349432f90c2230fe080286f003808389c323ea09f785b05968d4306ed46f3a1bb80de8071203a746929e063fbd851bb58c832ca18ba34dc11c90a3a8927024a847a901dbbdf951891a490e2487144377037980dda0702470305c3555f87f68260c147509b2f37e0b3313728d0eaa3120ad05c2432ca180c2aecae50546234836e430cff034181b71fec411c90e0c07498cf5068103428353c0d4c427a2cda2dfa0a38865942900289878f032fa166cfe121ffc85716dfb0ecf077f2a7fe26e410015b2e05431a17856da2710ffea32f85c2823921c180e2c071c039501d040e9207562326847a867f285552f008cff02f2973c82e1234fd0d408cff034181b480db816780b990a9e22c781e140f060ef78c912f840a3b424d025ea12f189bc1dea1ffc84b91319908fc1dfe8571028ea2af88c4684d922e23090008e4851d432d23c3917fe293a549b8d12c535e3ff003788fa190cb08716038e01c900e82074903ab01d8008f0051920870299d19ac287e08008471428e23ff98c0a8449044b0100c11ce0f1744d7842fc184c3d3b46db236dd19fe06810351835380d380d5e028e2b1e00984099f4ff5a1e310a3c341c68070ffe62e123318181e3444028e214751ffc877944d784310217e3d3b46db236dd0dba8cff034081a140d460d4e036901b0c0dd006b822e22f5b48aac45db078723bd95274b44b03788fa194e54a6db451782d380a1206684314c5d8828ea14100a043ebe1e1c8ef643bc22ffc5274865854d781bc41d6c875d4cc021bb81bcc0645038e838fc1d2e0714026e098e44f7481cc873a1dda0ef0851c428ea13688b748a3f1786a14503bcc3ffc227237ae22c08b4047a76af0d5397836d91b6e86dd467f81a040d0a069e0351835380da406c3035c013088b3c207302ce30e74689e344e629c8f3e828eaf5b48b2487794787214248aac05041a258f4b51dec8a2f7d0d051c489c8bc15e9dc14750c9a458244d7044e50ef0c5854298040292d64c89e0a3a8b3622b20776a2b6c57f832cb0ea47ff414758af684660b9dbc588239315c90de2070603a481d80201405c05debb37c837801cc80e9a3e951e1fb37c82b802b9c8a2034448ad13b4d0a3b078503c183bfd1def158e0a06ddd27a768db646dba1b7519fe06810342834981b8e06e8035c11484166d148a08008471428e217091ffc8c260288814a90984167a04cfa1339081884440256823bd0b9888fe023e8303814ee159208e2851c432ca1478144e05140477aedf465f417092cf43d6e099d0e2703a68647d7d2ad5ca08e4851c428ea1c180e54074903b00299d31e40509023d214a9090c05b8028b219b9dc5cdd203bb414750a06050203ba014710cb2877a477b21dd97ada3c781dd7a32f9193c0a26139f21428295414750a600532080523af90ec08761437701bc41bcc0712037801d340f0644f6227f913c877fc3ff9555286e15f4a81a0c7c4806dc082f07c3a25b047082e1a3db9323ebe958969051c47ff2f4ed1b6c8cff03518353888de8c260c8fafa540980894e19bd03bd90a2240e60c42904c06070303d63a410016744170a0a3ac4694677814b40a5c05300299040290cfc0cf7033e83af91d7e876043b121bb81bbe06f1037a037fc0e240e2f071b81bc00e9a0e0f225da15c00efc0eef225e2ee78b904f030b9041e1625acfa5408e0be240260240c1eddc1dd2259412880946baf20f06051c47ff31235135e0a4f029281df8891e0efe477b83bbc1e1c877943bc2f2941dfec49d442b864187bbc1dda0b86be3743bd2fa3c7c26077655ca0f12d0bd20b9f5a39a3058176c04d209910eef1dcf446f877b81df81dde4481442b8ee781dfc8f0e6241864183bb414710a02f65288f6ab94028e23c390ef489fe78c507764787214710a023d8c2239245c067bc21b84299447010633e829fc2446b8c8fafa540980bad00ef33c0c45738effa156a11980f0a42c903bf03bbc8620878302002100508e4851c428ea19691ffcc3b044d7013600a500a3f0292844e51dee077403bc2140c87680eff457383bf9885488571bba2ba64535e37721be2811c111bebe461a188dc61526e047a4533a3bd90de208bf028701c703300840e51cd23398103c0c6e1d6726135083c0d665d05a1a041afe15760cb28ffe6205a1b491b4e86d5467f81a0c1a1c0d76036c836d81b7e06c00343015590aba37cd02a18e81d0f008440056b018750c108cc6066388ac10caa06f11b8c0f0ea1f303c396e3086f1038301c700e8c074903b010fe90dda8de7437701bd00e240eb603a743c7823921969320c2e991be2811c111bebe46023d28cf877ec23664cc0222fc0f00a39a46730150c18dc439b0aad05c261e7233fc19fc0d7e036201b4080dc855d035e21af5740e8683034281b700dc406545bbba11c51ffe063a06378abbd09142dba0b848d7606df82ab90aac865542a2339082e123ff920ac3970432c232bd0ba004a306370dc700b98897e43c02307c0a88094e0b75a17a1261835da157c439d44370f5dc77f50e721d7413f43bd414751dfc85030573821ba1d1434990d2cb454067f834381b6c0dce410b3444873b0d3703571894834e03578c4a4ea05bba42a7a1ccc6135224035da0a38851d47ff23bdc0ee8431602818f2941dfea15f21c41005d0cf216af549401b95229101ba0800851c42e123ff910ae4363433d05abd1e1c8dc7437221b950dcc8cff034081a0c0d0a068903628369c0d82055d21b4817310ba0431d1d6721514083c3a07618f056d8200215106eec8aa7420f010482194147186b63774478730b59687884fc051f3e4b8200a11c91ffcc330467f836d80c4091ba1a1e01de56e30a9af174c8a3c4689606f11a18811e9785a84705f2301c300e2c071c03a301d240eac20b5077b2623c08c2040e43c02efd8103c239a5d6730c9518dc056a02aeaf191237635fe080085c246bf01b480aba4325420902a9d0a8805cc42e8431d820023ff9759c8545020f083a1740e8c26687905c3440f029d8154e854303c02a8c56cd50c452f8c8cfe467f835d9edbcf92028e50b4086108783043703bf97aee0eff5dda9906828ea140c0a3ac2eb43ef10bf9157c3fd05ba50ed35ba4414711ffc8fb659d88f07d0de20701070f0389c0eb80470422710bbc85dc867a85db42ec85db2774215d87e097b1851ca17383bf96e9434446e910a9e03c190b8985c2a31a43763c3a85aebca5077facec4783e86f10380838781c4e075c215d84709bba214711ffcb43c4787260240cf4f0ee0a3a89ae089ca140c7f74be7d0378c2c382b80fae50de206f0039901d36160c64185274ddd21ffc877e077785c7d2d663ba81dff0401428ea170d694c84da082b0efc5195e85cd05ef825fd0834129a0dca86836e5f423e427c81e140800851c428ea3ff9851a84d80527814a0147e0ef703ba01dd90f060502028203bd91e1c877a602c0fa3c3ec2be131e5aafa5d107c083f046bafa9009c4195684c685701f5ca1bc40de0073203a681dd90f060774028ea3bdc0efc0eef2122909cc0a040504077b23c390ef4bd8c1e4b8f94c1dfebba81dfd0857028ea14080a080ef6478721de97b183c9708b803bfd78683bfa0cb290161f5a218f865f41e0c1dee051d43ba01df81dde07766122881c01e1cbd8c1dce8465c0a040ef643bd301a1792e3e13042b83bfd847e3bfa10ae043119c7a3bf96f5c0eff5deaa2b9e120c14710a3a8ffe433d424099d8b39682820f0e8573bc349fe3a15c08158885703ba01e0c1dee051c6119a293c0f0b088a0f0a077661112f54c1dfc8ae71eb68eff8238a14710cb28ffe429521448144c08ef465f216a98d4c10010a38851d47ff21df81dde077660eba19e80a4205240527014a02d5ebe2807872f54c1b8e86e44372a3bf919fe0681034182ffc15ce06ae06db035980d580da7077fb079909b2293a549b8a6bc0de23ff0038b01d807a6286584637018a483dc0ef660f785d757d2e04107ea732fd0801051d44b3828b84094064506470130c6b18d23a080085c247ff21de5184c0c3e460701731216684ae025685d757d2e09b70208411c828e2e5608334419c07872f54c68880471477f22b9c1dfeb74b5e96036d91b6e86dc436ea33fc0d02068303428a4e9689629370693035581abc0690035c01bc47d0c8716038e01d040e92075603b00121811dec1a960ce814710ef285110295214283bd410010a3a8ef644db828bc7a5a850903bd2227c11ae89c6441f3e97a087077890630f2843bd414710a3a8ffe44d7026bc09b00a3f0291044e50ef0c0f308b803bf915ce3227477fa1bc40e0c0716038e01ca80e82074603a481d580ec0410e0787305b11a3c869043493016019fe0683068703bd91b8e06dc06e3028b80ca886554cc02de100cdc763208e28472428eb05241dec8a2e0533a66010ef4850e0286819b808f4bb9a424302d38761e8dc74372a373919fe06830687034b81a6e06ae06df81ab00d2c065544db823bd0c5a089f0dac90cc832ca19691ffcc128467f8371c0dd24130032aa1b810d0206e8209a032f9198c0c0f033421989169c0b7e5e103b9a87ff219b80c72061176a3065943bd2315c0c5a0cbe5005819b876a0a0e2080086ae06df819510caa8c76031c9046d107c08cf04eb0fa5c138c1dea08008659446ba10400818883f2089032f936e41dea0b84862a062b85ce42e6414750c9a29af1f4322ffc0a323fcd1feb0660116fcba6c5e98a19610c88064302c10de811d2e874c43770377c0e240730072f01301156c84b40a9d047142392147519fc86804341233fc0d020683068f036d81b7e0dcf034681b000dca40ce454f0f294085a0eff42ae8e82d088abe1602430243c1e1c88d7549d2d12c089c06f1023d21c2816bc050d71f1051d432ca3bf915ce3227477fa1bc40e0c0716038e01ca80e82074903ab01d800ec840ae078722ffc76de3e865feb014647f9a06584cc022df974d88629033702d38746053c20cb2c0871ffd051c432ca3ff9805489ae04d78293c0a5005220292844e51dee077403bf03bbc0eec878503c181de181028cfe434121a1919fe06830687035d81b6c0dbf037281b5481080efe457383bfd80a60f0e5c21a1955181ce43a0b8485565a00214d8200211c580da8a9e1fe60f5dc7cc68cff0346035f80aba3a0b603721af50d0a06910236a1084121e11167b42170a1dfc8ae7077fb014c7e5a3c3a08008471602c011b908da88b6022c81031113c08ef4693233fc1b7e0654432aa31d8eb841a491a1c0dc6032a2fd0432ac14750cb2864d05ff8edbc773c3fd61fe72ddc8526e3d31432c21bc47d0c8629038b01c700e82074903ab01d800ec805191fe6881280ef4998045bf2e9b11decbea8033701910169c0cbe5d1801e010cd0845c037426460236c100108e2c01a42248112811dc0f2f03cd03c3d680833f007932cfad15ce06905bab879483c181e147f7d00361dfe8ae7077f2f8440aac85441a1e0894915ac056972c105c247ff23bdc0eecbfee10af9000d0d0ca1555c0c3db19ff783bf915ce0eff5ffa233fc1a4c0dc70b578dd2d0db8868303480ea603bd4fa1d17f436d87a7696af5f54077a9a1dbfd69be6be27828e214a4232eb545469321a510d2c8cff0341834381b6c0da706e720a4867f21a090d0ca155467f81a0c1a1c0db642c3091f08f50ffe5e148620875b21d750ddc0de6074b81c51f1241f6976b83eda773cc89e74e214760da486d5467f834380d0cf98e1dde0ef77f87074d03ae33d583ba3fbf828e214047e58235e7f5ebfb00eed3fba437881bc1fd6c1ca80e9210e942e0211c90a3a865a5dbc244390cec63e272b014720f0a07837f593b9e77113faa0eed04da0f3d3f77442b814711ffc877e1fc603c390cf43f9a44d701de1784e3b88077f245c17d1e1dea7b181170077f2f0d01dfebf8d437881cc80e9a3f8059ff2fa540a8015727d72fe127d4e34441f5b8a4e91dfc86f11e528f07c77fc14711ffc867a1e2b3c3b8200a1bc01c4e073203a68dd54081cbe951e97097f8200a14717e8089ae0527814a00a4411395f3e81df87e5a0f0e5f5b83bf97aee0eff59d88f07d20ac06f1038f01c840eb8065843148fd49103c04520207211b909680d1f5f52a1a0409380d5e04e7077a82002fd251a3c8691467f81a1419fc06bd1e6c040c8237211b508a008af0ba685c5c1decbe650f010c763c413f24028e217090cb28ffe4787219e87e5a9197469321a510d2c8cff0341834381b6c0dbf06d383738dac4f2d43bd434790d249f76067f834381b8c06554fb71d8c828e21df87dd2852902900148c232e8d264693a1a510d2a8696467f81a040d0606850687034780d5c0db606a781ab01b4e06a606e70fc007e0490a75f5ca1bc47d4e07321f5c2ee799da4d0f07d4efbf67d4e3efb1a1e0fadc7a1a3bfa214ebeb9437881d340eb81056032c218a40ef4845102362273909c8893f0fbea1308211a04ea099d0471428e219651ffcbea703bd2f90c77fe3ea80b578fae91a3c8d1f4348233fc0d020683069301a8c1aac06e906af01b707d7c90a75f5ca1bc40e9a075c082b01961195e8629063707f8d0a3c050a050b023bd197c84c2030908068ff5c3ff968783eb71e848efe8453046e9e0f96b49ecf8efe82392ee786ea2ee2208e2851c432ca14a9202c050a065f223bd0b6ad4520a3a84da026c87b49e568dc786f3a5e4cbaac5e444bf436fd1b8c8cff068701ac80d243e934511051c47ff2303c142c9afa300c8c7766fb04004208975d939605c3822e3d6984df08d7828e23ff9135ef1c20d0490d57c250db6436e233fc0d0606d20350171e83233bc48239211e911ec361a6e010655540607ca820021048103e15920a3a86f043788ede1221c851a32010cff0341833f80da406a019c7971e8376a1bc11bce86ee037881bd01d6c076003a7041580cb0b383195f3426426e29cc8200234781aec046e45572f3608d541b810d02069c06af3360828e228f813fe09f70267259e82594f2807c26865548cba498418ae11ef5000919387ff246e9184cf80a7bc28a4e7c790472446faba65e8f435b91ade8cff0341833f81a4c069075310ffe42b90857df0d41bc40de00e2703a6be2482e1a1969195e8658466b0ce0c0cc4bb8042e1a1734177c04b812fd3bba14cf3d3a0a390ffe42b90857df10c130175a01306198c32fa080085c242ab22ab97b3e8544020abd149edb8f7e10aac8ad6799b3df57bbd051d451716a288b83cb59ee1865990983daf8200210057c0e040e420e812d8081889ef422935828200220787a92040c445bb3eb86db233fc0d3c06a306a7035f80aba224242a20130886ecf6dc799ee0d62df8f67e085a1170434021a090d0c86810341834380d1a06c5036001b540aba047142e123ff90ae437e77b8f051d428288de828e23ff909b0f6a20800847142e123ff90ae437e71e6ca33fc0d180d7e036201b480aba05cc5bfaaabbd0a88048a02ab211150d7a84212ddb3d462dd705cc5bfaaabbd0914111619fc8686467f834381b7e06d5032aa808096f4100511bea6a3021484b882e123ff92f8cb81a0343285551a1c0c1f2dff05c247ff23098218822525be686270b57c17091ffc857210af8e0680aacb72d429b05565be6a14d8200217091ffc857210af8f4f86ff437730aad051c47ff219e9e5f4f2dc7af88982797c1e760cb28655432a2ce5118accc467b1005c2434324a40b804170919fc8686467f834381b6c0dbf036a819510caa9b5105d3924882e1217100a883b4c0aad3cbb1ffd0abe7a17047142aaa35d90d7a8cff0342834980d22ee1e179c12ca0a38852908cba5b2de9dc100108e28dc7437221b951b9c8cff034081a0c1a1c0d1e06b301ab00d2c08d7422901140114c175d4477a26d8107e5e7e22e08cfe434121a1919fe06830687036d80dca06d57a9108a61f3d0ffe42b93c0b86bb21af519fe0685069301a45e30c14712e58d4621ffc857210afbcd89e900ffe829485abd1b8e86e5467f81a0c1a3c0d3f03413b77828ea2ffc0a0832be10ac2ade7a3e14761ffc85711bd70dd2d1b6c86dc467f81a0c1a4c069003500465ddbbc15c5ba5c141149c4123023d4114826503d1302e1219550c580c5602e62800498d417310da48da7467f81a0c1a3c0694263118901052354587ff22b99dac415c99f44100108e2851c42e1219651ffc972b1e6a81031116e0a8e0236a34791a3e86904348a33fc0d0206830342834980d460d4e068b834bc0db806bd0261021dc0aaa853902e624234095c061e4b3d26521199c0666051385a54477c1bc01c4e074d10422415875a013021aecdfa21ffc857202a28556867f21a0919fe0683068f01a51e30c15590ad2054444a504004238a14710a5216af46e3a1b951b9c8cff0341834381a3c0682034b11e087ff2f2dc0ae4f0ee0ae4054310af85569d31846d87ff215c90634196579403bff032aa683818ae0cbe4fd8a1b951b9c8cff0341834381a3c0682034b3a9887ff22af815cc0ecf769f280c0cab051c46dfa371932828cff06870124419fc0692403306594db906d6d08e2851c432ca36fd0dc086e146e3233fc0d0206830687034981aac06b20374035bc0d2411971e3c032f9144c063902952142811de8459046bad23c278411c50a388ffe462b82858181e066842d52511828e27f6518ae0a16032aa36fd0dc086e1467f81a040d060d263fdd045e02a4058c9673bc4088cbb3a38437076a8239219690e0c07490834a16900b4a16f60a3a8503785505c2432ca3ff91b7e86e1467f81a0c0da40dc7036e0de4c3104100508e48470446fa9a8c318c237d420721218091a081e311920c67877040142e1a1571678e2ade0caa8c5603162726828eaf0d114be3c1420d3051d42e1af049783c853002fe02ff99d941475125c050311bf3c0c6e9106d206e3a0a4837881ca80e8c074908872ede10b808b6f74e10760782b3bd55dda840291d7c8760437701bc40e60074d774b100a773107045ded07069dda8f0307730b3b1037881cc9dd44ef7828ec82910aacdc61526e344b1be28a6bc0de208df423821d040e8c0749467506d246d3a1b5519fe06830687034780d28068675310472432d232fc0b5c345516fd0401428ea170d0e020711071381d340eb834a651512237d173e8658426c82ef812fe8429027a04b88c8c8ca78299040291d7c8760437701bc40e60ee0616de05b86e450ae719d88ee61776a06f103993ba5832d21961195e86322d0f0472432d22dbc0b700662423d218c9006c1bb50de08de751aba1bb80de206f4075b01d800e9cdc820a3a865a433e033d83314ee790de09395437881c180ec033dc21d3065946db21b7119fe068306e381b858f84170d773c272c0200a170d0ab88ab7429e814f867b02e7e76f810061a4c9964467f995a823921c19bb3c1c180e9207601b9810e9832ca3ff90d8886c5467f81a041b6c06e476ff0b4e16fd065a43a481d80c5241cc9dc0c11b92d5211b60a388659429525240894cdd54c8fc190c5cfc1881453418860b5419a208680436081d0cff0db106440cc53490221d338f025e2ed8425ec17091ffc84a906130409c2e641bb50de08de7437701bc40de80eb603b001d38672c22fe432c2dc586e38e9fa0800846d42372108c082810321ffe07ad03ec0ed3c3ee41df5daa41475125c344c6e310eee07ff8ed3c3c1419c916ccd21209720ef7767f04da1edd05c247ff235d90d7886bd467f81a0c0d0a06d2036e01b880b98927b0c410774028eaeb2510ae077c0b9d814711ffc877503c201e180ed0077e07778ec601e1c867a1d728ec34764e219046070303c43769c9a0800851c4291014940ef48a6e031702a9d0caa842003702eb390d0204100208aa00828ea14107626077644973ae0828e245c16f5c85287617065959b18ffe828e21405d65c14710b84865947ff245c1085a085f067f21a010d0486865bd7233fc0d0206830687026bc1a2c0d760361036d80d1a06c5037281b5475b08a6f054f81731183e061d460781588157e0cbe5bdfa2b5d0b6c11160a38b79e4292ba1c8208010444e7414750cfc05a31b8c2a4dc689629af03c0ba338553a17091ffc854402e623038744485690c3b04015a4905c38200210c92eb4103222e0b7e77087051c428ea3ff9746a89ae04d78293c0a5005251d230eaf10cfc3aa51e1d051d5d522140c0a083ab503d4ae871bda4ea981f3ebaaa5bda235d90d7a8cff0342833f81a4c0691752f046d4ba281a45227eddfa7438e86e7438dd9a6f688d76435eae87019fe0685067f034980d22078103c301e11d48c11b5750a11ba08028472446fa11c1463edc760ef8076874c105c2432ca3ff90c600c5f02e6232f9183e0b67031e06728200211c5113e04512505371854d78d12dd1a411c90a3a8706038b01c700e54074103a301d240eac3a6c5d38011e90a3282d608e4851d423c014359b2414750cb4b48445bf232fc0a34367c0b6506f04b593a118200211c5116e49960eea077943bc21df81dde0f0e5d2c2e920236c3ff90c2c077642d18dc610de20706039501ce00e82074603a4815d07430b97042ff175582002e8e0238c100108e2851d449701dd96ecc8d76435ea33fc0d0a0cfe069301a4408da846e422805bec9414857dbda4a4dc0de2074103a4ba18828ea19650cb48ffe43028303c197c866e0cc02d2110cc48a5605bb818c8336c11c51ffc8c0e0823a436508fc21da6f20170a155cb77e4537b8438200a11c9320c37c5174c8237d463ecf6a0dda8de7437701bd01d6c074e6f4104b903ba3a07875b01d39bb2c14710a3a8ffe43ba8e7e509f20503028201dd91e1c877a433d0df9c4e92df120a388ffe430b0e6f1157c0574439c21bc473ae0f0e433d0e7951aec86bc435ea857d19fe0683034281495be5414716f68885711222293c0a4a39d903bb2dd91167c077a598c07809bbf2df9dc1b429b8739e0aae4553a215c0a86293a42cf0780828e219651ffc8d7646bba1af142be8cff034081a0c0a500dc71be221b0c0db80c0e0823a1875169e800e0800851c5cb0235d91aee86bc435ea857d19fe0681034181a14149e052802910149422728cfe069301b100da037c4468b834bc0db80691037101de16eec05d01a0603c39731291700237211b5732885450206211443bd4100108e2865947ff815b10ada86700244823bd16dc889e2dc70471423921dd90b463718486581bc40e0c07461cb8064186f8a2e9902382237d08f4844e024301234117e08ef45bf2a845169c081e2589051d42e1a1bb51bce86ee037a03ad80e9c105605cfa32bd0c8606460cc02d2110a32bfb60a38b94a42928e28444c8851c5cab81dd909fc1dea080085a31b8c21bc40e0c38dd028e2df14535e0470446fa8d9909f41dea0a3885c247ff2e4ad0cf2067a029405abd1e1cb8a1037221b950d02068303628369c6eec05cc5bfd0df350eec885702d18d12c0a7237c514d7881bc08e088df519f0780828e217090cb28ffe5c52a293c147e0522089ca1de171e88cfe434121a11706c8cff034181a140ba00d160364036d81b7e06e506c78e4301e1c865545d3818a84006187671fe077642d18432c6e3086f1038301c700e54340042002215c40bee3720a720aa742a1815d871f234010ef508a60ef5043e090b0472432d22d5db8841001716eb8e848b80dfd8155c85565be224c2019fe040c468f1a81820021dd90b463718437881c180e38072a03a48e14471b88857714f04714239214750cb4b7c514d78ba6408e088df51b3211e9089c233e024301230091a08bf03c02299d33008b7e42a1819b0169c0aa751cd214e418dc0ce61be22613519fe0d66469701a0411fe0d2711df0f0e5bfa81dd9715088571bb222cf80f0085430553a14e46f888cff06df8cc583bd41001155ca1560aad38171baf8e284714089927030e0da0b848659432d23ff90eec85a31b8c21bc40e0c072a03a481d801d9c38511c41015596f9a054402a18173144a4878046d3a1838184c0611034181de50dca3763464b04004238a11c90a38851d42e1219691ffc88571be28ba64535e0470446fa11e9089c2366445788cf8090c048c0246822fc0f008a6745bf2a8450a86168f4284819b0169c081e0553a307c4734840c4637014e4107e04f25be2217310a400cff06d3a34b80d0608ff200104005c23a207c081885450553a14e46f888877467f8d16820022ab90aac88272d4305c2467f21a090d0c8cff0341834381b6c0dbf037281b540ca8b7840b9937ee0b850400428e217091ffc89f61c0d0df1119fe0d3f06db0188123740c1f02e6236990daa86810687034f80d0c17c60557215590a8a040c44b3010584bbce0602f8cdf366ff03ffa08e285c2432ca3ff96ff437c4467f834781adc0db60310a1881183e061102e62369d0daa8683068701a500dca068608cb832f922e0046e4236a33383ef244be1ffcb7f65494218190b4445c1be6c17096fce37c4467f835d86fd09170434021a190d020d0e036281b55be0c6538557417090cb28ffe42e20df5919fe0d7606db036fc0caa862a05d3817580c3a8aae4308876348b8433f822e037cd435e21af50d060685036e01b89a0641001155ca13e0aad06c41be221b700dc43776681905a351e305c2436201b486eec17326e8edeae0b848ffe467f21a010d0c8cff0340834380d8406c5036ab7a1820021709155c85564537814e1bbac3ff942d08c0f6f5105c25b9e0dcb42e6419651ffc8682550a285550d060c1e44c337766ae105a0082b371f82e1219651ffc8d76435e284bd19fe068303690371c0db8062146070303d064435d90d7886bd467f81a0c0d0a06d206e381b700dc406545bbba17090cb28ffe45e3831bc44c618760800917005572155914de05380984040c9a0605cc9ba68ffe82a2b773974cb37582a2103682e1a1c110e0c86ee037881c480e9a1056104221301094662364e5411ea14dc2aba20acdc865d32cdae0a3a8b6f028d0191067743ff90d648d66467f81a041b6c0da6037220a5834181b71ba5c170d67fc8bfe05df855c83788443908f036ab69210c1f02a2056d99b38ffe828ea14159ea4ba65915417091ffcb7400310a4cfd0db88baf2ce505c242ea017542ff82aba0b84b73842f20179487ec17091ffc8620509781b710aac868305e7911d99ee05c08350059cc899c10010da486d5467f834381a7e0d760343012f10aaca38c2e51349008f50caf5b8e06588657adc5832c411559ed4170d0cb486440323337f83780641949d4170d0cb48c66031902e7d0c86198a16fc85b805b7811e90cc498f20319111e8238a14710da48da7467f81a0c1adc069408cb9440832d2d9ed197edbda08e28ffe485f8188111de8db6422210f98239214751ffc8783077b81e141dfc8ecf03ba0da046d568570057383bfd6d628c0f1b718a4dc17fedb620a3a865a452b014680ce822f4437881c580e320ea603b036908533a14240a1a0484028e219691ffca9af149d21bc41bec0716038e01d240ec004c316aa02df9195e8675075b21d7559fc06ee06f301de51d2e071406130821109808c3f59bd036d90dba8ef6467f81a140a224bd20cb28cbe46e7234380d2c11976d3f0472428ea5ea4676886f1039501d180e9210e942e02121016decd920a3a8ae7149b8a4e90de20df6038b01c640e380749075301d806d1a8a56028d08e91098828690ef10472428ea196914ce8509028681210292004c305bf21de50ceab3fa0a3a913943bc2a4dc0a34050d14cf051c42e1a19650cb4b59442b801e0c1dee0785077701df41dfc8ecf03ba02b9c1dfeb65242910a4dc535e293a5b0782ffc0de20caf432c21d180ec0342343148198916ec8cc6031881918197c877a45cfa371d114c34fa1d2f05c2432cad9246c940cbe539f282f50b888c266c88196a0cb2865a42f90d90c197c8cc66b0f04004238a371d0dc886e546e7233fc0d0206830687034781a7c0d6606d381a582e2811970477ad631526e29af149d2d83c0a2006f10657a393c0e8c3423463702dd9191e077a477b228dd114c045904cb811a909e4883f2f0f0659432e019740cbc066e065b0d63c6b28857003bf03b3db0543ad90eba86ee06f303a5dabb43ff91ddc077d077f21dd015ce0eff43088d6340cb4b5e01ac3a147516be0a1e1aee0299d08e2851d47ff22ffc6b9089cf051708a652272077943788188168a8273e43a301d2449948db64477a162019fe06c4036f01ba4687419060cb485f21ac30d7243314170d0e5087294395239590ddc0ddf037881bd00e880e97076381d7045e88e9614e882df9173e864616ed35ae02e1aa4dc535e34f61470832bd0cb0b4a6431901bc40e8c07491a11a93290b1c064605cfa3a5d0ef086ee03890395c0e6004c1455b212882a148a65526e29af037881d180e9224ca4647832bd1d6c875d4377037981d2e07146ae9047146d32369d0d02068306a781a500d4a08ef4261011104cfcd2410de2073203bf0ced077f41df86b088510028ea1969526e0a67450f019891d7cb4490ec13581149db4908457b3eb82b80d5c51d6c875c43aea1bb80de20de6037683a5c0e540714082b0d3d94108b37a09810ecf6add05cc460710d983be814750cb484b9149b8d2990de20e4f03a301d806846866245b30287814ce8774028e214751ffcb54309310d5451eae8a2e03d522dd9135e0c8f0b5ab4469a9b8d5140a3a8ffe477b228b8227216d8031021b710d0606906a37051c5a9d0ffe828e23ff9139e0a3744cb83bb824c435371a982293c232e96cb0c4105f20b6e232bd1b4c8c6e034081ba83394100108e2b522467f833f81a4c069808b8023bd08b2091642cd011082df610320a388ffe468f036d80c4085221a7a01de9114c059a08dd06d54b88a34380d0c45c20ce4b511498086e98200211c50ce486ea46eb21bb10d020683068701a001a4e0d5706b381a6811de8459048b213c908d4b4254211026d908a210320ddc0cff038901ab8c01c3ad94738d2920a3a865a47ff245c110be042d067f21a010d0886864851233fc0d0206850687011640d5c0db606b301ba80d5a06d50b6e049880c3ab4c4430283ad91d6e875c43770377c0de20726074b83af81d8e072a1a11a198916cc0a1e1006a19c914ce863106370d1b451bc3ff90c3a8605028ea17090cb48ffe549b8d2990de2070a03b001d906846866245b302878401a86724533a18a40c7a178502e628a21181c05d504db2a059089c273a1c4ed0f6114c2bfe0802851d42e1a19691d6c875d4377037980e4c0e97075f01c500cc484c04260a287814ce8a37425a012d59bb4640832d413744db411c90a3a8ffe430b01c180e380756023d218500a32269e68de14761d6c875e437701bd00dda07040381a3828238a14710a1408ef42db09afd08b23443431eb46982e1a389c0e9a1fda097d3423428c998082e1a2e7d20ac04b552290400428e23ff9232e04590295224590884040c5a09224fc08a204de02352217c0824054902ec22b5d181c1576091a2dda1ffc8d265a17233fc181c640e0c7c0ffe4308a9be8378b423838221c190ddc06f1687f106508f5104c4994b4358b66877882e121b480b98863d54410712075b01d3547441de509b214760b8485b6135fa11100bcc2b7a080085c2424c01264ca44a3c4682a237e084411160b848ffe469321a5119fe068306db0369d053c323d15141471144c13c208e4865a438301d240ec0047a4b3f0b7e828e24141142c0db74c6381709681a271a08e48460088e2299834f01ac80962277a09e09c7145110bae09c905c2432ca3ff90ca8865545d38763119bc187667d814720940734667fe14760c602bfe0a722aba09b43c5a080285c343780389c0e64074d05cfa5fed0bf80ab7454b817c0081c883712ff051c4787acfad67d08a4e6787051c446b2149823643ff91a3c86904348a33fc0d060685036901b700d7aa2220a38850167af047259d3065a823d222fc20742a5c20744c5c427a4cfe672c196208e497b30bd48ced108e088df437881c180e9210e942e021208091a11ea0a940a9605cfa1500207414710a5216af46e3a4c0500dc11c90e608732437701bc40e0807490874a170116bc583e0e9a075c673d0b9f4239219691d2e874d437701bc41d1e070603b0043a50b808b5e02d7043a823d445c4b8bc1274093c040c44ab85cc82e1ace5845e88658455ba157117bc05de173f17220b8708a611af05c2432a219550c7459fe0bac17320800842c042f040c87ff2a4a1181e85a2080086d54b95a34380858085e2e7505c3432d232380c8a0b9f431886628890a2b582cb02cd83d1c10050b86896e025b091405cfcc8a82e40336b1e1d047146db236dd19fe06810693034bcb43414711ffc867a02bc335e8310a1881181e9cbe5fda299e197c8c0f062b94f883e72c8a02004c8fc0f0a32680777014711ffcb2f8426c0148865f60ef7077f2cce10b10059903bd218b80caa8dbf4370233fc0d020d8e034e035780d920576193621bb81bee0dff023821138115c8aff44e7220780a721282080085c247ff2b3b86644077a476781e01662c8dbf4371233fc0d0a0543067f01b480d7a05564553a14e80a723301081905c2432ca3ff90c020602030ea1b710f9a868303171945998b2150d988419650caa86545016a315c0c704cb6080085c247ff236fd0dc48cff034281b480d1406bd0553a15590a700a6f021921731107e063a060f930f841f020fc27941f850b321fa50f91040042e1219651ffc8ef7196e0b3b865be8534029a81f940fc28fc64553a62881aec86bd4310a33fc0d0a0dc70371019550ca88cc732332cf643c188add15cc10050a3a85c3432d2a8c4572832ae0887265b0358006f103808389c08e088df446382318467c840e4382220bc083406ee071783a3c0b8285c045b781989198c066c066b8299d132c0f77028801db01ede32af03e521f490c5c112c155f217405cfc1665122410010802847242e12c9b10ddc0dff038901cd81cfe0e8f02382237d089c046104638231808f487054383238391bbe06f106f3039781cfc06f0073b01cd4081c8aee0417820d808343286429a014d80fc287c842cca7f29937aaa340b3205c343e521f490c5c20c60653231b80c720c761939a44b0173e854d174505b4516ee16420cb2b1ee47e7a331906648ef40f948fd65a05047243820385864b211ea0a38852504ff013f0316a0f8e03e4011c9648a86f1038301c3008f4b259167727ce8200a170d08c205b8046fa9acd1bfe86ee039701ce80e7c075905770164517bc32484214054d828ea247d219cbe2a0e0208df59202b3b9118e1f1a44c89cae08008471428e22058102e0449044b823b81e5e079a0793216646462852559fb051c5140214880f18862e032aa6320fd741dd00f0ac88a405e271e0b868e2703a68647d557e7f6a6400110e437881bc00dfa0dfe03808397c0e640470446fac82d08028472422b08258081c847a421501c110ab486ee02c1a013845721005081a08360bfd815690a9c8461046388cf936cc5f6e0802847242b802b9c5fd80470446fa22bc63d884610463011e90e0c86f10378090a0207432f90c72329a0cb485b231db311558ba2c6a0639a207f18e88100508e4851d432d2c6d9091808bf137629bf114ce8cd7039421ca50ddc0ddf0376837b80df8040e5041810684cb411c90a3a8460051712e3828ea29580802847258dd0c6d9091a08bf18d5a1bb80dda0704020721068323e86f1039501d040e928c7e08e4846004b3864c823d4100508e4847a438221c150ddc0ddf06fb81bf8115c840d08cb0e7f0747af81860786688200a1158632688bf187f210390b0606ed46ef2379d0ddc0ddf037a01c480e600e5e03a70170d557e0b9f42a72a9e8200a11c90a3a847a438221c150e0c8e0e4707a1bb81bbe06f106f301bd00e240728074781bf81c6e07450378040801c5c0762020729af4109c3176089e0a67828eac58832d411c90a3a865a58b02c4385ec4047a438221c151c1e86ee06ef81bd00e500e8f03a281d8814ce851a17f698a482392170d0cb48ffe430b0c4ed091a048c048b8c519607a0b7e4747a1d210ddc0ddf038a838d80ea80723026182699143e84d542f7032fc30a414750b86865a47ff2185814cea6ec4394232fc0ddc0715409f04014239214751ffc8616023d21c110e0a8e0e43770377c1bcc07120394039fc1d1e06fa037f038dc1c9c074503aa838b80986311b0533a28b80a340465442709c95557e18520a3a865a452b0bcb059fc96a016fd051d489c81df41ddc3037452b0c3ed831c1969620ea096587f21bc40cd80724143f0472423d21c110e0a86ee06ef81c881d1e074560a50472424688a1904b411c90a3a850e18522115861b830f1023d282590de29caa080285c3438221c191c1c86ee0378837980e60073c075701bc01cec074d020722bbc08542ec0055b216110bb418d208028472432d22ddc0b0630bf023d21c110e0a87064707a1bb81bbe06f1037a01cc00eaa075a03b301bc020400762020721989085430aa055b233b92232325e080285c34230022fc412c840e437881bb51bbc87560767066010ddc0ddf039801d6861540cee464ba2f7822322ada0b868ffe430b01855223205ed156d040142392170d1ffc861618432bcb11cfe874043a0a1d090ddc0ddf0378837980e080715039701cc40dfa06f8038d03a9c08f484c404572820c117e041a041b306c8200a11c90b868ffe430b0c1a1091a08bf139522df90de20e8f43a421bc01cbe073203770377c081c8715038c01d48105e041a041b013100992860c42e68176578f411c908f487044377037dd396c11c90cb4b04e023d21c110e0a86ee06ef81c881cfe0e8f03a28c1485e580b7e45bb232fc50fc1969143e8cbf02d616ca823921234117e3045504b21bc40e4807490c518a1f8200ac0f416fc8e8f43a4a1bb80de206ed6053065a43360bcb1143e8743437a07258200a11c90a3aa07f18140299d0e50872a437701bc40dda0704023d222fc47fa103a08e4865a42880123008f487044382a38391c1e86ee06ef837980de806f606fb83a3c0ea20745071701d8809882fed05bf22d385d380f7707b709cb50b5806624b06819b80f7a851c47ff219e85a0eaffe58000bc343dcc1471142c1ed61ffc8eff5786a303c0c428db646dba33fc0d020d56035901ba00cd08651062b832783c5e1f1a4656196a08e48dff438021c050e0486ee06ef81bc41bcc06ed037c81c101c2c0715071b01c741c7e072e039d01cf81d2e075403ac83af80eca0dee038c01c8c0e7a0740074f01d481d5e072a03a481c501ccc047a57e203bb97c4c10050b86865a4230816e016fcaf9457b1216b03160066251662be91311e040e422b029fc5f580b9f506fa44dc10feafaa42ed04c1888c8152855b4170d173ea0df42528263817fc1782080285c342620223d081a23db454b021f80c90059145cfa1604156c8bb602ec8132450fc14750cb48aee1359abcb00b6485914533a32fc0a940a2f192d051d45778bd800af02f80428c882d414ceaf2c16fd051d432d213100efa2f7013762299d4df88a2f066b8ba841eee2f54428e21ef509f81eda0a3a8a56179602df90b7204dc0c1101e0c0a38af54579ba27f809f81f1a13fc3e3a4dd885ac4df9051d432d244e50ef08519105a8623c33008a6745bf232fc5e74bcb20802851d42e1a19695d748509052b0bb1c5e682f37433602ddc5e588662579d222fc123e87bd42140bb00156c84dc088c8bb60173e85da161d0401420721159792414754e54850e0f7b051c428ea3ff90cf42f2b179609ca90a1cba6a4626196a0cb4af041784019894e54866e05a72f1d853f82c390c6885c342e6817680a9c2ada1dfe85c347ff2bc35181e062146db236dd19fe06810374019a10c521d8c458721785575419651ffc8cbe46e3a8a1505ec196919ac066c0b0d13d60dbb040142e1a196908ac04dc0207222fc5db00a1f465f8331819ac066c0c1102df90b088b66105a829f8173e85e117760bb745dc43f7a0a3886595772a82f4197c8a26028a07be828e23e990a223dfe1ffcaedd07d323dfd18eeaf720cb2a0bd065f280484e5e9aee0802851d47ff218580a1c19804c8ba9ca90b72044602140213c0b060ab6427a84464192e942e0a388ffe43f023edd1f6c867a10232ebb82e1a29fc0ab00a7e14c10b9f82cb2880828e214750cb48ffe53762299d4df88cc605178146419ae04c417508ba990fc08fb747db21f410cf405965d3b051c47ff21ef559cc067a50d70401546121321083021fa408c601a518497f810fd2ce640b90472428e23ff908f008f61685219e00cf2067a0292029380a502d0e11ceaba1c7874170d0bb205dd09832d1f56c00b6540f062e35173d8b9f45cf28ee6170787ec876b0b83c3d743b7c5c1e1f8608e485c242e1a19655c6c07ca43ed032f91b8e86e5467f81a0c0d5c06ac06d38b9890c522e1b0238211500902296a03182e38882b0b90c5cbc844e5c1b0472432d21391139c89b7424e0273c41088712471321c510ddc0ddf06f301c100e30070203ae811c111be865842408120046faa3b04334826583dc411c957282cb916dda11500904048115218a7e8195eaa3553530b9f42f085cc8767ae0f820022058102e079a0829a1e311b8e86e5467f81a0c0d5c0da70239217090b869cd14fd7218a4175c05cc42f082e7d5c360470422a012054b5437fd0e0087014381a1bb81bbe06f1037a03af81d8e074903af2e0c96e00b80c525811c20b86865a54de832b9173ead54085b8a898401a198a08e485c34227011500904048114b502e7d0bc20ef7032ca19695ba40cbe46e3a1b9519fe0683035701a080d580da716f2ab7790c5210e654dea1bc447488cbf4d9f05c247ab01f201f2caa1202e6214e5037c10010b8489ce4272224bc3efa89cf16c401731127e040c420eaa1182e1219651ffe06230312818980f9caa0e02722357d0d62868306870367c1b2c0afe457fa29b85ab411c90b86ab94165c8b6740a3a865a4238237fd0e0087014381a1bb81bbe06f1037a01bb40e120ec7039c01d240ebc18f20533ab69516be29e00cc50401432d22df94748867614e88b1244568a86208a8048114b50a90c173e864646e105b402a18ad78239214750cb48e9743a62a8c40ddc0ddf06ff81ca01d1e0745119784708200217090a68053503ec0a7f81f8ca9a30fa30ae716b6a3a5d0e98874d43a721bb81bbe06f1037a037fc0e500e7f074781d140e0c0de7023828ce846fc14755a8c8dff438021c050e048703519221bb81bbe06f106f301bd00e880ebe038481cb00e540749073301d785aa80a67568f211516a7411c90a3a865a4242028782d0e2dfa08e4865a42410120416fca3a446738a8d5265411c90b868470446fa11500904045502408a5a8173e8bf6169a21bb81cae0730075b0150851be32be0802865a437681c100e88233e0207210a408542d2605bf22dd90cea0ce75221074843a4a377c0de2072c03990150855b49c494a1c10050a3a85c3432d229580ce80662547082e7d537a8bde05fb018c80cd40ab65471048582b808e754e2429431e1d051d5678a14343bc43c580f7a87b5428e227f8418ca02a1ffc86cd506186ce905684018200211c50a388449044b81e3113fc8a021ebc07e847db83f9c0f2a8ef653f8a9fb16722ce8967581fd50b321fa259d205950fdd0b2f2fef0f0e42cb078083dea16583dd4147554622b941623a2318118e2cb4165c8299d473a865a565f2115008e087004380a377c0de20709039e81d245984acc945af816b40cc48674595904014242a2df908320b1f02c6816156564196958e0ac49033a0662832d2a9f8566c866245afab5a83952a9f10de20454038084708737a1ce10ddc06f1037681c100e02233e08e118e745738b2380cb48ffe430b01989566c8b5f022a011c10e00870143812377c0de20de6038481d481d5e0ec703a483998090a8b7e421e02c78554a060d031a866d828ea1969197e051a153f2115008e08dff4380a1c090ddc06f106f30387c0e74073e11d221c502d84854a0557812e026041dd008e293d4422088ef832ca3ff9197c933132890472428ea196958ac8cbf028d0a9f908a8047046ffa1c010e0286ee06ef81bc40e2a071803a901310473aa3a4424182d7851840f0e42cc87b8832d23ffc0cc4ab36422a011c10e00870146ef81bc40e120738152c29c8516be5afe0a3a865a47ff2185811be8dff438021c050e0486ee06ef81bc41bcc06f9038a838d80e3a0726039d01cf80e880759038481cf41d8e072a039c01d240e280e660533a144057aea72142b80b00058360662559b22d7c08a80485421e8b0542ba41969197e067611d2216490b5a2bba080285c3432d21989566c8b5f020681150111c0485420c810f0083004c316008aa94156c8b9f45eb817a557c42abc260c10050b86865a47ff2185818dc067403312331816be0b7e45b30163857d684540242a10f408320574455b2aa94ca14ad800b86aa9715468aa645672851c428ea170d1ffc85cd064b228b857b289af0613019654e643ffa1efc85990f8b0fff03fc81fe80ee20f2e03d801f700fc80ff7552baaee057942a7e566d065a422a0af14164e86760b7505c3432d21528173eabbe433b0a1a82c9419690cc485ba02c922bb90b60abd20a38851d432d23ff91ffe0c6e033a01989198c2b8f422a0ae6815dc2b9f0242a16c41fbeaba042a5032590ae2273e4517026bc3e0c16e82c8c100508301136025f2279c64b4170d0b602af4053f82e7d0a94ad161d7ca2f14377023181bfe237e080285c347ff2185856da08df46ffa1c010e02870243770377c0de20de6037681ce80e7c0744039e81ce01ccc040e454b016e80b228aee422a816c055e80b9f42f502ad9156e853c0aeb040144630231c081c86ed46ef21bb81bbe0712072701d68146eaabf192d0b5f15a20ad6811be8700500a2b578200a2318163ea6f2080285c346ffa1c010e04a72143770377c1bcc0ae7037681cb01ccc040e454b0aa94173e854202f50ab682e1a115408e0870043812377c1bcc073d076381c5055e80b9f42f502f7c260410050cb4aae9046fa37fd0e008701438121bb81bbe06f106f301bb40e2a0e36038e81c981cce0754075f01c240e1c0e6e039e83b1c0e700714020721989562c0fff158a8ff795762b1287ff8abb054ae85c347ff2185816be272155828121508aa2a3c42a602e7d22842a7f0ae90401423923ff90c2c048015790130c55ea2a3c42a6010a010ac0614026a028dd09b8943e4154914206338b0f87ff21858087c15d21ffc8c1f02a20ad7854b015e151e429f85cfc100508e485c3432d23ffc118c08c7020728bc40dda8dde437828b100cc486ee06ef81bc41bfe070d03890395c0e600736074783ab81d8c0e4e039a011c1146e848202400aab81fee859903f52aafc173e8bfe0260a1774177c19b6096a40a20cb28ffe5558832991b7e86e1467f81a0c1b8e2a8b436e032f90ce018820cb2863911848cbe85bf243a5163c2a954573aaa082e1219650c460624194d05c348a102ad90bb405d9401b2a9d48a102ff855b4170d173e854202fe0ab683fea16643f641f810b321f6a0b86aa8f05cfa18d4541a911e41511142153faa0d83fe216647eb417090cb28ffe43690371c0dd205cc465f230780ce4a838117b0faf830496d1832d219d153cc10050e5090260e55051d432d2a99c11be8dff4380a1bb80de2073a039f01ca80e920a67433b0164915dca39d42d68b7e8200a11c91ffe08c6020721bb5458806ee152b237fc1d1e0b1e02382120816fc1e0a1fee85990fd50401428ea1969547886ee06ff81ca011be8a674463019d8081c8dde437928b101bbe0de6073f039dcb60410051d6c875e437701bd00dda070320450401437681ce80e7c040e4577023185934170d0c8c292015140b9f874ba1d350e9c86ee037881bd01bfe070606f3a38283188a588657414750cb4870151af21bc40ce844020b84865943590371c0dd204f2465f217943394170d11bea99d114e0dff82e125dc07ff416547cb41005081ca2e1526505951fcf040147ff218580ae88e6f439ca1bb81bcc06ed03a201d28081ca09c16fd0d5e139d05950f0107e142ca8fc6946f2a7e11ceca54d0c868dfe0a3aa9c8422a011c11bfe87004380a1c0d0ddc0ddf037881bd00e880e97075f01c241d8e072a039c01d240ebc0a675390aa75d0cb48cbf14a9a190c4748a32405af03ff90c2c15d20b86865a433122d7c53a229cf173f0631085b866d92652191846485afe0b868c8e0657a2f5c4f7c196952d429c2465f8a54d0c869c3e52faa99d54d4a2d7d4dcc2d9d35dc43882e1c103916fc90cd0ddb29b144630432c17ee298245bf237981d1c2dda0802840e4376a379d0ddc06f4038903ad9496c196952168662422a83af9451c11c20cb28aa75037235d9425e8670271b0401432d2237d1bfe87014381a1bb80de206f4037681ce80e7c0744075f01d240ebc040e433122d7c16fc8b7643230a611195c863215dd064602a60b268200a1bc80e28040e44b784c082e1a2e7d52028e9743a621d350e9c8b5f03770377c0de206f406ff83a3c0e8a070606f3811c14d80237e0b8685cd14a98a4050c620b5f14b109b3c6574a480216e066d4b6483b191d8e876443770377c0de2070403ac81c004d46292208e10472428ea1969197e26d7433a0339c14ce872a472b21bc40de80701074b011c109042dfa08e4851d538c8299d4e4204704241043a50de20e2703a6a9258533a1ca10e5486ee037883a5d49341bb51bce86ee037a01c480e9ca3a20e04870346f301bd14754196552483ffa1c4e075c51d1068250992155846fa8cf8326410051d6c875e437701bd00dda075903818103911be88c60231064c8657a1d751bcc071409810bf60657a17c51d6c86ee1d3f05c3432d2198952028ebe43b0217340ddc06f1075718018200a19690cc48ebe475fa1d810ddc0ddf0378837fc0eb406f0081008a8911bea2b40c990dff438121c0d0ddc0de6037a03a5c0e28075e02e1a415845180caf426022f7c5cfc10642a1418c40bfa196217bc2ada0a3aa8050238237fd0e008701438121bb81bbe06f106f301c541d2e0ebe038481c600ea40ec7039501d240e280a6742880a3154eea3c3a1ddc0f0e545da39d82e1a19691ffc861602652263d19ae5f7a0a388ffe5390a15c0511689af140b21e0c0f0a0abe14460a2b81deea29e0a3a865a45af819890a3404c4143487b48242a2df947488b6606630a2680caa86290336a1de10b8684c603051670832ca3ff91b7e86e1467f81a0c1b8e06dc065f2a23c0c2218761ffc8c0e0617a838943087c883be81e14510ea1da435e18860fbc287e0242aa2041f6c843e1edd2046032aa18b87c7414750cb48b5f05af019890a3404c414348f6e83c1817090cb4a86d45af819890cdc226242e227b591d2233184eec9c9a0af02bba08e485c347ff2185816be0483142e25f784c7ca01c473a877d142781e1542a411c90a3a865a45af8120c0cc484ca428d04c483c18a1410c5c1f940cab280c4245051c47ff226bc0a44281643c181e141dee047247ff2a0985064848305bf28e9116cc0cc610008a0e119fe0db606df8804030ec17090cb286d206e381ba4250c17320a3a865a4242a2d3816be0662433701468098807b4431705ff4265419691ffc862d0607019550dc28683036e018755030048545a702d7c32a053e208e484834ef128120242a3bfd087c1de20a3a865a45af82d780cc4851a1eff0c570316a726832aa19510c5a9ade0ae02721473b047242270115009040455024008e750800851c42e123c394fa627d644ff01e0c4fde27cf429a014d80c5c065548918aff828e217090cb28ffe47ff8188c0c4a0626065b819550dc086e1434081a0c1abc06c906cf01b7009c88aff457f2148816ac856002b0862183e701f340f909f3e080085c2449781268c7649db93e6c89903e549dd44ee827b713db21de90ee80efe4316814e40caa8dbf437021b8919fe06810342836380d9206bd057fa2a9d0a8615da4f1827b303ba09add15cc100108e2851c42e1219651ffc84d8029103b3c0ef487740317019551b7e86e04370a33fc0d0206830693035580da40dc7037481a701abc06c9036e023bd0b9889ce42722307c094089b7430ea105818ec21c34e67051c42e123ff94eec852203bd218b40caa86e04370a1a040d060d5e036e02739093805d50c8fa18750de2200b466323a48316212290dd851c8238a1965141c050807c7218b8fd5410050a3a8570138c85fa00b8290e94533a10391d1e8748437889c840ddc0ddf039681cc80e9a08df4733839b808542748028e217090b8696b442af09d0d0ef4856644ff01770173e85e102e621b4919fe800a0b8685d005cfa4da40a8211252d6905d844e7236b90d0a1ac208e2865947ff29cbc0c408db6467f834981b8e06e90477a9b4465f418814d76138d1b6d065950750ffe921408ae85ff163f9279051c832d21d240ec010ea16fd2127457104014231010a409a828de0cb48dff4380a41750ddc06f1033b03af8c80c11c90e548e56437881bd00e020e9640e90472424081210beec11c94e0486f111d2212080b5a0470438021c0d1bbe06f4075781d79025c1c040eb0075c023829aa465742dbc5bf411c90a3aa6f2437881c0411be848c02468299d30002dfa08e4851d439501d2414ce891e16fd0472428ea43d04db686f103808825811be848c0533a1ca51cac8ddf037a01d001d2c05b216fd051d432d21ca80ec065ba08e4a2a251af01bc408e084824749051c428aa6bf823923ad90eb8875e437701bc40de806ed038201d100e92070302382237d0904233e2d9505b60ce50c5f3fdf04014214846587ff218810ce496ab1b6d0c6e105008c240f089aa208e488df46ffa1bb80e08073a039f011e915dc05b80b2504550c6d051d52e5214b40a5c25de4d430470532f08df8239214750cb48fff11a209a290b4a05a603fb294d00cfc07f8524b81f514d1a863a03f8a231c11bea28f0b25051c515c227f87cbc10050a3a85c347ff899e9126c093703d8a19f820148f67475fa925c1bbe07ac439004f6828ea98d84cb4867e067b840291d7c8ebf43b021d890ddc0ddf037881bd01bfe072003ad01bc00e3c0e0f02382237d467c265e07872925c4cba863a1f4f263c08e5051c515c227f92f3414711ffe264a07fba925c0faaa50a47ff818e80fe488c7046fa37fd0ddc071d071f939c828ea19690cf80cf6033123af90ec086ee0378837fc0e2406f003a6898ec46fc8cfc81043ffc1eec840150422415904fc3ffc4c620782428ea19f8787414750b848ffe43268925c4c088bc702f3018e80c40a12f06db236dd0db88cff034081a0c1afc06d2036b01b844c128cf7080521688167c0ebf43b021fa10ee00fa746ef81bc40aaca190439001d680de0071e110d25e587ff81dc40fe48b3f129e87ea828e217090cb28ffe47ff81731457086d246d3227f819fe068106db036f80c408cde0321216200f98851d467b840291d7e876046ef81bc40e40075a037801c780f8c8401426e01ed532f69822025b05fd8207414750b86865a47ff818a01fec867e03ff2925c1f5ca5d0459f01fd14a2c3e7a4b4e863a03fa2231c11be967c13dd05c242e1a19650cb48ffe47ff89501173c0628033083b9c1feca34412a1895d54b4805cc4369233fc1b6c0621431023378197c8c0f03f822b9c4b4e07fe504da1d71413286f105af01d242e0c1471457089fe1f3d04714239214750b848ffe45e382f380c408db6467f834981a9c2582104d81ff9492e063a07d721fd1118e08df46ffa1bb80e080e3f04f721440145e0a2e023d21f1111ec04d0422208ef8200a11c91d6c875e437701bd00dda07040381811c111bea33e12af87f48200a11c90fdaa24443268826d1d6c875d43af21bb81bcc06f4037681c100e28070302382237d089c233e03fa2957518fc24b31f5d0401428e217090cb28ffe42e628d410da4a2f6067f832f91a6e06ae06bb036d80c428cc7066708e341f3c84fa04e721270094084be440f209d82d10168c477a1fb64a5a8fff129d878282ab287c10c041688167c05a31278a8ef40fd0a5160f950fff03fb22cf80b4607f143fc294587cbc11c90cb48fff1289216900b4a0f5f03fb22df90e9286f1038081d7011bea51403ea2231c0fe28f97528b01fe146a085e14545051c44ff22b7924b88e0c3fc43bbd286c23bd0a24405a11be967c13df23bc1284239d830a9af4915c227f83e6417090cb28ffe524a817310da48da6436a233fc0d0206850357036d81b7c06ad03102337849e024f1428e28ef4457089fe0f9523bd0fdd051c432ca1969499008df46ffa1c050ddc06f1038201c741c7e0744075f01d940e92249811a8219090b100cbe515c2331813fc066243e3211c90a3aa4d0028c011e90b728caa08e4851d432d211e0499423e60cc5065a465f96ce9257292600a38865951a8226dc197ca2b84663027f8496224b6438221c190ddc06f1038901d35251c100508e487c642300118919dc1bc10de2242d0f8d047046ffa1c090ddc0de6037683a5c0e28249811a8226dc0a3885c3432ca32f94570a3d904ff02e7d0bf804c044b707c687872147109f88b160802847242e12170d0cb2865a47ff21784178e062046db236dd19fe068106ab03578477a243f431e831f818ec0cbe43f721fd5198c2462423082318489e22f10238219891bfe87004380a2dbc0ddc0ddf037881bb40e080e97037a81d24081c847a45cfa2df9094805400241841c8200a170d0cb488df46ffa1c090ddc0de6037681cf81d2e0ebe038a02e7d0cc48bfe11ed813050948103a08028472432d21184118c24281178810390cc486ed437822dbc0ddc06f1074781c191f6c26dc0cb2a3bd120c01fb91f5ea42602382237d118e046003faa18f0197c8cc61216a1bc4485040820cb48706039501d8047d8198a0802a40608e5040142e1a37fd0e0486ee06f301bb41d2e071405cfa2ff8098284c04252100f82e1a19650c740c6f065f2331847a0a3e5520708f8c46fc100508e4a3fc120183e9d08c4046002072106808a8111c323f0401519f223180e0c840e437881068c8fc11c90cb486ed437821bb80de20728074781c180ec0066251f603e9d16de04610bab8b7e82392147508c00518023d21204533c14609ce4170d08e08dff438121bb81bcc06ed074b81c5047b22e7e16de0a96164f040145ff013050980849c025206308081c84b60f8d0401428ea19690fa487e844638237d1bfe86ee071f81cb80e7c0ebe033122dbc0a300b27427c221582a6c2a79132419340cb2a36f517b032f9198c238811c028e754734a3b011bb08df8200a11c9085208bf023d21208090223a443788389c0e9a10560981051d432d21ca80e9207600533a43d45bf43ffc3c141bb81d2e415a080285c35170832bd195c85da05fb8415946ae0e97420721bb81d5c8dfa2f8c5bae0800843005572105825ec1c110e0c86ee037883ad846fe8a8a08e0a33e11bf237608e10bf7195f04560c6d04014239211e908ca8454037f28130207437fd0e0686ee037a03a5c0ebc1056195f235042f088a890de2070611ab88d7808e088df4200a8d8c46c4103a08c43bda08e48454023d2118077b4170d1bfe8703437701bd01d2e075e453f05c34376a379d0ddc06f4075b01d3914fc17090cb28ffe42e621b491b4c8cff0340836d81b7c0620466f064082e121a1942aa8d0e05e396ff823022e28200a11c9118c8b9245c4103a08028472428ea196946008ae7118f81039117e08c6023d2120809020b7e4533a19d85bb419650cb4860e066f033b8218a32fa0e06a312437a02fd80ebc32be08e4851d432d211c111be8456022a011e90918048d0533a2df90cd816ca0b868dff4381a1bb80de80e9703af02e7d0bfa32be0b848ffe46e3a1b9519fe068306db0369c313c188208e497b3456705c34376a379d0ddc06f4075b01d382e4432be0c7c063d45a7075c115122fd8657c100508e48ebe43b021d890ddc06f1037a037fc0de00e0f02382237d081c8461022a047a8200a3ad90eba875e4377037980de806ed074b81c500e06040e504221068238417090cb28ffe42e628b250da48cde3287047243820583c86a417090b988c7f49b50da6863b22b8823921bb50de086ee0378837fc0e0c0470446fa115408c211ea418c1952450619660c74063844c522910a3908c6081d04704874a1208887411c90a3a865a438301c300e54074903b0019890a340b6f08670299d31e411ea0b86874d03ae02e7d195e85da195d0b9f43770e978308a26382e1a389c0e9a075c114604158173e8c8e195f09e6451f04f1839f21bb86ffc31f858bc170d4108905605df0658828e227dc4ef443ac5bf433fc1b6c82fa44c48cb644cd09fe0f190659513c08989196c22665063019550c5a1e320b84865942e20849d44da8cc70333019550dc0868103648afe87ff218850db8868303708195518ae1e320b84a1251ffd0ecf44890c0f197d2117424306e5197d0ffe51292184444b005c24b3621559427a841a0a86214c428e28411436e04fc4243040042e123ff9425e2155031022ab90aac8db642a2833fc081886d2053b05cc911fa7ea03e6c1001154e841241d1051c42e1219651ffc8f0e433d086414372a21b46e3a1b9519fe0683036c836d81b7e0da703102888c0b98a11742ea01818174e04fc03292337831ae83e60b84865942e201790178e0652466388548304487c10f24100108e2851c42e1219651ffc89fe1093a656925201958065b0331c19fe17c60c4d819551a4c0d560359018810dc086e242f201794178e0681034281a701abc06bd0553a1048081884a0041f063093ef489b74453813c90a2423be08008ffe42a20307c425e06204553a36d908240cff1074235f884fc10010b848ffe50e5084bc42aa062046db236dd0db88cff034081a0c1b1c06d2036481b840b9885d405d382a9d0ca4842010b48103108202bfe0cb28ffe50dd017090b9886d2467fa1c0832ca331c0ccc16020cb28ffe5001a147132b489fe0ef506064007213d10d723ff91b8e86e5467f81a0c1aec0db606d38832c310417090cb28ffe50d0815591aec86bd5097a33fc0d0a06d20371085d42e6410010b84a199454781790425e21550b710aae8200217090b9886d2436aa33fc1a1c0d760343215787ff285a00c428db646dba1b7119fe06810341835f80da40dc7036b01af00dc2214c42e1219651ffca1710553a29b80a74053902ae8173141d08c1e05e3832f918ac194a080085c2454f810800818841110a6a18b02ec42c582bb43ff919fc8682467f81a0c1b6c17940c4306e5036aa0a486bb21af1425e8cff034181b481b8e06dc41490aae429d16a187ff233f9426c1a0a1ffc8c0f053702a9d421a84be0a8817320800851c42e123ff90cf406214b3624cfd1b6c8cff067f01b480a8805cc453b16a182e123ff90c0c05d405d382ab941e884be19fe068306db01b9509441a0c0dca800e0a88155a1ffc8d76435e233fc0d060dc7036e05abc31043ff924de81760b98a0010ca186d29063065582e121965197c995a467f81b483b1805cc432aa449c828417091ffc8dc74372a33fc0d060db606df8369c238c18860b84865947ff21790183c0aa74b678cbe82e6244a86bb417090cb2a0f902e6236991b4e86810341836f80dca064241d705c247ff21818174e136e0ca5065946bb21af519fe068506e381b88197c8cde0ca511860ca50c1f0308a0cc820023ff90c408db6467f833f80d88040c420f056d8200a14750b86847046ffa1c010e0286ee06ef81bc40dda0e97037a81c8c0e54040e45cfa299d226e1072417a32fa0b848aae4b72855682e62307865f43ff91b7e86e1467f81a0c0da40dc7036e20a5860f862082e123ff91b8e86e5467f81a0c1b6c0da72227047242e1a3ff90c2c05b90247066000986655209aa89a74427888e82e1a2e7d094c44da0b988c1e0c41062042e1219651ffc8611312705030a3b04c04251010a4207423185bb4170d4120196a08e48eb65047110f8200a1bc00e0208df4238222fc82443138189e32ba08e4875c43af21bc40de80749038181701091a237e40c232fa20ac13060802882f045722d5c43f411c90a3a8e2f438c21bb81bbe0704038001ca408f497fe11bf102908e1051d50380140c3d4c141028ec150d031411c50cb28aa746bb233fc1a4c0d9706e3823bd197c845d031f058c902f18d786078621829d1038840f88778b680aa790008620828e23ff90f7287b547b783ddc0f7807bd42b8818b80cf420460cab05722dc304c3071b01d50caa4377c6ef418d8657414750cb48a2e0322997c82e123ff91b7e86e1467f81a0c0da406dc0310a1881181c5e560800851c47ff2285818ae06554653a17e00bea0c7704db8630909c88414094105c25014019550ca8862d224d05c2500e8ffe831c81164194e88d744df84f0820884a082e123ff9341c85f505f305cc8f510f0f82450672820024ca108da9941422896aa86ef8ec7874785c1831c018e47d3c19550c0a0629028ea2878cc3419651ffca0014316819551b7e8cff06e38184465f436fcc03c17090cb29ff6065f2371d0dca8cff0341836fc1b4e189e0ca905c2432ca3ff9183c0cde02e627e4032a42d3c334435581abc0d6f3fc7051c432ca3ff91a9c0dc7065f218480a28267e08e2851c48cb814a90a220a2704db823bd113e139209462e7e0a3885c2432ca3ff93f7e85c40316846dc0caa8c2608cb836fd0dc28cff03418371c1ade06dc065f218790a2813430295247450a14044426830ffe499887ee03f628cff036c836d8d04c3ff90dc086e1434081a0c0db406dc3413065943690371cdb3c100108e28449044b04e4832aa6320272414710ff889fe3f1f0400428e217090a6805350202810201f9c87e144ff018b80caa86e2434281a280d7a04320aab06e14341834d81ade7e1222441b4a0a3885c2432ca3ff90c02060203fe23f590cf40bef031712ca8238a19651ffe0a0f023a811d8124c5efa08e28659428409b7862b89ce8238a1471121c4a120b84869248d123438178e0dc60ca906a30261194882e1219651ffc8d1e434821a4919fe0683068701b480db80dc60daa06548200214710b8486594df027b7d0a680edf03c801f94080a040805c7017243e6c852002918293c0924049108cba34991a4e8694434b233fc0d0206830687036fc1a7c06ac06e7019550ca89f3a431c832f918ae1f220f90896644db86530b1f414753e6605020fa3051c432ca3ff93dda1f14032aa36fd0dc086e14371233fc0d020683034281a781b8e06da06b781b700d1404b90258a1444291087c8480b032f90c24104c44332659430f412e40a38865947ff21f2118ae1ef4428887bf40ca88dbf437021b8519fe068103418371c0db406dc065f21848209899870c3d051c432ca18e409dc0cbe46e3a33fc1a3c0d6e394b06594258a72641a7c86544340818e48dc414710cb28ffe44d78136009629c99069f219550ca8868103e4218e40dc84b7a0a3885c247ff278a80caa8dbf437021b850dc48dc6467f81a040d0606850687033f81a4c069e0351835580d880d8e03690371c0dd20d5e036481b580db40d6f036e01a280d241eb643b903cbc0b90167848cb826bc09b072660a3a9e980f4f07a88136e1eaf0db41eab828e23ff9135e04d837f904004f518719937f898ca4228856f9107e10323bcc77ea0800847142248112846bc14710a461e9a4e68878c84db84a488cbc14710b848ffe4f170797d0b8805e504ab02f3c12bc1e76030f218813d0e852308cba6bd43b7410010a38865947ff279ec08189e6942080235d13ae052a4667166787ff21db92cce9016427418da820021471149e05220f36210080edc89c7427507010236c100108189e650238a4ca108da889e2591040042080104811ae845c02bb0aff828e217091ffc85cc4f2ba26bc09b00a4f39330400428e219651ffc84b90f1f8465c393284ac0a3aa14442b7c841202080176111ae86060261013b8197c91da4309041310ad019ca08008471428e2196510de0438020301db9096291da028885999197c9016450b011a44e7426d82784100108e28449044b1bd28200211c539461d7d4f0621124089408960797878683c6434790d248cff0687076311b8c66160a388659462b86fc8138c8523046ba34790d248cff068701b481b8e0dc636cf04004eee878152cf09d88436e220fcb39410010c5c076e0ef3077e9232e86944bce21a0c107e085e2d6104004efaa20fc084616ee097b04004ef6233fc1a7e101a442f05f1c0818978212cd0400467f01a7808188966442f15f4820021709179c129004ab81951081886e2442f17668255025583b101dd7462b818b4e67c14713b8685200249012443b988cff069f8406910bc0ecf21450d56035907631136c0639032a213c10dc484682ecd0471428e217090cb29da5423a076cc0ca8863902760763119fe0d6e029524cd00cca62760a38865946dfa1b810dc28cff034081a0c3b1886b506b7832d8144c050c0a5504004ece019511b7e86e2467f81a1419fc06a13aff0400428e2196509dc063902760763119fe0d1e06b7011b50a54885e0332810312d9832fa0b84865943690371cd2dc10010ee4167846db21b7119fe0683067f01a800818885e20351d2903b7071990f1807cd02e1275bd232e8d26467f836fc0ca88bce031c9a638200217093aae8bce0277018e43ac691a80256057d128ea841011af040042e12196538e2862a05d3832f9247886e4441f81a041a7c12c60a3885c2432ca3ff90ca88dbf437021b851b8c8cff034081a0c1a1c0cfe0693035580d640d8e06e381b241ade06dc0349026d83a708a260288832f939328cc702f2861e8200211c50a38852a4278222d808b2045c0206223bd0aec08f7047f011b9082415fa08008471428e217090cb28ffe462b818b439741bf20e67873b839ee85e505e7049bc2326127a48d1018810ca88dbf437021b850dc49bfc467f81a040d06068502570371c0dd206da06b781a28197c85140295219c90a1404e10304211b911ae8ae602250122410cc840211df040042e1217311b4c8681069f012c10964883f2a730400428e217090a4005230e688736919fe0dbf032a22f380b988da646d3a1a040d060d3e034a012c9080c465e08008471469301a78232e886f021c010182658257e08009cbc08e305c2432ca3ff936e40cbe431c819511b7e86e04370a33fc0d020683036901b680db805cc42f28662093d41124112c271a0a38851d43b903cbc2cf0850206db21b710dba87d6467f81a0c0d0a0d26034801b840d701197032a213b009dc052a427088d7828e23ff9135e04d80527828fc0a441bea0e48a18b83e6c10011b7e8dc6467f834380d3c06920dfa04b18200211c50b8486594e32a315c0c54066403b70719938e2065446dfa1b811b8c8cff03408343819fc0d2606ab01ac80da40d2f0349026d80b9884f044af0116408189b5911df040042e122f3809dc05cc43692369919fe0681068f034f8e284718428ec14750c5c076e0e30014083e3410010b84865944e787138197c8dc74372233fc0d020d1e06df834f80ca88bce0277012c5107e11b60800847142e1219b80c72065446dfa1b810dc286e246e3233fc0d02068303428343819fc0d26034f035580d6406c406c701ba40d9206da036e01a280d2409b60278222bc08b208b6022e023bd0962840c42bb022780bc205c402f282f3c0ce4857805b30100108e28ffe42372701108040412042f823bd0afc85a805a7018200c3a857005bfa3a3d0ddc073a039f01d64192c07c907cb21f2915dc059d0b2504004238a3ff9081888664437810e40ae415b608008dbf46e3233fc1a1c069e03490257d107e042308db065943572357919fe068103690371c0dc06d9e08008471422481128112c08d7468fa1e310d020d5e138d04004238a6f45102e089607978147537a6078c428101e3934101b7220a718da0f1918ca0f1904004238a6d2d0814077202010101808e81b6943b72147136c41b650db906f0118ae0a1635f3051c42e1219651ffc8cbe431c86821144c065446dfa1b810dc286e246e3233fc0d0206830342834380d640d8e036901ba41abc0d6f036e01a280d2404f2422e015d8372c8523052782338139c862d02e623078261e867245678620828e217091ffc9b7b0dc2a6e180a5484dd023726e29181c05d425bb0ffe49a3a18850aa2219a36f814720a3885c247ff21731183c130f433922b3c0c40852235eb05c247ff218b4137e05cc423723078261e854410cd05c246e3a1b9519fe068306df8369c0caa99a20ca9051d42810ede8d070cbe88668704828e23ff909b025da0cb28d3f4350a33fc0d0a0dc703710195535bc195234cc10020caa86544da8832f919bc0c6f08e2861e82e1219651ffc8cc703150627830f414750b848659428106a9535ba1b3403e321f20136c8d56435621ab519fe06830342836fc0dca06d4032aa195118ec063934b70471428e26bac232e1b22426f013740a1406554477a36fd1b8c8cff0687035580d2409b7422c88d78238a147136129b11431c86bc5144c0654467f81b810d64068102792357808b208ef444f9ac183e8826dd1aac86ad467f81a141b7e06d4341d06594d7f826dd1aac86ac467f81a0c1b7e06e5096f0655832ca6bc519fe0dc7065f2315c0caa86e0434083578114c273a0cb48ebe03b2991a868f036fc0caa865444df8275846bc19651a4c8694434b233fc0d060d0e06df81ab01b9c0655432a226dd18ae63ce0a3885c2432ca3ff9172c060103010180c0b90065d03eb21f3535941acc45278465d2d96187a357c89d6358d051c47ff2148809bc4b2a114c08d7468fa1a041abc062e139d17d142dc1395828e23ff91ffe065446dfa1b8519fe0683067f01a300d6406b9036201b400db8167844d7828fc09e48459045b0117032828b6e02229a9e828e2685d149e0a3f029106a7132381f3622e0054915bf040042e123ff934b4191c03e321f202f888c760d40019551b7e8dc6467f8343819fc06d2036f063dd2e7e869202e624c2c0c0c1347420621048082a11ba0b849a630d3ca33fc0da418f7431505cc8200211c50b848659468f034b80c5805cc46d32369d2e7286810341835980dca179f065f223bd0cc8089e047fa207c237417090cb28694434b21a0c1a1c0da706e7045242e64100108e28659465b068200fa207c64d1a2337c18de1a3d0d0721b491b4c8da7436aa33fc0d0206830687034780d5c0699034a01a18138c889f022886848477c17091b7e86e0467f81a040da40d5e02e6218b44e3c100108e285c247ff219511b7e86e046e3233fc0d020d0e067f034980da40daf06af01a48138e89c643168227c08a205cc4477a1031183c045802f421080236c1965340819f8465b0682077b4103108b0046d420f091682e1219550ca8862d063785cc8cc4061e828e228980c72103231ef051c4b3c21f590f9a8db646dba33fc0d02198446af01428113e271a0800851c42e1219651ffc99cb467f833f81a4c06b203690371c232e0cbe4c6d01f190f901984450b8673c0b988c76032a213c50dc086e146e3222d80d0206830687010311a5e06dc03490227808dc881f047fa1998183e187a1ffc862a0303016a4a7c434780d5c0d6e036c836d81b7e0655432a2315808e2851c432ca32f90dc886e54373237390d0206830342834381a9e0d6603560369c0d4c069608cb8664411de99a703e3266510a14089f0807052a8cd201308266e66820a3885113341062d063b05cc8238a1471332208ef4cca231d8332e052a4276969f82e1265e40f9059fe0a38993c428507c682e123ff92f3e07d103e3218b40b98928045e3818812cce3ffa16be19b60c72195208e28d26035905e7c477c14750cb4872a03b00642c533c1c780e42654608e2851c428f0142831ee88ef467f811641a3c0dbf0ace08d78331228d8533c11c90e508e56437701bd00e080e962c210ae60c11065947ff234990d2c8cff0687036d81b7e0dce091f0620832ca64287ff419651ffc8cce03329313826aa26990bdc185209b813da0cdc198a0d7014aa1a3c131108dd11974234834993186271a0cb28d4e06e398b78370865586e3a4ca4310417a85cfc11c51b7e9328467f8227cbac414710cb28cbe46e3a1b9119fe068106b701ad80a2c14aa0b8687044382a1c190ddc0ddf037881c481c6e0720038f01d34097c84dc02518131409ec8b9f42f609a782e1a389c0e9a59aa0c5c08a631950cee0cc50638197d06811a3f051d432d237fd0e0286ee0378838581d7c072a048fa299d0b72050e0cc50db606df81885198e1956080284350433840e86db062183b0059f8874c11c90a3a86ed437821bb80de207280874a1210533c19650d640dc704efa18e465f411c90a3a865a4242028782d202dfa0a38844e07ab227f8c65c1150207410050cb48b3e0be88103908a804704beea37fd20ba8b5f037702dbcb58c315c318498c80cab065947ff2150c154e8d76435e233fc0d060dc7036e032f90c2218820c5c06554272a1b810d02357a08028429042704d6867f86ae828e227f818ae0a16138f06594693a1a590d020d0e06a783738316632fa169c19a20a3889fe1ead051c47ff2184885a411c90a3a865a4246028d811be8dff4380a1bb80de20ebe03a4819890b582dfa0db8989b4341818e0b4042f1c2e6432f921ac17320cb28db6436e233fc0d060dc703709477825009ce865f24140bcac14e899dc15c87ff422fc088c247e096a2e7e30c61862428e2170d0cb48ffe430b028fc0a4a078603c021de10cc484a2075f23afd0ddc0ddf0389038bc0ea00e17071b81305097c913603bd2180112ce062e02ec83bd90caa84c8463b836fd09a404d1067f8247d0d6461361dac60760f0a065a43c3019891d7e876046ef81bc40e40075a038f013703044184f4b3c23f990fac86dc4896980683ba03b3cc24411c9115e091702792253826b43bf908e2851c47ff23bdc0ef48780477b227f80c5c180646dfa1b810dc286e2467f81a040d060685067f034980da40dc7034e035780db806bd0477a229c0a1409ce42b9017091ffc86214b7ca17542f8c12820b86846004f7213d517be192a08008471428e21709125e049a03c481eb41eac89fe0317019551b7e86e0467f81a041a4c0d5e0477a229c272c36fd228e1b860c5c19560a3884fc063b865484e721270260c18d887343a590de8395a0918299e0c0a53e221f612f60b86855a45eb055c8be9840182cb07e88805211c91d7c8762437701bd01bfe07080707811e9087804540242a16f0238411c90dda86f0437701bc41bfe0e8f0383011c12eae17060bba183208e0911a21d3040142d1011c111be85c0441b01195163c156a105e041a131f0472432d21bc1272a86f105b781c180ec010e94b3f047a8b4a04008200210c0baf419511b7e8cff06ab01ac8136c277e08e2851c432ca3ff9141c07e0433d052a822e031dc08da966f0ca90dff4380a1c0d0ddc06f1037a03a5c1d7c074903af1727839821cc91ccc86ee0378837981d2e0ebe03a481d74b93c147108b2051213bd0d26434a233fc0d060d3f06d385c5025ec307c2e641b94b57c1bd00e9c415a0e248e27438a21bb80de20de6075f01d2421d2875d2ead05c245e304b18200210310962868043408d3e82e123ff919fc86824343233fc0d060d0e069f836d80dca06d5025ea5abc0b9885d50c430cfe434121a1919fe06830687036d80dca06d50b579113889204bd82e1a379d2eaa86f402fe82fd80e9c2e7e085c10320800840c4433233f919fe1a261a4c23be090411ea2d1617020dda86f049caa1bb80de20eb603b005a2c874c10010a3888b6022c8103121448cfe42491729867f21a0919fe0683068f01a50943c35580d6409b613bd0d3f097904da0ef106860819040046d321b510daa86810342834381acc06ad034301031136c08b613bd0492036925c4519fe4f5e084a10320b8685a102e0a17012d168bf602fe8b9f87ff215c877f412f1080085c24254842740b9896730819046d423721168b52417091ffc85f42d6d047143692369d19fe0683068f01a50b78c10010b848ffe421602178081893d44343217d017dc0d0e036a85cc88b8240d0b6e414e8557411480a745a9e0b848ffe4b6e05abc155c85564310a1750b6ec23bd232e045a08db06a14b52846d8547040c820022ab90aac96e1429d02a3881ac17500bc81732116e10320a7410320b848aae42ab214e40a8c17320b848ffe42fb02f9c2e64217c085a0eee03be81dd01d9e13d40ef3055e159d16af49380d7685af96ca826d051d885006e589948d2685bb0b7e832d21bb50de086ee037883b180ec0526e0b5a0b770577059087ff21858090a843d0ae90dfe0390813d509ec8c8f08c90bee0b9905f2195f0eff42b88ffe83788760875f06628341040c828e219651ffc8678211d0cff0dd3045808190450022d08ef85572450023741a14348c22dc08a4428a12ce269a0a8a10320cea2dda08a0235e08e28dc746e7233fc1a1c0d2e034b023bd232e045011ff085e0216051d52520103216de198a1ffc857202a185a14310419690cb08caf43350339c331423fc477c36d919fe0d7e0362015742b6c1b8432a418b02e642d7c33142a382aac37fd0ddc38fe08009300133f05c2432ca3ff90c0206020c3d093e097b04bd434186a0889b0b9f86e323438349416b423d43ff9222c18860982913605ff0b9f82b886088200211c50a3885c2432ca3ff92bf685200249012442c08163e4205021bc087007720b25a59450b880ba70303138f832ca4cb119fe0dbf032aa331c999c3ff92c84132c467f836d81b7e061e432aa3158998c17091ffc85c4266b05fc173f05c248cba34991a4e8694434aa1a5919fe0681034181a141a1c0d1e069f836d81b7e068e069f0353c1b4e06a606e7019510caa962442e291d48200217090cb2960e43008331c197c8c6f031c818e00b9884050204022f808d884c2099ba12c9097a84e2201105c042dc047a89cd8ffe8239214750cb48a2f028c011e90cc48e0f437a07628200217091ffc8498024c83b58232e8c26086c0d278200217092be88404040782e3c0b9454520b84865947ff257142ba615df0adf218080c0805c502e4018792af68db6436e233fc0d0606900236a11b9113c55360800847147ff221bc0870077202010101827a415144308044a095bc100108e285c2432ca3ff90c0215be4437810e00804040609e9054510c204af6080085c2429a0101408100b8e02e49488820023ff92350046d4237256b1113c13d20abda18402520040c42118108427ae8cff06a704b7c4cf414712b3295a50ad38554096fc4ba425e2130a0cb2959b4667013090d468cff035a036fc0a1884e10cab14900970159187ff255c12b1414900ac8a33fc2a9a86062af5051c432ca35b81b7e052a432aa14508c3410010b8486594667055e919fe0dbf032aa2e9c266204520abda4a40256e84210819153928eb047142e1219651a4c0dc70aa6a23bd197c85c4048791da8200211c50b849558496b823bd08b0090f022c811682386155e467f833f82a9a840c42e2010549c6419651b7e1280032a219550cca4dba0a3886594a4804bf4197c954543150553519fe0d6e094013558238a14711a4c0d4e0369023bd211a0a2724cd051c432aa36fd0dc086e1467f81a040d060d260374035bc258614aa080085c2432ca3ff9101e04080a92a18040c04065d030f236d90db88cff034181b780d2006e10236a4c2c32a410010b8485cc48d401b491b4c846d467f81a04084608b7045b010841b7e0d4f06df0404c985410010b8494ef429a0542428ea8498024c81ec8299294d22a01040042e1210240ee405cc48d401b4908dc8cff26230400428e2170928ea8498024c81ec829ca53260cb2865546dfa1b8119fe068106e381ba00cd032fa0800851c42e12522109300499076b01ec8299294d20a6ba145029bc8cff068f011b9113e3d5a0cb28dc7065f253600caa845026510c571ead051c4295235b919fe0d4e266f0471428e219651ffc851e047b8285c08dc94a01a3d0471428e252e80caa8dbf46e3233fc1a1c0d2606a701a4811de846d45138243c266c11c50a38865947ff252a008dc8d1e4348233fc0d060d2606a70371c1ade08ef451381339259814aa0a38865947ff231582934851e02708527119fe0d4e06e38456c26741ad0286419b4331414710cb28ffe4a48032f90a280612029521339237835ba08e2851c46e3a373919fe0d0e06b701a58a204100108e285c2432ca51d90814086f021c01dc80b9891da03692369d19fe068306df81b94258c195628d4040042e1219651ffc840c467f245b519fe06010301036d830f4100108e2851c42e1219651ffc853603f284fed28828c5609eba33fc0d3c06a306a70371c197c85140309051100a5488f7028504ca008dc84c2032a2347d0d2284ce431c81a040d0a04b2434e01a84094212f61ade868303481171862b143e8477a289c295411c50cb29431065f2371d1b9c8cff0687034781b7e06960236a4f6c32a414711ffc85140309050502650046e432a234791a3e86904348a18e419fe0681034181a140d3c06a306a701ad41ade06a1029521308099c84b2425ea138028641471281e8cff035a035b89ec411c51a4c06a306a7023bd08e2851c4a01014a91ade86830348046a4236c11c509c204c204cfa243c08da91f11a3f0471428e219651ffc865546dfa1b810dc28dc64994233fc0d0206830687034980d460d4e06e381b241ade06920236a114011de8a270487814a927ba0cbe4309109e832ca333c2bec23bd08b2045a26dd12c50a550d1e22e3052a434286b8820024310206417090b8805c502e302e38171e132208c2845b408da846e49d72100108e28406045b822d8273488f709da019551b7e86e04370a33fc0d02068306e381ba01ade45f20b84862a05d384d3425fa136e0ca904004238a103110de043808ed018b00cb28ffe432aa36fd0dc28cff03418371c0db80cbe4303139b826e09ee8613061e82002101808b04d060de2070620d306ed437821bb80de20e8f03b01057832aa4768939449c065f411c50a3885c247ff24da026a6862a05d7046142478934d023721951113c134145138243c08b2045a09b7218480c3c8db6436e233fc0d06069e06a701a80097a475a0cb28cbe432121b910d0236fa0bf82ade0a3885c247ff22e9c0c0c0655437021b851b8c86810341834380d6a0d6f0349011b9113c04510286014a9144e4d060800865549a3a371908280d0e26790dbf4370a33fc0d060dc7036e11d4832aa17610dc086810dad05c245d392e78238a46dc477c3ff9155c91150c43069208dd0ffe42b9046e9222a2aba1ffc8c26099d0c2623a30dbf227d1331095b91d1832ca3ff90c24108d486b0cbe86a701b48211a267e19fe36da1b7e8dc6467f834381a4c0692263104004238a20580892044a047703cbc0f344a22232611a208cb846e82e123ff90bac05d4032aa449c310c36fc0af819560ca885e846dfa33fc6d7c22d8984c190832a422dc321410010b848a8f02120173108da86d2467f8d1e821104ce834281a98261414711ffc85140309018791b6c86dd467f81a141a4c06b808cb852a832ca3ff90d4686a6467f81a141b6c06e622b9065943328195509848dbf467f86a3823d2299d21d81c1219fe06a309850c57197d0fff03648367816ac15fa0cb286662589065947ff234990d2c8cff0687036d81b7e0dce030f219550c240665197d061e48938655822c88ef826604bc862b0cbe8270850c843b88ff8238a1471144e051e0477a11f033444add1b7e8cff06a70267909524aaa0b848659432a21955179c0c6f04cf235391a9e8cff034084a010dc8461a0a38865947ff236fd0dc086e1467f81a040d060d4e06ab0371c0d380d5e036e0267d0c3c8514028f01444197c89b7066381280138e1dba0ce432fa0cb28cfe4341233fc0d060dbf094021b948c4c46a02364465c236c32f918de19ca091014aa08a0040c422c08ef82e123ff91b6c0dbf030f22f1c32a417090cb28ffe493781879178e0c1e032a232f91b7e8cff1b8f065946db21b7119fe068306e381b84197c8c6f0ca9090f133f040c422d02278477c18447ff410010b84865947ff218a8174e05d605d7018b424901170091e248780818842402aaa35d90d7886bd467f81a0c0d0a0dc7036e01b8891fc19651ffc8cfe4341233fc0d060db606df81b940c3c8654466f0cbe832ca3ff924568cff06930371c232e0cbe4236a1a410d248683068701b701b8c061e466f0654832ca3ff91a3c0db606df811b50c3c865448cba33780d2c8cbe46870dce87ff247fc241e1218467f835d88b9411c50a388ffe46930465c11de84880295246946b7c14710cb28ffe42490227808dc8d1e4348233fc0d060dc706b781b70197c852a4338861e8238a14710a4611f5447b811f408dc882e468fa1a0434443ff923e405720c430db7434081ad42864100108e285c242e621b491b4e86d5467f81a0c1a1c0d1e034a01a18232e11700236a11b908a008ef422c01148206414711ffc8514030911d18808a18e4259417090cb2915e1ffd05c247ff2267d1a9c8d4f467f81a041b6c0dbf06d3018790caa8ba70b9906380ce5051c47ff214500c24061e44cfa36d919fe353a0d021b321ffc8c26234706e4197d05c2432ca3ff91a4c8694434b233fc0d060d0e06db036fc1b4e0dce22c104150819090f213d0ffe48c2a18408d141a0c0d7845ca0ae418820cb28ffe468f21a410d248cff0341834381b8e06dc06e3118a8238a14710924049111df065947ff234990d2c8cff0687036d81b7e0dce030f219510caa8c6f06638cbe82e123479225685c24349245691a1c0ba706e306558238a14710cb28ffe447b811f00a548514065f218a887fc15c85574114023741001085a085f081905c2432ca3ff919fc86824343233fc0d060d0e06db036fc0dca06d5032aa1731174e062a030f2184865f417090cb28ffe468f21a410d248cff0341834380da40dc7036e037180b98861e432aa18480c5432fa0d06369e19fe068303690371c0db8429e0b8685dc227b0691434286bd8316065582ef066d825f22699098a130e0a38912e1ffd04a5143f05c34260a2f5c25f410010d0406a0084e840c822808ef84d78779834186e1881804be82e6233fc3694145065f4187922221b860c7417320abc15960d0a1a86223e1b8219fe36fe1b7e8cff0d6506810d930c170cdb06a0097906f10383047a8378870182e1a17a80bd233ba0aac86dc434186bc82e623038310c1a0c36e43a3d206e11ea08e4851d432d21c180e54074903b0043a508f485c0448f016e414ce866c0cc5072a14cf06060cd110f614cf0556425e21af91a1c1a8a19fe06a306a7109e828d0662833b06628239214750cb485b9048f0198914ce8ebe437707288378874982dc866283a481d80201417060b86874d03ae02e7d195c85ea0cb10471423e811f833443ff9184c0545025904ce85378ac783408353c2674369d0d061b9608e4851d432d21c101c2c0ebe214d10a40a3b06ee1d1f04a0138d04014747a41190ddc0867021a909c8663066282e1219651ffc8cfe485d108982e1219651ffc8d26483e233fc0c020602203705c342ec82edc32c41450267414711ffc904c0310242550a4206e4437321a040d0a0d4f035310398826109b823d2198908c20a36123f04004802847183418682855f855d8261099f825404bc8376840e82e121965212a86020846a414065f414710b84865947ff230f90c408601033c8cbe82e1219651ffc860220d5051c42e1219651ffc8cfe434121a1919fe06830687036d80dca06d520df051c42e1219651ffc8d26434a21a5919fe06830687036d81b4e0dce0826032f90cf210500310218402e6411c90a3a8494024b047a838221c190ddc06f1075b01d3420ac1962184c18821bfe8701437701bc41d7c0749080505c082e1a17f817ee2e7e08e2865944770cbe828e23ff90cf206060c43051c47ff219e00c24188208ac103a20543ffa0b868e8f43a4a1bb80de206ed074b81c041c4e0b9f423822fdc206013020984133a088610320ddc1c120b98840c436aa3438343433fc1b7e1952080285c344b782f5c081c841a09830c0e158d04820b8305fc09810c0e187d06ee037881bb40e02040e446308df8200a1bc00e02040e423108df86db0c3e828e23ff90a0005f8097b051c450b013e8295414710a280ffe430904d0825b040e828e21444147c09b7138d051d4802065a8200211c50f90100208190cf7033e8662834121a0c0d2823be

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 17806 21901 == pos 8 ||| pos 22 ||| neg 39 ||| neg 42 ||| pos 45 ||| pos 72 ||| neg 84 ||| pos 90 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| pos 22 ||| neg 39 ||| neg 42 ||| pos 45 ||| pos 72 ||| neg 84 ||| pos 90 ||| pos 103) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 17806 21901 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 15, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 34, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [39, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 45, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 46, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [43, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 23] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 0 2 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 1 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 4 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 3 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), (sz.lift (by decide) (m.bitC 62 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 4 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 3 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 39 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 39 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 3 (by decide))), (sz.lift (by decide) (m.bitC 45 1 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), (sz.lift (by decide) (m.bitC 53 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 7 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 42 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨extraU0, extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| pos 22 ||| neg 39 ||| neg 42 ||| pos 45 ||| pos 72 ||| neg 84 ||| pos 90 ||| pos 103)) (b8 : f 8 = false) (b22 : f 22 = false) (b39 : f 39 = true) (b42 : f 42 = true) (b45 : f 45 = false) (b72 : f 72 = false) (b84 : f 84 = true) (b90 : f 90 = false) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 44, 79, 85, 90, 144, 169, 180, 206] := by
    by_contra hno
    have : (pos 8 ||| pos 22 ||| neg 39 ||| neg 42 ||| pos 45 ||| pos 72 ||| neg 84 ||| pos 90 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 180/2=90 by decide, show 180%2=0 by decide] at ek; simp [b90] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek

end C5Leaf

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have result := C5Leaf.last (CertH5.Sinz.extAssign p w) (C5Leaf.link m sz extraU0 extraU1)
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b90 : CertH5.Sinz.extAssign p w 90 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (25, false, false) (by decide)).mp ⟨i, (coord (q i) 25 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b22 b39 b42 b45 b72 b84 b90 b103
