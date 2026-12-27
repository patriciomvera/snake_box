import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (.fork (leaf 4496334851) (leaf 738254851))) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))) (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 9329238147)))))) (.fork (.fork (.fork (.fork (leaf 9866109059) (leaf 10939883651)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283)))) (.fork (.fork (leaf 11545476112387) (.fork (leaf 37933755179011) (leaf 11545744547843))) (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963))))) (.fork (.fork (.fork (leaf 37934560485379) (leaf 37935634227203)) (.fork (leaf 78582687194285503361908741) (.fork (leaf 77524764762243) (leaf 81922811273347)))) (.fork (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 81923079708803))) (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443)))) (.fork (.fork (leaf 12644987756547) (.fork (leaf 39033266823171) (leaf 12645390409731))) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851))))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 79187223900077411688054791) (.fork (leaf 78624276406403) (leaf 83022322917507)))) (.fork (.fork (leaf 91818415939715) (.fork (leaf 83022725570691) (leaf 91818818592899))) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051)))))) (.fork (.fork (.fork (.fork (leaf 117877573070759544562450567) (leaf 1122313)) (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 40133852209159)))) (.fork (.fork (leaf 40134925950983) (.fork (leaf 22541129293829) (leaf 40133315338245))) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 22541666230281))))) (.fork (.fork (.fork (leaf 40134926016521) (.fork (leaf 84122371432583) (leaf 92918464454791))) (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 110512261111943)))) (.fork (.fork (leaf 84122371432581) (.fork (leaf 92918464454789) (leaf 92919001325701))) (.fork (leaf 110511187370117) (.fork (leaf 110512261111941) (leaf 92919001391241)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110512261243017) (leaf 118482109776547054372307076)) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051)))) (.fork (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283))) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003))))) (.fork (.fork (.fork (leaf 1155085) (leaf 15944059559941)) (.fork (leaf 42332338626565) (.fork (leaf 42333143965709) (leaf 42333143932933)))) (.fork (.fork (leaf 81000834017453136196747268) (.fork (leaf 86321394720901) (leaf 112709673787525))) (.fork (leaf 112710479126669) (.fork (leaf 112710479093893) (leaf 112711552835717)))))) (.fork (.fork (.fork (.fork (leaf 112711552966797) (leaf 119690002524450360552145028)) (.fork (leaf 119691183116071077963448452) (.fork (leaf 119691183188128672001376388) (leaf 119691183188135269272494218)))) (.fork (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25839664226311))) (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215))))) (.fork (.fork (.fork (leaf 43433863553039) (leaf 43433863667727)) (.fork (leaf 81605370723245044522893318) (.fork (leaf 87420906365063) (leaf 113809185431687)))) (.fork (.fork (leaf 113810124972175) (.fork (leaf 96217938911367) (leaf 113810124955783))) (.fork (leaf 113811198697607) (.fork (leaf 113811198828687) (leaf 120294539230241169366663302))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1187857) (leaf 9346855575561)) (.fork (leaf 26939175837705) (.fork (leaf 82208726765350394861289480) (leaf 82209907356971112272592904)))) (.fork (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752))) (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243))))) (.fork (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731)))) (.fork (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643))) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 46731190542357)))))) (.fork (.fork (.fork (.fork (leaf 46730922074117) (leaf 29139004465157)) (.fork (leaf 46731190509573) (.fork (leaf 46732801187861) (leaf 46732801122309)))) (.fork (.fork (leaf 83417800140907063963435012) (.fork (leaf 83418980732527781374738436) (leaf 86321931657349))) (.fork (leaf 117108525703317) (.fork (leaf 117108257235077) (leaf 122109330011298504329281668))))) (.fork (.fork (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 47830836387863))) (.fork (leaf 47830433718279) (.fork (leaf 30238650327047) (leaf 47830836371463)))) (.fork (.fork (leaf 47832447049751) (.fork (leaf 47832446984199) (leaf 84022336846697872777953286))) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 100615582834823))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122713866717090412655427718) (leaf 1253401)) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 88520954929301)))) (.fork (.fork (leaf 84122774184073) (.fork (leaf 119307280507029) (leaf 119307280507017))) (.fork (leaf 119309428007063) (.fork (leaf 119307280490633) (leaf 119307817394313))))) (.fork (.fork (.fork (leaf 123317222723171364021371016) (leaf 123318403422882320981606548)) (.fork (leaf 123318403422878472489566344) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)))) (.fork (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379))) (.fork (leaf 1946378259) (.fork (leaf 1946378251) (leaf 3959660571)))))) (.fork (.fork (.fork (.fork (leaf 2080595987) (leaf 3959676955)) (.fork (leaf 1812094987) (.fork (leaf 3959644179) (leaf 6107127827)))) (.fork (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 6107389979))) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10537361555))))) (.fork (.fork (.fork (leaf 10537361547) (leaf 12550643867)) (.fork (leaf 14698127515) (.fork (leaf 10671579275) (leaf 12550660251)))) (.fork (.fork (leaf 14698143899) (.fork (leaf 12550627475) (leaf 14698111123))) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1286173) (leaf 15944730714125)) (.fork (leaf 51129237069845) (.fork (leaf 33537051025421) (leaf 51129237069837)))) (.fork (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 121506840682651))) (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 121506572230805))))) (.fork (.fork (.fork (leaf 103914386186381) (leaf 121506572230797)) (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559)))) (.fork (.fork (leaf 17044242358287) (.fork (leaf 52228882915351) (leaf 34636696870927))) (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)))))) (.fork (.fork (.fork (.fork (leaf 88521357615255) (leaf 122606352326811)) (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311)))) (.fork (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358))) (.fork (leaf 1318945) (.fork (leaf 53330676293663) (leaf 53330676293661))))) (.fork (.fork (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 106113677910169))) (.fork (leaf 106113677910161) (.fork (leaf 106113677893785) (leaf 106113677893777)))) (.fork (.fork (leaf 106113677861009) (.fork (leaf 1335331) (leaf 54428308889603))) (.fork (leaf 54428443107331) (.fork (leaf 54429248413699) (leaf 124805644050563)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 1351717) (.fork (leaf 29139809902597) (leaf 55528894308389)))) (.fork (.fork (leaf 55528088969221) (.fork (leaf 88255274378863047984037892) (leaf 88255274414894044026257412))) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 125905424130181))))) (.fork (.fork (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188)) (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655)))) (.fork (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895))) (.fork (leaf 56627600613383) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134)))))) (.fork (.fork (.fork (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719)))) (.fork (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 100617059360903))) (.fork (leaf 127005338427527) (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910))))) (.fork (.fork (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 57727112241189))) (.fork (leaf 57728185999399) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)))) (.fork (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280))) (.fork (leaf 89464347826477860678565896) (.fork (leaf 92919941079177) (leaf 128104447402121))))))) (.fork (.fork (.fork (.fork (.fork (leaf 101716168319113) (leaf 128104447385737)) (.fork (leaf 128104984289417) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084)))) (.fork (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056))) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 128759233702948603344208010))))) (.fork (.fork (.fork (leaf 128759233702949702855835786) (leaf 103915460059301)) (.fork (leaf 95119232770189) (.fork (leaf 130303739125925) (leaf 130304812884139)))) (.fork (.fork (leaf 103915460010125) (.fork (leaf 130304812884133) (leaf 129361999467265690067828876))) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)))))) (.fork (.fork (.fork (.fork (leaf 129363770408741611181998220) (leaf 1433647)) (.fork (leaf 61026184060943) (.fork (leaf 61027123585039) (leaf 91276186993368266130636814)))) (.fork (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870))) (.fork (leaf 91277957943850287122137102) (.fork (leaf 96218744414351) (leaf 131403384971431))))) (.fork (.fork (.fork (leaf 131404458746027) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670))) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)))) (.fork (.fork (leaf 1450033) (.fork (leaf 35737416622121) (leaf 35737416622097))) (.fork (leaf 35737416572945) (.fork (leaf 106114751783081) (leaf 106114751766697)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132504104607917) (leaf 132504104607913)) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)))) (.fork (.fork (leaf 33538661720085) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676))))) (.fork (.fork (.fork (leaf 65425170161703) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)))) (.fork (.fork (leaf 93696104730989123407757334) (.fork (leaf 135801968320663) (leaf 132384387839312852956790934))) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 1515577)))))) (.fork (.fork (.fork (.fork (leaf 35737953558581) (leaf 35737953558569)) (.fork (leaf 66524816023607) (.fork (leaf 35737953542185) (leaf 66524816023605)))) (.fork (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577))) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288604825))))) (.fork (.fork (.fork (leaf 136902151184553) (leaf 136902151184537)) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011)))) (.fork (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243))) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1548349) (leaf 35738221977629)) (.fork (leaf 68723839311925) (.fork (leaf 68723839311901) (leaf 95509714816837451367415836)))) (.fork (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861))) (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759))))) (.fork (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)))) (.fork (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047))) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023)))))) (.fork (.fork (.fork (.fork (leaf 134804600693310393056346270) (leaf 64)) (.fork (leaf 192) (.fork (leaf 4362592317) (leaf 4362592313)))) (.fork (.fork (leaf 4362592305) (.fork (leaf 8657575999) (leaf 4362575929))) (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 8657575997))))) (.fork (.fork (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993))) (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 8657575969)))) (.fork (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609))) (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12953559225) (leaf 12953559217)) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449)))) (.fork (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897))) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))))) (.fork (.fork (.fork (leaf 1597507) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491)))) (.fork (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539))) (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 46734412161093)))))) (.fork (.fork (.fork (.fork (leaf 55530505183301) (leaf 42336097181701)) (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 55530236715013)))) (.fork (.fork (leaf 46734412128261) (.fork (leaf 97926681115943859833552900) (leaf 117111747322053))) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173))))) (.fork (.fork (.fork (leaf 117111478853765) (.fork (leaf 125908377247941) (leaf 117111747289221))) (.fork (leaf 125908377182341) (.fork (leaf 136617030250594996665729156) (leaf 136617030286623793684693124)))) (.fork (.fork (leaf 1630279) (.fork (leaf 47834058006599) (leaf 56630151028807))) (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175))))))) (.fork (.fork (.fork (.fork (.fork (leaf 56630687948871) (leaf 127007486189767)) (.fork (leaf 113812943986823) (.fork (leaf 127007486173319) (leaf 137221566992414602499211398)))) (.fork (.fork (leaf 1646665) (.fork (leaf 57729259987013) (leaf 57729259986953))) (.fork (leaf 57729259970569) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896))))) (.fork (.fork (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576)) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 119310502125765)))) (.fork (.fork (leaf 119311039013001) (.fork (leaf 137826103662177163849269384) (leaf 137826103698209809360273544))) (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233316286277107722) (leaf 99740291233317385788735498)))))) (.fork (.fork (.fork (.fork (leaf 138430640403998419151503498) (leaf 1679437)) (.fork (leaf 59928551710789) (.fork (leaf 51132458639373) (leaf 59928551661581)))) (.fork (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724))) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939107644646129676) (leaf 100344827939109294114897932))))) (.fork (.fork (.fork (leaf 114912724082829) (.fork (leaf 130305886871749) (leaf 139035177109791426989342916))) (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860)))) (.fork (.fork (leaf 139035177109791426989293708) (.fork (leaf 1695823) (leaf 61029271330887))) (.fork (leaf 52232104501263) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929432590)) (.fork (leaf 122609573945487) (.fork (leaf 122609439695047) (leaf 131405532717255)))) (.fork (.fork (leaf 113813078204559) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502))) (.fork (leaf 139639713752531290929283214) (.fork (leaf 139639713815582235803861134) (leaf 139639713815582235803828366))))) (.fork (.fork (.fork (leaf 139639713815581685712470158) (leaf 1712209)) (.fork (leaf 53331750412365) (.fork (leaf 53331750412361) (leaf 53331750395977)))) (.fork (.fork (leaf 53331750395921) (.fork (leaf 53331750363153) (leaf 132505178595533))) (.fork (leaf 132505178595529) (.fork (leaf 132505178595473) (leaf 132505178579145)))))) (.fork (.fork (.fork (.fork (leaf 132505178579089) (leaf 102158438020455122562727954)) (.fork (leaf 140848787191138354948751506) (.fork (leaf 1744981) (leaf 51132995625029)))) (.fork (.fork (leaf 64327135158341) (.fork (leaf 46734814781461) (leaf 64327672045637))) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))))) (.fork (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164)) (.fork (leaf 134704738771141) (.fork (leaf 134704738771093) (leaf 134704470204565)))) (.fork (.fork (leaf 141453323896930263275028676) (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628))) (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896928613806145684) (leaf 141453323896930263274913940))))))) (.fork (.fork (.fork (.fork (.fork (leaf 52232641470535) (leaf 65426781003847)) (.fork (leaf 47834326425623) (.fork (leaf 65427317907527) (leaf 103367511432038939215151174)))) (.fork (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638))) (.fork (leaf 103367511432038939215052822) (.fork (leaf 1777753) (leaf 53332287348821))))) (.fork (.fork (.fork (leaf 53332287348809) (leaf 66526963769431)) (.fork (leaf 53332287332425) (.fork (leaf 66526963769417) (leaf 119311307448473)))) (.fork (.fork (leaf 136903762026649) (.fork (leaf 136903761928345) (leaf 1794139))) (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072694811)))))) (.fork (.fork (.fork (.fork (leaf 67626072629275) (leaf 138003542139035)) (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 138003407790235)))) (.fork (.fork (leaf 1810525) (.fork (leaf 53332555767885) (leaf 68725987057749))) (.fork (leaf 53332555767837) (.fork (leaf 68725987057741) (leaf 53332555702301))))) (.fork (.fork (.fork (leaf 68725987057693) (.fork (leaf 105181121517887267174711324) (leaf 139103053717709))) (.fork (leaf 121510330736797) (.fork (leaf 139103053717661) (leaf 139103053652125)))) (.fork (.fork (leaf 143871470702081848601378972) (.fork (leaf 143871470702081848601313436) (leaf 1826911))) (.fork (leaf 53332690001999) (.fork (leaf 69825498701911) (leaf 53332690001951)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69825498701903) (leaf 53332689936415)) (.fork (leaf 69825498701855) (.fork (leaf 140202699514015) (leaf 144476007398866557538582686)))) (.fork (.fork (leaf 1843297) (.fork (leaf 53332690051153) (leaf 70925010329693))) (.fork (leaf 70925010280529) (.fork (leaf 106390194929471084095537232) (leaf 106389051217826615441096736))))) (.fork (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 98)))) (.fork (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939))) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307)))))) (.fork (.fork (.fork (.fork (leaf 7181492323) (leaf 7718363235)) (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7718396003)))) (.fork (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435))) (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834))))) (.fork (.fork (.fork (leaf 15504023779) (.fork (leaf 15772475619) (leaf 16309346531))) (.fork (leaf 15504007331) (.fork (leaf 16309379299) (leaf 16309313731)))) (.fork (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954))) (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 64328477483107))))))) (.fork (.fork (.fork (.fork (.fork (leaf 57731139264581) (leaf 57731139264549)) (.fork (leaf 64328745918563) (.fork (leaf 59930162520101) (leaf 64328209031237)))) (.fork (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 134706081079523))) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165))))) (.fork (.fork (.fork (leaf 125909316706469) (leaf 146289027247455171178430628)) (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267)))) (.fork (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 65428391780451))) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711)))))) (.fork (.fork (.fork (.fork (leaf 56631493189671) (leaf 131407277777123)) (.fork (leaf 135805726941411) (.fork (leaf 131407143526567) (leaf 135805190037703)))) (.fork (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286))) (.fork (leaf 1908841) (.fork (leaf 66527500755017) (leaf 66527500754985))))) (.fork (.fork (.fork (leaf 57731273269289) (.fork (leaf 66527500738633) (leaf 66527500738601))) (.fork (leaf 57731139051561) (.fork (leaf 66527500509225) (leaf 108807751488355205487820840)))) (.fork (.fork (leaf 136905372803303) (.fork (leaf 132506789404873) (leaf 132506789404841))) (.fork (leaf 136904835915945) (.fork (leaf 136905372803301) (leaf 132506789388489))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132506789388457) (leaf 136904835899561)) (.fork (leaf 136905372803241) (.fork (leaf 132506789159081) (leaf 1925227)))) (.fork (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567755))) (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731))))) (.fork (.fork (.fork (leaf 138004481728715) (leaf 138004481728683)) (.fork (leaf 1941613) (.fork (leaf 68726792429645) (leaf 110016824881924623630630956)))) (.fork (.fork (leaf 110016382146554406048989228) (.fork (leaf 139104396091621) (leaf 132507057823949))) (.fork (leaf 132507057823917) (.fork (leaf 139104396091597) (leaf 139104396091565)))))) (.fork (.fork (.fork (.fork (leaf 132507057627309) (leaf 130307497500845)) (.fork (leaf 139104127393965) (.fork (leaf 148707174039094307952623788) (leaf 1957999)))) (.fork (.fork (leaf 69826438291535) (.fork (leaf 110621361578709332567834702) (leaf 110621361578709332567834670))) (.fork (leaf 110620845065368920025317422) (.fork (leaf 140203907735783) (leaf 132507192058063))))) (.fork (.fork (.fork (leaf 132507192058031) (leaf 140203907735759)) (.fork (leaf 140203907735727) (.fork (leaf 132507191861423) (leaf 131407143362735)))) (.fork (.fork (leaf 140203773255855) (.fork (leaf 141303419363565) (leaf 141303419363561))) (.fork (leaf 141303419347177) (.fork (leaf 141303419314385) (leaf 149916247450678124873580720))))))) (.fork (.fork (.fork (.fork (.fork (leaf 149915694034844014924660912) (leaf 149916247450678124873384112)) (.fork (leaf 149916247450678124604948656) (.fork (leaf 149916247450677025093320880) (leaf 1990771)))) (.fork (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675))) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179))))) (.fork (.fork (.fork (leaf 2007157) (leaf 68727597867109)) (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013)))) (.fork (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329300565))) (.fork (leaf 64328208916533) (.fork (leaf 112434676557187077582389332) (leaf 112434676557187077582389300)))))) (.fork (.fork (.fork (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 136905641205973) (leaf 139104664461525)))) (.fork (.fork (leaf 151125025727869210456785076) (.fork (leaf 151124878140404171691163828) (leaf 151125025714356761367576756))) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255))))) (.fork (.fork (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095))) (.fork (leaf 66528440148023) (.fork (leaf 69826975162455) (leaf 113039213253971786519593014)))) (.fork (.fork (leaf 140204444672231) (.fork (leaf 140204444672183) (leaf 136905775440055))) (.fork (leaf 140204310323383) (.fork (leaf 151729562424653919393988822) (leaf 151729562424653919393857718)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 151729341059218685667492022) (leaf 151729562420147570182111414)) (.fork (leaf 2039929) (.fork (leaf 66528440393833) (leaf 66528440393785)))) (.fork (.fork (leaf 66528440295481) (.fork (leaf 66528306077753) (leaf 113643749955258445950943320))) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))))) (.fork (.fork (.fork (leaf 136905775554793) (leaf 152334099125940578825339064)) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122)))) (.fork (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615731))) (.fork (leaf 8389615723) (.fork (leaf 8389615707) (leaf 8389615675)))))) (.fork (.fork (.fork (.fork (leaf 8523833459) (leaf 8523833451)) (.fork (leaf 8523833403) (.fork (leaf 8255332459) (leaf 8255332443)))) (.fork (.fork (leaf 8255332411) (.fork (leaf 8255266907) (leaf 8255266875))) (.fork (leaf 8255135803) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147))))) (.fork (.fork (.fork (leaf 16980599019) (.fork (leaf 16980598971) (leaf 17114816747))) (.fork (leaf 17114816731) (.fork (leaf 17114816699) (leaf 16846315739)))) (.fork (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171))) (.fork (leaf 16846119099) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732084845) (leaf 68727732084829)) (.fork (leaf 68727732019261) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460)))) (.fork (.fork (leaf 141304224768245) (.fork (leaf 141304224768221) (leaf 139105067245805))) (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067180253))))) (.fork (.fork (.fork (leaf 139105067180221) (leaf 139105067049149)) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007)))) (.fork (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 115457138711701987074490430))) (.fork (leaf 141304358985967) (.fork (leaf 141304358985951) (leaf 140204578889967)))))) (.fork (.fork (.fork (.fork (leaf 140204578889951) (leaf 140204578889919)) (.fork (leaf 140204578824383) (.fork (leaf 154147487882384119948886206) (leaf 2105473)))) (.fork (.fork (leaf 70927023611969) (.fork (leaf 70926889394241) (leaf 70926620958785))) (.fork (leaf 141304358969537) (.fork (leaf 141304358904001) (leaf 141304224751809))))) (.fork (.fork (.fork (leaf 141304224686273) (.fork (leaf 141303956250817) (leaf 4210947))) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251))) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243717) (leaf 4210951)) (.fork (leaf 4276487) (.fork (leaf 4227341) (leaf 4243725)))) (.fork (.fork (leaf 4292877) (.fork (leaf 4210959) (leaf 4260111))) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881))))) (.fork (.fork (.fork (leaf 4309265) (leaf 4227349)) (.fork (leaf 4243733) (.fork (leaf 4276501) (leaf 4210967)))) (.fork (.fork (leaf 4276503) (.fork (leaf 4227353) (leaf 4260121))) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041)))))) (.fork (.fork (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043)))) (.fork (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4210975))) (.fork (leaf 4260127) (.fork (leaf 4227365) (leaf 4243749))))) (.fork (.fork (.fork (leaf 4276517) (leaf 4210983)) (.fork (leaf 4260135) (.fork (leaf 4276519) (leaf 4227369)))) (.fork (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289))) (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4292907))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309291) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4210995) (leaf 4276531)))) (.fork (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765))) (.fork (leaf 4276533) (.fork (leaf 4210999) (leaf 4260151))))) (.fork (.fork (.fork (leaf 4276535) (leaf 4358455)) (.fork (leaf 4227389) (.fork (leaf 4243773) (leaf 4292925)))) (.fork (.fork (leaf 4211007) (.fork (leaf 4227393) (leaf 4260161))) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465)))))) (.fork (.fork (.fork (.fork (leaf 4227397) (leaf 4243781)) (.fork (leaf 4276549) (.fork (leaf 4227401) (leaf 4260169)))) (.fork (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089))) (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4309323))))) (.fork (.fork (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4211023))) (.fork (leaf 4260175) (.fork (leaf 4211027) (leaf 4276563)))) (.fork (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797))) (.fork (leaf 4276565) (.fork (leaf 4211031) (leaf 4260183)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276567) (leaf 4342103)) (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4227425)))) (.fork (.fork (leaf 4260193) (.fork (leaf 4292961) (leaf 4325729))) (.fork (leaf 4342113) (.fork (leaf 4211043) (leaf 4243811))))) (.fork (.fork (.fork (leaf 4276579) (leaf 4358499)) (.fork (leaf 4227433) (.fork (leaf 4276585) (leaf 4227437)))) (.fork (.fork (leaf 4243821) (.fork (leaf 4211055) (leaf 4260207))) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063)))))) (.fork (.fork (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521)))) (.fork (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453))))) (.fork (.fork (.fork (leaf 4243837) (.fork (leaf 4211071) (leaf 4407683))) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183)))) (.fork (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987))) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440453) (leaf 4407687)) (.fork (leaf 4424073) (.fork (leaf 4424077) (leaf 4440461)))) (.fork (.fork (leaf 4407695) (.fork (leaf 4424081) (leaf 4489617))) (.fork (leaf 4538769) (.fork (leaf 4424085) (leaf 4440469))))) (.fork (.fork (.fork (leaf 4407703) (leaf 4456855)) (.fork (leaf 4424089) (.fork (leaf 4473241) (leaf 4522393)))) (.fork (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475))) (.fork (leaf 4489627) (.fork (leaf 4538779) (leaf 4424093)))))) (.fork (.fork (.fork (.fork (leaf 4440477) (leaf 4407711)) (.fork (leaf 4456863) (.fork (leaf 4424101) (leaf 4440485)))) (.fork (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4424105))) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025))))) (.fork (.fork (.fork (leaf 4555177) (.fork (leaf 4407723) (leaf 4440491))) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109)))) (.fork (.fork (leaf 4440493) (.fork (leaf 4407727) (leaf 4456879))) (.fork (leaf 4489647) (.fork (leaf 4407731) (leaf 4522419)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 4456887)) (.fork (leaf 4440509) (.fork (leaf 4407743) (leaf 4456895)))) (.fork (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))) (.fork (leaf 4522433) (.fork (leaf 4424133) (leaf 4440517))))) (.fork (.fork (.fork (leaf 4407751) (leaf 4456903)) (.fork (leaf 4424137) (.fork (leaf 4473289) (leaf 4506057)))) (.fork (.fork (leaf 4538825) (.fork (leaf 4489675) (leaf 4424141))) (.fork (leaf 4440525) (.fork (leaf 4407759) (leaf 4456911)))))) (.fork (.fork (.fork (.fork (leaf 4489679) (leaf 4407763)) (.fork (leaf 4522451) (.fork (leaf 4424149) (leaf 4440533)))) (.fork (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4407775))) (.fork (leaf 4456927) (.fork (leaf 4407779) (leaf 4440547))))) (.fork (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (.fork (leaf 4424165) (leaf 4440549)))) (.fork (.fork (leaf 4407783) (.fork (leaf 4456935) (leaf 4424173))) (.fork (leaf 4440557) (.fork (leaf 4506093) (leaf 4424177))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (.fork (leaf 4555249) (leaf 4424181)))) (.fork (.fork (leaf 4440565) (.fork (leaf 4407799) (leaf 4456951))) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))))) (.fork (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723)))) (.fork (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189))) (.fork (leaf 4440573) (.fork (leaf 4407807) (leaf 4456959)))))) (.fork (.fork (.fork (.fork (leaf 1204235) (leaf 1138707)) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723)))) (.fork (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11543085067))) (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070))))) (.fork (.fork (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12214951990))) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))) (.fork (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451))) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13690830859)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13691347020) (leaf 14227767307)) (.fork (leaf 14228217940) (.fork (leaf 745483) (leaf 1794059)))) (.fork (.fork (leaf 1138779) (.fork (leaf 1794187) (leaf 876555))) (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259))))) (.fork (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803)))) (.fork (.fork (leaf 1990795) (.fork (leaf 16643981323) (leaf 16644137080))) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259)))))) (.fork (.fork (.fork (.fork (leaf 11274616851) (leaf 11275493416)) (.fork (leaf 11543085075) (.fork (leaf 11543928876) (leaf 11677319187)))) (.fork (.fork (leaf 11678146606) (.fork (leaf 12080021523) (leaf 12080799796))) (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 483347))))) (.fork (.fork (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051))) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291)))) (.fork (.fork (leaf 1597587) (.fork (leaf 13690830867) (leaf 13691412556))) (.fork (leaf 14227767315) (.fork (leaf 14228283476) (leaf 745491))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794067) (leaf 1204315)) (.fork (leaf 1794195) (.fork (leaf 876563) (leaf 1925139)))) (.fork (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 16107044883))) (.fork (leaf 16107331696) (.fork (leaf 942099) (leaf 1990675))))) (.fork (.fork (.fork (leaf 1204339) (leaf 1990803)) (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 11274616867)))) (.fork (.fork (leaf 11275624488) (.fork (leaf 11543085091) (leaf 11544059948))) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539)))))) (.fork (.fork (.fork (.fork (leaf 12080930868) (leaf 483363)) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067)))) (.fork (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13690830883))) (.fork (leaf 13691543628) (.fork (leaf 14227767331) (leaf 14228414548))))) (.fork (.fork (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387))) (.fork (leaf 1794211) (.fork (leaf 876579) (leaf 1925155)))) (.fork (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 16107044899))) (.fork (leaf 16107462768) (.fork (leaf 942115) (leaf 1990691))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1335411) (leaf 1990819)) (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 94569274638376)))) (.fork (.fork (leaf 95668786282536) (.fork (leaf 98967321215016) (leaf 100066832859176))) (.fork (leaf 11274772520) (.fork (leaf 12550733864) (leaf 11274838056))))) (.fork (.fork (.fork (leaf 13087604776) (leaf 112161460944936)) (.fork (leaf 116559507521576) (.fork (leaf 11275034664) (leaf 14698217512)))) (.fork (.fork (leaf 11275165736) (.fork (leaf 15771959336) (leaf 131952670539816))) (.fork (leaf 11275231272) (.fork (leaf 16308830248) (leaf 136350717116456)))))) (.fork (.fork (.fork (.fork (leaf 95669054717996) (leaf 11543207980)) (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 13087637548)))) (.fork (.fork (leaf 112161729380396) (.fork (leaf 116559775957036) (leaf 11543470124))) (.fork (leaf 14698250284) (.fork (leaf 11543601196) (leaf 15771992108))))) (.fork (.fork (.fork (leaf 131952938975276) (leaf 11543666732)) (.fork (leaf 16308863020) (.fork (leaf 136350985551916) (leaf 98967723868206)))) (.fork (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246))) (.fork (leaf 13087653934) (.fork (leaf 112161863598126) (leaf 116559910174766))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698266670) (leaf 11677818926)) (.fork (leaf 15772008494) (.fork (leaf 131953073193006) (leaf 11677884462)))) (.fork (.fork (leaf 16308879406) (.fork (leaf 136351119769646) (leaf 100067638165556))) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436))))) (.fork (.fork (.fork (leaf 13087703092) (leaf 112162266251316)) (.fork (leaf 116560312827956) (.fork (leaf 12080341044) (leaf 14698315828)))) (.fork (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 131953475846196))) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 136351522422836)))))) (.fork (.fork (.fork (.fork (leaf 12214296630) (leaf 12550848566)) (.fork (leaf 12214362166) (.fork (leaf 14698332214) (leaf 12214689846)))) (.fork (.fork (leaf 131953610063926) (.fork (leaf 548923) (leaf 1597499))) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13690830907))))) (.fork (.fork (.fork (leaf 13691740236) (.fork (leaf 14227767355) (leaf 14228611156))) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 876603)))) (.fork (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307))) (.fork (leaf 16107044923) (.fork (leaf 16107659376) (leaf 942139)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1990715) (leaf 1532019)) (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296)))) (.fork (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 14227767363))) (.fork (leaf 14228676692) (.fork (leaf 745539) (leaf 1794115))))) (.fork (.fork (.fork (leaf 1597531) (leaf 1794243)) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547)))) (.fork (.fork (leaf 1925315) (.fork (leaf 16107044931) (leaf 16107724912))) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555)))))) (.fork (.fork (.fork (.fork (leaf 1990851) (leaf 16643981379)) (.fork (leaf 16644595832) (.fork (leaf 116561923440716) (leaf 13690953804)))) (.fork (.fork (leaf 14698512460) (.fork (leaf 13691084876) (leaf 15772254284))) (.fork (leaf 131955086458956) (.fork (leaf 13691150412) (leaf 16309125196))))) (.fork (.fork (.fork (leaf 136353133035596) (.fork (leaf 14227824724) (leaf 14698578004))) (.fork (leaf 14227955796) (.fork (leaf 15772319828) (leaf 131955623329876)))) (.fork (.fork (leaf 14228021332) (.fork (leaf 16309190740) (leaf 876635))) (.fork (leaf 1925211) (.fork (leaf 1794155) (leaf 1925339))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16107044955) (leaf 16107921520)) (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 1794163)))) (.fork (.fork (leaf 1990875) (.fork (leaf 16643981403) (leaf 16644792440))) (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763))))) (.fork (.fork (.fork (leaf 1925235) (leaf 16643981419)) (.fork (leaf 16644923512) (.fork (leaf 16107069552) (leaf 16309420144)))) (.fork (.fork (leaf 136355548954736) (.fork (leaf 16643981427) (leaf 16644989048))) (.fork (leaf 38521847846) (.fork (leaf 38656098346) (leaf 38924746820)))))) (.fork (.fork (.fork (.fork (leaf 39058980934) (leaf 39193231434)) (.fork (leaf 39461732434) (.fork (leaf 39595999320) (leaf 40267268206)))) (.fork (.fork (leaf 5456447) (.fork (leaf 5538369) (leaf 5538459))) (.fork (leaf 5620389) (.fork (leaf 5702319) (leaf 46847615557))))) (.fork (.fork (.fork (leaf 47518786119) (.fork (leaf 5800635) (leaf 48324190793))) (.fork (leaf 5980881) (.fork (leaf 49800766029) (leaf 50606170703)))) (.fork (.fork (leaf 6259443) (.fork (leaf 6341373) (leaf 6423303))) (.fork (leaf 6505233) (.fork (leaf 6513241) (leaf 113))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0xaa7485a90200214c5172e8fff2a9d35d1d0818097a04bd812f80e640e6703a703a7c0ee2077203bc03bc81dec0ef7077da3bf81dfe46532a9d35d381dae8bf6058d15d48aeacaf508c6905316a7b154e919d677c60a62853a08d7265b04dbc14c50a64d53a4675956800a0212e1a01504004298a14c9172e8fff2a9d35680ae26854902a502a58152e0e7a039f01d681d6e0eea07b501ed81f1c0f8f03e503e581f3487ce07cf01748ae4e0f0f428082c6812e5248e0a62d53a451502fd8163405316a9d233ac159c8d66435a235a90cf40cfa033f01a400da80d8a06d3046ba408412310a628c9747ff954e9ade0892b028d028d8146e073a073b83abc1dcc07ba07bb81ef91efe56fb4515014c5aa748ceb04b94f22829921e190a02053144b9014c5aa7486420675956809e293ce20a628fff2a9d35ba01fac07e003f314f6ab1fc325daab656d84603832a81d160e8e076301d900ef80f7a07e7815900a62d5a004b950b5864bb5ad9188e0ca703a503a5c1d9c076803c001fa00a6285326a7b154e919d656b80e37a1b410cf4069008d7155c8ad7e85010ef7878e8298b53d8aa748ceb0ef795680a09c1e3a0a62b15faa75048c4298a325daa74d68642d702d781d0c0ebf077981f781f8c46850298a14c9aa748ceb2b50a13f00a0254051e2d569b6ac7a14c5aa748ceb029d54058298a3c5912e4053145cbb54e90c840ceb2ad0017219e280d8746c5340100cf40cfa067981ad00da40b1a1ae04d96ab39014c50a64d53a6ad0159d91cec0758075983b9c1ef607c22b1fa29c8145453b01e1d566f474b03b3c25c3586e1234849e03a6010050a6285326a9d2190819d6563f4539028a8a748565c4208811080e620e8f073521d010a020b1b9fef04004298b54e90c840ceb2ad01592caca08408039801d18ac4e39feab40561b446783b1caacc1d420802853142e6354e919d6097f0260013041ccc0e9e077d158429a9c4b840800848c47ff95618ac4c84420398039981cec0e8703a301d211d2c0806048f155c81cfe85316a9d2190819d655a02ab882c6a850414c5aa748ceb058d122146b8005316a9d233ac5f3cc4005f1f040142e6354e9abfe897f0260013041df407812b081561c3bb414c9aa748b562b052140487dc1db20a62d53a467582c6816364eb24298a27ec1dbc8edb43082c758299356ccabdad5ef681d154e916ac05316a9d2190819d655a02ac783c79a0622c30a061553a6ac38fafaa9d3577dabd255871f57553a45ab1563c1e348b1b0298b54e90c840ceb2ad04f3e8298a14c9aa748ceb2ae71563cabae8501ab1105316a9d2190819d655a005ab11a180f12cf149e7505710298a14c9aa748642067595680ab7084fc0280956fc1634348845ab010c677e414c5aa748a2a0298b54e919d60b569e7705316a9d2190819d60b56a09f05314299354e90c840ceb076501da4ab460751428082d581634504f0298b54e919d738feaa7486420a843c7d82e623ffc0a900bba073d83ad80ee80f6b03e403e5c0f980f9b47cf81f4025c20532603a558ea1f7553a8298b54e90c840ceb05ab13c5a828d11003c4c16a6aaf4100109188fff2a9d2233c09240731074f01d601d6c0760076383b2d1d9e08070247155980ea085a92ab8a15c6aaf42c68aa748bf60298b53d8aa748ceb027f010e0525a2d7f9e3705326a9d2140416ac05316a9d233ac163538420a62d53a4675c6868298a193116b6065e074383a280ec00762077901de80f740f8f03e483ef81f7e0fc703f2025c80a64d53a6aa22140487dc3c5e0a62d53a4321033ac16ac4f74670ea1624162e50160fa905316a7a03ffca9ec552207eb03f5c0e920ecb03b303bec0efc07be07bf03e681f3607e003f081f981f9c07ec49709167080423c6eaa1e0f8607ed83f281fb4076a03f481fa80fa20f8703e903b581e0c0e9b03c11544425c34e660a628972804305326a7b033c8a9f042ea44bd03a781dcc0ee7077503bcc0ef80efa03c001e041dde851902d60b1ec0b50436d430110bdc3b6414c50ef512aa164c0b4fa9e50e6604b943b88200a14c50a6485cc47ff9518d19ce06740675033ac14d40a6f0539829d814ee45cb233d946908d0654a844bf813001d3c0ee7077503bcc0ef4077c077d01df90f000781078325e6428f486d446d5a36b90cf40cfa067f835981b0e06c806938b1ec9d2ed4b9428c01808138e8deb46f721b681b74072a0390c2ee829933a5d87be051803010271d1bd68dee436d036e80e5407211bc7131940eec8b6a054fc4ae87ff95194a948c4ab0fcd0b1a2a4cb3c608d0e415e225693c708958467c03e910f5e8d343ffc1fac0ecb07cd01f806b7c2e360a3d2dffc0da88daa46d5a19e819ee0cfa0697035280d940d4f06bf8351c0d9043d707ff8d700776488ca4465b088ca8ee196a52f4a1578a4203d6e0800848c45cba3ffc09420449040d22af8109604260a2da2b3d17ae050c05a5a28180b280a0e1eb70fff21f90fce8246214c5192e8fff2a13a24ac0a340a36051b814700e740e77075783ac80ee20ee607b503dac0f740f7703de01ef91efe07c02a14a190812e40b1a0299313649e440786669101404a87c8b6a26ba8f6f85cba2e591b0e86c446c5219e819ee0cfa06c7034bc1a9606d22a1621e9918b405064505a239e252c2e5d191eac5a191d053144b9468382462325d1ffe540442d702d7816be0778077983e381f7607e043f11503d0a62897202e421b111b148cf7067d035ec0da4540d1ead053144b944ad8298a2e5d144e0c5a032321659191e85e0a0e30b1a8655053147ff94d21143e0538053914f641fac0748076583bec1f3407e629d214f70a7e646881e3709b2057d0eec9163432c91adf046f85f26bf875ae00361d0d888cfa188c819e819ee06be0360036680da80d07036601b6294ac14c51ffe0a271eb705cc69eaa177058610fae0a628532432634ef90cbc0e87074501d800ec4077a03e483ef81f7e0fc72254b4e900c840a2a03ea23c5d0a0249fb42c4d0168298a14c9a6c2536929d7a301c1d160e8e076301d901f2e07e9451501e310a03413aa74853ac03b553a38298a28a8a7468731075b03b381d748b1aa66d05718d1553a1631946898298b4e608b9651a403f501f481dac43f828c80f1f8298a14c9172e8a2a051394e2d1756074a074b81da01f3e07e828ae078e8200214c9a6fa840a022101cc01cf60746039a2140416344d2225dd215c66bac3d680a64d36d42c494dd50a020f0f076bd362a9b8215200e7c0eb726c50f0fa70782c6c1dd74d8a0a64ceb4280b11a2a46a425e81ccc0e9e077501df00f000f06458d4fbc8200a17310c84467b28d21057912fe04c0074f03b9c1dd4077c077d01e029a951a283bb414c90ac83bb25e3e82c680bec076c68d1a140498ee271e0a628972020023ffca65c8816040b81cc41d3c0eb6076303b2d1d9c4687458d1362d0ae25333029921d410a03342e9e260b9642e522dac8712a3ca0a648b9747ff94134a6188bab02eb01d281d2e076803c001f041f3e07e807eb312b138de86d04369219e819f40cf3058d14c49a6288501a6274e1d0c6b078ea986938740f1c8531427f33e0827e331f8200214c91ffe52e94206025e80e640e67074f81dc80ee80ef2077b03bdc1df6c67b432114be01dae8501a01509b2297a14bc85bd6fe1e086252ed42c4814c90b180eeb631dd016829933ab10bec463b9c69053247ff945cc8b9651a428da01d980efc0f7e07cd03e6c0fc207e607e701fb1a49e85891adf0cb24237c051921a483ffc1e36af935fc3a361d0d888cfa033d033dc0d3006a6035401af80d8006c806cb036680da80d07036601b606b800531429923ffc0f3089ff292c0ac4485a6c0c7206e0bdf9844605f6294aa27ec1e8cd2a848b5a243c1bb498dea4bd529c0805a68311b668db6436e21b681b6e0dba038201bc80ddd4a221bd68dee436d036e81bb406f10705d288820022e5d1ffe08cb4465346e508040abe042581131159e945b42db3246848d214c50a648b97432623ffc0a68053604fd83d1981ce5272452f014b81eb68cbe449fb4841197e04a005eb8ab74f1ac24690a648b97432623ffc151e85240525024fd1eb68cbe445f02e1812d6d210556d011e017b40bd7028607b48298a3ffc09cc900b2904a27ec7a341ca91cae86da06dd037ac0db807180d0610ae2170546d90ae2524b5e3ec160829923ffc78fa0b1a078dad6f8659211be206f814606b8052345588a1ca91cae86da06dd037ac0db807180d0610ae085c01e620800853147ff8be4d7f0eaf9e46c3a1b1119f405f6033d033dc0d3006a6035401af80d8006c806cb01a401b3406d4068381b300db007986111948091eb6d209429b148410bd4055e080e3405c567c1001172e8baf4a2da2efc157c206b141f04004465346e5109c08460a2da17a880e41001172e85cc47ff94754a3b20bbb42ef02ebd0c18055e05ed02f5817ae1f4f0567a2a981034d1eb0465a23290898884b63e70531429923ffc0a6809fb07a3281180f6884d102960271d1bd68dee436d036e81bb40e0b08b5ae9c871721c690db40dbf3aef04004200a14c51ffe05ea0a2da1570157c081a4413146e513f60f46461b82698138e8deb436d036cc0dc20e1e07159129134180412431e01178213e10c2119688ca5710324387ff91a183eb546b91dce0eea03bd01df0a35145fe8956415e233e11a24895251a7458dd19ba34307d8a254127ec78fc399a1dc5467d1dd4077c230f0776a255905788cf8461e0fb1517e28c7112ac87e443b820af119f09e3807d228c80f1f478fc14c90a033dce0802853242e6225fc09800e66077501df01df40f0668bfb3a5d0a020602263c89c7a34307768299345dd1ccc0eea03be03c190a313a5e895643b8233e0f1f4ab0414c9172e8c9747ff81908a16885d406038181018160606074583a380ec8077c07bd03e5c1f7c07e6639083ea9a2b489b2028082c6a471414c90f18a5432876142d877b2853167dc82c7c09fc34f52899a17d869260bff05fd040a93d1a0e2e4717a1c650db40db7036f038fc1c8e0e5b06f501c041c960dff03d62281c18d40c5a285b83d9d69bc86101e5d190d27251406d592e4fb6279e882511c7e87204390a1b681b6e0dba071581c700e540dcf03780379c0e1c0e2a06eb01eb1080285cc462d144383d0aaaa0287f01049155c0ada42b082eed183640181e5d0401452714428a1fc104a08008826179603d9d0c7406464368219e819e60d4e040d27a7102341005123485cc440d8158815b4912b02ab01221177684c80477a30bc9f34892e025302bc839343cba080285314299217310a880a8a053d814581ece87ac462d142d877b2cfb9058f87a3409fc50b742fb087944128ce4a280da38fd0e40863a036d036dc0c8c86f106fd039280e5406f00387038a81c6e06d046d333ffd0cf4067e02ab02ab819e606a1069d82eed082498d61a55830bc38741e8687cc323e9ff40b1a919b04810200212311ffe509c420501108110c08870398039981cec0e7b074381d180e908b1a25dd215c486fc0532439a214049a4535d608008b9747ff942310a920a97077501ed81f2c0f9a5a00a16240a64858c03e22469e80b42c68659250821909a19e80d200d8e270f233e80da51216a0d44f0905cba325da0e205ca45cb219b016d61c6b4657219e81b5686d0067d0323d0d9080f2172e8d8746c5219e819f40d8e036934a08200214c5172e8c57282a22dac172c86c446c5233dc19f4068a06bd81b600da40c8f42f002ef80b32cfc24ca78a982499c325d5f268c6f2be90f6e07c522c6e80b42c6a4fdc14c90b988fff05db81770188e0e9603a601da41dfe0f9e07e783f5d87d68642281c03c79a072d0334280079aa1978faf829921404a062503022200fafa8183406513653c52a03404014298a14c978fa0b1a078f32214145e49bb43cd227ec0c2007a44ca1238fd0e4286da06dd036cc1bdd007669f610060bed406278fa3c7a163526f2154c555a080085316801a10301cce0e9f03ba03bc8a0148a2a076ba2c6a4e7c159016344e1d076ba65280870d0960bed3fe29fee8548039f03ade7fcc14c914f60540028b0121a7c853ee4a62d3dccf2142c6a752c10050b98cfc142a602a6815360e7e03ae01f249fd83c7d0f11091a4298b3f2108620b1a1a01a14e013f64a280793a1e790f8c8610061b13f50201e0621471fa1c810db40db706ed038780e1d3f2a1234872a472b239690db40db706df8386c1c3e0dde1a628d0f42c342c689f8848852768ce818298a14e275942daccccc14c59f768a2a21ff324c279f4d6fa4ddd3de5163528a21b7cc8da46dfc49e8200a14c919dc06780807a1ca91cac86da06db8386c0e280e3f070f81c581c744f9f42b0830bc3b708ada457902ab89f34104a0b988bbb5556815589e1418820802891a4326217109eec8586442d812d017d68670170f0401448d217310c988ada42b1015840824864005dda306c9efa8584058382c1812d634b4049fab0ac65f4100515ec9e23020f05e9a7b923a280ec53dd60ac325829ee63c7d1e2f0b1a9c3b3c7d279f93cf80f1487510200a24690a628b1a279cb2214086249bb4c47a27ec0c200784461b070e09da0341303102b238592e0e3f439021b681b6e06f1037a037e81c3c072a072f01bc01bce06fc03870403c9e8018be0c9281049698a08361713224fd5e5c08be159534aa9aa48532873522c6a78ac3879801a387e9e113ac61634492f9dfd048c464ba28d8146e073a075901dc41dcc0f6b03de01f008d06cf2707b7b1a280b184f2297710571226c93c880f0c8b1a9aeb0531427f053d543d421e04c6d8d5aa0af0ed694748a4e5233920420b9885dc87d705718d0d4d229df70b1a9a450d8746c5219e819f40d8e036a01b488702a17a893f1e3e15b5062a87b50cf3433e233f90cf40cfa067f81b401b5606c910bd443c832113b0c1e3d3aea0802891a4298a14c99dc8888b0223022381d1e4ef04280cee5a77331e380a62c9bb439b214e013f64e944737a63f960fc14c59d8439aa9d748eca277013b0676d414c50a648501275ea3c691455389a0a62cec3078d31e389376ced10797a27ec9d9a1e8a6b80d04e0a648a8e1a28916b8200a6f491c7e8721436d036e81b660dee0914b006c273414c5145537360a648a1f05179373478d414c90a0243931e35053167582289c1d5605326759a14061ff538761ff51e3da01cd6fd52fd3ab99b9b003e9d2885f693793f8757c9a33e81b0e86d2033d01b5232cc10050b98cd88274a225e812fe04c0074f03b9c1dd4077a274ab3a5d16373a5a78fa1db298f213928c601dda080285cc6735215200a980a9b073f03ad80eb8077407b701f200f924e8523180f8a858d922149d024dcd0f1105324517814c56b804a281a01a1f191e4e89fb263c818400f3c84e64f0d2650909d80e3f436d037680e54116b0807864dd7af410051234ce54444581118111c049e049f01cc41cce073e03a212e099b9a0e6a458d814c9910a35c01a01a28bc98f300261234ce344467824e812760e9f075b81d849b9a4e430ea30e2e438c21b681b740e3f072b8403d04a414c9910a0a2f271f118c075dc14c56b8034034753227ec16364c79030801d519802640a9c5a875803b901ed81eec4dcd24fd8f0ea70e22d6c0ec00ef207c7938749b9a3c5e19e6867c467f219e819f40cff06c381b426e143629377c26ca4e7d38240ac80f56270b279091365362a9c204e12476ba6529dc6d37ec9b9a3c2a1365364208008b9742b8918c137ba097e8ce74da726da0790808008b9766dfb37e09bf64813420202e7c1dae994a021c28b08298a1d4109fcee36163e190d020022e5d67c24de644bd825f80e9c0eee5fc3abe4d19f40d87435301b480cf406d48cbf0c9766eea1d410ebcc389062d0b27119f40d8a38c94dcd05cba1e2918b43f876405abe4d19f40d8746a381a980d9006d2033d019190da923660a6284fe239190e4d19e6867c467f219e819f40cff06c3836ac0d92217a90214dba26c5918c00f12c78e8727040045cba25ec097c097e03a748a985cba1de01f1c0f1651bab0e411b0e8d8a433d033e81b1c2c9c4316202a84d9136289b208ebf03bc08dd51b0e8d8a433d033e819e60d8e035a01b48172eb5c01619815a915ac8c8e4647a2f78178e793a0800c92f440b1362d0ae3342e8c603aea0eb40f8e939f04004246210200812040a022102218110e092a0398039981cec0e7b074392ee90ae2437e039a226c80918853142992325d145e4d2a451b028dc0a38073a03b883da889b24d5c42fb03018583e87186699a36e813f60e5703c8a1e71201eb6ae0a628532432621e999a80100f26a5a27ec0f22879c430805e35765606182627018683a62de520a62853c4f00235690d5c8c5a033d033e81b1c06d216198c8f8298a1ca991c206da03ce237ac13f604e6429e2780109840d5b462d19758f00214c50a788d5a4357219e819f40cf3035a3baf8200212310a62c9fb44430221c9a428a270e710431989b0531458d934549a24046444fd839ad1cdc861022c0a30d83870b07e0bec2c8e248a0e6b83432343d0d10867a067d019f80da932620800848c429923ffc102c08170467811a008d2046a024902498124e075803b003b181d8e0ecb47678201c080c048e2669a10c4145e4c6742fb132ac99b605ca45cb23aa999ca867a036101b40191e8c5a99a90c97436a120410da28cf706a582df8195c86610663050686c3a36290cf40cfa06c701b500da510f218ac2dca0a648a2f263d217d8583e8e2e4717a1c610e3486da06db836e81b7e0deb0382037ec0ddc06fa072b836f822d6100f0d06132a899564c8c433d034281b1c06d4221e21b450da48cf7067d0341c1a1e0d8a02e521130e5ad159c298c14c5991609c662b3814c59918867a06c701b50992c0ea744fd8116011948d0f4344233e80cfc06d206c5c8108299219318878cc71465f832f914bc43e84547a13a44e7d320464bc14c5192e84ca263103a9d09a207564289131ed0cf406c206c381b408ed20b96495d0c8f86a74633a55fcc6786f5a62bd9d5437ad1bdc86da06dd01ca80e43319a0da086d14369219e819ee0cfa036a036181b142d9e3bbf4abe98c9100f058dac59858d924503a9414c513f60458046521a191a1e8688433d033e80cfc06a1036a01ad00da40d8b02b52172990208afb053384f68308476182992325d1ffe4c4046238329c0ca8074a074b81da00fd00fd64280c9fb87ff92edd0bec04e204df92f4516ac4c33473b83ac80f7807be43e04bdb87ff8ba3098580748077d81f800fccbe7a984e4c15473b03acc0f852f760802891a4298a1108088c088e073381d101d1c0e8f03a60b07d1c5e8db71a01a37ec13f61e241cdf4c11439801d181d2d2f6e123485316600224ec1d3e076103b203b280ed22c1f458d8d00d13f60ea643aa21840186c70e20a628532432632f75196e0eff07e303f3c1636043a043d868311b668db6436e2d00d0db40db706dd014e013f60ddf071f837ec0ddc484603cd21e9122d60fba4308030d80c428a7f05434ae7a5eca1f78583eae5f0e3505cc4326327ed180e0c0e0607818241def282697044b9b25dc016a4192e8fff17460159097828c07065503a2c0ec80fbe03f323f3e466d2e7c97742f4025c6b2e5d1d3e45581d7704004204cb9882d4cb89829923ffc96fc4b8225cd92eb51d6407be43e0014065cbd2ea11d3e0eb703b21277c75dc14c90b522f3f17a00ba30971a850125cba3f3c1d2c0eff07e31105c7d7c1dc80f6c0f7a93c146301cff05a925c48ba305e7e2f4025c6b2e11180e0ef722200fab87ff83bec0fcc44400fad073a03b883da81eee45761edf2f3f17a049cf873381cf81d1c49df0e814b7c02d4cb6e829923ffc0a340e76039e03acc0ee407b607bb03de81ef60f7e43e1014064f6414c91ffe4b64422101cc01d0e074603a423a580a032afe1ffe4acc07eb81d240ecc0efb03df03e680fc007e103f303f3896ac84fc6807091a4298a14c90b98864c47ff828bc0880043a043d868311b668db6436e236f9680686da06db836e81b7e053804fd8377c1bd60df703820386c1c6c06f206fd81c241c3e0e4b072f81bb81cae071a251401e611e8c916b07dbb2b58960ccb1c4543029e814940524065f224fd5e6e061c05c30ab6819cccb0a42fa064082992193195cc4b07429702a3d961489be04d312bcd09dc84f04332027bc0af00cbe466f02b1c2c44271d13ee8c3720394afd1235091a42992193195de0cbe452512b9895f8852e2572093f829921931151e866425798271d13ee89f242752b1b82e6226f8134c15c31777053243262187014bc4ae045430337895c609f7445f0bcdd87e276da137c09a6250884ee848d214c9151e8524049fabcdc170c09f74587a2698563c14c90b98864c43088184817768cbe461b8269814bc66ee0a648501250812b0c95688b5b03a201d841f8d2afe1cee0eb203dd01f0034188db3436e236f90db40dba06df838fc1cae071a080795c9974612abd1d1c076407e7c9fb8200a24690a628532432632a491116044604470223c127c0e6703a602c6c6806853804fd928a00e6c8e6f43a1218405672193b5973acb3115640b73052f2048a547a3a7c1dff27ee08800531458d92a0893f69a0c46d9a1b6868068e3f04fd81e6967be1e920802891a4298a14c90c9888d702360236811b6093b03b48104058800a2f1a01a14e013f60ea643aa21840896a0c360ca12b0b838700e3f439021b681b6e0dfa038001c201c3c071c072501ca80df80e27039201cb8201e4a2344df026381d569e436513128a01d7cca2d4275128cd94860cbe45b9819a965ce859a0244a29f8143609f742c21958829921931195e0a5e0c9ba18d01436090f075722ced0b680b9646c5268bd19f406d256a3064c5797032f90c6819374487859e8f122277d08a80448173708c7a4232ef2d619c14c914f404e95c6f053242e621931675884d104d303ab9177685de0d178172916f64a12453d02928197c86406969177944f72b7c874783b2834188db3436d038fc16366f4a0a6484e105ab1105c1f569a0c458d836cd0db40df7071f818851e5e8a862ef3053164e7a1dc80f6c0f7a03e091a2519d649e064f62b07d0e348b5606df8b97a4eed277908620b560298a68311b6686da1a01a38fc13f6079259ef8f3a83dc216a6318416a40a648a2f23dc91e380a62b5c003c921840680689fb1b36a3ce91bdc954c3285091a4298a1931925e85b102d902d9c1de40f8f07df03f1c0934049c2254a33ac0b5249ba42fb124c0910b0a966b80d00e0a648a2f02b2126451636499342188683110f60db346db236f90db40db706df837981bd60e1b071f8387c0e34499b07d9b2685183672fe0b988bbb64be876e1675886100993053157c4046f86fa4879644fd8184032841e82928449901f6745d20fa905cc64bd236cd1b6c8dbe436d036dc1b7e0deb070d8387c0e3404e644e5b260092fa2eee0b988c1b02f40af382e6230bc17d42c2a0802853242e6325491bd686f646f721b681b6e0dba0372038781c5c0dc703870372c76768a7f05470ece092be8ab305590104917768ac606178b0a8200a173115e6857a43080306c1874045145dda2c391036041e17b488bf82732272d92964940436d038b829721e5a080285cc455982ac80824b404042f8216c69862eee5f1011be9271040146f30386c15e6857a43080306c083c13267f0e8cfa03640b0cc6b80bdfa0a6c4415164f847499900531820022e5d91c4854902a502a58152e0bae03e501f380ba4467c4299228bc0a628ceb05ab12460923485f617c68acea4851245c3e2410c4a2842c6c591c0f26429931ed50c204582225a90b810cf033f44e1c22638f06c15c48d140c9747ff86e517f0e9a8f467d0361d0d8886c64360019e819ee0cff069f035cc1b3433f746b90357c19340b6e247502ba91e4c8c2a0231022588b0409ce0f1e0f3b8298a9e5d6bacad8359fba6ec513cc348b243105a891a5072a472ba1b681b740deb036e01c6216f46679a76418e818e40a0605d7a178632fc14c5144e1ea60ac8488f2466814c9145f230e0a628b97464ba2ea80c080c0b2255a33ac8e4247881f5505316443122cd0ce80cea0675829a814de0a73053b119ec82bc2e360bcc81f616b80b942915e467b20af116583ec41001172ec8a544bd812f812fc0404040703bad37bb19ae8c6048964807a1ca91cae86da06dd037ac0db807180d060b07c85bc42e00c3bc7918298b1e3c637e89fb079f21e516827160a0a628b97464ba1758194c44ac4675922188aec3eba0ae321ea19e6867c467f219e819f40cff06c381b401b5606c91619c8108298a14c909020a2f23d091e988f664824429b014e090d6415e04fd83d295b563cda16ac4828242a9218490ca2c3390c1053144fd81db990ac3b6a8f7c1b220a62c85d04fdc8498298a27ec901e0c8e64152bc8909a320b60c211d8e0bec2c1f4717a1c651b6e06de0380837fc0a6289fb241d12104908c0f2a56d58f3f88df0be206b8047694df2af7e820022e5d12f6097e076fa3bb918b50faa08008b9745931203c191c86360503920bd08080b9f23e58edfa415320b090163cde0a6484d137d9480b031d0f4b8298a27ec1e8eadab0f33053145cba16a0901a481842eb112b1637eb5c04679a19e80da0c582902ac67b63c832fda4089057879b4be3d8801202e8f1ec6fe86dc323e0da0ae400da50610240347bd97c7a33e80da40c8e61ee0c8f8298a2e5d192eb1bf4218821ac8fda85d6031203128189605ce02e88d70119e6867a0344835e80d9406d00e37a322d144e306d42b31e6ba3daa14c50a648b9742fb0b07d0c000bfb071721c610db40dba06e701ba81bee0704037701be81cae478e1ae022e7c1dbe8a2723e5a2c9816362bc056d50aa8908a004e805250ecd8d294325d5f1eaf8d067d01ac80da40aaa06472323d159c8b46063783158afac33e97c7d19ec82bc0fda23dba17d88f1ebe7a8f688431058db7d3988cb4278298a33ac14d40a6f0539829d88cf6415e07ed05e645c6c0f36430847a597baae4a9ae00232d08900b1b57810ce70807a1ca91cae86da06dd037ac0db807180d060b07c85c042de03cc861dc0b503151476d0d70119e6867c433d033e81b0e06924dd50531429922e5d192e8ba705d502e6c0c9c44ab467582d5877b2078c428091d4d13f607a1479721840145e2daa4807a1ca91cae86da06dd037ac0db807180d060b07ca5cc35981b0e06d0056b22e591656323e8ec21a0c764905324326236cd0db886da06dd038fc1cae0c3f430d01860197c9d3105251d3b82992cae1086235c04435833cd0cf8867a067d028bc1a0c06860358035981b0e06ce036801a480b948b9663950403c8e760b1b8e6505f60246214c5315c049642db02aa8159c8b46379705cc60098272d09cc8f2e430805e3517cc74c60e548e57436d036e81bd606dc038c30f483682636d98fc14c50a64c6f6450f82a1c1514058c04b911be98df684fe028b03d9d0b52058e238101f6916d40b9646c3a1b111b169500433d033dc0cfc0cf306b901a2031ac35920aed0b572260018e8191c85f6200d0d26166b51bdc299414c916ac3bd90517878c8298a25c80b520531429931b05145425431decb1b5d0bec102a471721c610e3486da06dd036fc0dd406ee06df068480b1814c508b591300191c863a07b3ad36116af1b460b18401a0298a13f80b1c329b03ed22da8234c8b9642aa0cf881b0e86c44a80219e819ee0cf30348035c831ac22a56965053243c6214040a62c697429c014c50a648b172260027ec0f428f2e461b116090bec2c1f4647238b91c5e8718438d218e80db40db706dd036fc1ece8deb0382037ec0ddc0e5706df014b009a22e7848b58403c34180a8f427489c6824621590162e31175ae0233cd0cf8867a067d01ae01b0e06921152a86a82d44684a0af0f87851334eaa0af076a82c6463085138f5682c6468287ffc5cea33b83ffc8cf64630477503e6982bc1f461ffe097a077db05783c1414c5144e0f4f076fc630820022e5d0818097b025f01cc80808080e22190fe1d19f40d16034601a980d500d7703601195d8cb00edf4298a325d18b406464505a31be1f6c809c64bd194c298c14c50b22048123292289c76fc14c5192e8edf631d119150a44052106572ab7418de0b47464722b2cda7c1231192e8a0a4505a23a918ac091b0657223ec16fc6ad60a003b6a0a628c97431d019190a148c56800b194a136f063a142f053145138f4e8200212310ac8461e44430221c111404940495039980e9443b84298a6aa8694c2c3321d7214e0232412310a628c9762e9317788bbe8a2a05fb1183d146c0a3707bf810e00a6284fe43c104004298a2e5d192ec5e243120312c0c4c0ca70767017380ba21c6f5418079a00da086d14369236991b4e867a067b833e80cfc0cff067981a281a5e0d4b06c5035a81a3e35bf05cb2710c15ac856a45b781544103488ea02148a01513748536454d43be475f912cd1bad175a2edc3b981de6078087630fff07eb03b2c0f7c07e0877944ad2256105781f0d126e1ffe457622e59171d1dcc07be60af0f868200a3ffc082243ef0e93053247ff916c11d3c0ee7077981de81df4077e43c001e041e0c876c5a79068f05e8e06020280814603546436d6063816b0777c3ffc8b588f9b60af07d287ff916581fac0fd7076581d981efc07e003f083f380fd88f1b4d1e0bd1c354640c707ff83edd0b5843ec61fbab95d588c14c987d644ad20af112b087e444a803b503c7d1dac0fcb07c38bd1c5d260a2f1ae00d0f07c240f4a479b26e902016bb2b06f5a37b922d606da06dd037e80e540e0b03909b978200212310c844561423482358124c09270767014c5354643a10d550b0cc8acc8a271d55439e4647b1378693c95f30b95455d477303bcc0f01131a1ffe455807eb01ef80fc1101a8aa24553475903dac0f79153a897044c5898d0e7703a203a5e263412310a648c976262912e0898c851a051b028dc147407ba03e0012440ca40786428091360897a05ca45cb214c50a648a2f2274914a10cf40d8e16198ba74172e9a4a05d7a69b91ad4867e06d30323d0c581e9a0800853147ff81a181ab40d6603c8b13b90bec2c3345f70363d19ee069a03510366c185445004d06236cd1b6c86dc436d036dc1b740704071f837ec0ddc0e5708b58403c372c079c44fd813d113d6853c4213014484cfc14c589b23b2b029e245ac13f6079c461b0402d1bd68dee436d036e81bf4072a070581c84201e6e560ad48ad6455f02d1815cc6f2a6b808cf3467f219e819fe0d66036801b24586644de226c8c8e85cba31c8168c0baf42a80ace974e853185cba16f8157405ca46c3a36290cf40cfa06bb035f81b1c06b4161982b39153e055002c88b9445d7d127624bc14c5192e8ca7032a0c581091886d04e5086d286c3a19e819e60d8e1ae01bb991baabcd572c8361e1bd698af76150d87433d033cc1b1c35bf377338418189415e1f95415e1fb5415e0fd342eb1f97415e1f97053260af0140478fc17844c5410051b66071c0209226a85f5c6f6c64bc1c6881542c5c8935105e13650f4e0a6284b817a3ba65858b9105d8864446b22488bd1e242414c514dc0a7208d721a410d24867a067d01b401b5e06c822230b0cc647414c55f1e9a8f4d1e06f74887e8cfa06c3a1b1158660a6b028901a301aee06c0033d033dc0b2206b606b901b6088860adf222311164645c100116d40a9f1bff9116c351e9a3c17a38361d0d88ac33033d033dc159c86b606b944458298a29ca219c100109188b976225a109011f6895a040d22d1d104e082a02af02bad0bc42ebe08008b4a45a5a4bb01095100688742e5e1574084a88050b975728910e53cbc16a620b468f037ba2c3306472d278647c31c8175e8c9746378d278195c8c1632b3442b0a6306d446d7219e819fe0d870693846b8d47c25bc14dc11ae434821a490cf40cfa06c381b401b5e06c805b51107567e22e3a172e8c9743232323d17ae0c6f6a0d0b1788290b17880d38fd0801441008d70d0493478b0ce172e86904349219e819f40d66033e01b2034dc2c335e91053144b90d27c6b806e5215be401110350cfa03642c338298b0fe81e148a271e3f05314515028987afc14c91ffe07ec428c85632174505783f5411d811dcb1fe82bc3a6e16acf1f60a4432ba85d10b4e82bc3f6e1416b16a191f0532452f20298368236990cf4067e0679834ec31ac81aa0a628a73053b43d7831603158172e8c97463920248298a29a814de42e968e9053161dfa339c19d643cd458bc3b18200212311ffe43b8058b901d908d008d6075b01d801d8e0ecb43b52dd35e9741630877443af21d890ee203b43ffc876c3b2e1ffe437d0e9143b121d79057886fa076a80ed0e66074f4076821c1b9485cba6aa887420c8f4647231c8693c8baf436a215400bc4067a035c0aeb864ba1b4135401b4a192e8c8e436821b490cf40cfa06bf01b501b140b4a4d4d0b968298a13f831accfaa1b0e8d8a433d033e81b1c06d210bd0c8e836a236ad0cf40cfa036801b208702a17a584d0b9743640cfb564e50df0298d057874d413f808c886864687a1a210cf40cfa033f036380da806d2164e2362c42f43496191d06422196816a0868e840142e62193185d4897a04bf813001ccc0e9e077303ba81de6077c03c00176885ee076c44e3a37ad1bdc8def436d036e80dbc0e4a039501c840e5034c603112192919be19066a3ac2f17f0f04014298a173185d4897a04bf813001ccc0e9e077303ba81de6077c03c003bbd12e40b1a1e3e8d6f80ed8b5c01bbf8271d67541dda778a8b17790f05890298b0c96175c2e391b0ea6ce433d033cdadfc10050a6285cc44bd025fc098004c1073303a781dcc0eea077981df00f0005da02d410bdc0ed889c746f5a37bd0db406de072501ca80e500c964325225c80a6285325fc3a33e80cf835c0058d81dd96efe3dec4777a27ec698c0632076f2190514bcd2de78fa85314539046b985e086924f1635bf8298a14e957d41624162e2c590eed097282bd12e182bd17996b7f0fff20af01d201d960efb07cd03e6c0b510b6e0a6489ff85b9053244ff2de88a5c09cb829923ffc0a32421b573090b505f525656843017321ffe0fb7429923ffc0a324181215aa29f80a84116b571a869481bb486ee436d036e81bd606dc215c02d3c857a9a0c8437053147ff9007c1e3684fe773505cc47ff816aa10d414c51ffe0b4f213c109e914ec05380d0903c6d13f6079847a330a910bec0b1a1adf0d7017cf43ffc8506100b448ba24591bd68def4237011e0834e06da036f105dc1b6606e806fd039280e54072803da21929336e916707ada18d80c504287467d02c69fc3c1a601a6c06a6035441a283752375d0dd886da036f036fc1c5c0def0394c01fa10b217d9dd9c10c40a628fff1e3e83c6d3418843a043d836cd1b6c86dc46df22c680db40db706dd036fc6b7c37ff1fc3a37380dd40704039301ba41c0e0e4b072b81c6819f40698069b01a980d5006be036001b201b2c2f7e42fb01929336eb4bb031b018a00f688f5b4288108b0848204894240262350a404223141f091a4299219311ffe08ef449702538151e8a4e0338814c10c8284f102f502fdd28b68552055f01661133c05a20a19040042370239c0912881a423c02af8159e8b2a1697040045cba3ffc0bc20bf744c52157808322b3e78fa3c6e78fa0f1b42ff018045ddc3ffc169e420943752375d0dd886da036f036fc1c5c0def03948ee6a0c14245d122c846e023c02c686b7c37ff1fc3a33e80d040698069b01a980d5006c00364010010802891a4298a14c9172e864c47ff8ee687764b5c0078db069c82ee07b460d4a1b681b6606e806ed037e81c0c0e4a03951070c082488460217011f8103489cb449fa2a981bdc8def44a702b3d1b7406de07ada15781c160728028802ebd151e864a4cdba459c0c5c0671031b1068909e214c2080084014298a2e5d1ffe0826041f820691eb684e64c6282af80a200def4567a516d0dbc0bda05eb81ca008548b4b4325266dd1156059483450deb0393401f8200a38b924d686da02172f498200a19311ffe0f4656f421bd91bdc8db706dd01c901c16418d020921201104c188d429003338141e8c6b42ef098a8200a14c9108c085a0217027dd149c0a5e0286219050bd4267a803e3c6e0a648fff05a782c686b7c37ff1fc3a33e80d9041625f574170437521bb10db40dbf039501ca5a5dc1731122cc164436d037ac0e4c064a4cdba31ec14340bbb45e789ca86d983769a6c4d6fc42eabdfa0a648fff5f57040142992173119e4407342a40153015340a9b02a7039ec1cfc0eb603ae01dd01ed60f6e03e401f241f2e07cc07cf81f4016344074206b305050c0440210f11343b457d103900a6485190298a16a05d262f471e3e83f997f0eb5c0067d0ddfc7bd8be1206bb81f190b220a76029a014d81e4e879e43f926a3d68248c3606c3a1b110cf40cf7069f01ad81b3406d406b901b60139c0adf03f8b039c1fce8ffe03ff03fec1ff407fc07fb83fd80ff40ff3207401fd81fd40feb07ef21fd08206872658f30e4f8cdba19290c500632031b103d90db40e3f061fa182832b222a50dd69e3585cba325d0c988e1e0395032f919ac067006572162132b289ee1c92a2f683f7502907f742e5d1ffe0bd60c2d0b4e173a8d7000b58377f0f8d05aa1adf0d701aa4416a07f0ebc7d067d019f06b81025a0a64c02103c4218080a30409c45a70b9d40b5807c65bff8fe1d19f406c8205ba2a7c769635c017bf2d021159e947a42af01b510dacb925033d019f80d700d8706b7c09d87c5214c56b800f27430810205188c9e1a453b027ec1c7e8448196481e790db408c7461b0387808a8161a08008ff203fc03fbc0fe08fdf455f1a6f854fae4da03e016a07f0e8cfa033e01b2204acd521f4fc24690a62864c42e21020513f6079e461b018891c7e8721436d036e81c3c0e2b072782c290b0c864a433810c88298af7b01f14b42759f2b3a19ae0219f119f40dab0a3d016a17c7cbd1c6b7ef21a0a003c9e0a6485cc432630081176c0c0706070303c0c100cba065d81d181d1e0ec7076503bdc0f780f9603ef01fa01764065806598146480b286028045403b45a702d680b580fb6458d0d6f86ffe3c7d1ae003c6970202fe507d5a30fd16360e3f439021c850db40db706dd036cc1c1e070e0715037b834181e315d9b84e6a01485d281f6cc02d061fa38fd0e4286da06dd036cc1bb40e4a06eb0393da70c14c909f805011dcd0f1a829925ce8187e8e3f436d036cc34180f1a42d43c7d82b2400782732d8204e5c1399139684d231c3058e164714c58200a158815ae0412444f857c86f5a62c17b2c1001104f003a2ab014ca10542baa0db40db7071f83958deac14c513f6da0678f205a880090528195d05325ec30fe0508623ff6454582a1c0a020f1e078b83c381cd407511e3e078a8299219317fdc8cb707dd23c790c0405187da305325ff2a233c0eb0076003af21d410c0405185cab05325fe90fefd16b60e87074501d881de407ba07c783ef81f8e0f174301014606b80b49f03ea22c6d970414c90a340e76039e03acc0ee407b607bb03de80f820f734787218080a3005ac16772d701693e0b1b0f713fb343010b8612ade956c073501c611b7406ee1023816b022d64ad60a64bfa21fd5a14607f528730075b81d85fd1c3c581634fe760a648518172a83e2c0e820fb2058d3f92829923a5c0ed007dc57bb078e82992fe187f2c8442039801d055eec1cd2408e3f9203a88b9543c54fe247f1c2e5503a13f8d9ec38ebe98e28ba500fb42e756b810e7707592f7f86d5b842829921cf81d6e0f8b57bb0f0f82992fde10e7c0eb703db03e3c1f3c0f8b5fae0f0f82992fdbd119e073103ac01d801d9e075e5fae075082992fd99188e0e9703b401f041f8e07dc5fae078e82992fd647ea2851a073b83ac80f7407c007b921e190c0405180280ae94829921cc01d0e0e96039a214600a020b1a6ea1064c423002c685fca20471ef50fca00f148eee03ed03ec81d7c074207b983ee82ade372f5be803e995d263e12079523cfd76488c360d062243c1b668db6436e2d3a531de86da06db836e8195e1cf64382037ec0ddc0e57336505315f6b83c780f180f0e073501d441e2c0ed702d60fbd90bec05fc05ff0b8611c5c8e2f438c21c650e3492f9436d036dc1b7406de06df81ba81bbe0de606fb81c101c4c0dfb072f81bb80df40e570389036f822d62e0c03c2227ec7df62fca5f3d2f9e4a3d2d3540f128b1b69810531567725d291e0e8afa058d81e255e8e2e9311f00f8487bd88784453b014d0186c1a8f57c7a361d0d888cfa033d033dc0d200d2b035b035c815be3e590a870f99461fc18087da23ec543a201d841eecba520b98864c46270313c0cb8074c03b4819250b5807264a9121b69744410051234be9e1f362222c088c088e024f0399c1d1c05ac1f4f81cd90a62aca3458d81d015e8e2e9311f00f8487bd88e6f453b063f8186c2f8f4d47a543819f40d874362230fd0cf40cf7035b035c815bef99645f2f8720802891a446b811b011b6093a074f81d90103c092f02d60d0e040c2be8f058d8ebb82b88ba4c7c240ea643aa2fa051c5c9166436d018381c1c0e26038a02ad8962414c925b0150e0244a29f80b988c360bb7830fd17768c1f04d30271d13ac2e375a5ba37ed0db40db7070702ad8c674f9a47cd08f7a5d290772638b3e135f140f8fd74a41001172e85cc430501838177685ea05d7a516d0aa00abe1a290aeb82002100509188e2e4717a1c610e3486da06db836e81b7e0e3f06fd81be81cae0dbe061fa66300c140412515282098092c881a45bf822a9a75c24690c988a3b028f028fc093207b84d06221ec5d263e1206d9a36d90f248f3a436d036dc1b8c0df706fd8114813b689be5c6f2e9443c9216b03418861006d9a36f90db40dbf071f81c980e3446220a62ae8742df029a814de0a73053b0bdc42f32ec160b58f8467b8c14c61234853143262b3b97bee364246dd01bf81636174a451d81478147c0a3f024c824dc19640cb607a721e4930e411770c24a5f0513f617611e750e2e436d037ac0e4c0b1b1ef7845993100b4820f70b66d17a38d02569aa51ea12348531432622d6c0b6205b205b302d9c1d140762077903ef80fc8065a07d9a3c5d0c0432e042d602c6c0fa8af47174988f800f2cbdb00c39066dd0c948c661ee2a38b90db40deb080581e8113f6b27a0800853145cba17316c84917705dda36e80bd40be7038802ebd0b108550022a02329118e8a76022506a8c4f36206a0a6285cc4d06221ec1b668db646df21b681b6e0dbf06f5838381c4c0726070f8392c0e3419b74325245dc5942953e0314031981eae85100320a2ad80be80be7059d2271d0b10846e02610115011948a76029b0be3d3426283e0b58d96a192e89b21ebfa32a819560e8b07633bd982462325d7a8a851a051b828e80e740e77075783ac80ee20f6a03dd03dfc0f800f72421c010010a628532458d013f8691c85f6170c2bf941c5c8e2f438c21c650e34851902d601b681b6e0dba036f036fc25f286ea06ef81c101c4c0dfb072f81bb80df40e570389036f822d62e0c03ce21e9943fe0a2611a609b8c40d4f4fd1d0e0760077903e3c1f8ef1f608008b975e97225ec097c073203a701de01dfc04380298a2c6809fc3b70545c217d814e6bed616343d28473b01d600f6c07c178fb3c8102992f47509f80500021c01d487a3e8e7a7a2307990735bc7d8298a118009fc04381e458f44c7a208c47074b03b3de3ec39e80eb40f8e6805048c448d214c50a64bcd342490249c1d9c075e54d2abea00bf80bfe170c238b91c5e8718438ca1c690a3205ac036d036dc1b7406de06df84be50dd40ddf06f3037dc0e080e2606f5037ec0e020e5f037701be81cae0dff0389036f822d62e0c027406fd81d4e8a0707552289879ae8752570aa29e80a4834ed127f075643a92aa390a40b8560a628532464baf279194e074a03ee2a2690bec05fc05ff0b8611c5c8e2f438c21c650e3486da06db836e80dbc0dbf03750377c1bcc0df70382038981bf60e5f037701be81cae071206df014640b58116b095aab8301e8e87ae45130f28c312a0fae458d8d3003ccc1a191a1e867a067d033cd81b410010918bc7d44430221c100c2f534463a287c1a1c8d0f50622b4c00e708cf7067d01ac41a7419b815550442039881cf81d2ef1f65e8ed6fe0a62ac7d51f0029d842ead04a119e0730075b81da00870d4820b581730495aae1882e621931164c3c5a462383138189e0e96076783bfc0f800f9e07e303f3c0b543bb802992d4801e3c8602028c014040c928b1a0727ad6f81b7407211bbf83ebd1636cee209188531464baee650bec0602170c238b90db40e3f1e19a24ac0e740eaf03b883da81eee0f7f048f8327c0f0c85aa021c013f816343c3a454f885d115ac8a73035a24654f38c14c5426a234c13718a4045f0c9be143ab0b97464baf035175605d603120312818960ca703a503b380f1c85aa021c02c680a6284fe1e100cf88f474100109188531453988d3048543c12024b2bfa810348cf3433d01a184e7e232a7820867a4e67068606bd09cd8465c10010918bbeb440b0205c08d008d602490249c1d8c0807024701d410b54374d021c02c680a6284fe17d40efdd0aa4a45a192e8ad646b32359d0d68867a067b833e80da80d7b06c50718c597410010918bbde420481028110c08870745820180e6885aa0298a13f9dbe4325d77aa8caa03c6216a80a6284fe058d010e195c414c5776e84fc053b065300a6285aa09e3014c509fcef0e1b1c86c8433d033e81b0e06924ddf0b17054fb9c58298a3b5c77700b1a1a1e0623d0f1289fb030802c6c38141e121634de02775c0f0f078b03b5c0b540b1a1adf0dffc6b80be1a169e3baa43bc03e39dcd41001172ebb9b1dcd225ec097c0438026e234dd1a74867a067d01b5028f40b1a67c1043867e5043869dd05325db6a13f00a0005010246216a877183b8a424901d411634043853e90786421c33ec9dc321d280f1c8b1a76df040042462ede90812040a04430221c1d160806039a22c680870b67e76ee8fbb058d39bd879702c686b7c37ff1db80edb924b0e01a1dae8438519d35c05fad091a4299219316efc8b4e1d8222d6c0b620b67074383a280ec00762077901ee81f1e0fbe07e3814640a628b1a1adf0dffc6b803ae9078baed416d620a76769335c01b49addfc0fa88b1b6d250aba1d280acf8298a27ec163407a043cb2d6f82016b5c01aa4037b96a3c0dba03ea21c859efc17311bd6b3cf1bdd2a8608032b3708030401448d214c90c98893f452f86234197caa9b4aaaa20ec477c37690ddc86da06dd037ac0db807182973100b46f5a37b90db40dba06ed037e81c5c072a070581c84762e116b761b091a42992193114f405240525024fd197c861a045f2e678299219315cc62a3e1bd68dee436d036e81c5c531268fc100216343ae8428d039d80e780758075981dc80f6c0f7607bd01f046ffe35be1ae0014c90a323ae907872e0400f708792458d8184065ca0c464d0634a49d6c05318200a14c574c888cf039803a7c1d640eb703b081d900ed0081e1bff8d6f86b803ad544d90a33914ecd4760800853145cba1d4570200ebb458d882511c7e8720436d036dc1c5c06fc070781c381c540e371d4d82b3d15ac855e055f02069755c867a06c701b50175e947a05df817845f1eb427467d014d80a7006a61bda0eab8298a3ffc0d0c0d7a06c381b285f26a54a05fba33a814ec2add02ef0232d1d4c8b8f455b811200c20b0b20800853142e623ffc153c0552055302069157c056a5d40219e80d0c0d8703650be4d17ee8a7602f50232d1d4c8bbb422401840131c1930555004f08298a2e5d0b988d4e06c701b50175e947a02f502f6817ae2f8f5a13a2eed19f40534029b014e018360698075322628131c05e94755a18a0408cb2da5eaa10020802891a5d1d2110811160446044781cc41cce0e77039f01d101d1c0e97024c024d86ffe35be1b9b8d701d2742da8153ee2d60b88381003a022c6c41288e3f439021b681b6e0e1e071581c381c543500454f02b3d0ab805864585a18645c3c325d73603a301d16232ac1d8c078c421c014c509fca33a0a64874a1aed814657a9ce6f47448875a07b501f381e1eb7ff021c380682462e885124cdcee739c39c31cdf8e86d0870348e6a410400448d214c50a64878943c30dffc6b7c35c010238d5201636209456260b25c69f00e3f439021b681b6e06f406fd01ca81cbc06f006f381bf01c1e070e07150e7505f0cb5524535029bc14e6147a571b01b511e0e88ca4465a19e80c2004480683035e873c28a9e0553015f11034844c5550022ac09400a8f4c870784820022e5d159e855e055f0c179103485de05df8209810560ab7155785998298a27ec311e87844308030d9aa7c2a7c738639bf1ce381e186b7c35c06eff04381a470dffc47c085da0ee20ed7421c065294674325d0ca8dd4a1d7e077807c701f8846ea8f1646c3a36290cf40cfa0679836380d68dd8609188532464ba26c80a3004811ccaa16b816be05b007dd8327846ea86c4467b835c81af606cc05cba3ffc5c9237d007d3a2a7c4c86857442f10c178298a2e5d192eb97945d5817580c480c4b0653019500e940ece064d8c7dd16d40a9f1321aa0c11af48d7b453b019e819ee391c0348034380d8835c041150b97464bade2472c485d405d50181018160cab0745814c55c9237d007d522da8153e11a642ba229d80d70b2b8433d033cdae0412310a628b97464ba3ffc71948a36028e01ce80ee20f6a048f8327c0ca4390917248df401ede8b6a054f8e4706b8039320567a35991ace86b4433d033dc19f406b603450352c1ae40d7b03660362815be1e715726a2ba9182e8a73022501788178c059945058474820021578157c081a42250e481724a0ad646b32359d0cf40cf7035b27cc85cba3ffc177c0baf4cba0bf78298a691915de8a7621230b9747ff833cd0cf8867a067d035980d700d7a06c38365c1adc0b8f5726a305d177c05e2056721681321c16f8157438fc454f882e11b0e8d8a433d033e819e606b41ae00acf820a047487ff83dbd719e38e946b3219e80d6c0d7306cd02b7815fc8aff4613811601856879142f505e3531de6832080085314567a15a90aa40aa61c6a0206908ac38db0a5ba23291a0e8a765ee506864687a19e819f406b606b982b79a98c2e5d19fc991d467f82f5970bc10c46b80991d461385e343c8c10010918b8b9444302228718637d11cff0b6a054f82ba90d708d72433d033dc0da806c40a3d1e719adf0dffc15f437d1711904004298a2e5d192e8fff104b216f815740d8743622bdc4159c867a067b835cc1afc0d9a06cf81b501a540d7206bd836780db0147a1ae9020690848084702d32160519ae0bd70615a32b9175e8c77462d82ef8149e2a6055b704004298a2e5d706eb79145b502a7c10d6384c1ae0225ec12fc0b9f05d30e1c50cf40d7a06c381b385f268b8f46750d8f90b402add5ba6ad90c2cb412310a628c9747ff81a400d6c06d4056f851e847c6af8f4d2321b1119f40cf7068b01a980d7c0d9606b901b3017ee0aea460ba2b3908c208961a4581980092ca83042cca2dfc0b440474556da299c505c1001172e8fff02a502e780ba40ace45fba1b295c7a365a28f4be3e08008531434a0361c5f268b8f4675029bc6c7cb64555bb38060200212310a62b81007758e011121e1a0c43ca236cd1b6c86dc436d036dc1b740704071f837ec0ddc0e571c09a27ec6fa48a6a0537829cc28f4ae3606d72232911968cff0455822b81a4e823e63da8f3e46179b9585cba3ffc153e377f456b22e7c174c0bf743652bd386cb410016f262e5e0a628eeb03ca2dff513f6dfea1acc9892237d31ed479f230bd8f4c14c5172eaf865be9219d014d40a6f0539851e95c6c06d446d5236ad0dac88cb433d033dc19f4067e06a501a881b3606a01a81827386fba85ea05ed013d18f6c1001172eb05e4a2da1784177e0abe040d220ac141e1ea65846d2966232cce25b4c040142e621931163633aa17ad882516f668e3f4390221ec0db40db70914a13991c5c072a038701c900842041e04c782eed697c05f41553a64c10ccca25a11ce283e0802891a458d8cea85eb62c97104a2b71c588021e3071fa1c8134180412436d036dc245284e64217038b80e540dc706e78383c0e1c072412df0aa6d697c08ef56129e1f8c931d8c82a481528567cde340f880eeb6b81362d0a63378b56e38f269ae02b71c76d4100109188468046b024981d8c374d075d2b71c3a94d6f9ae04d521b30412310a648c975bafa2d6c0b5c0b5e074301d101d7e076103bc03dd81f1c0fbb03f1016a816340b8f46c3a36290cf40cfa0679836380d683761078b21461b97c89806b7ebdfa16340532464badd450ca8074a074b81da00f820fc702d5014646e5e373a0f1d04816e8f048c424a039d96edc2da8153e29784597251e9234435ea091885325b9c2233c09240926039881d600ec0051902d50dcbc0ea09a12021c29a59023b7369adfb5209aefadccc169edcba08840730073b03a1c5c5cd88a6cb236ab5b8d0dc886e4a371f477901ee81f1edc5a1cce0e77039f3716874f83ac81d6edc5a6e362e2e428d01ed9b8b41dc971743a380ec80f7a07df2e2e8200a24690a62853242e62d6f86d9888d70236024e81276081e0208024bc687035481b3003aed1636208e16170b1004128af5b10480ab0c09128e3f43902473c192c864a4755a29f80a8406da06db837e80e100e1e072501ca81c1e0e2a1a5d878741d5c85101b6e8d54914d40a6f171b0232d089031f445e70ab78298a17310c9889fb075321d516da004ee44e3a17d013dc0ac71550864184df096f85c6e84ea32610401448d217316d6236b644458223c093c040e1aa40d9800e808b1b1047082515eb6193b439023259179c0db707078ab79aa40d9805c5c87b85b561a0c8745068316a90366003ea22c6d972c24690c98b6491b2d0d9386d1885b105b383a281f1e0fbe1adf014c56a90366003ea22c6c6cd2369208df0da4d13f60796480587a0988cb39a8298a29a814de0a73053b0b8d9975cda251d1c0f7a6c45091a5adf0d7e06cf8849e1a1c013996a90d9fa1cde87364c7f19029b300d97c3a0424690a62864c5b11228ec0a3c0a3f1aa40d9800f708b1b1b348d9b4660eb3e565a1053144fd81e4920163cea1bd68dee46f7a1b681b7406de071701c840e509c066a5014c6163633aa10480bd6c6c1048a66caa246a123484311b248d94d1274093b6c3f364e1b2623a381ef40fbe6c450e7703dd364a9adf0d7e1ae041469b114399c1d3e077207793622972a0212840d4239862fc37b81c9e12295b0404e68298a2e5d1ffe0cea0a3d21b510dac867a033f035980d700d8706cb835bc159cae4d45df0c1797c5a8ed90ce80daa436b233dc0cfc06ba06bf8366c1aded81e687012295b0a84e68a8cad0e00dd486ec4914a13990db40dbf071701ca5b044100568743608439321ca50db40dbf06d9837680dd8116b048bad41048b4b7782e641231172e8fff055d016f841700b8f456f052f123908aff4256011640b4c8bdb18570400429922e5d0a92054a054b02a5c0e7c0eb703db03e3c101e0b9e0952251e90da88daa48f8219e819ee0a7e02a1035e81afe2e3523ad35bc45a78d76c24b0d76a08701cd26bb084380f0d35d5421c078c855d11c89adf0d70108703b5e0800848c4298a2e5d192e841404138166515de866005df8a2e9195c8baf5a710185018ec1f48092d2e5a08012c7c0801067c51ef2f8882d40d6d11d0e0ef203dd03e3c1f7c35201e2f0b97464bad46c6b4c8baa03020302818160606065583a2c1d1c076407bd30549ad0a14681cec07721a900f0e8200212316b2e8409022102218110e0444024a01cc1a84c14c5691c3593427f29f483a8b58d85b5052cc08940b96556f34b29ac523b5d3294a7d20a62b52007350d5206a52053142e621e2516362c4c104a2bd6c55a8209010470d3e055860e3f43902473c192c8f0a436d036dc0de80df206fd01ca81cbc06f006f381c380e48072e1a5d83c2d0a20354f1aa9229a814de147a570b01b511e0e88ca4465a19e808a8044806830cc5409d0155504ef22f3c635c46f85f103119672d053142992623d13f607845a22229e9a28410010a628b975a0d0d0b045f20aba02df0d018159e856a42a902a98175e8bd60c8e8206908ac08ca42c0a29d81ae690995f17040045cba2b3d28b68aa605eb0206908ac415a5e8e2e931a8f219d019d40a6a0537829cc14ecb9420a6284fe594923e068112f8f5554af9e8200214c5172e854902a502a58152e0e7a039f03adc1ed407b603e50203c173c0f0f4952229d94fa420181016091e5b490cae57298baf8217126185cba3ffc17ac30aa0c9885c402bd22bd9199e16f215b6856e42b114b0829922a2c68f845ae0a648a8e0f46916b829923ffc0efc8cf21e0d05aa594908fe14370b1f43c708f712bf0fff1eb7064c46d9a1b710db40dba071f8395cc82411c4df5c45ac69b006410c9506215551230d80c322c46063f2c65848d214c90a2c6f5e0800848c436a236ad1b5c867a067d033fc0d0c067c069382329296608cb5a2984968b82864c82dd011402be438bd16168db71c3f06100c5d9e4382e62306c183cbdaa0a648a2e0325281bc64b419311bf4072a5bdd0ce64e6a06228200212313752049642e4a22a82e2a361e5c4640b20c988dfa0395063444fbcb6c464bc81951c7e8721436d036e8bc3480f0647c16317a3c2e5d192e8c6f0639032b90c522ebe0e1498b0294d0c9745cb24af02e542ffc187c0c3b030f02fe8f21c14c50f0c84fe44550c974663019882ba414c51e2c078603c601e381e3e8f0f076b833ac16acd00e1194a41832af0dda4377237790db40dba06df838fc0e3079f20800853145cba29a814de147a501405e640da88dab436b219e819f4067e0697035980d902caa10ba813791376aabb42e30d165083204c413678568820022e5d1034898b421482f282b4422a80894206a588e376a0a6485cc4326230d814bc2b0f465f211404a3aac2b0278217a0264424690a648a8f4292024fd117c2b3613ef08be127f05f668250b1b1f150718497b957786f5a37b91bde86da06dd01b781c5c072a039081ca022ce19b5187f0d66435a219e819f40d8a67f113200d2fb3dc820022e5d12f4097b025f0bf9426402fb404db0651962a2cac21b1c86c8433d033e81b0e069206d5a3b682fb2f9e85cba8f805e8e23f805cb21729377a867a06b323f1899031de88df0be9d7bf42a7c15742b3e135448a66232c4820f9ccfca1f168c9757c9a361d0cf433f7464d0cfc116fe4eda162cbe86192e86d410101e2a8807aad3963cc2c697e4c18a956ec2dac0c5413ae0b910c57175f073a11150786988c8bed0663e33e0467d33de8535029bc14e6b8da663a123216ae53ae0d244c6e0c20650a0a628a2a5c8f091a43262cf2514760a3f039e03acc1dce0f6e03e081f0867968b1f65a306da06dd038b80e42541a667026c01e1d0b1b02e621931676c8c4706270313c0a64a6c0189003c791fb68a2f0324a393d1b7407210623218403cd410050b98b3a844bf813000ef40780136001db167540532451789c786f5abd646f7410050b98b39d42a601f241f3e2e6e0465a11203c3486101e4f0afa02b20ce591d14076207e38cce17e5c2e5d192eac97104a238fd0e408722436d036dc0dbc06f406fd01ca81cbc0de7037e01cb80e0c333719baacde866703351196489b000f14b12012cc0f1f83b40c48065920ed652cc0ebe820021231172e8fff04652232d08a8044819ab21da0624026c00f4723b594b300ebe57c7abe4d19f40d87436221af80d80067a067b836680da82e20068381b300db0c93a172e8c9748b58cce06692862406250312c0c4c05ce02e88326c51041e3a4d803120078fa55804b30078a57c9a361d0d88867a067b8b8801a0e07844783a30d80c20cc561364cc020802891a42992222c088c088e074b8c4801d36a59803a12b9b8119488cb57c9a361d0cf42e200737a1cd965988610053d09df85138f57836824c7836941a190d10867a033f01a401b160b964e2f05ca82992cc40561e09f7559b0a8f848d214c9125c04a002920726908989c28041304c899648232908a832d0196601ee1312a3cea657032c3103132fc83b931bf848d214c90c98b2de1962216c416ce0ef207e38c48063bc0fcb43ea233c8163632e059648232d089032e74308079686232627057bc36cd54ec86da0617838fc31143ecd0b58b3ba123485324326228ec147e077203e08c7780f708b1b189003e1d19e42e6e0465a11200f2486103c110c3604fb2669c31141a190d10867a033f0362ce404cad996141f397e4c2e5d192eb2b243120312c637e0fda595caa0c18fbcba503ee42e5d0ba8c45e172eb2b345d5b15197e4b1519957a1590637ec7520800848c59322110064fa2e6e04652232d6530058e03ca2ca6c1f4caf9346c3a19e85c400f3e4c48252c8805c2d5c2aa8207329db0b1f10f18ca1043ca2094471fa1c810e4286da06db836e81c5c0de706f7048a509cca09a0a4001325155c2b6a396e8e3f4390a1b681b740e2e06f71e139749852cc312a08ca4465a1128103488460455012595ee28b7b0200a1638584614690209253091c5c86da06f5838fc09cc98900263079082002123164acae930a59823291196844a040d222a8092c8690433d0361cd47cb9b8119488cb590922be8637e1e8e5908b2339921a1008109c084b022622b3d28b6894702f002f5c0c18c7ce0800848c45cba3ffc1034ade24417020ac095c095b0567a17b0175e861605df8c859383c100109188b9747ff81f615f1e8cfa035f0c8515f268d87433d034281b342e2018f6a17a8175e945b430b01780177e084e040d2b7893956082b143fa256c0b3285a13c7b2e941f4d0d875f270794458d8b08c41289a0c071fa1c850db40dba0717037b85bd014b918a0296605cdc08ca58fea19e81b0e2f931e550690036a01e414dd288ab045718aa87ed23eb95b8e1e66585c15f2192e8b4b42d32165016fc2a60195d0f3e461b063bc3418100b46f5a37b90db40dba06ed037e80e540e0b0390845acdcac10010918b1d85749823292966c6020800881a42250b9b8465c14c9172e8fff077f02e7c174c0782428c018086388b1c54f38a2a7c1b14ae8d15ad2e941ddd0eeb57370232d089030601db504004298a2e5d19d61e6f09900c4646344897b04bf03bf8080831a342b88b9b81dbe853145138123111969c884362233dc1a0e0d4b0226272a8128c282a37283bae633e312058ce079985cba17441734c4ea172e8c9750310c6410bec1e8e4687a33e80da42f9e431203128645c100109188b97464bac5790c480c4a06258189862c808ca4465ac5ed089414b3040d2213811540acf424b263754ab43eb90c20317644558b6a87a3c10010a62881a4417011241056041618b4076c9144e0a0e43232352d19ee1b460b30a87f06bd26375834414c51a1e8cfa0369071bd144e1eba0a628b974d468b0cc175e9e8e456b2be18178e0d0f4ed9233e8144e78060a648ce70545033c8201e9e6f099001ca91cae86da06dd037ac0db80718160f8c4643b3a0b975892a1744174c0b9a079b214c5172e8c9745f707a390ad4af8606872343d0d108bde067b833e80cfc0d9e03690362c19168c8e45cb21984ddd410010f320f36588fa20385866be7a1db4040045cba2069175eac3347690d8e4d2e86c8829922e5d192e8fff05d382ea8180e060406050302c0c0c0e8e03b201df01ef40f9707df01f991f9e0b9b02e80bf9460a889b205178c3cd201e872a472ba1b681b740deb036e01c6034182c1f4163040058550c3590d0c8d0f4344219e819f4067e067981ad00da40d8b040d299081f54853147972184060de8ceb02e52c35d0bec056a43d62289c168c323a1636c15e0918853144652232d089030c7448d89a10089218aa07d5272211e5c8ceb0308306f82462c2c8092c84ae0200214c51ffe0f2e58310206919e69a5f433d033ac1a0c0d6606c381b2817ee044c4dd70b8f820021a4919f4067c040d299081f54b0601e5d04004246214c51ffe04021849a33ac0fd28602184b8c268092c8690433d01b2817ee881a4d080faa56e38f2e8455023291a1e8cfa60e11e6f099003cb961108690433d01a181b0e08ca4465ac19c5cb4c1e41f5486101841023291156c1c60d0c8d0e4344219e819ee067e03588362c60ec2e5a0918a684141d849687d52184060e485b650311e3c16d507a1855f145b83f4a18096e3414c51ffe05f605fba289cec9ca1a82464100110349c88442702b98567c99081f548b1b03082bd7820023ffc1acc06ca05fb82b59440c70aa591c20944d0620b78298a14c90f1884fe14fa217d85fccae1845ff017f019e405190717238bd0e3086da06db836e81bee06f2037701be81cae116b1819879bc3d1c8d0f467d093440800a34c129b881a8298a14c914d40a7311a6090a860188a7a079721231123485324326214901494093f465f2255c092ca68407d521840603207a1430d02c6cf21c100143fe081a4679a33d90cf40cf7034301a881194a41a022a0ab687b3c100134a48f2e57fe01e8509d021ff040d233cd0cf40686069b8232d09bc8448026109db82002123112348532429707074127e84a0024b2bfa810348cf3433d01a181a6e08cb426f21121557494dd11540cfa068788ca93300531829923ffc09f8054617efa95183f3414c91ffe2fd644bd03b981dd4077e428089b003b6414c95f62850102800bf35192e865603bc03e397cfc85f05f92bf164d803c5e5f8414c608008b9742a481529463414c55ec62fbd4535029bc14e62087137f8f07820022e5d5f64897b025f03b5d518285f6026e234dd263c34ea4d803c1e0a648fff077d81ef81f3426c0078da27fc3cc44c5cd0649c08298c2e5d47c00a9f0d2322b3d177cbd460d2006d4476d26c01e2d040045cbabe345f1e8ad642b5233e80abc0abe033e01b211d8c2e590b948b6b02db2add834903629375435995c801ad2172c85ca42e02f73833e2404137a410015efc8ad646c722a980cf4220610352e941ee5040045cba2b590ad48aa602a902069157e2ebe0a30ba520b202b43583f05c1297911970b9506904693a19e819fe0d8706d7051e82e54aa9c5ddc26980c3009c74c6f1e6d86f5a52ac6f7414c50ee80f9703c4213f936041931197c8b7358c307264727a1b681b74072a0390ac59821b0219c40d412310928b76e0bd82ebe1a6e8d3a433d033e80d2006d406c523e386f589cb8dfc8baf8679a19f10cf40cfa06c381a481b568f8e1f1cbcd61d16048c4298a24a80e940e9a473fa33acdca41178117cb1fe1d7e077807dd81f881f94a3754df38fa785b983078c98424690a64864c453d029f814b60a5a065f224fd183cb0ae5d2c091a4299219315dd09a0c421d021ec1b668db6436e236ed1b7c86da06db836e80dbc0dbf06e30377c1bcc0deb0382038981c7e07010377037fc0e24071a04e3a45ac5dec8a7a052d82968197c893f45bb011d812acaef70ae488a6860fae5d829922a3d5de0901c44ed02928e7b41731140e04c9450da2f3c0bd0090b024215c78200a14c90b9889cb46f5a1bd91bdc8def436d036dc1b7406de06d9837680e220e2e037001bc01c4e0e0b03908375c22d6156942c90bb20151eaeb3575202eed131e153431c90401448d214c90b98864c453d0296c14b40cbe449fa2dd808ec2a9b44ab223fc0824883e059f2319c19961cdc1777053242e622a3d5d480bbb4c7221005123488fe047f82428127e8412425401568211424690a64864c4c7226fcd11fc063e37df0a270f4d091a429922a3d0a48093f447f18e483952b0e072bc16b172c41a190d10867a033f01a400da8b27619f4b32608008b9742a503e38a28436ccd0642e5d0b7c0aba02e52361d1b14867a067d035d81afc06b40a2da16444f2e8bd70ad505324268814b04f9c33cd0cf8867a067d0361c0d240dab5c7106864344219e80cfc0690036a0362d374c1731187e89f7430718f0852f030d8c8241c6925f28dbf06df1a0c861fa74ed185e407210d6086610352e2e2e951a0c48b68e5782d6174a844b98c0860b0316c663c31c8dea4232d2966044a32d50b4f05b5082e0d06c1641530c2c78591cb7aa172ea17a0cadab271191c89bb42f22af0833d033e80d209bb20cf40cfa034801b501b14147a4dd30c3613e72e1e0a63053243932393d0db40dba06ed0382cd25c68311b6686dc46df21b681b740dbf071f999c8200a1070106c13c208008996045599488455822b96f141a190d10867a033f01b501abc56b627ec17320d922ebe2f3c14c60802ace702092132010ae04ee4244a184008ec5dae1234853243262b804151e8a5e0297032f9127e8b76023b2ded8200a24690a64864c453d064bc08248837041d012250b24059e459d219200ccc1884065f224fd0c346fd6405232fa0802993a12ad16e43c3d0b1e0d052c9a8200a1731139684e644d301348a3e4100109188cf30348208f864b219290be852f60800848c4204810280884088604438111012540e7b0745820181016091e16d2218080b502dba073fa39ad0c200401448d22c6c55a8209456d50af0143c60450044f824fd294eb076192e88c7434321a210cf4067e036a0362c28f46a720d0c8688433d019f80da80d8b35390610058d8af0108a0089f57cf059015a1ac588298a1cd15b0a85aa027f0b668463c325d172c85ca45b591a88298a2e5d0d0c8d0e4687a83110cf40cf7067d015481b1c0d2f069d01ad0175ea17502b5217c0137684dc4513098b83a0a16b16bd416f8157405ca481d8aff836a236ad0cf40cfa0364290382e62b5110bec0bfe02fe02eed1c5c86da071f8b5b10b50053156982289839c439fd16361a1202d40b55428f42d630310a1840735c14c5192e8c270f06a30d85aa40cbf073722e59195c8b72429501b0940c627ae0da8867a034308c78298a2e5d1b0e8d8a5474a19e819f40b9a034c81a841a7406b4147c2b50856b4b3b91636b4fa17940a6702888806026e414c5172e8e7f427f011910d0c8d0f433d033e81b1c06b402d40841047de83120a628b97427f011910d0c8d0f5062219e819f4055006c7034e80d680baf50ba8a4b82b5410050b98864c56840b3c50db40e2e0b2da39390e508db7036f0379c1c4e071e06f7813990bcc0c264264a18c8199e083f02108b3f8200a193130e40c1f03252596d1c5c8e2f438c21b681b6e0dba06f585eb11c3e0e1a072b8272d10be085b02b8032f90ce016220e4c2cd043190c9696588b3511364053144b9013f80870b3960802883637ef2cdf02b202c685996222a02d429f4874381d801de407ba07c783ef81f8e0b1a02d426c082b721561641cb3351e2e87964d062cc582e6237ac1c765f3659909a0c59690e7610648e6b86cb0bf79027a3c390f2485cc4c39032590c94acb3471721b681bd60e3f04e5a13990c448be60263061d480e4351c0d4c5cca1e1c813e410894b229730db346df21b681b7e0e3f039301c68a99c1001172ea1750cdc013793ed026ee16349b020a648500419307c90a9f0f66841588cb82c6189586c5a3e3836401b496464b238592e2c8b41610dda4377237790db40dba06df838fc0e300e5a37ab06dc4cce941b90bd0c8f86e521b990db40dbf06d981ca81c8c100f55050401456da53b50ac4400a0802917012350b174d6104343bf7053242800edb829922a18201e9d9409dd0532461b0b1a40c428e3f439021b681b6e0dfa037e027cd14f413ba0a648a7f0807a65004f9c10050a1c8a1e421709ae83262b165197c8720460f036dc0e1c2bce18ae80aa4124193241421bcd162821b681b940e3f105426420a4b437680e5420a84ef9949683832aa510dbc05fc0391209488fa0621848d214c914f40a5a033522ddc49fc1ba91bac86da06dd038b80e540721160f9bd5836d036e81bd606dc0d0609cb85cba2fc817dc2ebe0a628a271ebd0e1b55aa070e82da19308200a227816ee09564210193086390c8e848d21298228c36f928368dbf038d0173117f6ad120802891a4299217310c988e3f439021c890db40db7036f036cc0dc20dda06f9038781c5c072a037e01c180824893f42740403c57fe8c2f030c82eed197c898e317f040142992193157ea8542053d02928197caa9945c31e09848d214c90b9884ee44c7051d817768ac60587a25a8096209670547a13802184100512348532461b0af651c7e86da06d9837681bf40412449fa22ec09a466360c408bfb381f053255e0229fc150c100f55a821ca91cac8e57472d230d80db40db706dd036fc38700df706fd81b701bbc04f055b3051d84fbcaecc5696ab484310a31190db40718461b018001bee0dba0f06a1be909a410050a6485cc4326238fd0e4086da06db836cc1bb40df206fd01c201c3c0e2e039501bc00df80e0f038701cb856bc2b6c15bda30d8571004f042630263828ec041245dda729113ee8bfb053d829783c220cbe42be219a93c248b37156f091a42992193114f405240525027dd127e8cbe426902698170c0ac7161f040142e62193109d02ad04aaa82779197c84c604c701864170c041245dda2b18587c100556cc04e8156822779117663860802891a429921178117c0412449fa1319562410050a648a7e02a10277d09e084e84263051d8186c70c60db40db703902b4b85f92b028807aace50e5884e8436f0df6871701ca8201e05cc4310a31190be2060017770e2e438c21c690db40dba06df837280ddc0dbe0de6a0a8829922a18ecb410852df41005123485324326214901494093f465f2aa65170c2aa3021719d7848d214c90b98864c429202928127e8cbe554ca2e1855b4047e067322c3d17ce26be0b98864c4337030dc197c8bbb43090332809e085e80af905325558864c848d214c90c98852e052f024fd1bb48dde436d036fc1c7e0e5a0c81862185cba325d191e8c8e4316031580c700c73403f040045cba25e81ccc0e9e077303ba81de6077c03c02aef85ef8baf88d721a410d248d26433d033e80cfc0d3706b3019f00d902175026f226ed556c0baf55361e5e8c6e8d8782462ab5864bcab64246423f954d41a401a56095f092d0b7e05bf92e686ed2a9f10db405fc4137091a4299238fd0e4086da06db837681be406fc049fa13a00a48277e0a4813c21bee86fc436d036dc1c5c07201532230bc310c2e5d55682ab605d7aa9b04c5c10013e022e5e08009a1044c31e5e8677819d865f416d02be41308278417310c988c1b060f193e867d01b210bac1931197c8c6b031e064985c3150f8f069e4383380b0f848d219310b8804aa033485bc88b5848885c3096b832621bc40e54096b45c30cbe838221c190db406de071701c89532414c5149e0996029e280a013768d5a4df2a175823322339116e089b0825103e4311238b9226e06da06e520b086ed21bb90db40dba071f81c61532417311b668dbe436d036fc1c7e071a05dda2ff81836311a08008b97469d835a8137684de42f8010642b4c173141288bfe177721e3442714b10a63040045cba2fd8402e2a31551a0a93409bc89bb42f201310191e86d046d3219e80cfc0cf306b51eff8246214c5192e8d37434e234e91a76867a067b833e80cfc06d406c301ab81b140da60647a32390c520cae4336033680b90853c42520b7285cba2f28178e7982172eaa1204ddaa868545084ce14fba2ebd37ca1ac208008b9755070206919e68cfe433d033fc0d6006d0036482aa8191c9e5d175f0b9746b3235a90cf4067e06c7036983c9e2ebe192e9e684f542326901bc2e5d540c04de469da79a10cfc0bdf06d30c8e820022e5d130c041902b4a17c0175e8d8e433d01b380da00c8f4647218c1168c80ee0800840202149be28298a14c9172e8c9754d2a339c19e429e345d5817580c480ca60767017380ba20fda4515288385cba325d53b885d405d5032a81d8c997a538629c80f210a7551d7e077813672375820022e5d539e874e020202e7d4584100109188b9752072201c091c294d0ed50531451501f440ed407824d81053154de228a81f9407d103b501e0920241001172ea9b342a4815281f1c07d14567a2fd8d414a6c11d7e07784d61040054d48a6ad0e9c0404516124044dca076a85cba2e7c34a6076a480904004246214c5519c8816040b8249c0eb00760076303b1c1d9c0ecf040381018091c0490138102e5d192ea953546f0a5d1173405fa10d4aa3e10aa00ad6433d033e81ad6869906c701b501aae06ae06c5033fc172c869e05b70137913769fbe195d1e7145b502a7c21941b1252e49aaa42eb0b9754ae235990d688d6b433d033e819fe0d0a0356036380da80d0f06c501a78175e8b9642e5226ed51b804cc022d08ca85cba2b590ad4a956433d03639100c1a181b0e1c691197053145cba3ae95244076a451502fd8402e292d100d82e590b94a93946b3235a91ad6a6dc033d019f819fe0d8e036a036980d3c0baf549712c285cba2b590ad48aaa435821ac50cf40cf706c701a70175e85f013770b97547c233e81b140b9654788323d1b4c867e069d835a90d3414c90a3228fa548b217e80aa420c4056b2232d1ace8cf70683844c948482e590b948b6b1485a19e81acc0b97464ba841016fc807e192e86d4225906c446c5a33dc0cfc0d07034421e1869b8359936a417e80aa428f85062033e8119686840899075e42d628f585cba34e80d68869a51be85324280075288960c9785cba325d178e0661056b22dc91ace8cf71b0d0d874362236290cf40cf7067d036380d6206b410baa89b858da1ee8298a2898755414c5192e9be4455d817000d68a0f24657233e80998099b066301ab814ae14f208008b975460a15240a940f8e03e501f38159e8d66433d01b5028f44c820a62a89a43bc03bd81dfc28b845130edf864ba198062fc65591a6e8d3a433d033e80d2006d406c5232a8298a1e0919d60a2a05fb0805c32ac8d37434e234e90d3c867a067b833e819fe0690036a01ac41b140d6b11f182aa856b4a251188e0fc607e7a40e829921464324c2e5d192ea7044312031281896062606530329c0f820fc703f4017380ba20c9b032809fc14414a015434c14c550f28a260f5d06c446c5a33dc0cfc0d7b03442777820021231505c283c142f2697c1034844a0465a1a190d10867a033f01a401b161897092d040045fb0323d3cd006d046d3219e80cfc0cf306b50908040d410013cde081a42462a13c092c98aa034822e590cf4068606bd01b081196a70716e5040042462625d1b0e8d8a46c5a19e819f4067e034c835381a7406880465a2329082c095b0457012b119cca0e51154189a119504004246212590d2294d3467b8213810960d7f16971e7148cc264382462246c4ff8282545b782e591b16867e034414b38200212313cde081a49900a05c172c85b604a38232d1a1c8cf7035882aa93cdc12310d888d8a46c5a33dc19f4067e06978352c1a74253743440232d31aa89460250826cc0a0c654e08008bf60647a79a013768da64214819f81ad415aa08008402024621124315408cb45cb23439094404a4067b8352d3dac14c50a648ceb0537829cc1fb4a7e84280079993cca9f394fb427de424629d610cf40690024b222a9322410014f9ea792433d278785b789f504fa08897046f078ac4834100108042758433d278e82002717440d49ef50aa29f2a15be0d7215d50fff02250232d0d0c8d0e433d033dc0d6c0d7203660305c15d68afa15bf27ab13da219e80d120d4a06bd0990c11d405060f5d04004246233cc0d200d7e040d21259157c08f716970fff05b789e690cf406b60a59a34390d108cf7033f035c80d980d8b060b88a95412c2b7e157c2b3e0d0c52ce1f5c8b1b4f2b0aba02df0b47938d89e084b301f720918869006bf09e2024b4100119e60d7e040d211e8157c2d2e11e6811608008686068d0232d1056241a0800a753420102a98159e8aba13b789dd90cf4068606bd09c1c465c3ffc0d200699069f035f81b340c2a4ed3044902db011c811968b2e48cb0d0e82462125916fe0b4a4256011f011948d0e4687a33dc19f40d7b069d07bf4136c84d044e71e3c820021a181a3408ca442584828200212314e66867a0343035e8119488cb539b09cfc092c86914349233dc19f40d7f033e02069157c084b169704004246212b8115404ac05a5220691afe8cf719ed048c44a381284597c100109188cf30348035f810348abe05a5a2d1d1096084f047b82e2c1194849646872343d19ee0cfa0697835ec1a740b2f447319538200235991ace86b4433d033dc19f40cf306bf035ec1a1e2047110381f71119488cb5383820691096084e169704004553020ac2cc490504d569b0214e69bfe192ca0840c9505314535029bc28f4a028036a236ad0cf40cfa06b301b2136a433cd0cf8867a067d0361c1b560b9651ee85ca836a03629374c36ac172c85ca42462325d16fc0b7f283f0cf3467f219e819fe0d3706b301b2536a42e5d1ace8d6b467b833fc0d62069e0cb68aaa85cba85d4435209bb42b5217c05d7c10011b0e8d8a433d033e819e60d8e069d01ad042ea0ad6529b813790832206a0800a3341358a898046ea8d8746c52362d0cf40cfa033f033cc0d6806881101881a9206040092022898046ea8d874df2a3f8829922e5d192e8c0703020302818160606065503a380ec80f7a07df02e6c0ba0065113202950c0800a64213472361d0cf40cf303480206909189500534218e08246299894cd607e94aa581e854ce82684024b2811d34148a95112c4246080086904349219e819f40d66033e02069109c0c360567a1889153e266c0fb5048c425702e3d16d40c3603ed21889408e05ac407f048c4298a33ac14540bf602e522e59485404ae22710531532e81fa519d61e6f46bb040042462190829a608ca4343234390cf40cf7067981a041a560d7e06cf835c81034a2a5024b22af816fe08f702d32257d0854850818ef08f22aa10a9f425d044a0848a3378200210051f548afa12a2a1008104c254610f1810490a62a4d10246224690a64a34c45fb01fa54c208d8746c5a62a90cf4067e04ab8246c0d101e3c0465a1e85186c0f2e5023818890c202207071fa1c810db40db706ed01ca81c1e070e049fa45ac4b4085243c23053252f2097a50cf406901301a112411968d0f467d01ad0159e8aa64b21048c4f1e012590f428957061b018891c7e8720436d036dc1c1e070e12cca1231164c0aa60567a1ad119f40d0f0465a23294b4084ae02da0b8f820021a181acc08cb44170acf8200214c90ab80aca12c7211504b2e25b84348219e80d0c0d3706bd0232d089004160415826d91e5c84ca030801464188ca207071fa1c810fb486da06db837c81bf406fc070781c384b7aa5be0c98216d12a4496682e6414c913bc84f04274229e8df8412311234853242e20125912ae08ae03d0a30d80c448e3f436d037681c3c0e2b049fa2c3d408e0f2e48b582e1d0c20045002921e0682e6211201e5c86100e49a15f10bd02ade0fb4a047440f053242248232d1a1c8cf706bd895280fb48519440f048c4298a534c119486864687219e819ee0d2b035081a001af6255d4250011244a9407da52ba81e8513d689ea4535026cc172c84a20835091a429921931186c045e0311238fd0e4086da06db837681c3c072a0e04a1cb8127e8b0f430802dec170c0b8f465f216d01494464e091885314299212593c780b7f03d0a1729186c045e0535018892a2a0e3f47b3a1b680a5809ab06fd09f782db011c8171e85a0165d25430a65053252a121400797410010a62a53203f4a33ac14540bf6121aa94dd19f40d0f3d1d0400469d01ad0137684290ad50400528da1a410d24867a067d034180d0c06b006b30361c0cf8081a442301001119688ca442702b3d1554a49208990c1e05bb857c8200214c50a64a4d4040d233cd19ec8cfb433d033dc0cfc0d060343034dc1a940d6606bd0361c1a1606a206bf81a90119688ca4d2fa112014d40a6f053981464440e07da5272211310918891b02db0128408b48b8f4797213c40b40061005972311915940e3f4390213790db40db70261037c80df86fb609188acf42b529361123604a1022d2906809e88a0604d9828283d641231092c84ae025624948423014c549a08a260f592456433d035f8157c048c42992171049468d8a46c5a33e80cfc0d3a035a01a20159e98d54465a2329153c04c20224022a8115605191103812590f4284a0061b03cb90c448610039021c8939348db7036f014b812e6070e071501c18151ea4600af9048c523d823291a1c8d0f467b833e80d6206b40567a2aa94924049645bf823dc171e8b270b49091a4298a14c90b9884a002db02e3d172c8b7b0535087fc0f428c360311238fd0db40dda06fd01c201c3c093f445f014b921c4123112348532422a022a81156049643d0a1280186c0622471fa1c890db406de06ed037c81bf40708070f01ca80e0c093f4297027dd13eca45f139f0a4a0b79053242e6219310a32116b0547a2928197c8b86486f048c4299217310d0c0d3706c386355119688ca42610112008a808aa0455812590f428947061b03cb9171e8622430802dec1c7e9c9a436d014b81bf40708070f027dd161e8bea158f081a4679a19e80d600d6606c381b4015ac8b964647a2cac555410010d208692433d033e81a6e0d66033e026ed3dfc15aa08008531451502fd815ac841909bd05314527a04082462232d1194844941730532520408ebd0a000f2e079581001466822f2040d219f147bc79be180e07de120202c6c7d5c8f8042ea23f811ff21a4147f68f1a47c6a3ee436a215440cf40d6615ad0b9746c3a36290cf40cfa067981ad037f20ad642a80baf820028f8d0da88dab433d033e81a6e06b006b3019f047b6206a09188c974a3d1a338364268f119f4631a091891b2192f04004246214c5172e8c97456b215a9157e042904dda137114e60bca02e522e59175e86c84d1e033e815548dab2365040045cba1a410d24867a067d034dc1acc067c03640206942ea0ad642b522afc085288b228f423b3172d0aa715ad147a0a1185ca85d7a2a9c40d414c50a648b97464ba8dc519e68cf6433e233ed0cf40cf7067d019f80d0c06b806c3835fc0d240dab035e0232946ea1e6f4675851e90c080c0b074701d901ef40fbe03f4a146409188b1b07d528a943752208a0c4a812590b2207da43d0a12b00b58174a461b02d290c6c064a43932393d0db40dba039501c84340430fe09188c9742d702d785c7c100109188531464ba8d3c46ba2334040d28bc90b5c0b5e07e528980171e8ceb05150362940368cfa069d21b08200214c5192e8caa03f4a33ac14540bf60f4724c8046980d0f42b527a3c40d4190845eea33f4669040051a20232d31b48d0f420c833e80d682b5a0800841604170137937c22b5a467a233511970d0e467b835c8466e7a7e136c8a1609a1044a02a89cb082251e9f91942898042ea8d8e4364219e819f40d870349036ac28f41ca6172d040042462325d463285ae05af02e3d1b148d8b467d019f80d680688056b220b8465c10010a628b975183229cc3d1c932003432343d4188856a433d033e8154e041906c7034e8175e85f009b904005180a8311105c041931b504004298a232d3d1c84160535029bc4050137a0d0c989239b70400440d28bb51eec0f7a1136088190cf40d8e036a223885cba325d44b285fa1130089b10c080c0b074701d901f7c064e1151a1a191a1c8d0f4344219e819ee0cfa033f01a040d200d2b06a301a281a5e0d4b06ab035c81b3c0d3a035a0362c157c0acf458d812311f548a9f062f08a94092c88aa024628acc0b94943904ad0257811d4042a426d026cc133422af450302838523c14c514d40a6f053981001090208ea05bf8257d11ec084f0503026d90a0c262e112c0b6f0aed04004246214c50a6488ca4465a2138109608aa045581e8516360c3607d522258092c8f2e434821a450d24867a067b833e81a6e0d6606c3835fc1aee0acf454f02a7c15cc07da42c882e5914e60b4b4c6aa18d80984051902d6019290e4c8e4f436d036e81bb40dfa071701ca81c16072108b5866c88c3c123142ea8d8e43642660d0cf40cfa03430361c1b5608cb4a3d1c2982462325d0b5c0b5e07dd82e3d3c8a85d60800848c464ba88190cf40d8e036a02c6c448c223842d702d781f4e8b8f46c52540119f4084e035a056a864ba32a844840abe0ad504004298a1ad11ad69320467d033fc14e60d0f034f2130820022e5d28f41e8e49900343d4188856a467d010a4157e0d3a05d7a2f2826e412310a628c97428d028d8146e051c073b83abc1d64077107b501ee81eee07bc07bf81f00123e0491064f885ed0ae2213544010532425e068283d2e1bce0a4b238b90e3086da06dd037280ddc82a20b5887ba0800868606b302329109c15aa0abc2ebe43f68792132e08ab0465262244f3c85d51b1c867a068301a181a940400458d087851196882b020b028283d3480fc41200622506294968298a33ac42f4853c4b988d8e8c88870a82d421c186df24061050c1130465c14c519d6053c46ad21ab90cf40cfa06c7034e80da4217932b7040045cba13791376a1c646b321ad10cf40cfa06c70343c175e84ce040d21058465c10010ad48ad6421482a9840d42c680800a1a450d4a19e819e621b0469d21a7919f40cff0687835ac11948ad642b522a9ce44c1001172e84de44dda2f28098820c434230b97469b8359809bc8bca15ad0b9750ca233cd19ec8cfe433d033dc19fe0686069b8359842660d0b036482329425a2ebe0800a18b433d01a181a6e21330465a1379082c206a08008b9746c702ebd42fe04de44dda133810348416020c88310465c1a7919fe0d6b420920ba0a6521381edf154d172f0b974f2e21790647c2b5941782e5e08008b6a054f8843842c0867a06b3035e81b0e06ce0567a2b59171e8abe02fd0168010348b2e42cb2239c62fc2e5d0d6c0d8e10a602ebd0bf40ad646b3a1ad11ad68cf7067d033fc1ae40d8a034f082e009bc8adf05e305748200217e037f2855e06b3a1ad11ad6a0f2467b833e819fe04ce06b9036280d3c081a505c01379082c0adf15d5053142c6084a5144c1e9a09d0555608008686069b82329084c26ee16d4165a0bf01be404dda133022d410010a648b9742d401e450a0020d50465a23290894210e040d22af8084c20f245fb017e80bf00f8645d7a33c81b1c867a06b302b3d153e21031ee50b974679a33f90cf40cff06b301b2442080baf42fd1c4582fc1aab820022069157c042604558212c0f388c36106d883c917ec05fa07c32811c0b58174a4bb7a0f084dda6f842b5483990cf406890697034dc1a9406ce04750654d18bc141a172e85cc46a7036380a120baf43d8217a82d540bbb4d01116685cba120938b08d1a42fd017e0c6842e5d0d0c8d0f5062219e819f405500679836380d680baf42fc1bf99048080fc0c4490274c4b188085cba1a191a1e867a067d036380d680ad642fd017e05d7c14003c8c22bc24b42da904b438fd0e4286da06dd038b81bdc14b91e5d0401448d26ff8119c8466445b8117025c4104a0802891a4dff05230119c84664f4f093f86d9a1b710db40dba071f8395ca4b438fd04a410050aac098f10400ada82c5016f85c7c18894084311a0c449033188d207f0c991cac1035115a060d830783c1a188a16d4058c0dd48b8f877b03bf84050655a0b9886224623217c8cc74217c209438b90e3086da06dd038fc0e4c0e57031123119192c864a466591488200a38b90e30920a240505cc4326231e818f6464a11ce206a080089bb426f22668130c206a0c44a044188d067a0d430a2f0a65064c42e2080fc0c448c464c4021c991c9c86da06db838b80e540e2707150525831100b3b46678b7a901f8188931008726436d038b80e5440fa334c32fa0a3214ca11f4143216fe2d2a183e060e3c1b0c1e060d9e0d84cb04f488ad05439239e70e217ae2ebe172e8c974330818a4f23c2e5d192e8d37469da19e80cfc0d8e036a03698195c8c8f4647218a418e42ebe0c3427ce2b6614c6191c8c8f4315202085d7a1b2119f40dab06378cae85d7a32b90d908cfa1b570b9746c3a79586c5427ac26841001172e8c974fb207fc917560624062581d281d9c05ce02e8871bd3cd006d04368a1b4909bc89bb433d033dc19f40cf303480341c1a5e0d7b068781ab81b141efa4f7e816d816d4081a422601098463410010918853145cba325d3f8e88170234011a811ac08070fdaa1b410da28da6433d033dc0cfc0d8e036a036c81a5e0d4b06bd834ec1ad404de44dda7ed80b308b2f45e502dac175e898b4657217c017be05ee0283215a914cc0b8a19b70400424627ecd110c0887040307ed50da48cfa3c89053145cba2ebd130e0a47029e214a80a50134218ae663e191e8c573e4d0b974fa387ea90cf40d370368026ed191c8bdf3ddd0c97467981a401b1c06d40fc087e84191e9f6637b1040045cba1b450da48da6467b833e80cfc0d0706bd8343c1b140d3b02e42137913769f87040d21338084c1ed905d7a315c179405994e5508c682002325d105e041902cca18a8896410010918853145cba325d0b6c0b6b024b232b914ac1f664368a1b491b4c8cf7067d019f81aac06ae069d814f109bc89bb4523a261c130c1e5e175f0c8e46371eee8298a325d1dfc1956469ba1a711a748d3b433d033dc19f4067e036a035580d5c0d8a06d303239191e862a062d1f078246214c50b6c0b6b0e358125928a88a563c6b04004246214c5172e8c9742a482a5c0f9c080a05cf07c990da086d14369236990cf40cf7067d019f80d2006d40697835ec0d5c0d3b026f2262d18b4059842cb212880a080b6b3db70531464ba3239191e862a062d07c4c131604de469ba1a711a74867a067b833e80da80d56035703628f83c14c5192e8d2e4697a1a610cf40cf7067d01b501ab606c406ab832b919b4066c029e217210b6c291e179404c402b4a10a440d41001105e04190b3104004246214c50b908b2f42cb21060131688e602820125912bc14f20918853145cba325d191e9eb6462b818a818b405b605d7a36390d90867a067d01aa81ab4069206d59971824b265b865741231172e8b6a0f5b21b410da28da646d3a6f750cf40cf7033f033fc0b140cf3034801ad81b1c068a06b9035ec1a760d1f0ccc02b7c175e84de44c38315c17940bc602620166515dc84a108e90b97464ba3239191e8c57031502ebd1b1c86c8433d033e81b0e0dab095d85c8864ba34dd1a76867a033f01b501b4c0cae46370c8e858d8faa844d822d8209414c9132e099a03d0a14b07b3c1ca91cae86da06dd01ba80db81a0a0844906c821498d8858d1db586ed247d00ddc8dde46dd036fc0e300e5a3cdd1a520815079ed22d68dda46ef21b681b7e0e3f072d1496829926948151e902a038221c190db406de039501c88a4b42da8162e2e5a1634697e2054525a1be40dfa321f059642cc216d823a42e5d1a6e8d3b433d019f81b1c0da60e378baf8647a77d026f4133840d42f782b4c2e5d1eee0f7f0a7aa35690d5c867a067d036381a7406d205d7a26ed17be323a09188b97464ba16b816bc0fbb03f101721175e9be51b0f0d0f118d1c440b990f8e03e501f383b7a1f46160e78c616d678d609188531434801a84092c8529045709eb864ba1b501b640cdb195d091a42e202bcd15ec84a90b790cfa0cf9153b1a37040045cba1528152e0f6a07c71130861b04fa848d22bcd15ec84a93c3b094f3261194a32ad064c42e2019982de410050b988a9b03e8077a9327698af1c3714692973045012ad064c422802ddc3c0c32fa0b98864c430c830bcc9f42178587c277d3914311a326e1dfa46db837cc0df86fea0da4323e09188c9744958247c193e779a10dc206a0a64864c470501c80151e8672187f119b1a770e4646df86e68298a25c8ef6c2fd80a6284fe058d010e0eef410050b98854c054d8af68a7aa356d1abe8cf7067f836180d8c0b72172d040045cba4c800ad48ad642a50774d12f6041905e507184e3441001172e9dbe426f27725105c069c45cf833dc0d622aaa0a6284fe058d010e009bc9320069d215a915ac8cfa06879c68858d1dbc858d1a58821c014c517ec04fe31b50b1b06178620822819128990015a938d02b5a0a6487700ec9a2a181eb407a9430801ea01e9c1d9c07af03aac1eae100f43952395d0db40dba06f581b700e301a0c29730401448d2222c111c093e03a60277d201e91941bef0f5a0ec7875f81ee6763a3afc1f1a1ebc1d7b0f55053248b5868302f1a84e6437b237b9397c8db706dd01bf01c1604ee427c0a8f87a703d780f500eab0739074a839ba75d21bd60dbe0d0604e687ab81ea5123485324326274c43a968a7a0525014903aa29a0c421d036cd1b6c86dc46dda63bd0db40db706dd01b781bd60dea038081bb81cae0dff04e3a24fd197c8a07066f8583911fc287a0c98978d4273237ad0db4072a206905cc4e9da1b681b660e2e039506830177694b9437b237b9397c8db706dd01cb80e42645a1bd60df7071f8139909dc9c720d06213a10db88dba0df505cc44c702eed1c5c86da071f82c6c623414c90b988bb30e77213181eae07a943080740514940b730e8e21b681c7e73720802891a46d9837681be40e2e02092683022d614b94bc6a1bd91bde861806db81b7809d006fc03970375c2aaa866a495ca1140166c093f423f04888200a193139ec04124d06026a82f1a92294617037ad232832fa0c988db3436e21b681b740e3f072b8408061fc14c90c989cdd0e6223d5c0f528db706db0376c1be606fc072b0734d14940cbe461706830bc6c18403d4c30bc61fc1a190d10867a033f01a401b1614700b9515011c7f0401448d214c909e084ee444f8114009d08412449fa1860134c08ba029706fd061fc17310dec072004e3a2f9861fc2ac8579c37ad0dec86da06db837c80df804e809dd0610058f8c468246214c5119688c744fd9c1e85cba325d0c080c0b15d70449092d1ca80919048c4250844c8257015f822d4343c1b144c621234893f445d1c7e833d033e80d200d8a05cb2172916de413a0a649c93436d037dc1c7e04f045430c3f848d214c91bb4072a049fa403c0a480c3f4278252e83904213840d41231172c85ca44a384c5508988690433d0d0685cb271ac2e5424690a6485cc46d9837681bf40e2e049fa51d81776852e030c09f786f5837dc320c271e172e8c97431203128323416d816d66eb615cc2e5a08009a5f046527130465c2e5916d6189e195d0aaa4687233dc358c16d8827433cd0cf8867a067d01a48a2ec10013896868e468f233e80cfc0d0f06b5023291196856a456b22138e1542419090494624687a33e80d68710a0aa02b5a38702eee3880056a4e178ad686b321ad10cf40cfa034803628e02c117809ac27de1c5c8718436d036e81c7e0e570807862184fba117820941001120c8482420c010a040d420b840d4251c5cb424690a64864c4547a64dc0a5c0cbe449fa2ddc0c6219aa095c116a0a6485cc432621838183e0bbb471721c610db40dba03820395c201e116c197d05cc4310a1881201e8600327b0c360c43091a429923768321c701237bc2e5a08028db306f9037e8082489cf2ec3091a4299212e812ee24fe09d0277e08008b1734e5041c13b71bdf0803096719cd19a713ef0dfe03800281c287430d84fbc24fd149632fa09d0277a0a58143a0a62852105b78225c4a54361d3772867a1b1d0b16055d856a85550569834f233fc6b5c10b04d7450a02e541b4137841b4a191c8c8f4637018a8657424592a7040f2201e40fa0b7c0560168f05cc432623038181e188220fc41e20802887a2abb1bbb191d05314465a231d0a7009fb06472116933201b420cf40cfa06c502e590b948b6f05b71bad8645a289c31841001172e8d8746c5219e819f40cf3035a1a75864ba3ffc19ae30ae15cc2b5a09188c97434801b508d841231119688ca444b012b824b468311b668db6436e21b681b6e0dba0382038fc1bf606ee072b845ac201e0c360cd90c3f8200212310a628b97464ba3ffc36b61ab4420601d38101c0ba60d47a6a8c1b0e86c446c52362d0cf40cf7067d019f81a14069006bb035f81b3406d4036c01a380d101b0d0da7a28ac120c84824a09223cc0a6c09fb024b22dbc112c08df0463a164408b48aba0567a15a9168e8c6f0643032b918560cc742b911f3820022e5d08100409020506a8c35541a6e05d7a69b117dc0a9f15ad04004246214c5172e8c9747ff86ad10818097b04bf01d380808080e05cf82e9835461a8f46c3a1b111b148d8b433d033dc19f4067e06850345c0d2006b606bb035f81b3406d406d901a281a960d7206bd81b300db006d2034406b69361a1b1245b502dbc16dc0591024b232b9357e0a5606378336d159e8b4a455d012b00c2c89fb11951aeb0d7aa2a7c159405913609048c4298a16f816fe0496444b0232d118e89fb08b5048c4298a325d168e85a4431d031bc190c08fb4256032b9119488c7429b02b9c663c325d1ffe0acf455d02b7c0ae88c1743300198814163b7e09188531429c0289c0c880c8a0465a2329112c0474024b22dfc095805a645a522b280b32164609188531464ba2b59153e05910d5f86b150a700a6b0465a2329112c0ae7024b22dfc09580b4a46378321c198e32ba192e8c8e4647a31bc195c8c561dbf048c464ba2dbc16dc0ae6097601259195c88c74256031bc5a541001172e9a99440b86a8c34dc1aaa05d7a2fb80abc15aa192e8d8e4364219e819f40d8706d59a9c864ba35990d68867a067d01b501b140b9642e522db8896468f0351a840045cba15240a940acf435a233e81b140b96497605ca8298a2e5d34f285380d2982ebd17dc1a8202b522b590aa26a063440325e08008b97455f82f7810348c8e4679a19e836841001172e9a5f0990069b8175e8bee02b522b59157e05511035055005f90ad685cba2ebd17dc055e0639015a91acc86b4433d033e82c5e8d8a05b70b968679a19f10cf40cfa03430361c0d244c6608008b9742a48152825a23c3e0aa068960a648e2e438c21b681b7407040377045ac547c157818e4056a48ce0c8e820022e5d16d40a9f08d322e59152c0adf46c3a19e835b41231192e8d8e4364219e819f40d870349036ac172c85ca45b782db88d842e5d1b0e8d8a433d033e81b1c06d205d7a2fb818e6323a0a628c97467582fc815ac8d66435a235a90cf40cfa033f01b501b140da605cb21729191c8b6e25770cfa0d4d04fe0a6318d210350b97436a2681c6d5c2b7c2ba4100510f6647a08028872021e0412833d033e81a6e06c80cdc0baf8200a14c90b98864c48ad018893398872647272393d0e5286da06db836e81b7e0db306ed01bd01be40dfa072f01bc00e3c0e0b0376045ac331804124cd9021ec106e083604e78122533aa8a7a0334027cd13ec8cbe4613216080bb00ce6450d09af848d214c90c988a8f4c4682978127e8cbe4667895682e621931336a99b74717238bd0e308bcb066581b681b6e0dba0382038ec1bf606ee0cdc8c2684e3a27584f9c45accd9417e8cb5c14c90a32325a0a64864c428c9142848d214c90c988c1f065f22978151e852404eb824fd117c27da31be38fe0b98872a472ba1b681b740e3f038c040b431141b7130f0403e0e4c0e57038d199283150cc7820021231120c8482446f811c0caec14c90a30519a0cf4342a18b4262e17962eee0a5c27de080285324326210b010ac18be427d229783206273e0800848c46c721b210d92867a067d033fc0d0c0692067f02329092c88aa1035197214170d8e433d06ca867b8d4b824b232b9148e0a560a790bca09bd18dd1a6f098709bd040042462325d195c9799036a236b91034867a067f81a181a4e18e01195081a4479049685cba637026f42db8663c31fc5f5c115840d41001172e84be328d0b9744dda26d90bc2262e0a628c5602910cc78298a13f878b414c509fc3b5e10348986136d040045cba25ec136c3b5e186c0b1b0c410dfb46db8e56865f22eed2ac4395e313a2bda106c0489442b841282992186814bc0c3f4547a1c890dbc1c1a163615f2080285324326210b010ac18be44f921868139e8a4a197d040142e6220e81564041245dda1860c5f410e8209433d90cf88cf7067d01ae81adc0ade15fd064c460d830fd0c3453c20b74255a0db40e2e295b09cf13e7052e127f070a436d038b80e54100f295b0e5a46df8dde861fa27bc277430fd183e32fa0b989229427322698a5f414c90c988e2e4717a1c610db40db706dd037dc1bf60e570aaa832f90c345c4e134c2eee0b988db3436e236f90db40dba06df838fc1cae071a0807953986ff01c00140e286e098c104a1154125a0db437ea0db437ae0cf41a423192635e2e28635a119696e509bd16e413770bf3175f14cb080104004219026d9084c232a0c3432fa0cf40d8e175f0401448d2235c11b6092f29830b97426f22f684db436aca3d414c90a3004e648b3a540c6f7c11c84a5429282774100510ac042c13ef0401429921931186c06190274032f9149415554277220d826441b6871744650807c1231123604ae022604648200212311b0e8d8b433d019f819e60690034402069092c844911970b7e0b950c464387236dc39041a210cfc0d8b05bf85ca88ca07268465a23290894552e0cf406d428f50c362a5f0531427f0f07848d214c909600966151f10920d4305cc4326231980c6440861234853244a5812a8547c1931192c864a48bba18c819be0718465f236e872bc14c513f61e420c9898694c3621c990e5086da036f036cc1c5c613e0c949177466f984e8c31a38b90db40de606f581c98bbe4173122ee8e4e4394236dc0dbc0e2706f78139924528be605dda31980bd0185303c91522848d219310b620b660b390def29730e2e436d037ac245289a72ef104004200a14c52f4807b842c605f05108c081b0c0da1b680dd40deb039305d9d09cc9229464b2402c098404ca04d3810b80c500f3a43d8a12290a200a4f0237057c90a42181f040d2405d19ec867c4457033dc19f406a2069f951482250154410d617e3119705314299217311b6606e106fd01c000e220e2e072505d841e7497d74bb7852e5177686f646f7237bd0df0979204d5036dc1b7406de06df81ec51b8e06fc07078382c0e50070c02880293c08a40a8f464b2192913b6862805f381648098417d942370241c2be484304290811502fc0844a02a8821ac08c8841a4687233dc3404100110349017467b22dfc2a2a8cf70d2d14c14a768ab68bea85e0c61fc17312f968e4e4394236dc0dbc071e06f7830990bcc139a192c864a4a9f031980c828c2644d501c7924528db70ded040142e625eb10db40db3037401c001c5c0412447705e40187e975d05dda5e482f5a86de06f7838f82972309a1bae5d2e0b988deb039305d9d09cc92294325217d080e410052f1a1784440d823b82f205d7a0d1095c2433f033a81abc14f20a628cf3433e219e819f40d5a06d595ad826a031ec287438fd0e4295742ea30610061fa38fd0e4286da06dd036cc1c5c0dee2973175e439021c851b6e0dba06f3837b81c9e04e6464b23198264c1840277417311c5c8e2f436d036dc0e4c0e4b0325217c8320c31980c1c0c964ab08c3f86e3037981bee04522b6f0e3b071f81c98187e8c9646330c268200a27d910b627ce1636188a0b988c6602ad0306c0bcc060e064b239391b6e06e006e38229c211438fd0e4286da06dd01ba01bac0480091516a40ba3a1d30aae414c90b98864c4b9823038181e0e8f05d9032cc2a44064a4b9c830fd0a003cbe1c7e8721436d036e81c940dd60ab4864185030a0b833d0d5a8200a24692ae08442044581118111c07310733839dc0e7c0744074703a5c081c081f024c024d82e161712096c024592a5c118f439321b680dd012021034867a19e70a5e13ed0e2e4717a1b681b6e06ea03748120048b419312d541701471721b680e4c0c964325218c818f432fa0a64950e0a9f21c991c9c8e4f439421b681b6e0dba036f01bd01bf40dfe038001c441cbc06fc03810383c1c4e0e2a0705837bc140e05920b71a140039b4343d19f434ea0a62864c44b9057240e80858c0ae3214c50a648c9743262171019ac0caf052d831e816f40a8f4287214800a4c90274b56039a909fc16ae061fa27d819cc860a0307039bd16f6058e055b016a00870059c431405ad028f40cae42e522db8198e86c4467b86d8836a253a90cf4044a03430552c46541868185c26ba0b9884d4297f072a472ba1b681b740726038c153e8200a24690a6485cc425b029f80a840a8b04b9825d82b4c888b0223022381cee0744074703a3c1d2e074c02070207c2ba80e6a4af504b602a1c165b4393239390e5086da06db81b780de80dfa06ff01c000e22072a06f38389c1bde04e64914a59b909a80bbb4633017a0140e15c8050f231e8b1bc14c50b98864c4739a597519ac0caf0b07030fd0c4489f602f3016241cde84c944fd81840b14c59442c8430fe0b988c9643252463d18cc072a45dda1b680be80deb2453064c4393239390e5086da06db81b780e540de7037e037bc197c84e64aaa83068264c173122ee8726439421b680dbc06f406f7848a517cc0c3609b1064c4a9f21c991c9c86da06db81ca80df8571a172e8d7606c701644175e855e2261053142e20463d0e4c8e4e439421b681b6e06de037401bd01bf40711072f0379c1c1e0e270715037bc16f404e64914a13081ce485100b0704d74b0641868185c13620a6285cc464ba30fd13ec05e60737a136109928ab605278544d16f6048002c9016a00914859c4237018a02be48a6f029101729195c91a21b0f05314507a35291a96867a067b81b501ab656b60b98864c4717238bd0e3086da06db836e81bd6072606f5037ec1cae1229464b219290be80632065f231e819be09f609b109b20ae7238b90db40de606fb95c48ad6239391b6e0de7037e15c4858d94968483816482cf432f92aaa1cda2b6e1cda156417a60a628c97434321a210cf4067e036a0357828f40cae4294053c82e62276d13be85e609910d37469d219e819f406d40357051e829e43259231e8c66039521b682a641cda0b98864c4aae0548822d68dda4377237790db40dba06df838fc0e300e5a08c7a3038181e30fe1ffe0fd703a483df81f9c15220ac6055c12af845ae08028532432622a380cec0cef065f21ca91cae8e5a436d036e81b7e06ea036e03778a6a41bb91bbc8dba06df81c60a83c38b924d686da245d06da06dd038b81c9e54fa256a53261ffe0fb74301078a87ff81d450c041d9a12348916448ba23fc11fc0476097a893f86dd07188aa60e4f829921464145e3c7e10e6104a0b98864c46270548864b414000a023c1e108c206a2aa414ca0e14917929b90c1f052509df8437812092852232a17e6540a1b741c860800848c4457022ac10348cf3433e219e819f4068603490232d112c125a0b98864a4a920c96867b834a84a54426061fc1005122e89164475823fc209445dc311437981bee04c813b7058e0c4505cc4395239590db40db7039301ba40c948c9642402319818f62eee080287264394a1b681b7e0db306ed01bb022d653520802891a446b811b0245411f04afc27384f3c1931187e8c1f065f218f0673438fd0e4286da06dd01ca81c9e463e0b523b5a1cb4463e188c8622460d908e836f072885f78baf836d0e5e82002361d1b16867a033f033cc0d1004644465211280864206a09188531464ba28d8146e14f2197c8c6705b9866a82c7053802e642c7ca44c10010da88dab433d033e80d0c067c02322232d1156532a0adc8adb4557815845ddc10050e148e17436d01b781b660dda06eb84ae4977410010d208692433d033e80d0c067c0465210c810d4206a262412d80200a4b8097744604200c1ca80e42409e0b1c527e1c4e0e2a258904e644c70bbb85e78bbb8246252bc64bc36dc37e448a528ec139a0800881a422b01130463c2258465c5280390c2918663c2ab820942dac0b6c4b9a0e148e16436d036e80e540721292d08bb0825070a470b21b681b74072a0390903e86dd0dee893721b681c3c072a081f21c851b740dee070b149486232423431141731245284e64a442520017cc0ada42f40bbb8299225dc089c233a155615ba0802922942732520015b48b0f42108216c209410050b98856102b102eed131e104a0a628c97433a033a8657410050b98898e026302eed1354104a0d0c8688433d019f80da80d8b0a118b968200a21f810ee104a0c988c9648e38450461fc1001119688ca44158212c40d41a181a345076172e8fff035a036580ad48acf42f00bf785cba325d0ba005d1195d040045cba3ffc0a900549054b82eb81cf4073e03ad03adc1dd407b607c781f281f2c0f9a43e703e781014080f05cf01748a06c50b8172c8d8a46c5a33e80cfc068e0344014c50a2804fe283b0531428a013f82850931548c8068e824622419090484a204ad049682462325d0b8205c0024b216e0657424192824120a1b6686dc46df21b681b740dbf071f8395c0e3440fa091888ca4465a12b00942125a0a628c97424084b84280486740675032b90da8867a06b30acf898604f9d159e8d66435a219e819f40690068783628172c93f40b950bfe02fe0bbb8200a14c50b989325098aa104909fc0dbe4787a36fc17f60600038d0bbb8200a4e1c273213250209236cd1b6c86dc46df21b681b6e0dba06df81b881bbe0e3f037901bb81cae071a08b58403c26ee93cb02e52362919f406b4159f053145bd84eb5278a8440027f0f0f848d214c916b40b5702b60242c121c07d147c5a2df816fe103e429f015042704048c464ba1a400da804964657216d80c54466a2330165a0a6285324220a2b3d0a020d66435a219e819f40690068783628172c931544fd84bb01e768f2643e222c6c818c21fc1e1e8acf46b321ad11ad491be033d033e80cfc0f8b436a036281b4c137445cb217290b584dce0a648a2f028c83c3d25a21f460cf4068606c38232911968b96422a011200b68096b04ab093f89ba03e2d237c2b3e164c4dca25841f46080293250209236cd1b6c86dc46df21b681b6e0dba06df81ba80e4c06f203770395c0e34116b08078463c26b81f460b1c40fa0918891a4298a14c9159e92d106b32359d0d68867a067b833e80d20069906a3035381afc06d40345034bc1a960d0f06c502e590b948b7b098aa27ec0a680536029c03ced133c098a09980122508ec093f44ab814b8092c896b44a381150463c325d08f0105503d9214250a1885024336032b90b70066125a50531443d83c3d159e84fe06b321ad10cf40cfa03480343c1b140b96498a85ca86df2406098941231119492fb11970db3436e21b681b740726072b918f8246214c508740f0f4567a13f81acc86b4433d033e80d200d0f06c50232911968b9642e5212b8128e125a0e3092b546dd01bb88b5c10051bb486ee436d036e80dd406dc048ba23b820942dfc16fc048c464ba2dbc16dc049646572349d19fe36ba113424fe12e414c625b00916495ca11f81bb49152036d01c988c7c1ba90dd886da06df81ca80e52463e11d4283e08700acf46b321ad11ad4867a067d019f80da80d8a06d302e592584172a0c9885c422e70531464ba28a823428bf60647219840cd832ba0cc22dca12348916448ba11f88a5c100512348e2e438c21c690db40dba06df81ba80ddc0dbe048b2245d08ec08ee049fa11f8209414c5237c0acf4218848682538129244b91260829922a2c22d68dda4377210e00db40dba0787a1c60937410050a6485cc421c03c3d0a02126b093721b681b660dda03950104924980401448d214c90c988916448ba20fc11d604e6449fa1bd91bdc896606db836e80e040e0b039082a3d188c90270334052682e6237ac1c7e491a08028e2e438d21b681b7e06ea06f5836f8122e84e6441f8412892ba38b90e3086da06dd01bb822d6122e021c0f0f829921731244e04380787a14042202122e436d0376824808dd646eba36e80dbc072106f7831190c44922942732179817cc2eee0802891a448b2245d08fc042e0237024fd245290b306f7237bd0fa28dba036f01c840e5011670c4504014375037ac122c842e0299214044e5c14c90b988a8b08b5a3769087006da0787a37ac1c7e04e644e5a46a8623414c512e4485e09e414f2192e8fff058d81f1116d411a645cb21b1119ee0d7b0366016590cc0305e0db40dba037501c280ddc0adb48b58217848b410051c5c8718438d21b681b740dbf037501c280ddc0dbe02b72104922d647420db438fe0b7c11c8481d85ca8298a325d0ce80cea0675832b90fa286d446d5219e819ee0d6606bd035fc23ac872946df81bb023b88431159f0916448ba11e008dc05a445c58b2e864b219290c50063602cb22e2c5a3c108048bc38fd0e4286da06dd038b80e540e4f22cf05be15fd0db3436e236f90db40dba06df81c981cae071a22cf048c464ba35990d68867a067d01a400da80d8a08d702e590b9485b605b5812590b8432ba0918853144b7025bc24b4179813542eee0b8032ba0a003c9a16d40b9642ba2424c362419e836a414c514540bf605672323d1ad4867e1b4d059645cb235ed19ee1b1219ee35ee19f4362a0db41caa0c6419aa197c863117770cfa1a1f05cc4326232590c9486320633044ec65f445dc61fc17310c988c3f48b3a1864185e45fe10ec043e08250e4e465f22eed1b6e0c67071b85e9836d037688b5c1731192c864a46331143859d216790ccc2dea127e84124377236e836e42978547c24690a64897304bb093f88a5064c8326238b90e3086da06dd038fc0e4c0e57061fa32590c9486322291064c471fa1c850db40dba071701ca81c9e450a1234872a472d21b681b7e06ea06ef113a823b093f83252451c19be32fa0b988c964325218c40be42eee192c913f06658cbe82e6232590c948bcb031e0bbb849fa11d848bc2dbc24b437690ddc86da06dd038fc0e301039188d0c9746bf01b50168e8b7e195d040142e62193110b408ff023f010b822260622471fa1c850db40dba070f038ac1c5c071c070b02c3d213e8ada43380155817d62eee12348532432621864186c0cbe460f031191c7e8722436d01b781bb40e060383024fd0a600a4b151f05324395239591cae8e5a436d036dc1b740dbf0375037ac1c7e06f2070f81c580e300dde0869831190c408ce70679029fc0fa28b1a0200a14c5186c0f3b486a211e011fe042e03d92272c0a24063a0527816a41e1e8b4b44cb01b050a188cff0d5310c512350532484b8188919ce0cee0679029fc0fa28b1a218f0cf706bd8b2e825a0b87848d2427c122c848845a7011b82166093f44ab822ec12d68b7b02e52361d0cf40d1706bf01691168e863a11f7048c464ba128008ec0f4f47c5a31680b308d7a46bda19e819ee0690036a01b10092c85ca45cb2170816d632ba080285c4042d011f810bc0b87161f067a1b0f060e177705cc461782eed0c1c3c9a19ee35ca0cf41a1a11968d72467b8d0e86178bbb82e62193118360c1e20430401448d21ca91cb486da06df837281bbc046644672216882cc10051c8c904d46df821680dcc119a0802891a471fa1c851c8c86da06dd036fc1b660dda06eb01b98830410051234872a472ba39690db40dba06df837280dd406dc06ef01199119c8412441d82268091084b2127f08b602442129849fc2c582c04123112348478047f024fd094005a445bf8496848d238fd0e428e46436d036e81b7e0dda06eb01b9809108466446721298116c24fe188c90390c4508fe127f0d87433d0d738617817310c988bbb460d0186465f41864183c32fa0b988c464311218380c302eee0a6289fa203f05cc45ff82fe85ddc17310c988c46431121838183e0bbb46170cbe8298a293c132c279e080285cc426302638801c36fc38d41001091887b607bb02069092c867c467d069282992193119dc0678197d040142e621399139684c604c701348134c0bbb420921c691b7e36fa

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 18297 22392 == neg 8 ||| pos 22 ||| neg 36 ||| neg 43 ||| neg 48 ||| neg 76 ||| pos 90 ||| neg 103 ||| pos 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| pos 22 ||| neg 36 ||| neg 43 ||| neg 48 ||| neg 76 ||| pos 90 ||| neg 103 ||| pos 107) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 18297 22392 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [5, 3, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [15, 3, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 3, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 1 [17, 27, 3] (by decide))), (sz.lift (by decide) (m.upC 19 1 [17, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [23, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 39, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 34] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 47 (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 2 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 29 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), (sz.lift (by decide) (m.bitC 42 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 3 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 4 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 41 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩, ⟨(sz.holeEC 6 (by decide)), ⟨(sz.holeEC 7 (by decide)), (sz.holeEC 9 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.holeEC 10 (by decide)), (sz.holeEC 11 (by decide))⟩, ⟨(sz.holeEC 13 (by decide)), ⟨(sz.holeEC 14 (by decide)), (sz.holeEC 19 (by decide))⟩⟩⟩, ⟨⟨(sz.scStep1C 6 (by decide)), ⟨(sz.scStep1C 7 (by decide)), (sz.scPropC 7 0 (by decide))⟩⟩, ⟨(sz.scPropC 8 0 (by decide)), ⟨(sz.scPropC 9 0 (by decide)), (sz.scIncC 9 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 10 1 (by decide)), ⟨(sz.scPropC 10 1 (by decide)), (sz.scIncC 11 2 (by decide))⟩⟩, ⟨(sz.scPropC 12 2 (by decide)), ⟨(sz.scIncC 13 3 (by decide)), (sz.scIncC 14 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 15 4 (by decide)), ⟨(sz.scPropC 16 4 (by decide)), (sz.scPropC 17 4 (by decide))⟩⟩, ⟨(sz.scPropC 18 4 (by decide)), ⟨(sz.scCapC 19 (by decide)), extraU0⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| pos 22 ||| neg 36 ||| neg 43 ||| neg 48 ||| neg 76 ||| pos 90 ||| neg 103 ||| pos 107)) (b8 : f 8 = true) (b22 : f 22 = false) (b36 : f 36 = true) (b43 : f 43 = true) (b48 : f 48 = true) (b76 : f 76 = true) (b90 : f 90 = false) (b103 : f 103 = true) (b107 : f 107 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 44, 73, 87, 97, 153, 180, 207, 214] := by
    by_contra hno
    have : (neg 8 ||| pos 22 ||| neg 36 ||| neg 43 ||| neg 48 ||| neg 76 ||| pos 90 ||| neg 103 ||| pos 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 73/2=36 by decide, show 73%2=1 by decide] at ek; simp [b36] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 180/2=90 by decide, show 180%2=0 by decide] at ek; simp [b90] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 214/2=107 by decide, show 214%2=0 by decide] at ek; simp [b107] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := C5Leaf.last (CertH5.Sinz.extAssign p w) (C5Leaf.link m sz extraU0 extraU1)
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b36 : CertH5.Sinz.extAssign p w 36 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b90 : CertH5.Sinz.extAssign p w 90 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (25, false, false) (by decide)).mp ⟨i, (coord (q i) 25 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b22 b36 b43 b48 b76 b90 b103 b107
