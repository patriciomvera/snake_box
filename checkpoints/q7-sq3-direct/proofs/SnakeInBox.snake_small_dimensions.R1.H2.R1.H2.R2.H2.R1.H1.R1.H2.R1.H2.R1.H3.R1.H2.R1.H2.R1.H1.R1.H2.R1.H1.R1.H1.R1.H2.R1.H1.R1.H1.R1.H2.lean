import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 2348867587))) (.fork (leaf 4496351235) (.fork (leaf 1275158531) (leaf 4496384003))))) (.fork (.fork (.fork (leaf 2348965891) (leaf 4496449539)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9866092675)))) (.fork (.fork (leaf 13087318147) (.fork (leaf 9329238147) (leaf 9866109059))) (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 10939883651)))))) (.fork (.fork (.fork (.fork (leaf 13087367299) (leaf 10939949187)) (.fork (leaf 13087432835) (.fork (leaf 955748349207967563039883952259) (leaf 1089541)))) (.fork (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 20341569134595))) (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20341837570051))))) (.fork (.fork (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379))) (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 77524764762243)))) (.fork (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971))) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547)))) (.fork (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 21441483431939))) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267))))) (.fork (.fork (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 78624276406403))) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131)))) (.fork (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811))) (.fork (leaf 1122313) (.fork (leaf 22541129293831) (leaf 22541129293829)))))) (.fork (.fork (.fork (.fork (leaf 79791760605869319544422404) (leaf 84122371432583)) (.fork (leaf 92918464454791) (.fork (leaf 110510650499207) (leaf 92919001325703)))) (.fork (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 84122371432581))) (.fork (leaf 92918464454789) (.fork (leaf 110510650499205) (leaf 92919001325701))))) (.fork (.fork (.fork (leaf 110511187370117) (.fork (leaf 110512261111941) (leaf 92919001391241))) (.fork (leaf 110511187435657) (.fork (leaf 110512261177481) (leaf 110512261243017)))) (.fork (.fork (leaf 118480929112868742923075716) (.fork (leaf 118482109704489460334379140) (leaf 118482109776547054372307076))) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 23641312026627) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003)))) (.fork (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 24740152582149))) (.fork (leaf 24740957921293) (.fork (leaf 24740957888517) (leaf 81000834017453136196747268))))) (.fork (.fork (.fork (leaf 112711552868493) (leaf 112711552835717)) (.fork (leaf 112711552966797) (.fork (leaf 119690002524450360552145028) (leaf 1171471)))) (.fork (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 43431850270727))) (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863553039)))))) (.fork (.fork (.fork (.fork (leaf 43433863536647) (leaf 43433863667727)) (.fork (leaf 120295719821861886777966726) (.fork (leaf 1187857) (leaf 9346855575561)))) (.fork (.fork (leaf 44531361898509) (.fork (leaf 82208726765350394861289480) (leaf 82209907356971112272592904))) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752))))) (.fork (.fork (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499))) (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731)))) (.fork (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643))) (.fork (leaf 1220629) (.fork (leaf 46731190509573) (leaf 46732801187861))))))) (.fork (.fork (.fork (.fork (.fork (leaf 46732801122309) (leaf 83417800140907063963435012)) (.fork (leaf 83418980732527781374738436) (.fork (leaf 83418980840616371656237074) (leaf 83418980840614172431630340)))) (.fork (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317))) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053))))) (.fork (.fork (.fork (leaf 117108525670533) (.fork (leaf 117110136348821) (leaf 117110136283269))) (.fork (leaf 122108149311589196837830788) (.fork (leaf 122109329903209914249134212) (leaf 122109330011298504329281668)))) (.fork (.fork (leaf 1237015) (.fork (leaf 47830836371463) (leaf 47832447049751))) (.fork (leaf 47832446984199) (.fork (leaf 84022336846697872777953286) (leaf 84023517546408279848181778)))))) (.fork (.fork (.fork (.fork (leaf 84023517546404981246148614) (leaf 87421443301511)) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823)))) (.fork (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 100615985488007))) (.fork (leaf 118208171532423) (.fork (leaf 118209782210711) (leaf 122713866717090412655427718))))) (.fork (.fork (.fork (leaf 84122774184073) (.fork (leaf 88520954929289) (leaf 101715094462601))) (.fork (leaf 88520954912905) (.fork (leaf 101715094446217) (leaf 119307280490633)))) (.fork (.fork (leaf 123318403422882320981606548) (.fork (leaf 26) (leaf 154))) (.fork (leaf 2080612379) (.fork (leaf 3959660571) (leaf 2080595987))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1812094987) (leaf 6107389979)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 12550643867)))) (.fork (.fork (leaf 14698127515) (.fork (leaf 12550660251) (leaf 10403078283))) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467))))) (.fork (.fork (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 51129237069845)))) (.fork (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 51131384569883))) (.fork (leaf 85837127663781805736230924) (.fork (leaf 88521223397525) (leaf 88521223397517)))))) (.fork (.fork (.fork (.fork (leaf 121506840682651) (leaf 86322065875085)) (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 103914386186381)))) (.fork (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700))) (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 34636696870935))))) (.fork (.fork (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 52231030431771))) (.fork (leaf 86441664369572614550765582) (.fork (leaf 88521357615255) (leaf 122606352326811)))) (.fork (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311))) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1318945) (leaf 53330676293649)) (.fork (leaf 106113677910169) (.fork (leaf 106113677893785) (leaf 106113677861009)))) (.fork (.fork (leaf 125736550106432867944038544) (.fork (leaf 1335331) (leaf 54428308889603))) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 124805644050563))))) (.fork (.fork (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659))) (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493)))) (.fork (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389))) (.fork (leaf 55528088969221) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813)))))) (.fork (.fork (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 125905692565637)))) (.fork (.fork (leaf 126943852662114104741478532) (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636))) (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655))))) (.fork (.fork (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895))) (.fork (leaf 56627600613383) (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)))) (.fork (.fork (leaf 127005338443943) (.fork (leaf 100617059360903) (leaf 127005875364007))) (.fork (leaf 127005875298439) (.fork (leaf 127548389367904913555996806) (leaf 127550160255335989672951942)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127550160291364786691915910) (leaf 127550160291368085226799238)) (.fork (leaf 1384489) (.fork (leaf 57727112241189) (leaf 89462576903014139050622984)))) (.fork (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))) (.fork (leaf 128104984289417) (.fork (leaf 128154696997159993552978084) (leaf 90068884532266470469812234))))) (.fork (.fork (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786))) (.fork (leaf 1417261) (.fork (leaf 33538124898341) (leaf 24741897609229)))) (.fork (.fork (leaf 33538124898317) (.fork (leaf 33538124849165) (leaf 59926403915789))) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)))))) (.fork (.fork (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)) (.fork (leaf 103915460059277) (.fork (leaf 130304812884139) (leaf 129361999467265690067828876)))) (.fork (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372))) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 34637770743847))))) (.fork (.fork (.fork (leaf 25841409253391) (.fork (leaf 34637770743823) (leaf 61027123585067))) (.fork (leaf 34637770711055) (.fork (leaf 61026049777679) (leaf 91276186993368266130636814)))) (.fork (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870))) (.fork (leaf 91277957943850287122137102) (.fork (leaf 131403384971431) (leaf 131404458746027))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131403384971407) (leaf 131403384938639)) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307114532419996565646)))) (.fork (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 35737416622121))) (.fork (leaf 35737416622097) (.fork (leaf 35737416605737) (leaf 35737416605713))))) (.fork (.fork (.fork (leaf 35737416572945) (.fork (leaf 106114751783085) (leaf 132504104607919))) (.fork (leaf 132504104607917) (.fork (leaf 132504104607913) (leaf 132504104607889)))) (.fork (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242))) (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 33538661834789)))))) (.fork (.fork (.fork (.fork (leaf 64325524299827) (leaf 64324987412517)) (.fork (leaf 33538661720085) (.fork (leaf 64325524299813) (leaf 93089501971846011145191444)))) (.fork (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))) (.fork (leaf 93091568025198314593222676) (.fork (leaf 103915996995733) (leaf 134702859460757))))) (.fork (.fork (.fork (leaf 134702322458773) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156))) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195878797998850196)))) (.fork (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 34638307680295))) (.fork (leaf 65425170161715) (.fork (leaf 65424633258023) (leaf 65425170161703)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65424633159703) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)))) (.fork (.fork (leaf 93696104730989123407757334) (.fork (leaf 135802505322675) (leaf 135801968418967))) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414))))) (.fork (.fork (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)) (.fork (leaf 132386453901670706190794902) (.fork (leaf 1515577) (leaf 35737953558569)))) (.fork (.fork (leaf 35737953542185) (.fork (leaf 66524816023605) (leaf 66524816023593))) (.fork (leaf 106115288719541) (.fork (leaf 106115288719513) (leaf 136902151184567)))))) (.fork (.fork (.fork (.fork (leaf 106115288703145) (leaf 106115288703129)) (.fork (leaf 136902151184565) (.fork (leaf 106115288604825) (leaf 136902151184553)))) (.fork (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67624059232283))) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483))))) (.fork (.fork (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979))) (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645)))) (.fork (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093))) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 95509714816837451367415836))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115557138605) (leaf 106115557138589)) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877)))) (.fork (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735))) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087))))) (.fork (.fork (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063))) (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703)))) (.fork (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039))) (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 64)))))) (.fork (.fork (.fork (.fork (leaf 192) (leaf 4362592317)) (.fork (leaf 4362592313) (.fork (leaf 8657575999) (leaf 4362575929)))) (.fork (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137))) (.fork (leaf 8657575993) (.fork (leaf 8657575985) (leaf 8657575969))))) (.fork (.fork (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609))) (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295)))) (.fork (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 12953559201))) (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 12953526433)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17248559289) (leaf 12953460897)) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)))) (.fork (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123))) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 124807791796355))))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 124808731320451) (.fork (leaf 97926681115943860034904130) (leaf 97926090784102505085681668)))) (.fork (.fork (leaf 97926681079912863791333380) (.fork (leaf 117111747322053) (leaf 125907840344261))) (.fork (leaf 112713432342661) (.fork (leaf 117111478853765) (leaf 125908377247941)))))) (.fork (.fork (.fork (.fork (leaf 136617030286623793684693124) (leaf 56630687948871)) (.fork (leaf 56630151012359) (.fork (leaf 56630687883271) (leaf 98531217821732469624815622)))) (.fork (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135))) (.fork (leaf 137221566956385805480247430) (.fork (leaf 137221566992417901034094726) (leaf 110514274869385))))) (.fork (.fork (.fork (leaf 119310502125705) (.fork (leaf 128106595147913) (leaf 119310502109321))) (.fork (leaf 128106595131529) (.fork (leaf 137826103698209809360273604) (leaf 99740291233316286277107722)))) (.fork (.fork (leaf 138430640403999518663131274) (.fork (leaf 130305886871749) (leaf 130306155323589))) (.fork (leaf 130306960662733) (.fork (leaf 130306155323533) (leaf 139035177109791426989342916))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500)) (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109789777520525452) (leaf 139035177109791426989293708)))) (.fork (.fork (leaf 61028197523471) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726))) (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590))))) (.fork (.fork (.fork (leaf 1712209) (.fork (leaf 53331750412305) (leaf 132505178579145))) (.fork (leaf 132505178579089) (.fork (leaf 132505178546321) (leaf 102158438020455122562727954)))) (.fork (.fork (leaf 102158438020456222074355730) (.fork (leaf 140848787191137255437123730) (leaf 140848787191138354948751506))) (.fork (leaf 1744981) (.fork (leaf 51132995624981) (leaf 64327403610133)))))) (.fork (.fork (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908)))) (.fork (.fork (leaf 102762974726248130400518164) (.fork (leaf 134705007206611) (leaf 121510330785941))) (.fork (leaf 134704470319301) (.fork (leaf 134705007239381) (leaf 121510599237781))))) (.fork (.fork (.fork (leaf 134704470204565) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132))) (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896928613806145684)))) (.fork (.fork (leaf 141453323896930263274913940) (.fork (leaf 1761367) (leaf 65426780905495))) (.fork (leaf 103367511432038939215151174) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)) (.fork (leaf 118211661586583) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)))) (.fork (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598))) (.fork (leaf 1777753) (.fork (leaf 53332287348821) (leaf 66526963769431))))) (.fork (.fork (.fork (leaf 66526963769429) (leaf 103972048106303450790821912)) (.fork (leaf 119311441764553) (.fork (leaf 136903762043093) (leaf 119311441764505)))) (.fork (.fork (leaf 136903762043081) (.fork (leaf 119311441666201) (leaf 136903762043033))) (.fork (leaf 136903762026697) (.fork (leaf 119311307448473) (leaf 136903762026649)))))) (.fork (.fork (.fork (.fork (leaf 136903761928345) (leaf 142662397308512430458568856)) (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 67626341195803)))) (.fork (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771))) (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 68725987057749))))) (.fork (.fork (.fork (leaf 53332555767837) (.fork (leaf 68725987057693) (leaf 105181121517887267174711324))) (.fork (leaf 139103053717709) (.fork (leaf 121510330736797) (leaf 139103053717661)))) (.fork (.fork (leaf 139103053652125) (.fork (leaf 143871470702081848601378972) (leaf 1826911))) (.fork (leaf 53332690001999) (.fork (leaf 69825498701911) (leaf 53332690001951))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69825498701903) (leaf 53332689936415)) (.fork (leaf 69825498701855) (.fork (leaf 140202699579551) (leaf 144476007398866557538582734)))) (.fork (.fork (leaf 144474900589715786290544798) (.fork (leaf 144476007398866557538517150) (leaf 1843297))) (.fork (leaf 53332690051161) (.fork (leaf 70925010329693) (leaf 70925010280529))))) (.fork (.fork (.fork (leaf 106389051217826615441096736) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648))) (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 98)))) (.fork (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7718346851))) (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7718363235)))))) (.fork (.fork (.fork (.fork (leaf 6913024067) (leaf 7181459523)) (.fork (leaf 7181459491) (.fork (leaf 7718330435) (leaf 7718330403)))) (.fork (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235))) (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 16309346531))))) (.fork (.fork (.fork (leaf 15504007363) (.fork (leaf 15772442819) (leaf 16309313731))) (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954)))) (.fork (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 64328477483107))) (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 59930162520101)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 64328209031205) (leaf 55531981545509)) (.fork (leaf 107598678076773038304034852) (.fork (leaf 128108474425509) (leaf 134706081079523)))) (.fork (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165))) (.fork (leaf 125909316706469) (.fork (leaf 146289027247455171178430628) (leaf 1892455))))) (.fork (.fork (.fork (leaf 61029942616163) (.fork (leaf 65427989127267) (leaf 57731273482311))) (.fork (leaf 57731273482279) (.fork (leaf 61029808365639) (leaf 61029808365607)))) (.fork (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671))) (.fork (leaf 135805324288227) (.fork (leaf 128108608643239) (leaf 135805726941411)))))) (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 131407143526567)) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631)))) (.fork (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 66527500754985))) (.fork (leaf 66527500738601) (.fork (leaf 108807751488355205487820872) (leaf 136905372803303))))) (.fork (.fork (.fork (leaf 132506789404873) (.fork (leaf 132506789404841) (leaf 136904835915977))) (.fork (leaf 128108608430249) (.fork (leaf 136905372803301) (leaf 132506789388489)))) (.fork (.fork (leaf 132506789388457) (.fork (leaf 136904835899593) (leaf 128108474212521))) (.fork (leaf 136905372803273) (.fork (leaf 136905372803241) (leaf 132506789159081))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136904835670185) (leaf 147498100627510491568734376)) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771)))) (.fork (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 138004616012003))) (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683))))) (.fork (.fork (.fork (leaf 1941613) (.fork (leaf 68726792429613) (leaf 110016824881924623630630988))) (.fork (leaf 110016382146554406048989228) (.fork (leaf 139104396091621) (leaf 132507057823949)))) (.fork (.fork (leaf 132507057823917) (.fork (leaf 139104396091597) (leaf 139104396091565))) (.fork (leaf 132507057627309) (.fork (leaf 1957999) (leaf 69826438291535)))))) (.fork (.fork (.fork (.fork (leaf 61029808201775) (leaf 69826438094895)) (.fork (leaf 110621361578709332567834670) (.fork (leaf 140203907735783) (leaf 132507192058031)))) (.fork (.fork (leaf 140203907735727) (.fork (leaf 149311710744885116767158446) (leaf 141303419363565))) (.fork (leaf 132507192107217) (.fork (leaf 141303419363561) (leaf 141303419363537))))) (.fork (.fork (.fork (leaf 141303419347177) (.fork (leaf 132507057856689) (leaf 141303419314385))) (.fork (leaf 132506789224625) (.fork (leaf 149916247450678124873580752) (leaf 149916247450678124873580720)))) (.fork (.fork (leaf 149915694034844014924660912) (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656))) (.fork (leaf 149916247450677025093320880) (.fork (leaf 1990771) (leaf 67627817787491))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67627952005219) (leaf 67627683438675)) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635)))) (.fork (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109))) (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013))))) (.fork (.fork (.fork (leaf 66528306044981) (leaf 66528305913909)) (.fork (leaf 64328208916533) (.fork (leaf 112434676557187077582389300) (leaf 112434676543674628493180980)))) (.fork (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021))) (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869)))))) (.fork (.fork (.fork (.fork (leaf 139104664461525) (leaf 139104664330421)) (.fork (leaf 134705544077493) (.fork (leaf 151125025727869210456785108) (leaf 151125025727869210456785076)))) (.fork (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69827109511271))) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279095))))) (.fork (.fork (.fork (leaf 66528440148023) (.fork (leaf 69826975031351) (leaf 65427854778423))) (.fork (leaf 113038991888536552793096246) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231)))) (.fork (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087))) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310323415))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140204310323383) (leaf 140204310192311)) (.fork (leaf 135805189939383) (.fork (leaf 151729562424653919393988790) (leaf 2039929)))) (.fork (.fork (leaf 66528440393817) (.fork (leaf 66528440295513) (leaf 66528306077785))) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848))))) (.fork (.fork (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775554793) (leaf 136905775554777))) (.fork (leaf 136905641107641) (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064)))) (.fork (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851)))))) (.fork (.fork (.fork (.fork (leaf 8389615675) (leaf 8523833403)) (.fork (leaf 8255266907) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)))) (.fork (.fork (leaf 16980599027) (.fork (leaf 16980599019) (leaf 16980599003))) (.fork (leaf 17114816755) (.fork (leaf 17114816699) (leaf 16846250203))))) (.fork (.fork (.fork (leaf 16846250171) (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938))) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829)))) (.fork (.fork (leaf 68727732019293) (.fork (leaf 68727732019261) (leaf 68727731888189))) (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067245789)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139105067245757) (leaf 139105067180253)) (.fork (leaf 139105067180221) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)))) (.fork (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991))) (.fork (leaf 69827243728959) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430))))) (.fork (.fork (.fork (leaf 140204578889967) (leaf 140204578889951)) (.fork (leaf 140204578889919) (.fork (leaf 140204578824415) (leaf 140204578824383)))) (.fork (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473))) (.fork (leaf 70927023611969) (.fork (leaf 70926889394241) (leaf 70926620958785)))))) (.fork (.fork (.fork (.fork (leaf 141304358969537) (leaf 141304358904001)) (.fork (leaf 141304224751809) (.fork (leaf 141304224686273) (leaf 141303956250817)))) (.fork (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))))) (.fork (.fork (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))) (.fork (leaf 4366867) (.fork (leaf 4227333) (leaf 4243717)))) (.fork (.fork (leaf 4276485) (.fork (leaf 4210951) (leaf 4227337))) (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4292877))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4227349)))) (.fork (.fork (leaf 4243733) (.fork (leaf 4276501) (leaf 4210967))) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))))) (.fork (.fork (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741))) (.fork (leaf 4325661) (.fork (leaf 4210975) (leaf 4260127)))) (.fork (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4276517))) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369)))))) (.fork (.fork (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4309289) (.fork (leaf 4210987) (leaf 4292907)))) (.fork (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757))) (.fork (leaf 4292909) (.fork (leaf 4210991) (leaf 4260143))))) (.fork (.fork (.fork (leaf 4292911) (.fork (leaf 4210995) (leaf 4276531))) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765)))) (.fork (.fork (leaf 4276533) (.fork (leaf 4210999) (leaf 4260151))) (.fork (leaf 4276535) (.fork (leaf 4227389) (leaf 4243773))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292925) (leaf 4211007)) (.fork (leaf 4292927) (.fork (leaf 4227393) (leaf 4260161)))) (.fork (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465))) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4276549))))) (.fork (.fork (.fork (leaf 4260167) (leaf 4211019)) (.fork (leaf 4292939) (.fork (leaf 4211023) (leaf 4260175)))) (.fork (.fork (leaf 4211027) (.fork (leaf 4276563) (leaf 4227413))) (.fork (leaf 4243797) (.fork (leaf 4276565) (leaf 4211031)))))) (.fork (.fork (.fork (.fork (leaf 4260183) (leaf 4227417)) (.fork (leaf 4276569) (.fork (leaf 4227421) (leaf 4243805)))) (.fork (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961))) (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4211043))))) (.fork (.fork (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347))) (.fork (leaf 4358499) (.fork (leaf 4243813) (leaf 4227433)))) (.fork (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4292973))) (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4227445))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243829) (leaf 4276597)) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4227449)))) (.fork (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753))) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))))) (.fork (.fork (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453))) (.fork (leaf 4243837) (.fork (leaf 4292989) (leaf 4325757)))) (.fork (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4292991))) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))))) (.fork (.fork (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727)))) (.fork (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424073))) (.fork (leaf 4456841) (.fork (leaf 4473225) (leaf 4505993))))) (.fork (.fork (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4407695))) (.fork (leaf 4489615) (.fork (leaf 4424085) (leaf 4440469)))) (.fork (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4424089))) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4538777)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779)))) (.fork (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4489629))) (.fork (leaf 4538781) (.fork (leaf 4407711) (leaf 4456863))))) (.fork (.fork (.fork (leaf 4424097) (.fork (leaf 4522401) (leaf 4424101))) (.fork (leaf 4440485) (.fork (leaf 4407719) (leaf 4456871)))) (.fork (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257))) (.fork (leaf 4506025) (.fork (leaf 4407723) (leaf 4440491)))))) (.fork (.fork (.fork (.fork (leaf 4489643) (leaf 4506027)) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645)))) (.fork (.fork (leaf 4555181) (.fork (leaf 4407727) (leaf 4456879))) (.fork (leaf 4489647) (.fork (leaf 4407731) (leaf 4473267))))) (.fork (.fork (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501))) (.fork (leaf 4473269) (.fork (leaf 4555189) (leaf 4407735)))) (.fork (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4424125))) (.fork (leaf 4440509) (.fork (leaf 4407743) (leaf 4456895))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4424133)))) (.fork (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4473287))) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289))))) (.fork (.fork (.fork (leaf 4506057) (.fork (leaf 4407755) (leaf 4489675))) (.fork (leaf 4506059) (.fork (leaf 4424141) (leaf 4440525)))) (.fork (.fork (leaf 4489677) (.fork (leaf 4506061) (leaf 4538829))) (.fork (leaf 4407763) (.fork (leaf 4522451) (leaf 4424149)))))) (.fork (.fork (.fork (.fork (leaf 4440533) (leaf 4473301)) (.fork (leaf 4538837) (.fork (leaf 4407767) (leaf 4456919)))) (.fork (.fork (leaf 4473303) (.fork (leaf 4424153) (leaf 4473305))) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4407775))))) (.fork (.fork (.fork (leaf 4456927) (.fork (leaf 4407779) (leaf 4440547))) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235)))) (.fork (.fork (leaf 4424165) (.fork (leaf 4440549) (leaf 4407783))) (.fork (leaf 4456935) (.fork (leaf 4424169) (leaf 4407791)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456943) (leaf 4424177)) (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097)))) (.fork (.fork (leaf 4424181) (.fork (leaf 4407799) (leaf 4456951))) (.fork (leaf 4473335) (.fork (leaf 4424185) (leaf 4456953))))) (.fork (.fork (.fork (leaf 4473337) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571)))) (.fork (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259))) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4489725)))))) (.fork (.fork (.fork (.fork (leaf 4522493) (leaf 4555261)) (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 1204235)))) (.fork (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040))) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723))))) (.fork (.fork (.fork (leaf 1335435) (.fork (leaf 11274616843) (leaf 11275427880))) (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179)))) (.fork (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260))) (.fork (leaf 12214951990) (.fork (leaf 483339) (leaf 1531915))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1138747) (leaf 1532043)) (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755)))) (.fork (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560))) (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 14362001419))))) (.fork (.fork (.fork (leaf 14362435670) (.fork (leaf 745483) (leaf 1794059))) (.fork (leaf 1138779) (.fork (leaf 1794187) (leaf 876555)))) (.fork (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259))) (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 942091)))))) (.fork (.fork (.fork (.fork (leaf 1990667) (leaf 1138803)) (.fork (leaf 1990795) (.fork (leaf 16643981323) (leaf 16644137080)))) (.fork (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739))) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443))))) (.fork (.fork (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 11543928876))) (.fork (leaf 11677319187) (.fork (leaf 11678146606) (leaf 12080021523)))) (.fork (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526))) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587)))) (.fork (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 14227767315))) (.fork (leaf 14228283476) (.fork (leaf 14362001427) (leaf 14362501206))))) (.fork (.fork (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1204315))) (.fork (leaf 1794195) (.fork (leaf 876563) (leaf 1925139)))) (.fork (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 16107044883))) (.fork (leaf 16107331696) (.fork (leaf 942099) (leaf 1990675)))))) (.fork (.fork (.fork (.fork (leaf 1204339) (leaf 1990803)) (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 10200834072)))) (.fork (.fork (leaf 10939990040) (.fork (leaf 92369177608216) (leaf 94568200896536))) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336))))) (.fork (.fork (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216))) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 116558433779736)))) (.fork (.fork (leaf 117657945423896) (.fork (leaf 10201292824) (leaf 14698086424))) (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 131951596797976))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10201489432) (leaf 16308699160)) (.fork (leaf 136349643374616) (.fork (leaf 11274616867) (leaf 11275624488)))) (.fork (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11678277678))) (.fork (leaf 12080930868) (.fork (leaf 12215148598) (leaf 483363))))) (.fork (.fork (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659)))) (.fork (.fork (leaf 13423108168) (.fork (leaf 14227767331) (leaf 14228414548))) (.fork (leaf 14362001443) (.fork (leaf 14362632278) (leaf 745507)))))) (.fork (.fork (.fork (.fork (leaf 1794083) (leaf 1335387)) (.fork (leaf 1794211) (.fork (leaf 876579) (leaf 1925155)))) (.fork (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 16107044899))) (.fork (leaf 16107462768) (.fork (leaf 942115) (leaf 1990691))))) (.fork (.fork (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 16643981347))) (.fork (leaf 16644333688) (.fork (leaf 94569274638376) (leaf 95668786282536)))) (.fork (.fork (leaf 11274772520) (.fork (leaf 12550733864) (leaf 11274838056))) (.fork (leaf 13087604776) (.fork (leaf 109962437656616) (leaf 116559507521576))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117659019165736) (leaf 11275034664)) (.fork (leaf 14698217512) (.fork (leaf 11275165736) (leaf 15771959336)))) (.fork (.fork (leaf 131952670539816) (.fork (leaf 11275231272) (leaf 16308830248))) (.fork (leaf 136350717116456) (.fork (leaf 95669054717996) (leaf 100067101294636))))) (.fork (.fork (.fork (leaf 11543207980) (leaf 12550766636)) (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 109962706092076)))) (.fork (.fork (leaf 116559775957036) (.fork (leaf 117659287601196) (leaf 11543470124))) (.fork (leaf 14698250284) (.fork (leaf 11543601196) (leaf 15771992108)))))) (.fork (.fork (.fork (.fork (leaf 131952938975276) (leaf 16308863020)) (.fork (leaf 136350985551916) (.fork (leaf 98967723868206) (leaf 11677425710)))) (.fork (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934))) (.fork (leaf 109962840309806) (.fork (leaf 117659421818926) (leaf 11677687854))))) (.fork (.fork (.fork (leaf 14698266670) (.fork (leaf 11677818926) (leaf 15772008494))) (.fork (leaf 131953073193006) (.fork (leaf 16308879406) (leaf 136351119769646)))) (.fork (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180))) (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 109963242962996))))))) (.fork (.fork (.fork (.fork (.fork (leaf 116560312827956) (leaf 117659824472116)) (.fork (leaf 14698315828) (.fork (leaf 15772057652) (leaf 131953475846196)))) (.fork (.fork (leaf 16308928564) (.fork (leaf 136351522422836) (leaf 12214296630))) (.fork (leaf 12550848566) (.fork (leaf 12214362166) (leaf 13087719478))))) (.fork (.fork (.fork (leaf 109963377180726) (.fork (leaf 117659958689846) (leaf 14698332214))) (.fork (leaf 131953610063926) (.fork (leaf 16308944950) (leaf 136351656640566)))) (.fork (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971))) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776)))))) (.fork (.fork (.fork (.fork (leaf 14227767355) (leaf 14228611156)) (.fork (leaf 14362001467) (.fork (leaf 14362828886) (leaf 1794107)))) (.fork (.fork (leaf 1531995) (.fork (leaf 876603) (leaf 1925179))) (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 16107044923))))) (.fork (.fork (.fork (leaf 16107659376) (.fork (leaf 942139) (leaf 1990715))) (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 16643981371)))) (.fork (.fork (leaf 16644530296) (.fork (leaf 13422362691) (leaf 13423370312))) (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 14362001475)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14362894422) (leaf 745539)) (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243)))) (.fork (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547))) (.fork (leaf 1925315) (.fork (leaf 16107044931) (leaf 16107724912))))) (.fork (.fork (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555))) (.fork (leaf 1990851) (.fork (leaf 16643981379) (leaf 16644595832)))) (.fork (.fork (leaf 116561655005256) (.fork (leaf 117661166649416) (leaf 13422518344))) (.fork (leaf 14698479688) (.fork (leaf 13422649416) (leaf 15772221512)))))) (.fork (.fork (.fork (.fork (leaf 131954818023496) (leaf 13422714952)) (.fork (leaf 16309092424) (.fork (leaf 136352864600136) (leaf 117661971955796)))) (.fork (.fork (leaf 14227824724) (.fork (leaf 14698578004) (leaf 14227955796))) (.fork (leaf 15772319828) (.fork (leaf 131955623329876) (leaf 14228021332))))) (.fork (.fork (.fork (leaf 16309190740) (.fork (leaf 136353669906516) (leaf 14698594390))) (.fork (leaf 15772336214) (.fork (leaf 131955757547606) (leaf 14362239062)))) (.fork (.fork (leaf 16309207126) (.fork (leaf 136353804124246) (leaf 876635))) (.fork (leaf 1925211) (.fork (leaf 1794155) (leaf 1925339))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16107044955) (leaf 16107921520)) (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 1794163)))) (.fork (.fork (leaf 1990875) (.fork (leaf 16643981403) (leaf 16644792440))) (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763))))) (.fork (.fork (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512))) (.fork (leaf 16107069552) (.fork (leaf 16309420144) (leaf 136355548954736)))) (.fork (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 38387613732))) (.fork (leaf 38924746820) (.fork (leaf 39193231434) (leaf 39327498320)))))) (.fork (.fork (.fork (.fork (leaf 39461732434) (leaf 39595999320)) (.fork (leaf 40401535092) (.fork (leaf 5374525) (leaf 5456529)))) (.fork (.fork (leaf 5538459) (.fork (leaf 5620389) (leaf 5702319))) (.fork (leaf 46847615557) (.fork (leaf 5784249) (leaf 5800635))))) (.fork (.fork (.fork (leaf 48189956681) (.fork (leaf 5882565) (leaf 48995361355))) (.fork (leaf 49800766029) (.fork (leaf 50606170703) (leaf 6259443)))) (.fork (.fork (leaf 6341373) (.fork (leaf 6423303) (leaf 6505233))) (.fork (leaf 6587163) (.fork (leaf 6595163) (leaf 113))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0xfff288f15e98b1ee8a2a0390039fc1da55d8614be8fff288f145adaf0a8b0f2bc9961100fd40fd60397039781d36074e03bb01ee01f1c07e003f303f381f5cbe8b43e823ed9b1ba04a1b08b0a5f68b5a286c09425876029823ffc153458b74288828781e8e87aa452fa3ffc09d05861452fa2d5da2d68c9f0af4a195119668caa032d0337c1a8e069a16761463c0c4c8c0e0304132d10b68853104b9cc86852fb545caf4c04e82c582426d3d421b0a14be8fff28b5a327caa2e042e09caa1ab91abe86b146af01ac00d640d7b03700377c1b1e06c203861624cb13456061e8f05306a8b95e150b0c57a62c2e214fa673423ed0a608c5e47ff9545caf0a85862bd3015a0b09488cf1f3c0f9d918e68520029081e410912d271424b023982276885e042f857a5202c8897032a21118a12414c113940541053d029f815340fff2a8b810b808681395435721ac51abc06b206bd81b100d8458562c2e03d1db0be52710f210a5f68b5a327ec25d545caf0a85862bd30233c7d0ef97a1ffe55172bc2a1618af4c584a4467949c408f8879044734db382654c95852fa3ffca2d68c9f266b0f47abd357a0ac0a960f4b07c8714072381cc6c05560d2c1d439f81eb607bab01558312c16a38b80e6c0ed603bc57c085ff03a7c1f255f820e580e9707c501fa2be054478aa2e57a62c0e1608cafc08e8603df23acda8823deaa23c55172bd301d401f5e87606a2087d1a88f1545caf4c04580745a1cd1a8821d12a23c55172bd3017881cb4074c03ba01ed81f9e0fab6a368f9e8200a23ed14bed11e2bd315f81103e043e022082218110e090f03950396c0e640e4e4715a392d094257f5043bd6af852fb45ad143604e82bf2010b815340ad32bf5949c471b5545caf4c05ee1764015853140be971bad053044e5013a8a9e238da14be8530688f145adaa2e57a62be5238fc0e800ed303da03db81eec07b147afb47bd139409d60275012841df4d4f20f13511e2a8b95e98af808e27071701cb00e6007266a368e4aabd315ee51cde0771077503bc824335e5aaf4c57b32bd8a3f180ec29219ac4357a6090cd7a4abd784866bd4d4478aa2e57a603ef01f51a8da3e6eaf4c5621075f579687ff946183f0c3ffc1d26074e6ac08e6aa6dab5e710fbc56821d7d05306a8b95abd13ac579668f50f9ba88f15a08aa343ade1ffe511e2a8b825281c5e0e6e03b401dc01dce0eeb477783b691d4ed4411daf0fff288f15ddd12940e2f073703b3c0ed00770077383bad1dde0eda6b6d8ed787ff94478aed28e47074303b580f580f5b03e103e281f1c8f9203df35b6c7bd43ffca23c575b451501c801cfe0ed207b383dac1ede8f7303d83545ca8da3d7a14be8fff28b5b5d440fd407e003f303afdadd48a1b2c69511e28c315d190bc40e5a03a601dd00f6c0fcf07d5b5b6c7cf54478ae788bfe039881d400ef007ba03f403ebdadb61f46a23c5732439503a4c0ee207b403ef03f180fa8d6db1f37511e2b8a15ca81d640761075ba39a81d7d546a14be8530688f145adae308e3f073f01d001da60f6e07bb01ec5add48a1b077d22758aa2e51ef1ebf5710439803a7c24335a0a11f6890f0399038ad08028a5f4298345ad193e56ea45358286cae02881f021f01c501cb60e3344eb4e5882003545cade856f944070389c0e580ad29d6b55172b41211601d2e51f40e71040142d634478129e04a804a90254c1c5c073607755678890c83ffca23c521a2b6d210f81c4e0e2e071f8394c0e58072e439801c991c94d517a8b70fff2b4d15b490e300ed303b901dd9ad041d52ad9456cf42615690852fa3ffca2d68c9f27168784862f34618ad828638072d95a08ad1e56aa426156a9ab5e2297da2d68c9f05694e04847da14c1aa2e56af44eb15ad5121f45baa23c55172b54a1d000f62d1e71ebf511e2a8b83bf91c660efaad3b56a6ad3756a707cfd694ab4803ffca23c551728d281e110f040e33077d03c1c1ce4545b1dff51a51dfd05ac42dd0297da2d68c9f2a8bce6c852fb45ad193e55179c9355179c7f053068b5a275836880761075f039a8ad0cd5ae1d550a5f68b5a327c15a53822080285ac688f15885129e04a804a90254c1dd40ef2076da1db1acc40877052fa14c1a2d68c9f0763b2f75143604e8263f010b8a4e24c95076521d99119e052004f926d18a76c297d0a60d16b44e5014e814f40a7e04eb013a813a60ec7476523b2d143651a5458783b79ac7c95e9432a232ad195c8caa032b032bc0cc00d06067781a201a2e0d5a06678353c15a4089f29380456852fb45ad5df08caf065f81988199e0ce7033b019e00d080d3b06a794cc4a91e27cb43b32337d119e0caa04f921950a49a8db24293035781d9c8db70475050682d623179a23c55812b02a1808180e07d843e922c7815340877052fb45ad193e55170785a286c09d0042e09caa1ab91abc0ddf057b2233c0f48d271992b05ac462f34478ab728bcb02f302f38179e0b6b03eb357181f3e8a5f68b5a327caa2e0b1e270682b4c153419644783b384017540a1b2af514dac3ed4297d0a60d16b46238327caa2e08a60274157790a220f4642173f05847da14c1aa2e043809cab57010d5c86b146af01ac81af60d930369037580e0206c21f5d82fe90912853e0473053b508f888cf12d7053044eb813a81f3e8ad3054d1545c087013954357235780d700dd633c30a5f688f145ad193e55172ad4b51b4ab580eff450d938b5a2d6d517ab0b05306a8b8275a716414c1ab3889ca04eb0275c1dfc8a5f688f145adaa2e0a1b03e6356328d2c297da2d6d58342610286c14bed11e28b5a327caa2e07cc6ac5215a00ad44e04427401618161f4cda14bed16b464f9545c9cce85860587d360aa8b938b077f4100511f6d11e045b81170117408bb074d01d44102e07466aba1370c7394297d0a60d16b6a8b81308143604e8074522c7815a60a9a2aa7215040a740a7a053f013a813a651514739a35ed0d7c8d5e035801ab81b6e06ca06d981bc015ec8c0a021708f34786a873c44fd01419096c537614be8530462f345ad188e0c9f2716a50d9aa445527428894545150c0a7b2a979338409f486122a99a37cd0df4ce3b435801ac815640de703864e3eaa8b84084335c18a920ad551706d9236cd1abc06b006f9038580e04913214bed16b464f9545c99561cf2aa2e0d7b46bf235780d640df2070b03819251d545c0ea854571d6d040142d623ffca23c05440547815200a92054a05bb039180e480742074381da81eb407ae07c303e1c1f1607c607c7a3e4c0f94081e02dc03df924320a5f4298345ada9e089ca04eb013a80efc8f16450d810ba938c3deda9d8075a458f54ea852fb395a8b5d395514bed16b464f8130809d04e9868b5a2c3c0f808ad302171533c156c86e646e72373d1abc06b00359038581bae0e060803951c117f68bda74810a5f68b5a327c17545271078b217b8992a0530462f23cf90a2208cf0290152801e56d4b445430426d11e44e104e1c01b0536120c7343580379caebc297d18bcd4970803870e018e6d4ab07a7a149aa52c14c111d406210296011f120826d2612dc098a466fa32a8113e51da0a608c5e6a4b1525c200e1c380639a296c0be86de63cb823ee0a608c5e4543023c89c209c380d8495d6852fa18b91ffe516b464f82558146e481444c5a337d0ce48caa0659034bc1a9654790a6ca1820181c0bd306332ba64d6dc297d0c5cd16b464f92054149e04c8063329ed8d6dc2fe9157e859a74810a5f6a2da38f8a8d004a1a8c70a5f68b5a286c0eb088770ef90758452fb45ad188e087703be213a04dcd3322a882075e075d01d801d4e0e2a039a014c1a2d6d1ef44e50275813ae1b44090c83acca2d6d44642c302c3ca6a43aaa14bed16b46238327c085cf37a08008a5f429822d5da2d68b1e26bb227280a820542029d029f813ac09d702750274c4dcc536a2a002252c129c0716073583b7c1ddc0b5e076321d9109420a1b047d2297da2d68c9f056982a68085c043809caa68bd0d5c86b1435a2337d0ce08d5e0359035a819540656035c01b981bac0dd306fb8199819d60d3a055b33505a70a044603b721209161ef3d611f48a5f4317345ad193e53eb459302c9c1ca4074803e081f881e36878142508286c085c2ef84657834ac15a42d4e080088fa452fb45ada7a0880e0407821f810fe0e5f07192128414360a5f68b5a327c085c08aa43302198919540caf0697819c41a9436824587d248852fb45ada7648e9e07852128414360ad3052fb45ad193e0a9a0217010e0272a86ae4358af4241abc06b2035c01b981bac0dd3055b34e141f6e8b0f0dd622b4a79d4100116aed3ab45458151815a411439b0d0a5f68b5b4e950e7084a1050dd21a8217010d00870139543572357d0d6286b446af01ac00d640d6a035c035ec0dcc0dd6036e037280df00e2606e9837dc24320ad329c203bdda2d68a9a055b34e140f008b0f79bf19e50b590a5f68b5a286c0b588a9a055b2679411f68a5f42d622d2ca2d68c9f055721740174e05d22231a32690b48893b023e21424119e3bc94587ce2d852fa2d5d0c5c85b102d9018c81cae0e960250810ba4dfc297da23c08a6027414d480e4c0eb743e6214c1a23c042e26bb213a8a4e21e320a60d16b462394cd81d6c8e2a05698fa75a3de8a9a0810a2fc809d409d306f921be91d56875646af01ac81bac0dd302ae0158515a45271444f81111e61549201c940f9a698f02b4a993c297da2d68c9f1676234bd0d348caa032d0337c1966f55aa4d8042e052fb4478a2d68c9f293883c5d992a7a6a14be853045aba18b9a23c516b464f82ea815a452fc450f07a650f50bec14af4a1951195c8cb34655032bc0cb40cdf06a38353c0d34518f031321820181c05b44633332d112e60a4f990d053068b5a311ca4d852b82958a29ec2136cce203602361d1e7e8d5e06b501c381c3652e968b5a10b9fd7c297d16ae862e462f34478a2d68c9f078bb32550bdc15e9432a232ad195c8cb3465501958195e065a066f834181a4c069406a3835181a9e069a2962031cd0c880c66451d030380c4cd18f061b22e6a654c297d0c5cd11e28b5a327c0c742f6b4633230280b40062657340b53852fb45ad193e445a021703cfda4e2fdda14be853068b5a327c085c5271078bb32540bdc0f3f446781480a50cd29946af035ec0d8806d20370011f13ac631670a94811d1781c10050a608c5e435701b001b540dae070b0f774a50e04ee04f93338412cc04b20639b2378353a209a11d4f7420a60d16b43cb2227c7ac488ae46bda1af91afc866246af01ac00d640caf06cf038581b4c06e203388264c6a502a1ea33145ae11f48a5f68b5a327e928423e914be853068b5a327c09d409d3078ba1e59a49c885e0af4a4f600ca88cab4657232a80cac0caf044f819801a0c0cef03440345c1ab40ccf022b33378088c42dea48f45ae14bed16b464f814e1147706fa15a5490e5df0ae120657819899e442b4c153426e60f730ff5089503aa5452fa14c10b58d16b464f829f813a6042e09caa10e00d5c86b1435a235780d640d6a035c01b981bac0dd306fb82ad90ab8521d1fbd8678517ae0b7742aa03cb97bbd38be99a88e4f4467be87847d214c10b588fff288f145ad08b00480038a01cd81cfc0742074903a5c1d368e9f0745b47d00e70d1f244e50275c09d409d3039d347e90b0c0b0f039a21d111d1ca6e633eb0ad2052fb45ad193e042e25d71e0882982275a8f8d47c03a242b4a702d35d839a547b11eb64d761d6751e943da135d875d5479d0f75354615340ad328ec947898da135daa2d68c470b1d0fa741d640a5f68b5a327c2433396214bed16b450d84864a3a4cd1e421d0eb2847da297d18bcd16b68d1214600a340907027403ac9163c51a5458783d994dcc05ac68b5a2b48085c1395421c0f68c0d5c86b1435a2b3b01abc06b206b501ae00da406e606eb0374c1bee0ab642ae0155016ee8bd702b0a1110112c95f4425514ed852fb45ad193f38b614bed16b464f939390b0c4d760ade813a01d56842e177c232bc0cc40ccf056911f455bf60654465548d9852fa2d5da2d68c2f265ba16d11474095b265c513a847da3179a23c05940595816581cac074a03b903e1c0fc80c6b07d523aed0f9c8b1e056982a68776a516b4623837581bbe0704776d0a5f68b5a327e7274297da2120fff288f1453c0fd40fd6072f03a6c0e9c0eeb03bb03dbc0f700f8e07c781f800fc207e607e703eb91fae8ebf458f848648c7133ba0802bbad11f70a5f689c933cc14becb5a07bb83f681f9407ec03a903f481fa60f9603de03e5c1d4c0fa6473383bcc0ec484a1a19d482861810a5f42983447812940736076903b4c1dac077103b901dd01dd40778077901de91db6c45803b621d51163c05de028a12e8513ac04ea025092d5c763c15b8a12a858602c402c38a214510d6888b2d6912940ed2076b01dd2864c3ffc1dd60f6f03f3510787bb83f481de7441e14be8e2e0250cbbb820022d5d1ffe50f342a202a2c0a8c0e47074303b581eb607c103e103e281f1c87c807c903e591d66bebf1ef50a5f47ff943800fd40fd6072f03a6c0e9c077603dc03e3c0fc007e107e703f5d0fa08ebf4250900465a14297da19250dc4250cd13852fa128499f64e24267b933c89c4a4cf6265f1345095684bbd49f423e5c9aec85304275133c596ac1e4a08028a5f4298216b10c5c84a804a981cd81da6077103b903ba80ef00ef203bd311600ed8875442ef01450974289ca029d0275809d409d3025092d651d8e8eca4765b3dad142e052604b7032ad195c86584a7a21958195e0cb2051b8147814760cfb06a7819e809d823e54633232282814297d1ffe5045464d8327c14cc0534029b029b814de4cfb268113bb09a085077439b03b4c1dac077103b901dd01dd4077643bc03bc80ef494f427b5814c19df538861ffe50472839b33d43f342b48a0a8ce24268992ad099ee4cf22712933d89a0647b707cb89dfc67921371677721a9919544bbd682e214c109d415e9775504004569857a4852a88af45d50262d59a2b4421ffe07ea07eb03a6c0e9c07b807c703e3c0fc007e107ebb33b98e512ef61ffe4cbe1f9d08fa452fa18b91ffe502c4515814581c7c073e076783b480f580f5a07b503dbd1ee4502d425082b48a0604e2ba05d0a5f450d937903be52d687bbc23e90c5c8fff2806a2c98164e0e5203a403b7c0ee207c107c303eec0fc087e2090c933dd16a486944695a32a8195e06540697819c41a940ad22807a130a6f241e05343f324e14be8fff27b2a285814d40a6b053393ff00fd4072e072f03a6c1dd60f8e03f3134499efc297e0b58cff842dd139aa6494297d0a608c5e67f2231c81ca60e56074901d280ee40f8707df03efc1f8e4cf2450d81e0913ac4d8e42b44e67852fa14c19ef84f8627eaa17881cae0e5a074b01d301f160fd2450d83c1913ad394e9fa607529f9d0a5f450d93f390e2807429ea10a5f67e3b345114360eb2477d221dc7afd3ef40fd84cfb268113bb01fa60f9607cb83a9896b93bbe14be853045aba286c9f628b66072f81cc40ea00f9303f413b6c785414c19f4e843e0713839180e580e2a47192275815a537ce9f468ebe4783a21dc7cfc14c19f2485681d5b91edc9f3889d69d014f9626baa15101c8e0e8626fa8efb8717839b80ed44d8b1d8d053067c713e319d903b1a0a60cec81df70530672c2275809d409d302174e7d852fa25281c5c0736076b01dd00ef0077a450d82b4a705414c1188e0ca7268113bb095688736076983b580ee80eea03bc01db10bbc0ad223db92efd0a6089d6027503b1d1d9495e996910a5f4250810011ffe4f4d4204010240e28073603a103a581d368e9e2689a2b489ea084c2052fa13a0085c3a5275cd0530439c2275a6f7c23e91ffe4e7a279ca397c0ef007ea667b26eb11a8e8d4a4655032bc0ccc0d2b056902d590b548598250909ca76290400429822d5d1ffe4f1e44a50252c094c07160717839b80ed0076a03b803b981dce0eeb668133c901d8c89d69cc50ad202170f50c9cce89ca1d2f098787ff93bac99f64eec278481d380eec07b807c703e3c0fc207e607e703f5d1ffe07d065e3814c11ffe07844513cd05a77b23b4c1dac077203ba03ba80ef4c458277ea13089c4289ca96b905304763a2758177c0a2725d0b2ef83b6533d4997c4ab42681938941f2e4bc70569133c49b1c1e1a1c5d2eee0a608b5747ff93b1d0b6205e2072b839680e98077403db03e2c1f7c07e6676ca130813ac0ad29b0708fa429823c199d9289ca02750274c1e3c8f3245690ec18113e13b5022b33459088c4a129a3e3e7a13ad399e080088fa47ff93ac9101e043e043f021fc1c4e0e2e071f839181ca6072c0397238a915a44bb20298238c913ad37ce08008b57675722a2d52743ffc9d4e077607c783ffc9c5a4e3f0f094e85274813a809d424e5867168efaa7168f0782d6213089d388b729c7f08fb674c13a59121f393a0f5c3d449ccf4e53447da12189cce85680569cd9a83aa33a3510ee1db2080285ac44a7812a012a40ed303b903baa703c14c1139409d602750274e73fc2b4c77f410b89cdc0ef7477b22b4a35d416b11ffe05ba05ff01cc01dde0f9207e783f599924ce6d0785b386de75d39a03b0d39489c5a3c2e14be8a1b9b8508770fa54e5f4717839b80ed40770076bb3944272a3a9e9cb08544072383a180f840f7a668c8eb3a727339507bdc286e380421dc3bf538b638042b4a6c74130a71fc1ad19af88d6a99d34e49472b01d289c580ad29c254e2d2720139149c7e3bfa9c7e0e722720a9b98755535f2360c38cd15a5379218e68b0a43248b07862f237c91be686fa46af01ac00d640ddf03808379c0e183e7899d907a167110f1a85694e0c85694e06852fa13a027fead88168da57d468352ad0753416b10b75324a0bdc8e86080285ac44a7812a012a40ef29c0f06944695a32a8195e0d2f035303528976aacec99db4cf267060782829822a187ab0426e177e659214be8a1b9c093a4c1d5bcd75a7020eaaa5ee8ec782614d8b82614df6852fa13a09a364bb9432a232b919668caa0657819680d280d4f034d0b3b269e537be6c441d040f83362e9be2cddf9b454d8e66bb0e4a87ff811601cfc0e92074b83a6d1d3e073466f2a2efc3a2536143a243ffc9b8884c626ef23dbd177e3d7a1ffe4dd507eb039780e9c0fce231ba4d992002fa5a177e0e4b26e52389c0e5807301767237dd1ad406b40d668e2aa6e3a3a4c1d35366a0fa40f9b26c7cd8ea6c6cdc1843b8e8aa6740761829823ffc9b6c843e07138394c0e58072e4398027589afa392a9b600fff0b1a0ebf847da1225997a758e0a6089d626cc136989b428592039503a4c1f8c4d7d1f370720073f83d9c1ee64d7d1ebd4d9e4725a21dc715d366910ee076107354d8e83e903a2a6c74396c1d344d904357235780e021b3445698f9f89b30f9f85df8f9fa6c5a3d7d10ee3aca9b108ebb443b87cea6c1b36047bd410b89a742b4c3dccb2aa9b008f9e45dfcd7da6bb935e01d6c93664358a1ac80e18100785ef0bbf1d6d4d4f4569cd19847d218b98f8848f90d55b2bad0d288d2a4655019580ccc0689068b01a9819a60ab726ada16802660059e02d083199270c048243030b8ba4ccc100111f4c9b324dc011592ca4089e0205212091054123a15a64d190ec1053045130e7449a6a4d3626a1333d014be84e604e781e591e2e85ee9a5d4d349a77062e47ff8267d099c8c7a17a74ba20c510ed702170219c2cbc3a7b7a1f4d3114bf3a4a6f7d0a5f42c3134c1193f2ef62cdc07d174431acd4298231790d5c86b146af01ac80e02070c05fba17d017ce0c734df10291ce3942b4e68e4f3a97d2133569a321d7a1a8e95f576291395537307b99654c16a9205e4f7295681ef295681d4a1ffe07ea07eb01cb80e9c077603dc03e381f1e07e107e703f5d0fa0cc911d7f0fff99fd4ab41f2d0fff04a503bad95683bce1da40f6f655a0f778200a3ffc103e4caa1cbd4ab41f954ab40fd94ab41fa52f7b5d9d4b5b1f974ab41f970530655a027583c352d3e5a2c6cec317431cd200e115117f70df7204307d2443b8f0b82982233c342a8a727ced08cf7c89053042910184427d423e914be862e428f028ec18cc84824228946b82b44cbb899cbc558200223e914be887e043f811001c74871a471921159146e095628050a5f439f03b3c0f580f775f452327c2bd293ff4a688654a55a0fd3846582339781c297d09d0042e7ef709ff0989062e4617132086334297d0c5c8d0606a3814e10c4c8a4f030413238633410ba64a52ad0733c18b92bd2865446572196119540caf06590331c19be0cf6034e0354c1a9e067a02622319913b4095b0da809ea85693f769fa640058af4bb99a55a0fda82c810044968d2d1616ae86a646a7a32a8195e0d060657034ca601c13c013cc0502573e84c486a7a32bc195c15e998ab0a5f4298229cc0a780511050f01d991d9c84e8047d2297d986a4c3c25fa93155195e0ccf0673819d80d080d562629218e8181c0a3a029c32054149c0ecb4264012097d528b321734a35780bd006d2026a03b2912ac0446099d067106990b3b15154297d0c5c8c5e43420353c1ab60c6643220293c4e52c81405ef017c41d948ecb44e3236a91b568d5e035801b481c2ee8e20c5c8c4a0617030bc0c484c2a2546b57e83173301118940c2e06178189098540c6646a7a32bc195c57a614be8b57431d028e8983a8caf0338819f01a6405b444ad8fa8d13fc131211f48a5f45aba333c19ce068406ab014e1902a0a4e027f03b2d099004825f54a2cc85cd28d5e02f401b4809a80eca45e9025582ba31f3297ea57a695320400452fa18b90988882b0278827980814853844238293c140eaf6618cd0a5f45aba18b90ca88cab4657232cd195406560657819681a8e0d5a06a781a6859d806264607018202a168c6642da21684149c6cde97a68a5f42982326c193e077a43b621778977c4b5497434bc9622c32f1114be89ce04e583b291d96aefc45f5aef6a5e312f083b646b6a5ae4297d09d0042e05693bbb83bd2177896aa4ba142c8075487ff92ed83e843ffc97621cba14be84e80af4bbbba55a0fa685aba34c879cabc229760297e9568399a09d00456433021989198c8caa0657832c81a5e06a606a50bc210d2c2cec1f498c4f862392d7808028a5f4298216b118bccb6065ad22528129e04a804a9038b80e6c0ed2076b01dc40ee80778025092dbc131c0ec74274010b896900eca4de1aed5d0bdc07014703211107d6a8d5e0359028d814e405200523838580e104b5303b3231cd18b48ecb4286030ea5b2c366d0d9c86b206b38fae518bc8e06038602fed568617fa1d9c852619e4853d04eff2ae614be876c96b74b5a4569876c85694aed8250cab4890ccab48a488fae076743b29085d2d220a6085140ea90c5e4639afaa50be8e9ce1ffe4ab407c7814c11ffe0ebf428a4b47a5460a5f83e83003d50243ffc1f5c8ebf429823ffc0a284aea259c2426d0d8486b2035884e543e852adc11f68a5f47ff810b80fa08877021a04e550870078443572357d0d6286b44274035780d6006b206b5126f81aec0d7b06c981b480dc00e0e06bd0365c1b56070c06fb81e4180160c5a4d642fac854fa10920d63030a893804ab803d52c0b495f4047c4477b2bd91274049c0a94a33e919f684e4051b032a80cac079a46830353826e3205611f688d742490124426b423ed14be8fff0236023bd1274049c027212b7c3cd51edc2bd24a98758709ca255b83ffc1f6c8b0e056911edc918c8caf0338819fa56ec149812dc141214be853047ff810b80fa0887709caa1e110d5c86b1435a326f81abc06b206b501e411c1c070c06fb8274880162a7d03cd2fac818b48f4743d52c0b41854052604b70c544130e850244572277d9e4cc5444554ac582d643ffc0fa0c00f356304014298216b1194e4a8b42a202a3c0a900e4603a101da81eb407ae07c303e1c1f1607c607c981f28953489ca0275027581e2c877e421749be9ea24a9584b985b4852fa14d814dd243e0a60ca8e2548a14503ad41d691ef685908dfd05de1ef7115319bf09ce937d4a85472d92a1d0bbc3e7e1d7cc0331f3f053064722177894d885920729839581d24074a03b803d9c0f840fbe07e381f901d76851402c8014c182f089ca0275027580f1cc8160f0505ac462f329910c04073203a881d850b2100be934c4a5c422c01c501cfc4a5d251e073495e60530a52b210f81c4e0e3f0298328f4715414c194a0872a074981ed0947a3aea94948a2a0390039fc0a60ca3d0eb14a444717839b80ed00ea7651e85308298210b894768e5a03a601ed80ebc85140569ca27a51311b74945a46d1251921cc40ec08f0a42c849bca517227288d7c49d4937546be94570e6a443b8e7285699289c1d6649bd9375059093d90a5f429821308114c04e8250c21c840e800f5b03dd03ac99190851402c849808298327e093504a09056992804940a053064fd126f893f884ea1fea0bc147d5c3ade0e62075007d7afde03b0439a90e8cc9eb428a2f188298238ad1c9c8514178c497483c62fde249743acd7ef01efa0a60856e24f0a29f809d4492e42c8125d015a649ed43a849eca4f5927a89cac3a1a48841ab90d68919d06af035a888c687010707037dc9e95276d1c8e07310a1702b4c8e9d1af2939e49d864ea0760a4eb2511de7c5274d77628ad379ff0ad323a71000c85f719da14be8530474301d401cd4bbaf2488214500b200ad323a7017b85668073c428640059ea685ac85693bab826546b4a3a2c9a78298227598da438ac75523aaa0800841404538102908482b2e080088fa452fa18b9165e059806332120914a6089e0a7d13fa82c83f808a3c053082c6125fd14540e3f0390839f80e80076807ad81ed00f6c07ba0217498a820021a511a5486964655019581964068c034703318270c16520b13a20a8082c2b9e14be8530475921450930884e88da1498103c4b23223c7c14c109d505e20a60c9074261124a913940541053f013a813a63dd40569496e87178391c0e540e5a03989199871b52591087c0714071781c801c8e072a072d01cc4902c38da080288fb64aaa1160116e045c0713839b81cfe0e86074981d300ea04910423e49428d5881d60928407340715124b91dbe07c10797a3c6d15a63c9416fa21a510d2c8caa065901950198ccf220800885e042f83acc1d4e0760075d01cd01c54075e0755a1d59081493d8032a2227c195413b5034a0faccaa5c3acc1d4e076003af48dca493238bc1cdc1ab11d4f4922472383a1835623ace0a60c8e7428a01cd0085c0758075d02b481c540ad31e4a01d801c560a5f4453013a00ebc474e7f5346b41ce70a5f4533014d026e294f419e48354926f11f460a60c900247e01ce01e140efb03c0c8fe8298323f076341df01e0d23ea144e09d691cf48f491dd0d1b4347232a80cac0d2a74b70530421f0389c1c6489d60569c6b8829832399139404ea04eb03bd9085d1e3e15a6b63a15a646dd5b1d48602463a161891920744074548da82d6262b862f4297d90c63aae1ebf235a0cc02e36422308af83e901f381c960eb643e883de81dae0f9e07af03e6c1c94042e056936d8a4118530a35a0789a45d48c586a7c7d0829823d7c26a007d207450392c0f9c07cc477f2275874603ada09840f9e07af01f381dae0ad207af83a281ef407d2072581f311f360e4a03a201f4490c4042e052fa14c1114c04e8241d8297d0a60c88342860285c1d6c8f3f43d422c7c907e852017302c2391be486fa46fb237dd36228d5e03590359c1ad40a7606bd836c80dc00ddf070701b080db00dde035a48649e6f8b7bc0f2c88af4457222781136154917c0232a819be0eb6420022c7c907e84ca2435ab7ed105e3a4744c5a1678175430661f350400447d2297d0814ae364ddd21231a47d11502984273a35a414c11395209a0adc07d22412a2ef8611c86fa435901c301ebc07d103e701d101c940f9e2427a297d09d04d421dfc8530641f22c381d6c8f7a07af83a281c960ed707cd83e690a28042e1abca13a88ccc3c5e1f360530641d2145075b43de81ebe0e8a072583b5c14bec827056911edc2bd23ac34533014d00a6c33c91abfa1678748f1f4629e857a60a6084ea902f053064092272809d409d607bd03b5c1f3c0f5e07cd839280e8807d1077f23c5d085d1ad228f8297e14be850c5d3147c242c301f381ef40f5f07450392c1dae0f9e07af03e6c1c94074403e8810b80a608c5e63eca15a02aa42def23ed2289c114c3a2223e781e591e2e8eb64d66a1ab90d628d5e035901b100da406e006e3837580d840dd3038611f91148e0c7342fa38f2884d823ed0a608c5e4543a296c14b40c734244a2f6d7f5415aa3d2422988fac0ad28f490ad223db91f3c1e2eaf0575593d990801137174ab0a5f44e78e8ddd60418b91ffe0cea067b01a7035b684f4463b0bd383462554068d43e6c15a407d103a211ee11d1407ce072583d7c63683ada085d1ed6195cadf7749947aa475b23de81ebe0e8a072581f381dae0f9e07af03929cc9c3de8114c0f9e07af839287d140400452fa3bf91dae04e823cc229980a68053609b8a53d067931e5674983a5e1d3dbb928457235491136065a0205219a16fdc3ffc8ec0856823c491e1515a63f3a1ffe149c03c322efc7ebc3ffc8efe0ad307eb01dd80fc31df61ffe0ad31f1f0fff23baa2b4c1cbc074e03dc03f5d8e6c1e121ffe476263b8a2b4c3dc43ffc15a60e5e03a701e118e4e476916f7c69587ff91d9834aa3eba1ffe0b0e075fa6ac47db43ffc15a63f5e0a608fff23a281de81f2e0fcb073381e191fae87bc07e983a981fb40bbf04eb11d3d291c1d8a8e8d1d3214be8536852b0876043b8fa7415a43a370d8c3ad394649007829823ffc2938472607eb039780e9c077603dc03e3c0fc20fce03c22289c8e6aa8c95d5d0fff239402b488d2aba3716f7b1cb01f6c9ab18d6b0fff204103afd54083eba1ffe05901d7f04014298216b118bc8ca72380a253c09500952076981dc81dd40ef20763a2758144e098e43662366d0d9c8d5e03590359c1b540e16070301c240bfc8bfb45ed031cd0c900c9713c0031691d96858679bf46f343bf221dc3ad43179156c86e646e7a1ba11abc06b206b3838581c0c0709550505ac462f31ba9179605e6072d83a681e0ea8cd17ed053042d6231798dbc8602060301cc80ea20f0b45138bb655198383a8db48530428a0289c755414c18da68e5603a501e091d7689d6758546be2367a3ac910ee3bea0a60c6c244eb0274c1ce40ef747552164035622a0403c023bfd161cf37e85ee23c349b3221dc735438ad10ee38ce15a43d0d7a1f2e121d5bb3c882982289c55304d9a77864d9a09844666075903ffc8d588ebf42982329c3b141d898d368a16075d83ad914be8fff075fa1d501c56075a03b08f5950bbc0a37234482b4e002c3aec1cd40fff233891a218d1e3afe115c88af444f0226c11160446202d0761075f119b80ea80eb643ad3eb484ab400287ff83afd0ea80e2b03ad01d841d7c466e052fb19e90a6c0eb6633902b4e33b43ad98ce44674233a82b49fd4d19b0298415a0746ef51a15acbc9a1ffe0ebf6336a177875b42b4a334d0a5513a642980ead3a37075b22b4dfcdc10050b588fff2004111648c8c894f04a981c601cde0ed303b901dd90ecc877a622c01db114be859002ef1112d0a6c0a1707673191c1db6c3b64298303b914e4053a59cd08cf5e17053042d623ffc894ac63945b981cc80ea20fd6465381f490b2005de80654636804140110fa10fff0fa105304653918b511160446052fb112d0a640ad25c81460342b402b4c1ef607ce07af8e8dc115ec62142c302c7c1636eba21f3e0e8a0200a297d0a60c44b479fa392c5bde8a1719dda1ea10a82053a02fd0cf988092407003e622c381f3495ed4475030f81c1c847c570ca357808cc08562c6d45950453117201ef607ce07cf810051ebe45d95847237c91be686fa46af01ac00d640d6b06bd836ac0d8406d022ed115941c96109b04c9023ed14be85306225a1e591e7e8a1704e981ea17456087b452b011983622aeda08f945d714bf0a5f62ea21618889685363b250f3f452fa14c188968796429b0274c56ac2b34483c840c980e0764a11f68a5f462f217780b20444b429b0285c8b3a45b722d9228c81466148a03d3303b82854764a11f68c5e459502cac89c01e8a8b608e5b7f71053062d69064a2d0c100511f68530445d01cf11cec8e7b601b029580e8cc0ee20410e8f82982f3fd5b9c09d31e4d040142d622a3c0a9007ae07c381f1889f83cfa11f68c5e44d71161914640a3307afa297d0bbc05902225a52280a6c0a17208207b182d63160116e40e5b07cfa1779fdc416b18a9685de05d782ed81ef60b7746f9237cd0df48d5e035801ac81ad60d7b06c9836c81c1c0d97036e01b080e1807ce0200a229889da4563440b8206c43dd0bd81c960a5f484d9112d1e7e8a1703d42e92036b8455003e6302080a608f9a5abca30f811d4053a0a1308cf060f811f10c588a0b13ed0401447da229889da45172282a10400910081a071db14fd0b20392e80920e4b452fa14c188968a17038f306410a82053a053d076490b58c51a47072383d1abc06b00377037980d940db3037811481119e0c1f023e213f111d43a4842e314b88a1722b68187c08ea058521550da4cfa9818b48c3e285d0401447da297d0a608412045d024380e78c5062229300d814ec444b450b839ed81dc3baf3b2505901d15040142d6313ad151e054807c383cf989f885901ef70a5f462f3112d1ef68a17055b23d3d0dcc86e846af0359c1c2c0709062d30d6c62dc297d0a6d0a6211f68a5f462f3136516540b2b03d13112d0f9c8a1702c803d4d844c44dc0a161d92861f023a85cc216128960adce0ec9214c10b0c40492265a29d814f605410d888cccc5668c070358d0401452fa14c1896807cc45871112d80e00f9a450b857b56af287a84384a14e8187c08ea06b38b86508f88d6f042b0119843dc1005247e08cf20393c72879fa164035623f7805691009d0f428b0e8109053042a08f66084dc297d0a608fff07cb83f2c1cce0fd743de03f4c1d4c0fda2225a3e990a6c053205338285c88b889d3079ba2b485c2433c84330219850cc48cc6465501958195e0cb2065d0332c0ccc0689068b034bc0d4c0cd3067581a480d2c089f16f7a2adc88ec888b7b670400447d22d5d0c5c93f14998016780b4205a002c4a237c09048c664a3fa123917a408be02da26a5c205431790d5c86b146af01ac80e02070c7a0d26e60f7342f88467bd768a4a8530829823ffc0eec8ca70ef5302a4539303d8200a23ed08220412045b81170809211f20802853042d6231798040c32f44a7812a012a40953038c039bc1da60772077503bc8081c05b603b321de90ed885110653817780b20441c453b029ec0a82109b599990d680d828d87462d21ac01ad40dab070d857b418e68ede53c0030e81d968ece614c40b182982317987fa8a4b0539014e8282c0ad3220410f390d808d8746af035a80e0223a7470d82fed17b40c9718e70530424b0295c14b40ece4765b0a608726c0b106bdb0ce46bfc297d8758435a21f230ed487948ece4533014d026e2a77f0353235391a9e86a853c4a32a80cac0caf0659033a819f60cf30699019d219a414c118bcc3ce436021b051b0e8d5e0358035a81af606e00707035e81c360a87462d2316d2bda0c7344f7830e811de11f211f685304244a14861bec297d092c43b5076730f051abc3ea921aa21498765c14c11af606e0070702a1d18b6bea604f783b6d08f888e620410ede8298211c886fc8db746af035ec0dc00e0e21ab047c852fa14c118bc8a7a04e983b2d8530436b21bea1258871c8d5e06bd836c81c1c09f244f9a316908f00c1b21c9a14981d9c8506461d3d4b847d2297d821cc1c7451d900a852fa31791b6e0e1621bf03b3981620526076f304392bda94094707a19100d602eab18e704720a0d08fb462f21225119409f246d9236cd1abc06b0035e038580d7c0e0f0af6811f118b48c5b61ad88ef836021b051b0e8d5e0358035a81b640e0e036e0386c13e495ed023c03b790a0c40b11d9d0c1b299d053042910306c66666b22150e89ef18b708fa452fa36a886920482451d811186792410e045525738765c297d0ccc8ccf4655032bc0cc00cdf0683032b84f8085386094028d81d96b3331d24bea986af035a81dbc8e16038515ed82760b3a0507023e942642cc58200a14c10b58c3044547815200f5c0f8703e301f281f2e8f3e47bda1450194e05de02c8014c118bc8ad3178b02ad91efc86e646e7a1ba11abc06b206b3838581c0c0709062d2316d2bda0c1b03e0231cd161c064805fda274c79be3cae85200fcb073381ef01fa60ea607ed03e993dcd0bea15a4fe6e4dcc42f511e2a2b4d654c1618ec94100111f48a5f429822d5d0c5c89d3079bb0a60858685310294029480a4c42c44330219850cc48caa032b032bc0ca80cba06658199819cc0d2f03530199019a60ceb033889f010904bd4a0633302f0088c05b445990261d091c8b9304ab8231d0814889a04293020846fd05760e94297d821c8a3b028f10a65080088fa45aba19810cc28662465501958195e065406658199819ac0cee0679033e81a5e1b22065b819900ce227c04241302e55070044e025c025bc130c049a51f4a102908e085be0445820d98104231a82bb096614be8a66029a4119852fa1938193c0a66029a3ba8847da14c118bc85140653908910b280596072b01d281f7e07e4024201e890f9c85de02c8108981f5488a621128297d84b486544657232a8195e0660067503418199e0ad32135853d114760ad216fdae3682983099c0f3089d382ef08fa452fa14a00904bd0442f4010e0272a86ae46af01ae01bac08960ac5425682f30a5f6087228ee0e14297d0a6086604330a1989195406560657832e80ccc0ce606978334c19d6067113e0305e10a8209d303cc308f867928a3b028f419e8200223e914be8b5742988f5280a500a52205e016d10904939404c3a2e4c088c095702472102908bc089a042924e5508d83d660d5d08cf5e3d0ad2746f08fb452fa14c18318890f072d81cc81c768e4b42ef01640809241992100a1938193c0a66029a04dc5746e8b4f13bf81a991a9c8d4f42b4032a80cac0caf1dd4233a819de27c044e99033c38e507fc15a70642080088fa452fa14c116ae862e42a08274c0e38c1c74298814a014a441d24330219850cc48caa032b032bc197406660673034bc0d4c0cd30675819c44f8084824633302f07a94044605990261d0b68848e44ab82e4c08bc040a423e2226808d8214a080088fa60e42337d0ce08caa032b0199819d62eef090541014f970a5f6087228ec0a3c41ba20df232a819be41284f970400447d2199819dd0592080088fa45aba19810cc28662465501958195e0666067706c88196e067113e0212098172844e025c025bc130c2ea751f4a102908d805be04458fdf041b42b48113e3ea219e4241109de414c1195c8caf06a784dc415a6415d038e2274c541c2e2b072730208394423ed18bcc0ed428c028c81466074007b703dd81e768f5f42ef01640291407b14298305d80f2889d382f10ad275f70ad3154c13958200223e914be89ae208e214d00a620a3b028f1057d19be86714655032bc0ca806660677019880904844e04552222c0998519a4f96c15c45692e128200223e916aec1324330219851954065603330335819dc0cf2067d034bc36440cb70241302e55070044e025b012e012de098603d32126947d2840a4236016f8104e088b041b2141908bc0db7436e235780d600d9306d90357d1e6c100111f4c12846550199819dc0482605ca113812df02fa08008b574675102d50970096f04c308fa508148b7a044588ee84554297d821e8a6609b8a9dfc29e806a646a729fe1195406560675033be067d041814be853853bf853d01a0ca7cb4655033ba0634297d0a4c07a66077102087b34100111f48b576078010291134096f04552261d088c04ac04cb8120947d28cce42e4019591f34255c1116bc36187d001a0a60c066079fa1f481f3e0e8a206b22ea84f808caf03310333c1a9e1371206c2274c0f2ca7cb466fa32a80ca8fd3615a4399377350a5f6040a2c7c163607cc47cd300960414100116aec0b9425c025bc130c23e9420522de961cc100114be8538605cacf245b58896f026c01029111622aa097009af1662a3e982002f391130e889a27c5409244c3a22680958f3f608008a5f44b70149881428402044d011b881488caa03360337c58b2f3f619e40cfa02760501820030249195406540679033e8081484ec04ab8140928e2898746190236c28129dfe08008a5f45aba337c1a0c27cb44c3a14e109580957051d88fa5081485c847cb3ae80d8c33c88569400ea0249009880e23d46203d2f3d9088c764a0802853043e62233c247e2a0e5e39215041074602a7d6c8e164386235780d640e0e037d0fa98638807cc45870f9a82ef016408066406143a8c0328200a23ed14be85306016a22dc08b8073c6024811f114f60541179181d198096864e064f029980a683a3745a7815a1dd442b4c15a5010a1af68d7f46af035a81be40e1603852a7d8298300e10a8209d3023e239d9637e2e1219e42eebdd5bcb8ac801c3a3e0a609416453d2a0e8569bfb882d6231790c041ac85dda8e0e8d58900985b9c07a14569100387ef01e8214be864e064f029980a6833c9566b053047ff83f581cbc074e03bb01ee01f1e07e107e703d1d1fae87d04289100413d44baba5b9cbd0980170b0e1d260ee91d7dc16b117660bba16ef0a5f428640049f5bb09b85693fee85693fca9ff78530852fa299826e2a77f03532353d0d509b5704c5a32a8195e0cb211f4a33a819ec0cf3033a0694954ce276a194ef3fe114c3f9b1fd4afdec7f703da31fe50ff4c3dcc3fd4029821e4979fe89d307872227c115c93b503302331919540cb2068501a582840859e7efd2ced0a6105304753239cd194e051402750bc607a1eae2b775f0a5f451b825587b02bc5e1d7da19810cc2866259e4a32a80cac0caf0679033dc0ce21b570d2ca3e98298216b118bc8bcb02f303a681fa68ca70c4c0bf684ab0bbe147720caf03310333dd3b43af87f4a8c471f4ebe9f829821d89194e05305ed18f24874bc1b181dca27179fc5c14c10b0c3a5e0d8c0e9ec76283b9a46578ee647f120ebe03b12fe01194e3ab71db9a13a813a6ee720b200b1e058d0eba01f648fba44572e96579ea65960ec4858e1d6f0f1a4d588792822f047c9ed18fdd959d8f6060a608ca7540b08fa5ed18b3b07eb88caf065f81988199e06820342034ac1a9e08ae4457ab7ec113e089b044f0223d5f00891a065502d4d19be05a01abf25658200232b80ce23f5444c5a30380c10095a35730b574338835281316898a43132256d75642b49d3b42ea8176e05d802ef0fcd10b0c3f4143b021fb1163c3d4c1f5f3f3b03b122c7816340fb245693ed99ea60fce015a4fa7e163c0b1a05690f435d78c16b118bcbf1545ff01808180c0c07030201d441fb487615ea601f61272a855a055901ab91abe8d5e03580377c1b2e06dc06f382bd908f008f6058506d080fb8bec01ead0401447da31797e0a88b7045d83a681d4c90215ea6037c90e8c8d5e06ef81c100ab459320a6085ac462f2fb7d179605e605e702f3c0fd00fd3475f2f5300facbee7056984e550ab4043a021c01ab91abc06b806c981b481bac070104b582fe90a7c04d433c30a5f4298218b909d409d3078fa3ccd4ff0fb3620428df746b501ad07d9e93950ec1040047dd22c3874bc3ae80d8c0262d131488ae44ad3af289ca82b49f63428dc12ac14b713e5ac0d114a41b3c29b305305ec08fa7d1d5684ea2b7b3d8e6afd0b0f75cb053042ef0145015a4450e166c044a158f070918b50a0e4d6e0c5a856938ef8e1d05fe8569bc948569bc5282982287c18b4aa7718b704014b3b02a6840aa1fca78f30c5e46d5038597fe414c1183e051218b7060809e908fa4317216849bfc297d09d0fa7279ac50e27734bb141d2f0e9ec195eee7a2aa840860b5885da05dd8b77831722d59242216aa176e0bf305f7017e00bb08f6a1ffe3afe14be877c42742ded82aa04e550b5886ae435a235781ad40aaf06bd8377c1bee047c45bba16080c242bda0c22059a0af908fb49caa21dc0d5c86b146b3235780d640d6706bd81b101b260db2036101b6008f888e604750122509dc09f2427d218483ac6e92211f685ac49caa10e010ee06ae4358a35991abc06b206b3835ec0d880d9306d901b980d8406d8023e22ad911cc08ea0244a13b83ac623d913e505304250029d8128e109b4d8881b010d8286c246c32361d1abc06b003590359c1ad40d6b06c981b481b640dfe038081c381b5606dc06f381c000d620daf03688386c11e4042e09ca86b3415a407440200a297d18bc8fff1f07a13a02a5884e6078381e111deeaee002f7031cd62ce05f435870fff072501f4114be85ac462f2f7d516dc0efe47bd03b5c1f3c0f5e07cd83e990fa20a1b1c77a2ea8173c05ce0284813b809f486111ed90c738200a16b17bc80b774309013f109f4883a04b301710170c04ee44132264817eeba2b042b951282d623179179605e605b5817845fbc227de57c23ed1b6686da435801ac80d7c0d8b023e2f55c8aac35ed637e8d5e06f9308e8200a23ed0a608c5e484d811f11af686be46bf235780d6006b206c701b901bcc0712070f01b885dc00c73429601884150e9b8e429081225168c113b49c4bd9082232e408200a16b113e484fa4255020e8171615f444b5221ed16ee844402f702f982b806d9208008d2f469921a6919540caf032d01980199e0cb31d3908ae836021b091b0e8d5e0359035a80e0206fa48b9042c02ab0b0b852fa337d0ce086715827032a80cac0caf13bfa349c1a56051c051d33e2847d2297d146e27c044ab032bc131695f443310333c60809dfe08028530429f02a18200e8e16438626c251abc06b2023a035ec1b6406b106d78c39441343579d2e414c10a2405141d5d05860587811f11f34846c047501ea112dc098a51d58cdf977086c0859b301b847d2297d5de48531051d81209089c08aa4445bcef85d304c082c4277c8dc78c7385aba2df8598ab7ca130f05681ea122b4c7bdc2b4c76bc2b4c1d6c84004298218b90ad40ed71d3d8b7bc2aa4076c1d110ee6974bc1d9253e62f3d411363afb03cb232bc5f009549020523c5d13a6067c065502d590b549aab0417020bc11140d2602cf01f3116668f9a5e85831dc18f604f6079fa14447a220fa646538c215841c69042cdc7a6a36303a5e772f0d2f4aa80d3283e622c5c7cd437dd1ad406b4272b0c7345ed0bf6852fa28ec088c3a775e7b8538829821451d614297d0cc00d0611dfaec2845542b49d17c26c84554f3d1113c9f3211f484824333232a80d28f3ae0800840a4447a25bde7242b48d55cf155200e870c435901ac49cdc303c2da4261d136e899704cb0cf2445542b49a94c3aa915a407340d8c0e9ec77563a5e03b03af882982161827d08ea70759838a81cd40ebb07590f3211394054204eb0f30c75542a68795c90074cd722f5ccd3c68e1e60457a52a48115a15343cbc075903aede57414c113a604ea090c83aad0e68075e03b001d890eac8ad2044f810b874c0bbe25b062ca9102a82ad9085c13660cd3a1550475a0eaa490c817b850021ada0755af04c0e68075e03b001d890eacaef845690e98c195e066275f70c4707158100578a40e6a1dd8aeec00ebc0a9a075d0f1d440aa042e0d2a8f1541d549219099aa209c1074041c041b8f1c835383c790a960ef29e36414c109d405ee11d9a10f82982b60d14fceece0a608512060f8bd9518b68a7a74790400452fa38a80e680eb3075381d801d568eae44ab028dc15a41a8a0205219510cb094f44655032c819be0cf611dfa19e8d2cc14c113ae2ca927370530457d0f0345b062ca916c722858144e0a1f02890f108085c12190a960ef281d74f0c60bdc1bc351d981c050e04855c06af01ac00ddc0de606f90375c1cd455ee0e980e724739af03c73b4297d16ae8e2a039a03acc1d4e075e075521d801d568eaf475722558296e0ad2051b8c539149c304e0dab8e8e94f12a3e944b9027ec16f41a524d1f833d9609e22be334e8bd70d81062a45fdc1cf1296e39ee0a6089ca04eb0274c09d412191dffa15b8085c075642c4a227c15a43a600d250eb3075d03aa9085c0400447d22d5d0c5cbbcb071501cd01d4e075e03b003aad0eac8eb7444f82b48115c93b517090e8dc0cc086614663232a80cac0cb20344834bc0d4c0cd3055b8ef350b4c05a002d0831992812048242230123928fe88be05e9010290b68855202f8104a8a1122cbc9de438f96f6c38f9de241e011e348f2e47a9252dc3d0cb7b43be41ab90d6286b449ab035780d640d6a08c6bbb19d3d8e97876283b9a4657bb998d138abf86af01ab89cac1b992aa84f0a1d6e8b0e0eb90e8f45870746845b8117023e4ee9829841fb0746e1e4a54c22cbd57a509d302753ba39d8908fa85aba18b9178c0bc705e53a7987552ee643b141d5967903aae199e490e14be8a1b6d053b9443dd0eb487afcedcd15a607d203e883a281c960f7b03b601f385bde1d924457210010a60bac0077f2e8881136089e03cb210292a92082f02d526aac75c8059e03e623e991f348b16075b214518334ed8d17fc07d256f78764975f608ae422201e451136089e0aa482d5935560b2e0de107d88200a16b176a8894f04a901de00ed8adef0ec92ebec08880eca42f7026a937766f0e080285ac5da422a3c1f0e0f9316f78764975f60444078b217b9080cec7c59523b3b03e88ecb45bde1d9244572ebec0888089b044f0ec2478bcebe9766e873103a813959d9684e555bde1d925d7d822b908880e73444d82279d84c100511f6844104438b7bc115cbafb044d822781c6c954902f702d59165ceae611f68c5e42ca016581f8e2def0ec92ebec0888078e42f73ab986a3a49186a541981198c8caa0659019980d2c0b564dd285aa84cd05388aa4817b85c042d5a11f486604663232a819640666068b01a5835420b5642cc04829d3e840083b001d79d7141001475a076256f787649355a89ea1096102a14be8fb2477fa3e9d14363a554657819c41a94da0a756e3a291f4f2cec4ef92ebb6afd0a5f450da27a82002b7bc3b2488ae42220226c113c040a4aa48222c16ac9aab0755a2cb837823ade7556bac303d8a10015bde1d924457211101136089e02052552411160b5643c4a2cb8de14eadcd5444e550b20aa620a608f9e07bd0eaed144c3ada1ebe07ce756505fe4a9b056283302331919540cb2034b1bb29d5801f45d55c401d0e1886b2035886b3475b4eaa11dae8ad359553a955d5222b4c59524e560800adef0ec9222b90888089b044f010292a92088b05ab26aac165c0eab4de10eb796f7822b9115e8eb65d40a227c1136089e03cb255240bdc3a8002d526aac0b3c07cc47cd22c5c735e189f739f399f0801053044af81480e3ac22b9733c22be1a5e9b161a650f1e5d360f3289f08a5f847d222bd74e24a5a24142fee5bf668c2080088ae4457a11301116102a14beae1219e4219810cc28caa032b08f6119d64f860ca88caa03301e088657819884574337d248c19c61af611f20ccc06a62a970b5642d522cbc0b30baa6199e0d2b06a7ae1f8697a34c919540caf034a0353d7b8432b92010b89e5d96bb3a1836316e5dc410060ccc86684655019680d280d5209b885aa862f237981c2c15d718e70e0f4a0884fc852fa27384c3c593426a4297d0c9c0c9e0533014d00a6c33c955ff0b1f6369040045aba2a2c0f824d3a0a608a5635a306604663232a819640666035301a5970fc782452fc3b5c1ef439d11ce701f31739a8c47058783e69085c08730d66a219c10de06ae46afa1ac50d688d5e035801ac81ad40d7b036201b800e02070e036101c301bee109b1cee0297d5856b9f2079fa6801143439e74f042227c73680a3603302e731195405a627790530462f2bb80119e1a154639a29c80a5c1dbe5781a2af88a54297d0c5c89de050d0680173681e0843302cf2519540a522b8f0a5f429823179139e04e6078ba1e590bdc16a745fba291caeb4401d5db61c32610a3e9a0b1031b41f4d0a5f4317231790cc0b9ba465501470147606a6079fa3c5d18cc895f04678191018e69acd45ed9bce83302331919540cb20d9101a585a9c297d18bc863a064f0e6b8639c2c6d7be410010a60af72075b22898728439825cc90e64c3630399d0457a22b93d0438f2078ba222cd18423e90cc08cc659e4a32a819640666034b01209126616aa0b0cdb6214be85ac462f228d81474051e079fa3c5d0bdc38f24e2b8325c0c9033330d888d2e976cc297d1f4cb977451d014781e2eb5f25c79216203d042def115d08fa5cb0822bd115c9e821c7903c5d1116396a424c012090ccc8caa5c6d0400447d2297d0a7094f40683210291954044c2a1908fa452fa18b90cc0866246632cf2519540caf0659019980d2c04824294024cc149c079642d522d4d0f508b0f02c4018f018ee0f9a4475018842c6284aa0d1f8bcbdaf94100114be8b574317228f8166438f74330219850cc48cc659e4a32a80cac0caf0659019500d120d1606978199019a60ceb067b834e80d540d4a034b02adc16ac85861b6c03e99161e058803e62e409088c048e5c87220c809a295cd4267231d817a4089f04d9816d10acc8b9302e60626820022d5d081488c7444d8277834448bd202da215480acc85f0341d0b5747ff8d7c934448c0e02f522dfc16f404f45797a13f8313422bd115c84460f4103c5d0bdc1acd4e341649847d223ed14be8530462f2130871508541029d029f813a604ea03cb23c5d5c2433c8433021989198c8caa0657832c80ccc0cee068b01a880d4c06ac177c01a5826e20fa65c59a18e80a3c0c7359e4a14a00a4c048243d42122816640c3a05a9a2d5916760586062d238391abc06c006c7037980e240489464d22f980b3c2fac1f3508fa452fa18b918cc8a5219e4a28ec09049b22022705215753c100114be8eb65c4b229980a68137153bf8cf2429e80d52432d019a0355c098742002defc5bf6102a14beb6d542c30db601f4c8b0f02c403e690f98b81b466fa19c10ce28672465501958195e0cb2032a032e80ccc0ce60679034bc0d4c0ceb067b834381a4e0d36035001aa80cc4068406958352c59d838401c2eae1a1181c0a3a0313213d129b284fe4eff08fa452fa18b918cc85a005a9ab9c8166689da028e0245c4f3c23e914beb5f25c2a0e1050a3c277f445721261824423e90c5cb84a05a9a1684090485a006332302c17a4b9a60800b8440599a4f455cd88418152f08fa448d8ba813bfcbc05c144100111f48b5743172e0756e86040a42110defc704e35f24256016d170528b32063d831dc0904a77f4313224bc093005cc10a52e68060b862684ef025581e2e85ee1c10022b91134677a0ad40448176305fe85a9a16858244100111f4862e5bd70dfcc59d81a4144c5212a86e2037f5020521951195c8caa06578331c19a4066c034a01a701aa60ccf06a782d4d0b42048242d0031996fee37fb425635f285aba16d112bc89734fa5095b060737b885aba12e9bb4c23e914be862e4697a34c90d348caa0657819680cc00cc70669033a81a0c0694034e0354c199e0ce706a7832cc16a685a102412168018cc8a3e029c210011ffe37c904c3a262d6f7e05d60625810290c7c85ea444701339135e13220800b7c202052256812ae1e990f490f178200210086f7a95e40801056a5cf108fa44c52175818961284452fa18b91ffe05a00633228f80c7c85ea44cd8255977ec100111f48a5f431723ffc165c05a61b7b0dd71080437685bb78262959d88bab02eb0312c1a5e86984699234cd195406560657832c80cd80cea067b034181a4c069c068b834f819ce068a06a7819e8156e377b448b8246c12340b32029c2319917a60a5205278132013b404d05c8308fa452fa18b91ffe04824599a317c18f605385747812600be42b3a08008b574425810a0097437631b9585b482002261d3482884b021401a611a64865606578345c0d140ab7159704005ba0a34bd0d30869a4655019580cb40cb6068301a181a4c0cde0659810296e86098744c5a573c0bac08fa452fa18b9152c2e755cf9095a04abb5f28200214c116aeacec0d20a2629095404b61b88010290ca88cae4655032bc1a7e0d4706a78dcac0b68b72944b9828783d4412b012b6d7ca0a608b574317231790b688973025c02e680f5087964313223a814ac0c0a063b8305d18cc89de04ab019102c7c8f174639a3578148e6d6a0a608b5742d6212b812b4095702da23cfd3d320f1745c7825cc097008cf029001ea10f2c8a560d8882ddd0bd806120eea213f12136922f1b650400433323339199e8caa032b032bc1a8e0d17069f032b81a642ef81676069051e2e898a5b710102912b47a6a08008b574425810a012de04ba02da217000c4c9b25159f05304623814519ddc14c16d8c86664667a32a8195e0cdf034a0351c1a6405aa5b4103e990a28059e6aff36c24655019800d28490608008530432a0332c19ac066e0679033e80d180d1f069781a986b008caf032e0332819b60671033e0343c1a3c06a106a50da081f4c85141abfada216b1084021b4b02d590d2c8cb2066304d5408008b575b1f016d12bce84ac04ad85790d15c100111f4ae1d048b816a909048462434b2236815bc0cb2057f23318084c22ba0800b5f603d4227686c70367b08150b575676069055e108c4f44c5217017564100116ae862e46238d5fd6cc2098744c5a573c109c084b0214016d116f605be04f583cfd5cc007cc42ba2b874165e059802c0a31990c8cba9e08008b575b27ab8740b5486964659033186ca0365502da22df966742d5d09740aa604c522e482c0cd9182004100116ae8b56434b232c8198c364502da2d8f9109422ba16ae85c002e08256c0ae80f3f573007cc85aba12e8154c098a45c9016782c0c10010a608c5e42010d7f01f4cb57f5b020d86d0834082f02570256812ae0f3f478bab9800a4007cc5b0e015d118140c16431d031cd0a580c3a1999ae438dd41532847d2297d16ae862e44c3a262d2b9e097642da22dec0b7c09eb079fab9800f9885744dd402cbc0b300c6642412294c089c126a11f488de459f824b80b54869646590331845742d5d59d81a414627a2629095cbab20800b5a002052d7c4aa5c7a6878bc14c11a548d2e432b019680d540d0b1af203e990a2835e15abfa236caa4cb3b0348284ae4dcb053045aba311c0a28357f5ada013b028e207965aeaa12b85d2a16d211f48a5f45aba18b9131695cf02da22de816f605be1ae2214c4149e0a4e0633212095cea18fa14be85304317231790a708a06451b030c818cc863a063d831cd0ae80a5b03e622c7d99ec23e914be8b5744ad0d5f9130e95cf02da22dec09ec89eb429881470147409fe024126c8847a2858142b214408200214c116ae840204b90261d13148b7e1676016d11f4c8b9305c9014506afe846e02c021605140e8ad7570e813b109e2054c0ae904004205220b86b068b3f2a6508fa42412245cd51434acaa5cd5907cd42d5d1316898a55152256d8264297d0a608c5e5ab2229a80a180a171a78a3ad91e7e87a8453902c6c187c052c1673231cd611c8c1b06f926a78316414c135b434f14525829c814ec351d18470d569695a50d215a43555437121ac80e10d3a66a6ab54f03cb23ad9163632556a5308fb42982317914b40a5b052b0122518e687a845eb03ad916362e091701ac55c637e315f07072383d1e2e8d5e03580c5381b5c0db317e98f3f8298216b118bc8b77475b22c6c5c1232551a9481e5914b60be724352def3c110530462f2262d1314a7cb0255025b81e2e87a8426a214b0b26c37c91be686fa46fb237dd1abc06b003590359c1ad40d7b03620364c0da40db203700377c1c1c070e06cb836ac1c4c06c2036801b601bbc06b405690d3dd17540bb605d783ad916363119581281e591326cdf2377e07cc475b22c6c357031441e7f34e8436021b091abc06b2070701be8611c2e031d6d34c145d502ebc611c8df246f9a37d91bee8d5e03580359c1ad40d7b06cb81b700db006b4090c810b8698a07cc458b03ad93596109b0d88ac26461583083051b013b81e7eb02d03cb2cef981a415b81d6c8b1b05693119852fad1b0094234b142170d2c815a4d2e6183c2dde1d6c8b1b084d8b80d637e3333451b323c9a569ab8852fa3cfd0a1834ac458d8eb6862f2c6fc69408df246af01b800e080e0e0aea8316d0c28864068df1145470721c211abc06b206cf036a81b5c0db7037201bb81bcc071203710381815b4348e20ad0a6629e905680217023ed0a608c5e5a37a28d814f6347603cb2d1e01e2e8a4605238122518e6861c05a301611160c9389023b05568a5b8d1c03d44bee81e2e899219fc2d1c0643c1ea261323ada0a608a8758f10eb6852fa14c1162c123f0869851902270af6558df8c55c1c1c8e0f4384215a01abc06b00359035cc1b2c0d9e06d5036b81b6e0dd2038901b281b660dd706fd038780dc433e8079fa276c0a18121902170d088150eb43944d70be1c17eeaf6c02f403c5d36ce8956051b8225c347e22ba11f488fb452fa18b90f2c899319ed8cfbc1e2e9e0843302cf251954051c051d019980d4c04824633212580c880489448fb08d8298228d814f604004200a23ed0a6085ac462f210b867f8afba05230291c0f2c899319ed8122518e6b03453bf853d0168c061c09c48326916ee85f60a91816f047d295cf425502568171c89aa4205220fd3c543c5d132433ef59f0816b14efe14a759e226d5c096c23e944e3216f081141e5967b614b70a53a1ea1096c0c3e35d30eb6484daf86852fa285c1d6cae600f511b222ec30f3f44ed8cf6d5f74099202b52fa7847d223ed14be879659df214980a500b8f061d81ea135d28a0f425b023b835b08489465501228a864c25052fc1001115e88ae4445acfc981a09dfc0f2c898b57dd0255878bc297d0f2cb050654d0a5f42982317964aa0f9a458701f3166e48baa05df02ed829388baf1847237c91be686fa46fb237dd09d00d5e035801ac81ace0d6a06bd81b101b2606d206d9036ec0dc00ddf070701c381b2e0dab036e038980d8406d0038601b601bbc06b4084d82b6c604a079644c986d7066f81b11581e828d81e7e89db02860c0d165608526052386d603d44297d0a608a4b05390c0a81e7eb02702860c0d1146e3c5e14be8530491f8bd9563680efe42740ccb0667a8a4b053b0cd691c1c8e0f4384235780d6006b20360038581b140e1e0371038197efc297d18bc8c5b462d2307c1834060e032503cfd18e6850c070b238691c3694c806af0359c1ad407a846bd8364c0da4070103688361c629c0f175813ac5904c9c14c136223333086e238591c368d5e06b501b801b0e6c2a0a608e0e4384235780d6406c003711b0a8298228d814f60a7219448485c287c32d9198083c5d66360c5b4a260307c0f50b02d18a70f3f8200a297d1c1c8e0f4384235780d6006b20360036b81b6e06ee036f01bc00dc4303d056d8ca941e7e89db04132143010ac042a18a7014183d44297d0a608c5e42900291c1e7e850c1978a38391abc0e160639a17b817ee85f419748796886e242f828980e1745fba1ea10d600dab64bf0c5e4707235781b2c0dae06db8385813b60c73444f817b8115c8bf7581702f980c90bd9e11f488fb452fa14c118bc8a66194f238391c1e870846af01ac00d6406c006cf036a81b5c0db70377038580dbc06f003710c0f415b609db195822918148e04894639a12580b3c05ee05fba17d03d04079649da850892850120a08028a5f44c90ca94104c9ad1042b010a80f2c8506029307a88200a107010760af64579a30682a3e292a14be85ac486e2316d18b490be0a260385d1c34860e05fba1ea10d600d6705bba14981b5606d105d301e592d12271a08028a5f462f237c91be686fa46fb2421d1abc06b003590359c0bec064206bd836ec0dc00ddf0707036ac0d8406d003860377818e68c5a581e82b6c18740f3f43d42c0b464be852603cb25f680bdc055e055d820995e4a846815e7277f0a7a0c0b8629c08ae478ba225c62a209a604e3879682982317915f430be03e62c464637e31e3451b029ec14e431b4077f2c8f11be486fa4d5c035780d640704070701c3018b695d503200614852fa50d0641e8e0e4384235780d640dae06db81bb81bcc0e16038901b8861320ada17f481ea11e7eb02d02740c8784efe14f418170c538115c8f1758a88bee83cb4297d0b588526182701e595f740f1744ab06d5c4f12898751f4a12d80b78102248970401447da297d0b588c5b462d2451563880c3e061d838591c2e870c470d2c0b40f508b7746af01ac00d640d6705c382e280d700dd6037b036ac0d6206ea174106b2c09d031e6429301e592fca8837049382099112c84d235a3302e0457a1110bf2cc7790a608a76084da6c44a1a414c163a81b110543a1b810dc48d5e0359038580e104516149631c04d5c050d063888e0e4707a35780d6006ae06d7036f80ddc0de606d982b69877416b118b68c5a460f106c98dc0f3f86bda35fd1abc0d6a06f9038580e14451614beb1b4077f213a18d646b350d5c86b1435a235780d640d6a03809abf852fa13080a1831441704850d062ae0a5f58cb03c5d146e095618a709dfc0f50898b4ae7823a847d2847c430501178a60410050b5884ca18b201e5963080b77461d831691c1c8d5e0357036781b7c06ee06f30264c15b4c35a080288fb4298217b017ee8bde08ce8c59c104c842a023e2c5b5088804910457a12250cc08a57065501ea119cc0cee04c7a89e82d6226ad09ac899345c5841ec6cf410051074083709ad08fb429822968091285ee0200a23ed17ee919d04df826ad5e800491301506d246d3235780d600e16070791458200225b81134686e08008a5f451b825584efe14f418170579c0814888b115f0400452fa37c91be686fa46fb237dd1abc06b003590359c1ad406c406c981b480e080e0e06df8379c0d8406d00386037780d6815d5062da316915b40c0a030a230f81876063a03d42c3641e2e8a3704ab09dfc29e814c04a590579d5344297d0a608baa05df02ed829388baf1847237c91be686fa46fb237dd1abc06b003590359c1ad40d7b03620364c0da40db2037001b701b7e0de7071301b080da0070c036c037780d68109b056d013a0619c8a4b05390c3b81e7e850c61bf0401447da14c161ca082642150bfed08f88a5a205b0401420e020e808f889f2447504ee852fa3cfd61b20f17451b825596f84100561a8099317fd8bd004134100511f68530452d06ddc5fea122614be9b11451b0c2645fd2302d03d423cfd61808526182701e594f122fba1e2f277f0a7a2a2a852fa15b8610a0589477f21a450d248caa065781988114c04e80457a22b961060796444d011397c0414c1119e052118502c2391be486fa46af01ac81af606e003611a15847da5190242e143408aa847c861f023a8507c30f811d40a0f423e227b84edc1981198c8caa065901a981a145276260216b218bc8e0e4707a35780d600e1606d3051c8639c2ef8247e6b360b58b06645db02ebc16ee8df246f9a1be91bec8df746af01ac00d640d6706b5035ec0d8806e006ef81c381b2e0dab071301b080da0070c06ef01ad02136c09628c811385704850d01c1c8e0f43842426c1abc06b00359035cc1b3c0daa06e9038580e2406ca06eb837e81c3c06e25f910c3e5dd50caa5f010a5f452730488659a25cc0cb4069a0b690cdf4338a32a8195e06620457222bd1136be02088c08ae424c04828200a307c119e1a15023e22b6c08540af6441d88268200253d04efe098b44c52256965f453e452fc297d142e050c0f390c1f04678ba4c3164bd0012d653b611f68530462f2c068150e8a5b052d031cd09128b370465afec8200a23ed0a608c5e453905f68104c841c041d811f1600c0adb057b22bcd18a40c7f0a8f831cd091285f436b708fb4298231795f8a08e6047502648091284c0029209e00639c100508e808570583a2c29187cbb525fde047c57f6210a809281b4a104d08fb423201244ac2c1005301624ae0b38ba1e11f68530462f229c80a42052217d92122518e688e622a308fb429823179150e94b40639a325c0a5c0bf74244a1578157cbb9a11f68530462f22a1d59cc0a5b052d013b818e6848944652ede97b2abf141324be9e11f68530462f2bee914e40a5b052d031cd09128c1a05ed93e3847da14c118bc8a8745230291c09129a9518e708fb429823179150e852102911b548200a23b816169b49442d113b8200a14c10b588c5e57caa17d82a462f8745f3817d016ee8c73454f814880b340b8e4bf2a20f825a414c10b588c5e45fba2f5c17b40b774639a30ec14b60c9a4db3a53b0168c114a2d3c16b20a608c1f0d0aa233c5cc00a722bd10400447d219500cccac025ef08df746b501ad0d66cb824359a86ae48ce8357820e02fde0ad42ecb5dc7062e45ab216a9165e455e0bdc2fde0a60862e431d0291cb38cbba83d44511467dcbcb4114c08fb462f2bcf90b280b2b02cb0bd5d0f9c85ee0de1a2a685dca1c0a0f9c8401454d0bd211abc0df214a921c090d600d7206eb81bc00ac08af3441baed08200a1b981bac0ddf102a8158115e6841e104d0401441b9b5d979e24e557984a8391ebeaf3246af037c852a48e0746b3836481b8c4d8e0d9006e026c70f5f541d0cf3033e14d3835721ad11abc0d6a0380838381bee510e5e4814c2241c317a13aeb39e080288fb445d039a9282c1cf211f68c5e42ca02cac0f448c1f5c31053042752ccc8200a16b1151e0548079f22ad9183e06e84a0c0c5b84c3a13684554307c18b6941213ed0d3206a50b3b031441ac535806cba080290b411f70b574317234bc0d4cbb5a118e123a0a60853e0803a744426a434c859d89f020a608a770803a64584e3410015b10ae8f4223022a9113409b21660040a8200a2839141e885b12ff08cb125706b006eb8abf96159b30841d096a89050bfa829822f69750c14c10a440c1b09f506b239cf052120610530465382ef862bc3199185616d211f68c5e4326024f852f423ed0922225a0b588bb202ee0b7786fba35a80d686cc20a60853e3a2704014380a1c091abc06b00357037481bae082642ae020ec2b0c18b919be86724655032c80d4c0d4b03142313d185c0c2f06332302d205c14c15d2e317a173416d21b660c1b13e708fa5751862e847d2199819ac049a09050b3e059f922e82911bcf847d2297d0c5c8b32048d03199099c8a5209910a370a71065203280c7384b9830cc503c14c1150e84fa450504ee847d2297d1a5e8d324655032bc1a0c0ccf216f044a0fa625f9509ac84645c2908fb462f22d2c12540c8616752aa519bf04824599ab9dc18f614e259526b2e14be8a4e4d0308fa448b8246841b4297d0c5c8c664599a293c0a3814e20c5c8c77031e05c289c38a5f847d2297d0c5c8c664599a1918123614e2353e316a080288fb429822c7c183e08cf091f8316d1c1c8e0f4385235780d600d6a036001bb81b6606f006bf8426c08f8847204750239c09128adb0413214842be02bda0a60851418af09ea34570400447d2b8d9195406540333010290904889b02d093fa847d219780cc013914457232b9113c0caf35a508fa448d024582b942c6c56ac2e0916c61056832a232b919540caf034a0353c16acadf60b550b5642d5223e90c5c8b3e059f932c89191b8e862da15e91c1e86b00de105ac42e30550847d21951195c8caa065781980199e08af494b88ae8380a38191abc06b2070b01c20163645160bfca3b3059701c090ab806b006eb8562847d222bd115c888a374d0caf2b8308fa48ae062e847d218b9164c0b270b51277f131706604a971c5e847d2297d0a60862e4240828a814560516051781c800e7c0e7f076781eb01ece0f6a07b583dc81ee608fe0318018c45b868a16050d814301eee8758479d2329c1ebc859009caa1ab90d6286b446af01ac81ad40e0e0386037dd53ec14c116aead7e56c403ddd194e2d9144e9813a81e4e878856d6a195119568caa032b0337c19d40cef166288fa50b94b31e15a4b67208008b5746832341d0d088caa032b032bc19dc0ceb03388b300598a040a51f4a25bd663c10015b2a040a56602222c19d69042115f096f044d022b92a4a26de1ebc8ad31654acc682c60b6091c2ca80146af030ec918c297d193e2cec429c25344697c5a0c3734163056ac11454a47a44c852fa14c116aead0f168d83ddd194e2a4607af22b4c5a7c2d65432a232cd1954065a066f834180d34098a429c216d109700f2744e9ad2a852fab5305a9a098b44c52b5711a5e8caa06832d2b820022d5d0b5885b453bf02e3c097407884205217b83786895a1660a1c0515366b665a5c297e0800853044e9813a81e4e878853e0232bc0cec067816600102912de089a136f0ad216860b4c50ca88caa032f0198019be0cea04c5ab314095c088f115f0a5f56938262d0ce28caf0342014e154c22b6142c807588200214c112b604ae025603ce9081487884290010880bdc22ce37870a5f464f814e11a0c86844655032bc1a5e067106a50b3acd20c20bc205416181ebc8ad359f7040042982274c09d40f2743c429f014f968caf066fa19880cec0caa04572b3000ca8089a0815053043ac2b3c81eee8ca7028a0b34d0adc1ab128930a5f42982327c4ff2078842751eb08a2c8b5785aba8fdd0b8018a254882d5e55304e6e11f68530461f023a816360c5a470721c210e148d5e0359035a80d8006e206bf8426c08f88a8744651dbf83d8248fd663410010cc00cdf04572212c4c54ad5850800bfb480f254c0a8dc172026e44e543ac42d5d0958098b45bd099e91d08f3a84ab8222c267425bc2054b2b41f6487ec09b8a1a9919540660034a01d8916340fba42cf02b480b5088ae444f139482c6016400ec0b28226cc86ae4358a1ad11abc06b206b501c040e180df720ad277f0a7a04dc50d4c8d4e46a7a1aa1195406560657832c80cc0066c0675033d819f60cf30699019d01d4e2bf30759039a81c560eb743ae2b09513bc246d160f83aa95844040045aba16b158562b894380a1c091c0c8e0746af01ac00d640d6706d7037ec1c2c0d7706c5036981b660dee06fd038780e100dc6162202ddd171e05b442ac0b15d104e040a562ca12d812e42c4d0757a187862bc68ad0958261e080288fb42982209958908856053d8b1343748891e11ad0c5e460d8314c18e68be60ba904004200a2099588251ce15360bd7060f2bd585aba2e3c0b6884ae04c5a2de858700eab444584d1847da14c118bc85ee029002a1d3e8a1f4b0dd227d301836048942970c73835721ac51abc06b2038081c3082b43ab9583c2c1f1d550df246af01c055c4ca3355c4c100108028b5755fc8276834a405b451dfa2e3c36ae04aa04ad03aad08149b2e02110209911f685ac4de1a17b80a9c04490380a1c091abc06b006f9036981bae0dee06fd02ddd09ac8ac755eaa24a910b410015454abd711f4a8efd1866a9ce0a6085ac450f8289c0a24062a0757a3aa91d6e8eae55152a99c1d569bc342f701c050e048d5e0358037c81bf42bd711f4a8efd171e04aa05bba2a6c5c742d5d16f6a9be0b780b8e425523bf82982adc914e62bcb15e421d490a281cd20a608e66428a0e2a95e32a9187bbc14c157848ef34513aada82982aef90f7885141d652b8803af014c10ec48a1f0513814481d5e876013bf853d026e286a646a721aa1195406560659033a819de0cfb033a0a7741cd40eaa47572a8a954ce098f0755aadd8365c07564200a16b1378687014703235780d640daa06f90373c571a0826442b85701156c8be7209f04004200a209c1076a6663786ad0a0a6085140a4721444143c0e6703f603f481e948f5749b8a1a990d508caa0659033a80ce829c6478b0b5744b70a2790b906b6256c20e6707bb839980f780ea603a903bcc0fd80fd209b8a1a991954066003b127a7c566a1e4a55302a9a158a8ad5855f884580713839b81cfe074c03a82b5595448c5e862f24dc50d4c8caa03300ad001cd42afc46f921be91abc06b20380838380e180bfb42ff2316917b441a215a42aff1d570401447da21dc08701395445b811705656ab3442f7039cd15a4abfe0bfc87014703246941abc06b20dcb038580e10a9f615a4053042d6222bd55fe04440739a6f0d0bdc1ec703812381908f886b00359029ec0d940da603840135918b68b8b12d70400447d210f80e280e2f0390039680e6214f409b8a1a991aa48caa032d019800cd00ad20457a22b91136089e0ddf040a8457a222c088c693a272a1366157ba383926ea1c2218b68c5a4605030a85536870147032469420f20d5e0359038581b9e2a7d153b8ab5c55c88e3e0767aace8200223e91d5eaada1567221f810fe0e57072f852c845543b981ddc277f345f0400447d222c81166045a073d239dd140c950e13d508fa43172ab0955888a2e07b503dc80ef88f3a55210f4b83b001d78a7a41001080285ac555788f690ba40ab6441d820990844040a43ac03add0ec0075e09cea3ab908c0095a298104004200a16b117140ab6442b82099104e040a43ac2aa486550cfa83af01d8026e2a77f03532353919540656067da998954605ac839081d01498c16b10d5c86b45224a35781ad407010707037dc17f68c5b55450c5a85fda17f9173e6aca1be486fa46af01ac80e020e0e038602fed0bfc8c5b462d231f8834416b118bc8c5b462d230781836435a0b588c5e461d0187888dc25cc12b405044237040a820022d5d16b40b7e0d6c213d912e4046008150b5744ab052dc477e84c805bd1adb829823ffc0adc2a53072f01d380f7007e107ebaa9590a283afe1ffe135609ca8ebf820022d5d54988a8b03d6010b815a44d3a54648a2a07b383ddd0b1c2a0e4298214503ac42e480b94140a16ae86544655a32cd19540656032d0337c19ec0cfb034d069480b68897304c522e482814a8950f6c0fbe07e9216380a60a8ba428a075e8200226291316897204ad040a82982a87508b00714073f03a480ea4aa050e69042e047da14c154268486048703a990b1c2a0e428a0e6a9501a1cc40f740fc7150387ec942002fed2a368e0e46af037c81c2c415a0a608760428a04d589cac23ed26e2a77f0a7a01a991a9c8d4f435423549195406560657832c80cb406600675033bc19f606900679834681a640674033402b5c53b6890f02440399d0b1c29dd142002fed2a368e0e46af037c81c2c50720a6085141c570400447d2a75910fc087f1155053054bc2a7451f9685141d77053054e001ef01de60762428882878291c8f4a47aba4e5548929b2e02f401e4912ac14b73473053042d6231790a280a1f0513814480b1c1a2f07590a6990d5c8d5f4358a1ad148928d5e035801ac81ad40701070701c000e180df714d28bfb94c529a08a91840ac18ac864805cf8bea82002100515341377102a82099104e040a45aba3ab91d5e8eaa44b90262935b094a705c903aad0a0885ee02370669c3ae437c90df48d5e035901b980e02070c05fda17f91d5e8eaa454d0815437861b020755a1d5950709f0252a0a94c14b4a37c91bee8d5e06b501c041c1c06b405fdaa5a90b1c29312a3713953585296003de0a2b50d5c86b146af01ac80e02070c4899058e14a923819508086b203840316928981138061501e991ecc88db059f8aff85fdaa4c02ff423e90904848a149fa3f2d0b1c294305fda17f952608df746b501ad14a041c051abc06ae09ca8ebb94690a3ad0b1c2929549ba1c051abc06ae52630bfb42ff2a4c11bee8d6a035a04e54759442f90e128d670374016b115340bd7428f08fb4298216b118bc9356142002fed0bfc951b47072383d0e10870946af01ac00d640d670360036b81b7c06ee06f3037c81bfe0e1606bb81b281b6606f0037101ba00912901e08158548c18e68bea4a28819080c820b9f02e8817402a520ab6454f06954272a096a147a02a1d371c093751e108fb42982295c127c04ee0585827cc15b615000af50c5e43de03bcc51aa05fe42f40a38d2d641bea4898870c435901ac426cc280745abaa00537860b8f03c9216d10958044609a3070146af01ab9456c317918dc0c6714612a3290e028d5e03571366946321c310d6406b126cd244c46fba35a80d684d9a0a609a2f1403aa2c914ec0a7b1459a163850800bfb4a8da38391abc0df2070b244c92329ac2944e8263c515807924d9704e543b14163850800bfb45ef017d02a368e0e46af037c81c2c101e140283c391e1e896e09b908fb462f213284f80a87814472163826ac284005fda325c2a36a85c0707248bc244c23ed0a60a87e144221c051abc06c00244a14b85028a0f611f68c5e45fda325c50b8246d091306ae435a235781ad4070106fba44c820022d5d0b588c5e470b21c311abc06b20380838380df40bfb42ff22f780c9005f405f302ddd0b780b8702da28efd18ae05ca04ab83cdd0814845009bd053042d62a050507a858e14028a10017f68be60a8da38391c1e870846af01ac00d640dae06f9036cc0dbc06e202770548c16ee8a8742de029294f228efe20f2143e48d29b96879baa0e01eaea830458f076285aba25b8296e0987427602df80a048b920b6904004200a2a6850488e0643590373c088c2055045522099113451d217f6905645f3037c91be68d5e035801b981b2e06dc06e50379c1c4c0ab6502a89f2455742d5d0be8279e45fda12d80e02898746af02df84f7685b453f622e48d9b41e1926ac8f0e18740c5a470724168384416b11c2c870c46af01ac80e0206fa082185fe93eb077c85aba1a991a9e8caa06578337c1a6427c044c52262d1c6e84b827d507014703235780d640d8e06cb036dc1bcc0df2070b01c480e1027b707dd22d180b1406210477044ed28dc8c9a42709b8e871f04ffd4f808caf0d0927c053e5832bc0d04068406a7a5d485691c6984c5a12b13e3c2d1811dc51ba08008b5744c5a262912ae04b804b7a7818657019c41a64098b4256277e862f238584f60279e18e7058e21b90b57431722f4818ec05b446178626847da16b118bc86c006cb036781b540e1603890122513240c7342fa053b0138e84c0424f02e9864d417d048968d5e038082fed20428df3437d21ac00d640dab0368026493c041001080284aa04ab827d9081488d302110826820022d5d1316898a44ab812b012e6097211ff05b482fa09c68a518a5f85aba8ffc2da4100111f48a5f45aba18b91ffe25a75201896c04e96894b04a701c581cd6080b0d17a337d0ce086714339232a80cac0caf06590332c0ccc0cd60353033ac1a74068406958352c189e86284303031990c2c0c2e03230322c08e0053842d5228ec09048bd3024d211504cfc100111f48b5753712102408b00714039b039f80e840e92074b83a7c11fe26e5138089ca119540681069781a980d5805b4523f826291734097305cb812e0189e8d4a465781a104ba885a0191f0a5f429822d5d0c5c8cdf06830351c1316898a429c2313d0c508734425502558096c0a36028f030a817340c0a073ba16d10a220d3246578353c18cc861606170322c1d1c8e7a42d5223a80ad00744447da997429842d5d0c5ca6f146550337c1a8e098a4627a18a1173406460303016d118cc8d3246578d4f85aba18b90d020d2f02da291fc13148973025c014a9191c99fe08684bfe16ae869451f88d2b820022d5d0c5ca5df42a202a28151c0722072383a181dac0f5b03e103e281f2404040203016c04bd28c0a0303018240f3ca689134b09ac14d7c0b52434a234ad19540caf03530352818cc8646189f062e4647031990d4c8d4e46550195819be0d4706a302629189e89ff02cf0c36852fa18b94d3e0b5253530313d19160c664a04853483534297d1a8e8d4a4655032bc36448684280708fa452fa1a511a5c8caa032d019981a161403090508fa423f09a3119541b2205a9234a90cac06640347268a86638346c08c215c60c5c8598133f03199272886a6465501a51340414a04bb4168415a416aa11f488fb452fa14c10c5ca6100627a30a819160646030b030b81efe8f4e42870995c0904866646550337c1a0c069404c5a26290a7085aa4759a12a8096c0a3607bd215a011d42451458d014e814ec0a77052ba61e852fa14c1092c263704c52337d0ce28caa06578332c19ac06840695814e10b548a3602b403acd08e00f7a4475012691634044e07952274c14ac24515232a25e8200e9149361304b613190262d19be8caa4c3108fb452fa14c1095426184655034180d28053842d523acd146c0f7a42b4023a816342451429d029d814ee246d0244a232809f8847c4a2c0db38665833580cdc06ac04bb211c04be284d8093508fa452fa351d1a948d4b4655032bc19640ccb0333033580cdc0cf2067d01ab0375006620342019c8090484ec04c5a262914a6053844cb026684be28c2e0503224b8455418b912eca5ed464523d891e08323d08e009b60935062843522352d0cac0cb2033201a380ce4098b44ab240e8200223e916aea5cf523f8262948f48b9a043f021fc4ace313e14be862e4633214a80a3c14e2080088fa45aba18b9481605b444c5a26291a5e86984699225581954065606578351c19bc0cef06a78313d0c50860606332191819140c2e1221221fc0880080a04dd897685aba2d9816ce0e5f074f02d7c4816098b44ab2442820022d5d0c5ca50d12c1a2d9817fe0601072f83a7816b60b5f0dd62902c1a8e86a446a52262d13148caa032b032bc0ca80666065f033680d1c06620342034ac495ea4b202cc01029111e084b11550400447d22d5d4adc84090459022d8100e256043522352d0cac0cb2066d034380d1c067204c5a958415cc85c10a990400447d2957910fc087f0403095811a948caf47cf0a5f4317231990a54533e181e6aea0c508c0f49af0b57527c0955519540cdf06a382629189e8b9a4945062e432a019980d180d2f0353094a84a96062852879b38820022d5d0d488d4a46a5a1958195e0cb2065f01a380cc40d2b033902d491316898a5299010290974084b02da2303c0b8205744dde88aa8200218b91064041a02b8a15d10ad8860620a10400447d2297d16ae862e42cc02cbc09048c6645298943d0d488d4a46a5a1958195e0cb2067f81a100ce4053844c5a2629147e895b04ad08fe02da4313d1856928a14be862e4777068bd19be86704338a19c9195406560657832c80d4c0cff0342034ac1a960c4f4314218180c1292e2080088fa452fa2d5d0c5c8a8a054701f20080805ae126ba351d0d488d4a46a5a32a80cac0caf0659019980d4c0cda034701a100ce4098b44af2182415cc8570448b813c8165e923e14be862e4627a18a10c0c060912620257813168cdf4338219c519540656065781a9819fe06840695a4b8852fa18b90cd88cda466da32a80cac0caf03530341c1a5406800633219181916053845a92166051fc10011064041a15cd0400447d2297d16a4857242b8220cc12bc88bf027901209126614e2200e913211f48a5f45aba18b90c50a48d4607818180c12059802da234bd1a648caa0657833f81a0c0ccf06a79a8e824126a2c63342d5d0c5c8c4f43142303c0c0c05b44697a34c919540caf034a0353c24202d4a0ce4a4764659018181a9618a216ae898a51ffa2e68d8dc18b919be86724655032c80d4c0d4b0633230ac627c1b01241406c246c3a1ac81ad406fa070da44c8d888408448b6909b43602361d1abc0d6a03808386c82b414c136220a87481081b811b8c8d5e06b3838581c0e415a11d40509436e21ac01abe4e562042415a1b3c0daa2cf306ae435a235781ad4070106fb840842ff4100111f48a5f45aba18b94816098b44c52255c48368caa068301a501a8e1bac0627a18a10b688606034c234c90d34865606578196819ae0ccf06a7832cc18cc840a43230322c109c084b029c22d490934091b09050b574317234bc0b688bff030086eb10d4886560332034380d1c054c02b822b990b30118616ae8cdf4339232a819640d2f06a586eb02da4303c095806284edc098b91fd8400834d210290cb432ce1316898a44ab812e820542d5d1ed40f7209ffa34190d088caa0657834bc0ce20d4a02da226291734313e16ae8fff3527066211550cef137508fa452fa32ad195c86560657833bc199e04824227014a026f46e602d642e184b5423e914be86660677012090a50044e1377062e435301ab0191e319a080288fb42d624e55117404fa44f922e2c4b541de81d4c4e561d8e0e72273b040051df0b5787ff9a9b854582a380f5807c120a904d8133f06544659a32a80cb40cdf034d227a86e921ba91abc0d67038083868a49c68e036881e1a19540cf2067d013b0a38c14c11b6407010382027cd45f017fa0802853042d6213a80a40239544a7825480ee40eea07790848826a423ed14be8530462f287e44412236a42c9016500b2c0e53074901d281ece0f8707df03f1c0fc80faa455fa37591bae8ddb46af01ac01ad406ae06cf037c80e0406d40de1a17f119360ca70fce23f2d26cc044402c401e0909d004a142cd040142d628b18465c854802a483a1c0f94040c1080a8bb40890044a10e608d291abc0e16080386f0d0e048e06435801ac81aee0dd706f7035b84468234b021e223590eac7ba91a1414c116960dd6037b01c04157e9bc346530b3a829821b001b5c0e16080386f0d0e048e064703a1ac00d640d6706eb837b81b9e0dc6055fa2ad9150e88f73e7b04014298216b118bca301428888c550c04060403a8818d044c22320116f04fa8200a2d2c08cc0826435721ac51abc06b206eb01bd81ba688f20802a2ed118308b3837869007470b21c311c348d5e03590359c1bac06b10375153b8200a23ed0a6088b7045d2300873522eb827d227c912cc22f646af01c040e081bc3465383298613437481c2c10070de1a1c090d600dd706f70157111a436c9424036ce0802853042d623179459c1bc34653815003f92860203020898445b48db2504923578089258da0802a2d244f9a12c8104c88d64357235786bb416b118bc8602030204fa8200a1c050e048d5e035801ab81b4c1b88104d040142982206c103c0816113c2285814fe05400539814440a1c0510028906f0d27d007014381235780d6006ae0360036381b5c0dd206f9037ec1c2c0d7706d98375c1bdc0e1e1151a1128ffcc23ed18bc8b4b0244a23580ab82234055fa8a650c682cea080284ee04fba4864095409660217010a810a621ae449fa321d16760b2e03b12297d193e0b52434a234ad19540caf0697819c41a941bac113e01d781d6689ee343a68be1d548a5f42741a4182982897437868ca7054308988200e8e164386238691abc06b206b381b981bac06f6037e01be80dd42230055b210d0fcdc10d03b0c1128412404fa44650761847da16b118bc87014381238191c0e8d5e035801ac81ace06c006d7036dc1ba40df2070b035dc1b660dd706f70373c1bd60dc6111da18080c080634027d288f508940926158f0b4b059d1f3e8200a401c444a842a02ae015850894888618bc8b4b02b0a889855fc16b118bc8b4b055582ddd0ab8096602b0a2afd171c844a442905304f4f82a1d3e8a7cfa08028530453b0426c11ac08570200a2ad910ac22134f9f2317916960c7f167505ac45a5813f109f48966027722ddd0a129ba40311059182d62317916960bce05e7831bc18d41b34438121ac01b4c0dd706f7026ad157e844a167505ac42b7087d116e40e9a3d7f040142d6284c508880448022481128428821c442a4015240f94081e10e60878d0dcc9ec51b9f0ab6458f087511abc0e16080386f0d0e048e06435801ac81b660dd706b721d184af84fc86b5836c81bac043c455fa257c15dc0aef09f9053042a0014440a201bc3470321ac81adc10f20a60a19c453f8150014e605110de1a1c050e048d5e035801ab80d800d8e06f9037ec1c2c0dfa070f06f3c3d38076102d62317918e68b7747350100511f688264244a100518bc8be60555810a810a60856049fa19242ea486693dda1d86080288fb42982317942ca87014381238191abc06b0035901ab80d800dae06e9038580e240db306eb838781b9e10070de7831cd42f608264244a81550a5c1f30449ba05b8200a23ed14be8458045b822e81c4e0e7f074981d300ea009f2427d2128412be0c1f073923a9909d00c9f0f72810b8ec94100511f6853042d626f0d0bf88a860803a38590e188e1a46af01ac81ace06d206d901b981bac06b1037d01ba80ab80abf50a2a22dc11741d10427d2259815dc0b7742e80ab68f981ff8847da31790b280b2b02cb01d281f0e0abf46eb2375d0dd88d5e035801ac80d5c0dce037887bfd163c3aee11f68530462f284950b28074a07c381f9037828ca702a007be904048404421c8751423906d246d3235780d600e1603811ec19089235781bac070102b0a6f0d200e8e1a42ae2359c375437481c2c100702ae18a08200a14c141b820fa42a006f0d0e02870246af01ac00d5c0da60dcb88268200a16b10a9207ca0ec8262812aa6375a0802a0ef026b212c8104c86ae4358a35780d640dd606e99ff98200a16b118bc86d246d32369d1abc06b0035901ab81c2c0702036d02099378688d302590401d0c0413f20802881e10698835041929f2a0803a450502ac8328298414c10b588c5e430103018180e0604031b0831d0a801bc349cc18a08298282c837868a770543082d51abc0d9e1049013e9417620b313570da6436a21ac01ad40dce06eda09986d90826c27d482a84c9c1c091c0c86b00359036cc1bae0dcf104c84fa8200a2d2c0bf884e01049013e911a4209750430826d1abc0d8e06f782d1c085424fe0dcc0dd6102aa2bbc563c23ed41180489502aa54bc360436c90db48d5e0359037480dd87fe611f688d2057781225158e99250d81058a0555011d840aa8b0a4a4306e6829823aec40a68a86053b06f0d365c07014381238191abc06b0035901b001b5c0dd2070b01c481b660dd7070f0373c1d6e8401447da317915341ff9422481128104c8489502aa24dc1d5c9bcf0639a7cf915de0aee0dc2a13e917cc68ca08028857156d0401429827fbc0f408a9a100f06f0d365c07014381238191c0e8d5e035801ac81ace06c006cf01bb81c2c0d770365036980de00dcf06e302a1d26cc20314224880b5104c8adb42c51534862f26f093c68059a18e708fb4298231790892044a0235012250a5c0a5a0639a264c0b3404d4457ba18404b5c100511f6853045a5829dc0ca21007470b2385d0e188e1a470da35780d6006b206b3835a80da406e606eb01c041b1e06f8035881be80dd40d8702fe27fe10b141ff9422481128104c848942150214ceb2415702b0c10050b588ab6442b81740104c8b7742248259c26b410050b589f9b075ba2a683fb89007470b2385d1abc06b0037301c041b940ab642fe2215c0ba019a7155d0401462f26f0d365c07014381238191abc06b00359038581c3c0dcf0de782ad918e688570f1a21124413410050a6085ac45a5829dc194c1007470b2385d0e188e1a46af01ac00d640d6706bb01b481b640dd6037b01c040e0806dc0358836bc0df406d10375017f10ab81f9c422481128104c88d6059d02afd15360b77461302e7c0ba204fa4277210a8284c7dd02d6414c10b588b4b0f9807d7d14ee0ca60803a38591c2e870c470d2386d1abc06b003590359c1ad40d760369036c81bac0dea037b01c040e0806dc0358836bc0df406d103750361c0b2285fc42ae07dc11674844a04d5a13591326896620450401447da16b1157e8562454d8153808940b77461302099091288d605cf8174409f48476370d05304de1a1c050e048e0746af01ac01ace06c006d7037481c2c0d7706d98375c1bdc0dc60543a2accfa1c1128495c317911ac844a026b278d009f053263e6808d63e7b04014f9f27cd03e7a841c11ad055c157f08fb42982317916961f340244a2ce914ae0c7f2bd10c5e4225016703c6831ce11f68530462f22a683e541e4437870401447da14c10b588a770803a38591c2e870c470d2386d1abc06b003590359c1ad40db206eb01c040db806b106d781be80dd40d8702fe21570157e8561459b02bb815de04490244a13f109f4882644b3013b916ee88eb025f02e7c284c1005156c8af3442b8234c413423ed18bc9eed0cb207ac10b280b2b02cb03ea90f448a9a046782c78f59c1f610f488b1e3d5f053045430426d24166f0e3d44401e0b0c1ede03d201cf00f440f460f580eae8200a23ed0a609ec0445b811701174090e074d01d440e8c8e6a4a1b22a683d8e047c454306f0d0e0498a94358025981b6627ca1af68d7e46af01ac81c2c0e0608039bc38f5f2659075f423ed18bc9e9e4f5787ac10b280b2b02cb03ea9153408cf055fa2bcd30481bb23d447a8e0b588c5e43010301c0c0807d8454d0233c15ec84fa4379235a86db4401cf4fc1c310d6406b1272b1b2e272b0ebb03b095bd84b3018485c747a590a608f3f42888eb68eb1076d81ebe0e4b029821db01ef60e8a02f707a2d0a403cfe0a608f9f0f34a29d80fa407ce03e623cfd3d003ada0be8089f0f2d05ac462f2426d362206c046c32361d1abc0d6706b501b480e02070e03688386c17ee9bcf0639a17d017cc099305bba259826a423ed3ca68586058783ad90fa407ce03e623cfd1f3488cf0f13078651c2c8e1b4d84a35781ad408e603620361c3ac6122614be8f5e072503e6c0e8807d107cf03bf90fa407ce03e623cfd09d004a10f178eb68380a1c091c0e8d5e03580359c0d800e16070f03718379e0a874639a14b83c68844a091318080edf21ac01b3e0da636bd08cf0f13078651c2c8d5e0380817f90ad0042e3c2f08fb4298276f93bd606b005fba1b041b140e074eb18359c09128dc63b6f0c5e4f038c73847da14c11c2c8e1b46af035a80d8806e006c38758c150e8489452d071a83cb41398113e22ba080288fb4298218443bc21bcf4eea21c391c3c8e1f4388a12c81abc06b00359035a8104c86c006c7036b81bde06be036d01b183adc84fa4eb1876fc277416b118bc9dbe464b82f980d601b1105bba36cc12cc6c7211f68530435721ac51acc8d5e03590359c1b6406e0038701b080db0771209f8853046d9236cd0db48d5e035801ac81b3c06e103810369c150e8bf7426a226fc4c9c13e928088a87427722cdc14ae12260a608c5e437081c08150e8c9717ef114e0ce5052e150f0530453b814f8150c0ca6032883e7c0bdc1d8807af831791ef6076c03e901f380f988e8a079fa31cd1c2c8e1743862386d1abc06b00359035a81af606c403690363c0df006b106c3876183b183ada15a41c5e115f040142d622a3c0a921586080284d64224875b8413423ed121e74661ebe07d2079fa100509641ce346af035ec0d8807ce0803a385d0e188e1b435801ac81ad40d8f037c01ac41b0e082643e623ad9080288fb45a58233c3ac604894238811f110a60b1705a3893f8225168482982731c39ba853e07cf817b83a808724074381eb81f0e07ca07bf23cf9200e895f070b21c311c348d5e03590359c0d9806d206d9073851b5e06d104c721351119e099344f9225dc277474dc0f408faa03d8839380fb0074604af873b0803c100511f68c5e4e8e228cc0a34072103a003ced12be04d44369236991b4e8d5e035801ac80d5c06b606cd01b68131c89f24d6686cc010ac08d310f51d190e0687440e82c100511f684410443012200e6409ab4803a45003694100511f688b7045d024380ea2073c4803a27c91c2c8d5e1b65040142d62317939d81cee4301018100f4889f346d9236cd0db49bc606af01ac00d6406ae035b036681b4e098e426b26b34e64c73980f44401e1c2c870c46af01ac839c286b1359b1be30e70a35781c2c07ce200f040146b581b300da473320bdc1cd70e6c072f80f62733a397c3dfa0a6085ac462f21798179e0f4645fba148012be70ea384a1cad0f99098e4db48135910ac044910f504014298216b1129e04a804a901d99131c85ee387f08fb462f272c10a30051a039081d000f5c0f76079da257c0bdc04d44e2b9c3d8e4d017b81ef60401447da14c10b589ca0445b822e81216090e039e2148012be1c57386b1c9b471da257c38ae1be138171c60393305ee384b05ee03e70703911f68530462f26f8837c21c7545390291c148c1acd443381ab91abe86b146b3259251abc06b003590359c0d980d97036e01b080e1806d804c72122518e689db03240530908e4283e38e48d5e03571acd836901c0409a89baf0d66a264d0d6286b20da1089f0e2f08ae862f21ab90d628d5e035901c040e18101717ef05ee0e2b8f3f83302331919540cb2033301a5826da16aa080288fb4298231790a40095f0e2221ac01b3e0da6026b213510882051a04c9a2f9c09780bf749c5098e82d6236680e04098e42e88bf78290070e46cd46ff037e08d5e0da5070249c904d482cd01844304c501213e48db246d9a1b691abc06b00359036781be40e1603810369c1c3e0b77426a25a204c9c14c10b588c5e4301018100e6407a442900257c13e68db246d9a1b691abc06b00359036781b34070206d38263909a8964f13271c0c44af8f3f879fa100511f68530429006ff037f08441040d013591b4c86b0035b01c080bfc856a10f505ac42248234c37ae135a08029bf046af035ac0d9806d204c726da4dd8410050b5886ae06f90209916ee8a9f030902e391bf486b006cd021584c74233cde84219c8084100511f6853042d621480119e1bd0422082218135686d246d3a35780d640df2036d06c705bbc6f38d66c1668a0241ab90d628d5e035901b48363c06d004c984d486d9235780d5c6cc20bdc455a15a60a9a02f71538858b146484450482847d22458447c4e48381423e916ac85aa448d048f5111e86664655065e85ab26ea02d54215843d41b300da4164f131d0b57431722ffc0c00313a0b300b2f3645089e09050598206707014381238191abc06b00359036b81b660708027d2315d0c3c13ba372c2dde0964135a1be486fa46af01ac80e02070c08038bfa8b1a8e178298236b81b6e05094285214384edc12c80892135a0a1213ba0a6085ac4380a1c091abc06b006d7037c81b660b7744b301848d1bc2a1d30062fea0a6085ac462f217b017b60b7746f921be91abc06b2037001c30200e109f18e7044802f704d686cf036a81324271e0d808d8646af0359c0da406d104c989ab841d09a78d9e8401849d8c9a85ed81c38643c53385074297d139c09562b9f04894639a1870168c326a1ffe095a04ab011890bd40b320c7d083a09ad0d9606db825fc284c369d0d641b6a14be8a1b1d55040142982283d0a108a56042b097f86070c668627a18a11856060618cd0bdf191f059e02a8857e82d623179179605e60bf90401421b148b835721ac50d688d5e0359035a80e02070c06fb901e831723ffc191417ca11f4862e433301a988ad436c835e8861209f90c4f432a232a86a3c1951195c8caa0657819800d280ccf2483053046f921be91abc06b2037001b0821362a1e1c2c8e1b46af035a81af60d87084d847c8200a31790be8102b4639a37c91bee8641063f035781ad40ddf035a06b40413416b10d980db204c7227c90978097705bba13b91bec8d670db10530450f86b8528c8113844eda38391abc36ba0a608a1f05072519022709a9e1b6f1a8f14bf04e814bf155416ef0fff066f834dc130e898a44ad8bae866784828bc904018200a1070107615f20802886f2ddb04014218821ac413414c10a28316e0a608c5e428a10628ae00826852fa327c3b14544c803c38380e180df702982289c9ad418244af459b0205437c90df48d5e0359038380e1857b6170e2dde0a609395428a11938457a22b9105e68c216ac85aa42d093838457222781136154905ab24e0c2d5455245ab422780b424f721bcc8d5e1c1d0a5b2b811a341d550cdf069b8573c175c262e0aa404ba10a50b4602fa139e82da22eb91a5e8caa1a6f0a37133d04824633228fc14a614e214be8b57444d822b9276a06604330a1989198c8caa032b032bc19640cd6067901a241a2c0d2f0353033dc0ce20692068501a58156e13710d34014e134b205b4425d01548131485c80acd08fa452fa18b90a680531051d014700904844c03b0031990b4405aa424d223682c4c256c34a4898744fd89da82982289c26ac4d9a16ae895b027a22dec4c5c100111f4862e4633253d00d4c8d524205232a80cb406600334058ec45742d5d2bec262e0cc0866146550195819cc0ceb0264099e8d160a5f84fba13f10a1c13ba14be850c1d5d04ee43100c9a844d840a820022d5d094c686614361d8a16ae898a44c3a2df84af416b115e48af345c38233c613c297d181c0a3a0c7d0a5f42740781852fa13a07634102912b4261e08008b5744a58261c763423ed0a608511046782a1d08f8852122ab04014298216b118bc9a004547815200f8c07ca0795a3ded13a60ad30b588ab68298216b133bc89d3027501c701e660f36079721e590eac8ad3054d010e0272a86ae4358a1ad11abc06b206b501ae00dcc0dd606e9837dc156c855402ae02ddd17ae0abf42b0a2cd844b4673d337c1438439401f680fb80f9a49caa1ab90d628d5e035901c040e1810072d73071c079983cd80f2c8756456984e550d5c86b1435a235780d640d6a038081c301bee100720ad0c5e4cc7838ac1d6c8ebe03b082b4c153419a745eb82f68315219ae0803831cd0be82fee0b588e164386235780d6406e6037d18a28ccd0401c0bfc87014381238191abc06b0035901ab81ba40dd706e79990870b21c311c348d5e03590359c0dcc0dd6035881ba80ab855be11f6853042d62317931b88a7702a002a180ca20ca60c92064c832c8195d430103018180e07d2443b82a68272a8f0b43572357d0d628d5e035801ac81bbe0de7036102bd915e48478046582cb80b088489459d8125816a69422444d954982d6231790bcc0f9f456984e55312e17f2080288fb462f231cd1c2c8e174386238691c368d5e035801ac81ace0d6a06bd837581b1e0dab035881be80dd40d870be8064dd17de055c02b0a2afd106e049405970209909128422023a0214c092c1678127f0401447da5700104c855c2e190401447da317908820887072d81cc81c968c73456982a681c2c856146af0dd68200a23ed0b588c5e45e5817b817ae0beb0c8a21108110c073204e3a31cd1b5686b01c2f0401452fa16b118bc98f80639a385d0e188e1a435801ac81ace0dab035881be80da215c009ca82ddd13240826479fa1f44138c886f050d025ec2da23bfa0b588c5e430103018180e060405b781f4910ee0a9a021a04e550d5c8d5f4358a35780d6006b206ef8365c1b5606dc036802bd91324047804e32283c260423ed0a6085ac462f262f90c040c070399018d00fa49395456982a680d5c86b146af01ac81b7606e006ef81c040d840af642ff2426c11ec08cb02f701225149442e2080288fb42d623179313e844104438396c1c968ad3054d0628117ae0bda0c5482fed0be80be70639a2ddd29241c320b5887014703235780d640df206e782ddd0aa82ada2a6e15860b588c5e4c4aa2f2c0bcc0f9f45fba4e550e028d5e0d5d0a5f4298216b118bc97c946af01ab81ae606c006cb036781b540dd206f3037c81c140e16038904e5421360f3f43e88286830e485ee05eb82f682056099205bba31cd14b615c004e322e9cb40c100511f6853042d62600430c0883b054f85f41104c8b7745398296808e80be70244a2fdd11965fba080288fb42982317930468a7305130287811ec184442cd02cd818e6848942fa02d1817ee95c009c481c09104c84c00358020e8106e09c646d3013584c94100518bc982f4381238191c0e86b003590359c1bae0d7e06e305f95106e08264ae0217d017ce055c0639a18e8bbcc16b118bc8bf742fa02f9c18e68b774b44218401c3e857c435906f182d62605417ee8be702ae02ddd2d108e1e438821ac01ace06be037083768b8f41c091c0c8e07435801ac81ace0dd706bf037180ab85c7a106e047c421508268298217d014b60bf74543a381d1ace371a080288fb4298231790a780a720be805f68104c88ce041b85fb50b340b360639a12250be808e605fba515c23e431792fc80c7342fa02fdd0e0486b006eb81570563423ed0a608c5e4292019000912857c447301bc128b011f208028530462f2215810a615c04271217d013248a4718e7040142d6220ec153e082645bba2f9cae04100511f68a5f4298216b118bc86b806bd8364c1b7606e006eb0377c0df80701038201c382d720f3f43e8828682dd80bf742fa02f9c2ec086b2036101b400dac0dd303860426c0ab80c73431d016682f20853c053901490148e048944c90239808f888ce044b02b19153e0b7746fba35a80d680826442b0214c271410050a6085ac4b440321d16ee8df346fba1ac01ad40de7070581ad02ef2883b02bb015e0104c8474042b811f116148a1e188d0401452fa14c1158c971e4222020dc143c08f30457a20990f508c460330a331929648857032b032c80a380b0b469381a5816760b3316a704004200a14c10b588b4b0358836bc1b740dcb037a01be80e0c09db05bba2a7c2df28e17470d2386d0d600d6706b5036ac0df006d103750361c0ab8109b0b8985c79144c0a1e047983bf9188c172642110215c16168b3b05a5212582a920b53459702b19088808af43302198919540caf032a034bc0ce2040a44ad15f88200a2099229a083a041b82c29171c8aea158d0401447da14c1150e8a5a0244a232c166c047c4563210a8ab5c100511f68530429e029c82e0c08264467020dc08f88ac6447302cd8244c100510ac047404298215c0a0c047c42712311813248b0a426902bac563410050a608c5e4639a5a210b3406100523815f1171c88ce025a2219c413410050a6085ac42f702f5c17b40c270b6821ac80d6206fa05bba2f9c17f6855e055d815f111ec08ce0465811e8104c8a4a043382a1d1dfc8a560b4e87a8847da14c118bc86ba036101b400dac070c084d8264818e685f4052d8570017f689c742af02aec08a4857c4483023d814942a1e18bc8ad309caa2fed0bfc86b142fa02f68a8a41b991b9e8d5e0359038581c0c100705fda17f90be840b20b5886ae4358a35780d640701038701c3017ee968820450a5f42f4017b81e2e8956051b85a4d10be088b0ae688af847d2297d29d284460b112229c2bd293b50a7a22938241417b84c94317917ae0bf742fa13e6859b092b86af037c89bbc23ed0b5889c644e3a2e9808a4849e04730b0b84c909c6859d855245a9c1b991abc0df2070b0401c9bbc3199190e85a028430efe4433965e85aba18b9113608ae4330232a81a2c0d2f0353016d118cc855202d002f7c567c10050b588e4b074503dec0ed80f9f03e903bf9176405dc043790038200222bd108c115a17ee89be09a90bdb18e70af64579a31fc613c16b10d5c86b1435a235780d640d6a038081c301bee100728890dae06db8276c2834113024143ffc1d548eb645df8ebf83570826835806dc87ff81e1110ee1f420a608efe43d42289814ac09770284a26390d988d5e1b6f04004205210c10ca88caa1977040045aba581c115c960d02052195119568cb34655019580cb40cc7066f833d81a8e0cde034d011882b9e16010b6908fa4af3a113019be84824655066683302198919540caf0af1a19c4af942d5d16b4095b02eb01820098889eb4313227f84bb42d5d2be895cf2be314d02bd308af4a65898b82eb098b82eb05b48200a1080084213f218bc8c5b462d2306c838c4eb4200413b827d4100110bc0987442588ae8200223e916ae86540333034bc0814848242da22178089804ba299b15c318bd05f418e70c5e462da31690c1841c619540d2f0b6915c516af089709c506604330a32a80cac0ce6067595c683530c66826404ce84c5a17284c3c1920192c2c1a1a9e4dc608028853042b04e48200a23ed18bc85ee0569856590bbc102145590156827d0943846f9237cd0df48df746af01ac00d640d6a06eb01c041bce06c206e981c300d68100705fd21570157e856142cd02cd8106e0c734244a209908ec54462aca05fe4380a1c091c0c8d5e035801ac80d5c0dd20377037981be40dd706e7855a90ab8561212d6135a0802957b03ae22c381d6e8a9a055b2158510ae55ae080285ac4ab7a2a6c0a9c0a9a055782ddd104c8ada061d810a858541005156c85614555020dc4134100527d09438454d0555455b410050a608ca70803a4fa11c2c870c470d22a681abc06b206b381b981bac06b10375153d8555153b86af0df288a01007832a232b919540caf034a0333c1a9e13710a998b568200223e90d2886964655032c80ca806660663010290904888a115f0ab6442b820990ab804490ac30ac742ff2375d0d601c0a15542ada266016aa115e93ce0b5511401c1d0d5e0dcd0caa03531371852fa13a0139e3bda11f68530449b024e8543c411067745340330416b118bc860e060d1018847da14c10920092a150f0c5e462da3169217c8c1a032401be918e686b20e190bea462f232580c902c2e19f48caa19ed0666090508fa452fa18b9195c8caf06678353c09048c66428e0293ca7a423ed0a60846a448301248123c452e0828115a198c94b24659032781a1414e214be86544657232a8195e0d0606a7949d82f704d48200a271d0858271a080089560812a33a919d68caa032b019500ce0040a442f025c84c3c297d146e095604c3a337d0ce08caa032b033c819ee09da09e9053846550d0686550654851d0538861d0c7384572261d0cc48caf0ce30c8718e70e164386235780d640e0e037d144c82fa02f98260c297d09ec8cf6467ba32a80cac06a60683949d856d8af6852fa25b80a4c529e18340bda27c90a5f431721981198c8caa065901a981a14137106332293c29c4297d146e095604c3a337d0ce28caa065781a980d0813710a710fff0a4c01e110bbc3bfa1ffe0bbe02f007d0828a014447a54401c2ff41ac837d43b39187c3b7a28ac1c220a6085140513078682190826847da31790a300a33282f0d5e1bcd0b5742f88323d159e84de457d947a83350355c27d2123a142e05260a71050005cd861a82750275877b4339819dc50fe104e102a0844102a28d014c214be896e029305018298218840a58515614be85a00529141085ed8291c4d5c102912de26de18bc8df2437d2421d1abc06b2070701c3018b48c5b430e106082eb140a835806be86bf21ac870344e24161685094555097f82d622da818bc8c6705eb142382d6231692884316e0f608b0e0f650f7f458707be832b0d4e88258bf7885f0bfb8307018785bbc236c24d4263c4dbc1c051c0c8d5e0359038580e1043720eb88b0f0ec50e8f45878ea683602361d1abc0d6a07070386c8a2c1ca1161c393a1f548b0e1f6707b145870f66847d22cc8123413bc4822045685f50bf789d60b5385970b53847d2297d0c5c93df16a708fb44878122015a6415a1ace1c261e768c1f04678316d09f48e0f43580db382f88323d09bc8acf4615825bc553c2eac2da423e914be862e451d8147891741844643c28ec29c413390cc2865619d708fa452fa18b9145605160a710400432a033580d120d16020521269156e084f15970b5745a9a4ef1159c8acb49e8a2e58095816d215be18fa1d6e85880ec50c73430801668643c2cdc643c255c205428ec088c134227788b32063d90b785aba18b9178e05e4159d040046a7a4f31195e088b0657040a882f8bf68317231ec0c781346198c8cb20d2d040043532353d19540caf0330032b808ac88af444d139f837321ba11abc0d67070b01c2486e418b90d120d16035302adc18cc85f1159d040043332333d19540caf0330032b8115c885e273f0400434a21a5919540cb2032a01a241a2c0cc6055b822b915968424042f840a830e0c9a89b304e547554100510dc0866104d055c4380a35786e944330200c23e926f418ba0d60369a08008a5f42052226c115688ae44e7888f89b90e06861f82f9864d428f831f4100116ae8a8e0ad90b2f047d218b90b3004824334216800cb40d5218cd0b2f02cc122e832d066883732373d1abc06b2070b105783590d9b852fa18b90c9c0c9e18cd06604663232a8196406a6034b04cc05ab4100510e4086a104d08fb4298231791696051805190241c121404a4150f0c5e462da467420c22fde0b1c48fe080088af4457220b81094102a1dfc8bbe1f4d040045aba3ffc0a880a8a02a302a380e440e4703a083a181dac0f5b03e101f101f140f8e43e403e480b60132a1d6704014810a21b810cc400a08028826421e21ab91abc35ae11f4862e42d08168009048b3218cd0401452fa14c10c5c921909822326c0c9c0c9e064f831991f2c86a646a72145019540656068d81a401ef48434021c017780b200826491f81ab90d6286b443df235780d640d6a070701c301bee11ab08a28f7f884884bf125fe3dea176c0baf16ef04014810a10e08014100525dc1093041321ab90d628d5e035901c040e1810070977a413891544af43f8c14c1142c05110513029fc0a800a73029e023cc11ec079e477da100511f68a5f4849813a0104c86ae46afa1ac51abc06b0035901b100e020d8f036101c30245485a1059d84b050ccc8caa033001a50115c88af45ab2225c08880b2e049f824ac244c23e911f68482493112188200a4ae40f7c90c8241f0401452fa424c104c86ae46afa1ac51acc86b446af01ac00d640d6706b5035ec0d880ddf0380838381b1e06c20386037781bee109b0803843701f2c8f7a443b83bed09d00a1b094a922a822701118241423e911f68b3b0939a11b008f012834655019981a3e103c07a7248c01efe88e60244a12280b42120a11f68530433001a50115e8b56422202cb815a61056453d024ac091288e6054d02b6c579c23ed0a60847c44658233c0912879e424b049890ccc8caa0330022b9112e093f452d0227c795423e914be8482428e0494816ac86964697232c80cb40cc60685822b90a7088970525893f852fa18b9247a8b3203302331919540cb203530342818cc8c8e0a710caa0657819980cc40d2b05ab248f42d541ad1201848ea11f488ae491a08af835721ac51abc06b2070701c3086e424c81234120a1abc0e0e18b506180b010d5e0d8104824633219a10cb4354a0a608c5e47ff816a90d288caa068b01a7815948acb45ef0227c1e5485f244e98191020582fde0942297e091412261af68d7f46af035a81c2c070a21b90c7706458c6682b7120d83210a4a88ca048247bfc1b011abc1c0608028a5f47bd210d010ee0438077da2099094206ae46afa1ac51acc86b446af01ac00d640d6706b50364c1b6407010382038381c4c070c036c037781bee0ada03f82479517bc059e08cf240bc2d542b4c0a6085ac462f23f7d17ec8bfb44e9813a80a740a7a079521e2917ae0bda05bba25a818e6905f07cb230982388079e44f9a13b90c400c9a459d816a90d28889f065503458565c182412ac07f247eda3ff81fcc87fe07f3a3fec0fe88ffa07f521ff01fd68ff707f723fd80ff40ff307f901fe01fde0fde43fb02ae83f74316d18b48c0a0615015c1169c15fa0e028e0646af01ac81be40e160384109282cf0aca835721ac50d688d5e0359035a81c1c070c06fb90928217118a835721ac50d688d5e0359035a81c1c070c06fb91458200a297d1ef48434043b810e0104c84a103572357d0d628d66435a235780d6006b206b3835a80e020d9706f381bf80e180dde06fb82b6822d6115845ef04559227a14c20a6085ac462f2410015a60bda05eb82fed18e68b7744e9830fc0aa805d448aa0b0a82cc02cbc090485a218cd106b17ed05a018cd0ad30bfd08e6091308ea12fd0c66465506a6862f21920192c16121964352e0b5885d00aad0a5e150f055e12570401447da1198119442d20b58911f18bd05860869113f83732357870b410b8212244d2209409d31e550530429702d1849fc16b118b68c5a4307106c8200a16b118bc911903df22c380b100f7f47cb23de908700826435721ac50d688d5e0359035a81c1c070c06fb8316d18b4861c061d831cd0c182dde08028a5f4298218b918bc90cb44e50274c09d409d6029d03ca90f148efb42508437421be0f96464f82c3c14360f7f47bd210e0104c86ae46afa1ac51abc06b0035901c041c4c070c05698438017ec8bda0639a1910113e08ae43302331919540cb2068b01a981a140acb463322cec0a3c0c9a429c218840a4c3d3a17bc412a21aa10d421b9109e080305ac462f2316d18b48c1a03070416c639c425c200c4310200c424062f41005200e870c435903de90d620434218f0401484884319212e401e0870209a080290c146fba35a80d684252216a0401484e90ba82d62316d18b4860e20c70701083585fe852d0a87829c214a0241442c07bd41225104c86c2435906b18200a297d085c0438041321ab90d6284a106af01ac80e02070c085022f782056104a1e550ad317f70a5b150f0e0e46af01ab884a423ed0a6084a204a30489838621ac80d620826421c0f7a88350c5e821a0f7a8380a38191abc06b2070b01c2018b68c5a460d1071862f237c90df48d5e035901c041c1c070c05fba316d18b48c1a20d10d5e07070c5b862f21c051c0c8d5e0359037c81c2c070820c5061c18e705ac47070316917ae0c3b16ef0ad31ef50c5a483381920639c16b118b68c5a430602e7c5bbc316d20be0c7e18e705ac462da3169170e0c3716ef0d5e0359037c81c0c05fe48200bfb83172347c0d4c057e459f0c66854d8b7782cf03de916343dfe0bd82dde14be889f0273022b90acc902e0cc10caa0cc10bd716ef06560cc30d5e1af705ac462f22f5c17b4406211f488fb4236011c811d4048947bfa122815fc8b3f090505fe48158bfb82390489834a232a868b42328244c2f68639c16b118bc8be702fa02ddd17ac31ce14be8a3704ab04d185f38b7782d622edc0bb02dde0b588c5e42ff22fed0bd80bdb05bba2f98639c100111f48fff07b783e380fc0402e080285ac4258012c4801c35a86fbc102909048cae46578ccf8298231790ca20ca618e70b774413237dd1ad41ad2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 18688 22783 == neg 8 ||| pos 12 ||| pos 36 ||| pos 38 ||| neg 39 ||| neg 48 ||| neg 68 ||| neg 102 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| pos 12 ||| pos 36 ||| pos 38 ||| neg 39 ||| neg 48 ||| neg 68 ||| neg 102 ||| pos 103) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 18688 22783 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 15, 3] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 3, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [9, 15, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 27] (by decide))), (sz.lift (by decide) (m.upC 11 1 [9, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 45, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 63] (by decide))), (sz.lift (by decide) (m.upC 47 0 [43, 39, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 63, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 23] (by decide))), (sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [57, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 5 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 2 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 33 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 53 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 57 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), (sz.lift (by decide) (m.bitC 61 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 3 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 15 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 1 3 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 4 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), (sz.lift (by decide) (m.bitC 43 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 3 (by decide))), (sz.lift (by decide) (m.bitC 61 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 55 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 41 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 55 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), (sz.holeEC 5 (by decide))⟩⟩, ⟨(sz.holeEC 9 (by decide)), ⟨(sz.holeEC 11 (by decide)), (sz.holeEC 12 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.holeEC 13 (by decide)), (sz.holeEC 14 (by decide))⟩, ⟨(sz.holeEC 20 (by decide)), ⟨(sz.scStep1C 5 (by decide)), (sz.scPropC 6 0 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 7 0 (by decide)), ⟨(sz.scPropC 8 0 (by decide)), (sz.scPropC 9 0 (by decide))⟩⟩, ⟨(sz.scIncC 9 1 (by decide)), ⟨(sz.scPropC 10 0 (by decide)), (sz.scPropC 10 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 11 1 (by decide)), ⟨(sz.scPropC 11 1 (by decide)), (sz.scIncC 12 2 (by decide))⟩⟩, ⟨(sz.scIncC 13 3 (by decide)), ⟨(sz.scIncC 14 4 (by decide)), (sz.scPropC 15 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 16 4 (by decide)), ⟨(sz.scPropC 17 4 (by decide)), (sz.scPropC 18 4 (by decide))⟩⟩, ⟨(sz.scPropC 19 4 (by decide)), ⟨(sz.scCapC 20 (by decide)), extraU0⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| pos 12 ||| pos 36 ||| pos 38 ||| neg 39 ||| neg 48 ||| neg 68 ||| neg 102 ||| pos 103)) (b8 : f 8 = true) (b12 : f 12 = false) (b36 : f 36 = false) (b38 : f 38 = false) (b39 : f 39 = true) (b48 : f 48 = true) (b68 : f 68 = true) (b102 : f 102 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 24, 72, 76, 79, 97, 137, 205, 206] := by
    by_contra hno
    have : (neg 8 ||| pos 12 ||| pos 36 ||| pos 38 ||| neg 39 ||| neg 48 ||| neg 68 ||| neg 102 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 24/2=12 by decide, show 24%2=0 by decide] at ek; simp [b12] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 76/2=38 by decide, show 76%2=0 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 137/2=68 by decide, show 137%2=1 by decide] at ek; simp [b68] at ek
  · rw [show 205/2=102 by decide, show 205%2=1 by decide] at ek; simp [b102] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have b12 : CertH5.Sinz.extAssign p w 12 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, true, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b36 : CertH5.Sinz.extAssign p w 36 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, true, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b38 : CertH5.Sinz.extAssign p w 38 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, true, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b68 : CertH5.Sinz.extAssign p w 68 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (3, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 3 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b102 : CertH5.Sinz.extAssign p w 102 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (102 : Nat) = CertH5.slot 37 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b12 b36 b38 b39 b48 b68 b102 b103
