import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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

namespace C5Leaf
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (leaf 738254851)) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611)))) (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 13087334531))) (.fork (leaf 9866141827) (.fork (leaf 13087367299) (leaf 13087432835)))))) (.fork (.fork (.fork (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387)))) (.fork (.fork (leaf 20341569134595) (leaf 37933755179011)) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467))))) (.fork (.fork (.fork (leaf 20342374440963) (leaf 37934560485379)) (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 81922811273347)))) (.fork (.fork (leaf 81923079708803) (.fork (leaf 90719709601923) (leaf 117273036364967636236304517))) (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 39033266823171)) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 39033669476355)))) (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 91818415939715))))) (.fork (.fork (.fork (leaf 83022725570691) (leaf 109412615250051)) (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 22541666164743)))) (.fork (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 22541666164741))) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 79790579942186610048679940)))))) (.fork (.fork (.fork (.fork (leaf 79791760533807327459983364) (leaf 79791760605864921497911300)) (.fork (leaf 79791760605869320014209030) (.fork (leaf 79791760605869320014209028) (leaf 92919001325703)))) (.fork (.fork (leaf 110511187370119) (leaf 110512261111943)) (.fork (leaf 92919001325701) (.fork (leaf 110511187370117) (leaf 110512261111941))))) (.fork (.fork (.fork (leaf 110512261243017) (leaf 118482109776547054372307076)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))) (.fork (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011))) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 1155085)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 24740957888517) (leaf 42333143932933)) (.fork (leaf 42334217805837) (.fork (leaf 80999653353768227677749252) (leaf 81000833945388945089052676)))) (.fork (.fork (leaf 81000834017446539126980612) (leaf 81000834017453136398098442)) (.fork (leaf 112710479093893) (.fork (leaf 112711552835717) (leaf 112711552966797))))) (.fork (.fork (.fork (leaf 119690002524450360552145028) (leaf 43432789794823)) (.fork (leaf 43433863536647) (.fork (leaf 43433863667727) (leaf 81604190059559036492267526)))) (.fork (.fork (leaf 81605370651179753903570950) (.fork (leaf 81605370723237347941498886) (leaf 113810124955783))) (.fork (leaf 113811198697607) (.fork (leaf 113811198828687) (leaf 120294539230241169366663302)))))) (.fork (.fork (.fork (.fork (leaf 120295719821861886777966726) (leaf 1204243)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267)))) (.fork (.fork (leaf 45631544647683) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643))))) (.fork (.fork (.fork (leaf 1220629) (leaf 15944596496389)) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701)))) (.fork (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46731190509573))) (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 83417800140907063963435012))))))) (.fork (.fork (.fork (.fork (.fork (leaf 86321931657349) (leaf 99516339658901)) (.fork (leaf 99516071190661) (.fork (leaf 99516339626117) (leaf 122109329903209914249134212)))) (.fork (.fork (leaf 122109330011298504530632850) (leaf 122109330011298504329281668)) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447))))) (.fork (.fork (.fork (leaf 30238247673863) (leaf 30238650327047)) (.fork (leaf 84023517438318590189256710) (.fork (leaf 84023517546404981246148614) (leaf 84023517546408279781031942)))) (.fork (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823))) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559)))))) (.fork (.fork (.fork (.fork (leaf 118209782210711) (leaf 118209782145159)) (.fork (leaf 122712686017380005652349062) (.fork (leaf 1253401) (leaf 13745439023113)))) (.fork (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772))) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 119307280507029))))) (.fork (.fork (.fork (leaf 123317222723171364021371016) (leaf 123318403422882320981606548)) (.fork (leaf 123318403422878472489566344) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)))) (.fork (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379))) (.fork (leaf 1946378259) (.fork (leaf 1946378251) (leaf 3959660571))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 6107144219) (leaf 2080595987)) (.fork (leaf 2080595979) (.fork (leaf 3959676955) (leaf 1812094987)))) (.fork (.fork (leaf 3959644179) (leaf 6107127827)) (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 6107389979))))) (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10671579275)) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 14698111115)))) (.fork (.fork (leaf 14698373275) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173))) (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845)))))) (.fork (.fork (.fork (.fork (leaf 33537051025421) (leaf 51129237069837)) (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)))) (.fork (.fork (leaf 103914386186389) (leaf 124527476834463938610626700)) (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 34636696870935))))) (.fork (.fork (.fork (leaf 52228882915351) (leaf 34636696870927)) (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)))) (.fork (.fork (leaf 88521357615255) (.fork (leaf 88521357615247) (leaf 122606352326811))) (.fork (leaf 87421577519247) (.fork (leaf 122606218076311) (leaf 125132013540254747425161358))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1318945) (leaf 53330676293663)) (.fork (leaf 53330676293661) (.fork (leaf 53330676293657) (leaf 106113677910169)))) (.fork (.fork (leaf 106113677893785) (leaf 1335331)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))))) (.fork (.fork (.fork (leaf 54429248413699) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659)))) (.fork (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493))) (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389)))))) (.fork (.fork (.fork (.fork (leaf 55528088969221) (leaf 29140078338053)) (.fork (leaf 55528894341157) (.fork (leaf 88255274378863047984037892) (leaf 88255274414894044026257412)))) (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349))))) (.fork (.fork (.fork (leaf 125905424130181) (leaf 125906229502117)) (.fork (leaf 125905692565637) (.fork (leaf 125906229436549) (leaf 126945623585573977877397636)))) (.fork (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 30239724216359))) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56628540153895) (leaf 56627600613383)) (.fork (leaf 30239724199943) (.fork (leaf 56628540203047) (leaf 56628003266567)))) (.fork (.fork (leaf 56628540137479) (leaf 88859811084653856798556166)) (.fork (leaf 88859811120682653817520134) (.fork (leaf 88859811120685952352403462) (leaf 100617059377319))))) (.fork (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343)))) (.fork (.fork (leaf 100617059360903) (.fork (leaf 127005875364007) (leaf 127550160291364786691915910))) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 22542605918217)))))) (.fork (.fork (.fork (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)) (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))) (.fork (.fork (leaf 97318121824421) (leaf 128152926073696271925018760)) (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696961127348041973896) (leaf 128154696997156145060937864))))) (.fork (.fork (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)) (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)))) (.fork (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 59927477723179))) (.fork (leaf 59927477723173) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)))) (.fork (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)) (.fork (leaf 129363770408739961713229964) (.fork (leaf 129363770408741611181998220) (leaf 1433647))))) (.fork (.fork (.fork (leaf 61027123585067) (leaf 61027123585063)) (.fork (leaf 61026049777679) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)))) (.fork (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307114532419996532878)))))) (.fork (.fork (.fork (.fork (leaf 1450033) (leaf 62126769446959)) (.fork (leaf 62126769446957) (.fork (leaf 62126769446953) (leaf 106114751783085)))) (.fork (.fork (leaf 106114751783081) (.fork (leaf 106114751766697) (leaf 92487031319405306755432466))) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018))))) (.fork (.fork (.fork (leaf 1482805) (leaf 33538661834773)) (.fork (leaf 29140480991253) (.fork (leaf 64324987412517) (leaf 31339638464533)))) (.fork (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99517816152213) (leaf 134702322573477)) (.fork (leaf 134702322573461) (.fork (leaf 134702322458773) (leaf 131779851142528144019587220)))) (.fork (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)) (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195880447467618452) (leaf 1499191))))) (.fork (.fork (.fork (leaf 65424767508503) (leaf 34638307680279)) (.fork (leaf 65424633258007) (.fork (leaf 65425170161687) (leaf 93694038668630720082395158)))) (.fork (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150))) (.fork (leaf 93696104730989123407757334) (.fork (leaf 93696104730988573316399126) (leaf 100617327796375)))))) (.fork (.fork (.fork (.fork (leaf 135801968418983) (leaf 135801968418967)) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)))) (.fork (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)) (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558569))))) (.fork (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 66524816023605)))) (.fork (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577))) (.fork (leaf 94300641405253634983526424) (.fork (leaf 106115288719529) (leaf 106115288719513))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136902151184567) (leaf 106115288703145)) (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 106115288604825)))) (.fork (.fork (leaf 136902151184553) (leaf 136902151184537)) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011))))) (.fork (.fork (.fork (leaf 67623924949019) (leaf 67623924883483)) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979)))) (.fork (.fork (leaf 138001260044443) (.fork (leaf 35738221977645) (leaf 35738221977629))) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917)))))) (.fork (.fork (.fork (.fork (leaf 68723839311901) (leaf 95509714816837451367415836)) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885)))) (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087))))) (.fork (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)))) (.fork (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167))) (.fork (leaf 140200686117039) (.fork (leaf 64) (leaf 192)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4362592317) (leaf 4362592313)) (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 4362575929)))) (.fork (.fork (leaf 4362575921) (leaf 4362575905)) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 4362477601))))) (.fork (.fork (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)) (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295)))) (.fork (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 17248559293))) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 12953460897)))))) (.fork (.fork (.fork (.fork (leaf 17248559281) (leaf 17248559265)) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395)))) (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083))))) (.fork (.fork (.fork (leaf 124808731320451) (leaf 1613893)) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 55531042054213)))) (.fork (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 55531042086981))) (.fork (leaf 46734412128261) (.fork (leaf 55531042021381) (leaf 97926681079912863791333380))))))) (.fork (.fork (.fork (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 125907571875973) (.fork (leaf 125907840311429) (leaf 56630151028807)))) (.fork (.fork (leaf 43435608825863) (leaf 56630151012359)) (.fork (leaf 98531217821732469624815622) (.fork (leaf 98531217821735768159698950) (leaf 118211393167559))))) (.fork (.fork (.fork (leaf 127007486189767) (leaf 113812943986823)) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135)))) (.fork (.fork (leaf 127008023109831) (.fork (leaf 127008023044231) (leaf 1646665))) (.fork (leaf 57730333745223) (.fork (leaf 57730333745221) (leaf 57730333745161)))))) (.fork (.fork (.fork (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)) (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)))) (.fork (.fork (leaf 128106595147973) (.fork (leaf 128106595147913) (leaf 119310502109321))) (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103662177163849269384) (leaf 137826103698205960868233352))))) (.fork (.fork (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)) (.fork (leaf 50033081294923) (.fork (leaf 99740291233316286277107722) (leaf 99740291233317385788735498)))) (.fork (.fork (leaf 138430640403999518663131274) (.fork (leaf 1679437) (leaf 59929625469003))) (.fork (leaf 59928551710733) (.fork (leaf 59929625468997) (leaf 100344827939109294114947140))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939109294114897932) (leaf 121509793849541)))) (.fork (.fork (leaf 112713566560397) (leaf 130306155323589)) (.fork (leaf 114912724033677) (.fork (leaf 130306155323533) (leaf 130305886822541))))) (.fork (.fork (.fork (leaf 139034586759936223286427788) (leaf 139035177109791426989342860)) (.fork (leaf 139035177109789777520525452) (.fork (leaf 139035177109791426989293708) (leaf 1695823)))) (.fork (.fork (leaf 61029271330891) (.fork (leaf 52232104534031) (leaf 61028197556239))) (.fork (leaf 61029271330887) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726)))))) (.fork (.fork (.fork (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)) (.fork (leaf 100949364644900102929432590) (.fork (leaf 122609439695047) (leaf 131405532717255)))) (.fork (.fork (leaf 131406606491791) (leaf 139639123456720932223631502)) (.fork (leaf 139639713752531290929283214) (.fork (leaf 139639713815582235803828366) (leaf 1712209))))) (.fork (.fork (.fork (leaf 62128917192783) (leaf 62128917192781)) (.fork (leaf 62128917192777) (.fork (leaf 114912858317001) (leaf 140244250521373594172883088)))) (.fork (.fork (leaf 102158438020456222074355730) (.fork (leaf 140848787191137255437123730) (leaf 64327672078421))) (.fork (leaf 51133264076821) (.fork (leaf 64327403610181) (leaf 48933972254741))))))) (.fork (.fork (.fork (.fork (.fork (leaf 64327403610133) (leaf 64327672045637)) (.fork (leaf 51132995510293) (.fork (leaf 64327135043605) (leaf 102762974726248130400632900)))) (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164))))) (.fork (.fork (.fork (leaf 122610110881943) (leaf 135804653068487)) (.fork (leaf 135804653068439) (.fork (leaf 135804116066455) (leaf 142057860602721072089546950)))) (.fork (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414))) (.fork (leaf 142057860602720521998090390) (.fork (leaf 1777753) (leaf 53332287332425)))))) (.fork (.fork (.fork (.fork (leaf 66526963769429) (leaf 53332287332377)) (.fork (leaf 66526963769417) (.fork (leaf 53332287234073) (leaf 66526963769369)))) (.fork (.fork (leaf 136903762043081) (leaf 119311441666201)) (.fork (leaf 136903762043033) (.fork (leaf 136903761928345) (leaf 1794139))))) (.fork (.fork (.fork (leaf 67626206978075) (leaf 67626341195803)) (.fork (leaf 67626072694811) (.fork (leaf 67626072629275) (leaf 138003676356763)))) (.fork (.fork (leaf 138003407855771) (.fork (leaf 1810525) (leaf 53332555767885))) (.fork (leaf 68725987057749) (.fork (leaf 53332555767837) (leaf 68725987057741)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53332555702301) (leaf 68725987057693)) (.fork (leaf 139103053652125) (.fork (leaf 143871470702081848601378972) (leaf 1826911)))) (.fork (.fork (leaf 69825498701903) (leaf 53332689936415)) (.fork (leaf 69825498701855) (.fork (leaf 105785658223678075989245982) (leaf 140202699579599))))) (.fork (.fork (.fork (leaf 122609976598687) (leaf 140202699579551)) (.fork (leaf 140202699514015) (.fork (leaf 144476007398866557538517150) (leaf 1843297)))) (.fork (.fork (leaf 53332690051161) (.fork (leaf 53332690051153) (leaf 53332555800609))) (.fork (leaf 53332555735073) (.fork (leaf 53332287299617) (leaf 106390194929471084095537232)))))) (.fork (.fork (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 98)))) (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307))))) (.fork (.fork (.fork (leaf 7718363235) (leaf 6913024067)) (.fork (leaf 6913024035) (.fork (leaf 7718330435) (leaf 7718330403)))) (.fork (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))) (.fork (leaf 15369789603) (.fork (leaf 15504007363) (leaf 15504007331))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16309313731) (leaf 1193447346517305449837751713954)) (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 64328477483107)))) (.fork (.fork (leaf 57731139264581) (leaf 57731139264549)) (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 59930162520101))))) (.fork (.fork (.fork (leaf 64328209031237) (leaf 64328209031205)) (.fork (leaf 55531981545509) (.fork (leaf 107598678076773038304034852) (leaf 134705812644067)))) (.fork (.fork (leaf 128108474425541) (.fork (leaf 134706081079523) (leaf 134705544192197))) (.fork (leaf 134705544192165) (.fork (leaf 146289027247455171178430628) (leaf 1892455)))))) (.fork (.fork (.fork (.fork (leaf 61029942616163) (leaf 65427989127267)) (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 65428391780451)))) (.fork (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743))) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510))))) (.fork (.fork (.fork (leaf 135805324288227) (leaf 128108608643239)) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631)))) (.fork (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 66528037642343))) (.fork (leaf 62129454243913) (.fork (leaf 62129454243881) (leaf 66528037642341))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129454227529) (leaf 62129454227497)) (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 62129453998121)))) (.fork (.fork (leaf 108807751456828358694338600) (leaf 136904835915977)) (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 136904835899593))))) (.fork (.fork (.fork (leaf 136904835899561) (leaf 128108474212521)) (.fork (leaf 136904835670185) (.fork (leaf 147498100659037338362216616) (leaf 147497805479605312215908520)))) (.fork (.fork (leaf 138004750229731) (.fork (leaf 138004481728683) (leaf 1941613))) (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 62129722662957)))))) (.fork (.fork (.fork (.fork (leaf 68727060930637) (leaf 68727060930605)) (.fork (leaf 62129722466349) (.fork (leaf 110016824868412175078228012) (leaf 139104127590605)))) (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 148707174052606756505026732) (.fork (leaf 1957999) (leaf 69826572574823))))) (.fork (.fork (.fork (leaf 62129856897103) (leaf 62129856897071)) (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463)))) (.fork (.fork (leaf 110621361574202983892762670) (.fork (leaf 140203773452495) (leaf 140203773452463))) (.fork (leaf 131407143362735) (.fork (leaf 140203773255855) (leaf 149311710749391465442230478))))))) (.fork (.fork (.fork (.fork (.fork (leaf 149311710749391465442033838) (leaf 1974385)) (.fork (leaf 62129856946281) (.fork (leaf 62129856946257) (leaf 62129856913489)))) (.fork (.fork (leaf 62129722695761) (leaf 62129454063665)) (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336))))) (.fork (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675)))) (.fork (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635))) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109)))))) (.fork (.fork (.fork (.fork (leaf 68727597867093) (leaf 68727597867061)) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909)))) (.fork (.fork (leaf 68727329300565) (leaf 68727329300533)) (.fork (leaf 68727329169461) (.fork (leaf 64328208916533) (leaf 112434676557187077582389300))))) (.fork (.fork (.fork (leaf 139104933028069) (leaf 139104933028021)) (.fork (leaf 136905641205941) (.fork (leaf 139104664461493) (leaf 151125025727869210456785108)))) (.fork (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69827109511271))) (.fork (leaf 69827109511223) (.fork (leaf 66528440279095) (leaf 69826975162423)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113039213253971786519593046) (leaf 113039213253971786519593014)) (.fork (leaf 113039213253971786519461942) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231)))) (.fork (.fork (leaf 140204444672215) (leaf 140204444672183)) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983))))) (.fork (.fork (.fork (leaf 140204310323415) (leaf 140204310323383)) (.fork (leaf 140204310192311) (.fork (leaf 135805189939383) (leaf 2039929)))) (.fork (.fork (leaf 66528440393833) (.fork (leaf 66528440393817) (leaf 66528440295513))) (.fork (leaf 66528306077785) (.fork (leaf 66528305946681) (leaf 66527500640313)))))) (.fork (.fork (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950812216)) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 136905775554777)))) (.fork (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)) (.fork (leaf 152333840858011647692439736) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))))) (.fork (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8523849851) (.fork (leaf 8389615675) (leaf 8523833459)))) (.fork (.fork (leaf 8523833403) (.fork (leaf 8255332443) (leaf 8255332411))) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16846315707))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829)))) (.fork (.fork (leaf 68727732084797) (leaf 68727732019293)) (.fork (leaf 68727732019261) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460))))) (.fork (.fork (.fork (leaf 139105067245805) (leaf 153543024963568506460930236)) (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991)))) (.fork (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 69827243532351))) (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889967) (leaf 140204578889951)))))) (.fork (.fork (.fork (.fork (leaf 140204578824415) (leaf 154147487882384119948886206)) (.fork (leaf 141304358969537) (.fork (leaf 141304224751809) (leaf 4210947)))) (.fork (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4334095))))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4243717) (.fork (leaf 4210951) (leaf 4227337)))) (.fork (.fork (leaf 4276489) (.fork (leaf 4309257) (leaf 4227341))) (.fork (leaf 4243725) (.fork (leaf 4292877) (leaf 4210959))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260111) (leaf 4292879)) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4210967)))) (.fork (.fork (leaf 4260119) (leaf 4227353)) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657))))) (.fork (.fork (.fork (leaf 4342041) (leaf 4210971)) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659)))) (.fork (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741))) (.fork (leaf 4292893) (.fork (leaf 4210975) (leaf 4260127)))))) (.fork (.fork (.fork (.fork (leaf 4292895) (leaf 4227365)) (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4260135)))) (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4210987))))) (.fork (.fork (.fork (leaf 4243755) (leaf 4292907)) (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757)))) (.fork (.fork (leaf 4292909) (.fork (leaf 4309293) (leaf 4358445))) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 4276531)) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765)))) (.fork (.fork (leaf 4276533) (leaf 4210999)) (.fork (leaf 4260151) (.fork (leaf 4276535) (leaf 4227385))))) (.fork (.fork (.fork (leaf 4276537) (leaf 4227389)) (.fork (leaf 4243773) (.fork (leaf 4292925) (leaf 4211007)))) (.fork (.fork (leaf 4260159) (.fork (leaf 4292927) (leaf 4227393))) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697)))))) (.fork (.fork (.fork (.fork (leaf 4358465) (leaf 4227397)) (.fork (leaf 4243781) (.fork (leaf 4276549) (leaf 4211015)))) (.fork (.fork (leaf 4260167) (leaf 4227401)) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321))))) (.fork (.fork (.fork (leaf 4211019) (leaf 4243787)) (.fork (leaf 4309323) (.fork (leaf 4227405) (leaf 4243789)))) (.fork (.fork (leaf 4292941) (.fork (leaf 4309325) (leaf 4342093))) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4309327)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211027) (leaf 4276563)) (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797)))) (.fork (.fork (leaf 4276565) (leaf 4211039)) (.fork (leaf 4260191) (.fork (leaf 4292959) (leaf 4227425))))) (.fork (.fork (.fork (leaf 4260193) (leaf 4292961)) (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4211043)))) (.fork (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347))) (.fork (leaf 4358499) (.fork (leaf 4243813) (leaf 4211047)))))) (.fork (.fork (.fork (.fork (leaf 4227433) (leaf 4260201)) (.fork (leaf 4276585) (.fork (leaf 4227437) (leaf 4243821)))) (.fork (.fork (leaf 4211055) (leaf 4260207)) (.fork (leaf 4292975) (.fork (leaf 4227441) (leaf 4260209))))) (.fork (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4243829) (.fork (leaf 4211063) (leaf 4260215)))) (.fork (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601))) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243835) (leaf 4292987)) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453)))) (.fork (.fork (leaf 4243837) (leaf 4292989)) (.fork (leaf 4325757) (.fork (leaf 4211071) (leaf 4260223))))) (.fork (.fork (.fork (leaf 4292991) (leaf 4325759)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))) (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755)))))) (.fork (.fork (.fork (.fork (leaf 4563499) (leaf 4424069)) (.fork (leaf 4440453) (.fork (leaf 4407687) (leaf 4456839)))) (.fork (.fork (leaf 4505991) (.fork (leaf 4424073) (leaf 4424077))) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4424085))))) (.fork (.fork (.fork (leaf 4440469) (leaf 4407703)) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4522393)))) (.fork (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475))) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424093) (leaf 4440477)) (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4424101)))) (.fork (.fork (leaf 4440485) (leaf 4407719)) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257))))) (.fork (.fork (.fork (leaf 4506025) (leaf 4555177)) (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027)))) (.fork (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4407727))) (.fork (leaf 4456879) (.fork (leaf 4407731) (leaf 4440499)))))) (.fork (.fork (.fork (.fork (leaf 4473267) (leaf 4522419)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4407735)))) (.fork (.fork (leaf 4456887) (leaf 4522423)) (.fork (leaf 4555191) (.fork (leaf 4424129) (leaf 4489665))))) (.fork (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825)))) (.fork (.fork (leaf 4506059) (.fork (leaf 4424141) (leaf 4440525))) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4424145))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489681) (leaf 4407763)) (.fork (leaf 4440531) (.fork (leaf 4473299) (leaf 4522451)))) (.fork (.fork (leaf 4407767) (leaf 4456919)) (.fork (leaf 4538839) (.fork (leaf 4424157) (leaf 4440541))))) (.fork (.fork (.fork (leaf 4407775) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083)))) (.fork (.fork (leaf 4555235) (.fork (leaf 4424165) (leaf 4440549))) (.fork (leaf 4407783) (.fork (leaf 4456935) (leaf 4506087)))))) (.fork (.fork (.fork (.fork (leaf 4424169) (leaf 4424173)) (.fork (leaf 4407791) (.fork (leaf 4424181) (leaf 4440565)))) (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803))))) (.fork (.fork (.fork (leaf 4440571) (leaf 4489723)) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573)))) (.fork (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 9663807499))) (.fork (leaf 9664815120) (.fork (leaf 1204235) (leaf 1138707)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723)))) (.fork (.fork (leaf 1335435) (leaf 11274616843)) (.fork (leaf 11543863340) (.fork (leaf 12080021515) (leaf 12080734260))))) (.fork (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))) (.fork (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451))) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635)))))) (.fork (.fork (.fork (.fork (leaf 13422911560) (leaf 13690830859)) (.fork (leaf 13691347020) (.fork (leaf 13825064971) (leaf 13825564750)))) (.fork (.fork (leaf 745483) (leaf 1794059)) (.fork (leaf 1138779) (.fork (leaf 1794187) (leaf 1925131))))) (.fork (.fork (.fork (leaf 1925259) (leaf 942091)) (.fork (leaf 1990667) (.fork (leaf 1990795) (leaf 16643981323)))) (.fork (.fork (leaf 16644137080) (.fork (leaf 9663832080) (leaf 9866182672))) (.fork (leaf 83572547584016) (.fork (leaf 9663963152) (leaf 10939924496))))))) (.fork (.fork (.fork (.fork (.fork (leaf 92368640737296) (leaf 94567664025616)) (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 100065222246416)))) (.fork (.fork (leaf 9664159760) (leaf 12550537232)) (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 109960827043856))))) (.fork (.fork (.fork (leaf 112159850332176) (leaf 113259361976336)) (.fork (leaf 9664421904) (.fork (leaf 14698020880) (leaf 15771762704)))) (.fork (.fork (leaf 9664618512) (.fork (leaf 16308633616) (leaf 136349106503696))) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739)))))) (.fork (.fork (.fork (.fork (leaf 1335315) (leaf 1204259)) (.fork (leaf 1335443) (.fork (leaf 11274616851) (leaf 11275493416)))) (.fork (.fork (leaf 11543928876) (.fork (leaf 11678146606) (leaf 12080021523))) (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526))))) (.fork (.fork (.fork (leaf 483347) (leaf 1531923)) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883)))) (.fork (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13690830867))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13691412556) (leaf 13825064979)) (.fork (leaf 13825630286) (.fork (leaf 745491) (leaf 1794067)))) (.fork (.fork (leaf 1204315) (leaf 1794195)) (.fork (leaf 1925139) (.fork (leaf 1925267) (leaf 942099))))) (.fork (.fork (.fork (leaf 1990675) (leaf 1990803)) (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 10200834072)))) (.fork (.fork (leaf 10939990040) (.fork (leaf 92369177608216) (leaf 94568200896536))) (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680)))))) (.fork (.fork (.fork (.fork (leaf 12550602776) (leaf 10201096216)) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 112160387203096)))) (.fork (.fork (leaf 113259898847256) (leaf 10201292824)) (.fork (leaf 14698086424) (.fork (leaf 15771828248) (leaf 10201489432))))) (.fork (.fork (.fork (leaf 16308699160) (leaf 136349643374616)) (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11543085091)))) (.fork (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678))) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12215148598) (leaf 483363)) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067)))) (.fork (.fork (leaf 1597475) (leaf 1335363)) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883))))) (.fork (.fork (.fork (leaf 13825064995) (leaf 745507)) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211)))) (.fork (.fork (leaf 1925155) (.fork (leaf 1925283) (leaf 942115))) (.fork (leaf 1990691) (.fork (leaf 1990819) (leaf 16643981347)))))) (.fork (.fork (.fork (.fork (leaf 16644333688) (leaf 98967321215016)) (.fork (leaf 100066832859176) (.fork (leaf 11274772520) (leaf 12550733864)))) (.fork (.fork (leaf 11274838056) (leaf 13087604776)) (.fork (leaf 109962437656616) (.fork (leaf 112161460944936) (leaf 113260972589096))))) (.fork (.fork (.fork (leaf 11275034664) (leaf 14698217512)) (.fork (leaf 11275231272) (.fork (leaf 16308830248) (leaf 136350717116456)))) (.fork (.fork (leaf 95669054717996) (.fork (leaf 11543207980) (leaf 12550766636))) (.fork (leaf 11543273516) (.fork (leaf 14698250284) (leaf 16308863020)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136350985551916) (leaf 100067235512366)) (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246)))) (.fork (.fork (leaf 112161863598126) (leaf 113261375242286)) (.fork (leaf 14698266670) (.fork (leaf 16308879406) (leaf 100067638165556))))) (.fork (.fork (.fork (leaf 12080078900) (leaf 12550832180)) (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 109963242962996)))) (.fork (.fork (leaf 12080341044) (.fork (leaf 14698315828) (leaf 15772057652))) (.fork (leaf 16308928564) (.fork (leaf 136351522422836) (leaf 12214296630)))))) (.fork (.fork (.fork (.fork (leaf 12550848566) (leaf 12214362166)) (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 112162400469046)))) (.fork (.fork (leaf 113261912113206) (leaf 12214558774)) (.fork (leaf 14698332214) (.fork (leaf 16308944950) (leaf 136351656640566))))) (.fork (.fork (.fork (leaf 548923) (leaf 1597499)) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683)))) (.fork (.fork (leaf 13423304776) (.fork (leaf 13691740236) (leaf 13825957966))) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 1925179))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925307) (leaf 942139)) (.fork (leaf 1990715) (.fork (leaf 1990843) (leaf 16643981371)))) (.fork (.fork (leaf 16644530296) (leaf 13422362691)) (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13825065027))))) (.fork (.fork (.fork (leaf 745539) (leaf 1794115)) (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 1925187)))) (.fork (.fork (leaf 1925315) (.fork (leaf 942147) (leaf 1990723))) (.fork (leaf 1990851) (.fork (leaf 16643981379) (leaf 16644595832)))))) (.fork (.fork (.fork (.fork (leaf 13422518344) (leaf 14698479688)) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 136352864600136)))) (.fork (.fork (leaf 113263388508236) (.fork (leaf 14698512460) (leaf 136353133035596))) (.fork (leaf 14698528846) (.fork (leaf 16309141582) (leaf 136353267253326))))) (.fork (.fork (.fork (leaf 1925211) (leaf 1925339)) (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 1990875)))) (.fork (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 16644923512))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 112))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2dc98bf6822226b930b8312e4c258c3e6539c98f2e87ffc14461f3305c9878f4120536c993e08761a4d93084d0f91829f42c7a15dc9164c797411a61fff04518328c11860ac31e844c3262be21fe50494879243de1374984f8859743f12177095a4c27c411a60c8b0fed88cc4111135499078835624a93097305f54e526180215f1046385b1c2d7617bb055d857ec3df621c106204c92643120c009124c79cc16e608f304b985dcc19e6175b061d82e6c7ba13f89867a87bc42d8e17bb0f7d4ee2618da3c8895c4c21ec3d8d338984b987dcc15362d8986368d6c42cba398985f68a6266a120a5c98c4c31b45c112189855d8fa262d6a0c409744c7c6c153609730fb987a6c3fb60cdb17f84f22613e208d31ad88597414ba0bed1844c3474123a3f09844482f4c13160cf30b1d4ec2641c208009584cb8042b353309866185b0c7a1315dd05c182f4a6a1309f104698322c3fb6310994d88222242133ec106204f8262d7615c69704c27c411a61e7305b9825cc2ee61f1b0b45830ec6b62165d052e8a026736208889804c78a4125215889ff8c56cc11292ff190208f7426fe30bed13f8c26cc17a53bf184368597257e308890b6885dc247e30c01055d8309c124e0c410ae685ec42d6a09ac90f8c234c3ffe086d10208328c114616530529858cc2d660bd29678c200418da177105b8827442e6209809078c561c1376170697b8c5aec178d37718f8d825cc3d3623511c384cdc63e360a9b1eb8c25cc3ee61e9b0fed8336c7ba1297185b88232414b92171861a85da42c621dc09b38c300419b208d90bb482a6418812271969887f9278e30c010bb082584188124718bf68592270e31e5d0fff8326c153617730fb982d2c19b616590f2c8328c1146157d16d8c7cf42bb935b18636896c62fda165c9cd8c2fb453630b1d05e94c6c610021e5d0f3987a6c3fb63dd1046d85dcc16961e590b2c876a417520981060c8577251631f1b054d825cc3ee61e9b0fed8336c766323511ee84acc618da165c9998c32d416992331860e82f4a7a630c3506204b4c616721595049c494c61ad20cd89c98c7ffc194608a30fc18310c6c612e3185f687cca6c631e5d046987ffc198616c31118c577417a6159b1a18c5dcc1875243184f885f9418520a290444480c61916168b04c5825cc2ee60cf30bad8566c2c763dd18f2e8234c3ffe0ca3045187e0c188621d18aee8fb463e860bd29768c57741186171c9368c25cc12961e589568c5f942b4a15a9044a876ac2f5609730bb987a6c16962351062c4fd462ca62f5199288236a6ea309730ed549d4646a23b519110876aa56a30c5d19a8c3474111123518f2e87ffc2ffa2c109aa8c7f9419b21f5904bc82e6262a308130ec2485463ae61eea9f28c7b3419e92e519bd087a6a6ca31f1b13d082a6a74a30c9b05298c9462ee61dda9128c336c78a31f73054d4b1462ee60c9a9a28c316410421e589c28c7c4c3c892851854d8297260a30cf51028c5aec118d3f918fe6859225f231e730479825cc19e6175b05cd8bb0247231e7304c04f64619a628a10fa985d4c11c60d1306194c6462de20afb04fd85aec10f61f670bb38ea8255231e5d0fff82cac6bc21d730bfe8266c2bb9389184008797410321fe90aee826046e230b9b1388c33cc11e53b118bd987f0a56231dbb06738a2824623095d0fdd8c44410f609a7061e4e44618620a3114804c44619a60abb0add8c6842d761dbb06898259c19ce0c33047187d4a58230c030aee4d04615f609fb0b5d821ec3ece1767145087c4c2ea537e18af885bc43de215b104188562247c309851ae08294a5bc309730bad4d7861a560b2b04b9875cc2eb6099b17604fb8610da27209770c7ec41ada16f09370c273412593ae1840085f942c5208950ed585eac12e617730f3982d2c2cb220e18f508768413012f6196b08316412960b4b04b985dcc3d3608db17604b58610023661176087a6c1736097306798252c11e62c609b30c20042eb608db04b985dcc3ce60b4b1630c2604128216589230c25743ffe0c23061e85a0c194e16bb04334de8612e61f1a93d0c25cc3ee61e9b066d8bb0247431f690bb48b686187a35a18f4c831024b431fab065187dcc19b531a1855d856ec2d761dbb04b38339c754328a10ba94aa8651421f529950c7da4187922a184d082e8413012ca194508295269430cdb044a87dcc3f5528a18ff28334c2ce60a7306194bc867c0216a69b90c8c84163527218f31877e4684216529990c5d6c194523218eb98266a7a4317690fb48f8826a431dbb0b53494863bda165c9c90c300412ba0d6905b48f88618822e21861e8d8863f76087b04d34e8862d760ca69510c5dcc2ed532218aee8888612e61e9a9e10c594c2bf234218aed875cc3c5538218f39825cc3de530218bec87f6414861e1097e0c2d043c2137c18583823624f8316bb05834ef063ffe1fd9065187b2c7b831d730fad4b706167a16529ae0c34ac12e609da9ce0c25cc1a5529c186538c7062d760afa90e0c5bc47d8309b10ac44bb063cba34410fff49b06118615dc9d60c5f943ffe0c790f6187ae27983164305914b3063d320c3c9a60c257419061703061e4a30610021e5d0f3a859d45682097d04c0857542bb92b418f2e87ffc3ce608f304b9833cc1ad6175b05cd859d411460ca304be85cf42bb9264195208228a7483175b04514a9063cba1e750b3a87b5412fa15dc9a20c228c194608c30bc18577260830899046c481063cba1fff0efe87ff42bb92781853d87702770309f10469823b419da0c5c9ec0c27c411a615d30ee982222730309f1043f87b7c1111218184ae87c0c1a060c3c9b40c7ffc199a0a4306514aa063ffe0acd0f01829d2790308830581830f2690317bb04434920612ba0abb0fdd85aec10f60b0704d38336411060c3c9d80c257415f616fb0b5d826ec194e0a7b061e858d43b8129018620856242b763e018edd82fea5c0317730b454d80612ba17050f0287af43ef20c3d062385eec3d4d34018400827c43ce60c8b04c0822fc1111) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3fd58bf28797411a61fff0f918b0e42c7a1df50aee8cf2418fa17eb0ff5875cc3ee6083b065d880a417a536d58f2e87ffc6f4a1f230ffa8230c127a15dc966ac75cc127534d59d9282144160e16bb05bd4c3562d7617bb0fb382d9c7541375584e685cb24eab082d0b244ed5610021e5d102a87ffa46ab0a5d048e83474452935558bf2879743ffe22c906518228c3fb6083b05618230c12e61d730aee8276c3db60b3d04298594c198a1612942acca543ffd30558ae6826b240ab1ec304dc821342efa0b21059a4ee56692a0afa95cac2da419b13395846987ffc11d60beb0fed85bd417a60ac306264c6561a421ec890cac791c128e16bb04dd85d1c11ce2ca0954acb7042c85329599e48228a452b175b12f2825cc569134958b5d8791a492b0bed0b2e4e256123a0bd2944ac22241a3a0a5c904ac5f943ffe16c30672856e24e2b0c010afd82fec2d761dbb0583856ec780935158f2e87ffc17063ea506514c4562fca0c290514858a4680209730f79835ac3f420c74910ac234c2eb625e504b987fb43fb60bd2940ac90c414b930158fff85e0c72c93fe58bf28234c3ffe0c790f8a82974136623e584e182f4c1ab635e58eb9820ea4bcb175b066d825cc3ee60c8b054d890c42cb936e58bf2879743ffe16eb0f8d859743e2a24310b4587a2c2ee61f730acd82bac2bba1ef50bc187fd4127a0ca295b2c20746a1133658fff87fb41086165d112882c8a4acb2bb90afd4e59610060ca294b2c5f943ffe1f1512188e994114536658438879124ccb097306854e9965bc20c8a9532cde8414b93265949c8899614ba165d068e8a8e268cb09730fa582f2c5d49286584ae8e484187a0cd913e08329a6f4b1fff0f8d85d6c18ba098d0f9148e963cba08d30fff87c8c158608c305e98a8e42bba3ea58f1e87cca5d4b0ad90f5c4da9611a61fff0fa582f2c3fb60ad91e52c2f4c2d861eb89a52c79743ffe1f1b044d825cc3ae61e9b0f75857742f060a0c9d92c336411b20c991c9048c9640821e9b04b987c6c77e12525862a85d4a724b0c270493857343d59212590a88226a7c4b0c010f9b876dc1a6e16b70adb82f9c3ec20d611612c3104684b0abb0add87eec2d761dbb043d8259c19ce09a711e249f1640821e6d15e2c7a6c6f42165c91e2c257419a631a1145082c4c12261f5318e2c30f4438b08e306194fb1610020c0104f8857c43cba095d066987ffc5272165d1eac85eb43fb6083b061d828ec2c7609730eb985dcc3ee60cf306858562c2dd6175b040585f2c16560b730acd82b2c13161f23102088d4411121d830b1e8290c2bba0ad90fde859f418fa279905e085f0415220a21157c85aa4134a0be10ac1820dc180215f1159c896e46b7224050fc08354416a21f510b44825dc191e168f1942c92142d760afb05788ee242f6d248584ae8334c124e0ca70fb3856b4187a28a1048982da418660cd904718221c3ea617bb05b3494161802095d06698268c2b461fef05a98259c16ce16bb0bdd82aec110e3c05929883102580b0c410474830f2480b0c0104ae87ffc18461e9d0f9b876dc186e17370adb8e48419b22481058387c1c190e0c410b5d876ec10f60ca7041387b1c187a1ecd051a833d255f3095d06698cee413060837159c896e46b7232790eeb8334c3ffe0c230edb830dc3fae0d370b5b856dc17ce3921066c82c1c110e16bb0bdd8299c3ece0b670fe18a2842f661752953cc329c1879327986008257419a61fff061185d543eaa08d5059f87dd4118e16bb04938299c76221eac95dcc5aec12cd33b98f5b820dc567226b91adccee247a7125b98ff282d143c4a0925061285e7c199e0ad104b849ae63fca1db7061b8775c3fae17370adb82f9c5a7209251c908fe6419b220590b8387f841376158711384ace63fca09790abc827ba7a7339390f9b4b4e63fca1e3710ec828da727308e105eb4a4e611a61fff0f8d82a6c12e61f730fed8336c48512a3984f88234c3fda081d1f844b0e613e21e5d0fff83174103a0889064582a2c2d1609730eb985dcc10b6175b0bf58566c3e4620410b1e877d412060a7d0bc6487662f8a3a689f6cc797465b20a7d146c85e346a520a8a996cc79742bba090304cd8764c3ae61f3b05d94a3663cba0a7d063e8e66417661feb0fb9832ea76b31e5d05f587a6c7b92178c9eacc27c42fca08d30fff831742cba091d068e8563417a608430f9185d6c3eb609730eb98322c3dd6093b044487fd450b30865182cc5f343e6520599fc8820327f3317e50f0a8205417092799840085f9413021e91060887ae4101a0815066085922733309f1040e877d411120ac90bc64ba663cba1fff05fe8200c2bba1e9b04cd8566c12e61d730bb987c6c2eb617eb061d89c6415860a231bf449c6611a61fff0f918210c17a6091d062e877d414ba0bb50bc64a4662dea178c988cc234c42330bed05e94f8662cba0d3305e94d86611a60c5d068e82634141a16eb0f75857ac12e61d730fb98322c3fb60c5b059d8ff2417a537e98f2e8234c3ffe08030aee87a6c2b3609730bb985bac18760bd30ff6859742f6a3ae89774c25cc2dd61ded1d74c3174131a1ff49974c27c411a60c8b0fed82f4c3fda0c5d068e8263411121ff50424857ac3e663b698fb982cea56d31fff0fed820ec187609730eb985dcc2eb617eb0acd87c8c17ea33c89734c31f4176536698b308280414c13a698ff287c643dca08d91b6485ee258d309f10bf28234c3ffe0c8b0bc5879ac17d61e9b0fed8bca43e461f5b0eb98762c3dd636a905e987fb418ba165d0b0683474111208651fc84daa6100209f10bf287974123a0a5d062e82934176a081d053e8222415ca1ec9069082cd25e531e5d046987ffc2c7a08430aee82f4c14fa091d05264d4a63ae617ea9294c27c43cba08d3068e826341112168b04c585dcc19e6159b0b1d8577417a6093d0ff687fd248531f231c14c210c17a5282992a485d6a60531fa50fec480a615ca0bb29fe4c27c42fca088915a4821947392165c99e4c79744d921ffe9ee4c29f42bb9) (ReplayFast.packedGroup 6 0x9630be68577475d20d350fbe4f48e12160b2b0f6d82ac4102617849491c2bec13f616bb043d87d9c2ece28a106a94e88e3ffe0c8b10218888e11a61fff06458262c12e60cf30bad858ec7af9202398e08bb827f87080104f885f943cba1fff17c88be0c5d82175b0fad8236c12e61d730bb98322c2f160beb0b9d8762c1496093b05a58990c2bba08c316a182224103a0c5d048e8d3f4108608650f9989bf413020c19062c89d5416c60a110f344b50e2fca1e5d068e831743fda34fd05728abf417660b7d17b04990e13e21fff0bc18f10c7a7a08889e21c207418ba091d1b3e8d3f270871fff0f4d8fdf44087097304218cc825f07080104f885f943ffe3afd1a7e8210c3fda0ca3062e85d6c3eb608db066d8347412e61d730bb987dcc2de60c8b0f5587a6c3f3616db0ec587bac127609f3045587eac111208650f9989bf41302380312018230c1a6a31030ac987df43c3209190b724c40e780609190fbe85a1477121fad0be687fd42b1a16610b904f00e142616e50f0c87df248072ffd0f2e4e00e2fca1e5d044a85e4c6ffa2ffd84b1857726ffb17e50fff8230c1a6a17cd0ffa856347dfa1f7d050982314110a17210fd6859827dfb09191dc482d8c178926fd860889d5275fb091d169e4abf610020c9118ca8293279fb0a5d048e8899269fb08d31fbe82f4c5d822de10fed483f612e6173a9fbec234c3ffe1e9b0acd825cc2ee6175b061d8f5f611462d7d856182f4a6afb17a104c0495f610021e590b2c83064103209810bd487c7a6cfb09f10bf287fb418ba0d1d0444821944b912c7d9d848796268fb09f1046987ffc2bfa2e99155e88d442ffa1e9b0acd825cc2ee616eb0f1d830ec5c9a0ac305118899417a61fed062e8de9475d2252905068212460b12abd8f2e87ffc65ba0ac304618288c6a7a08d310208566c2ee60c3b05e987fb44649273d8600857c41aa20b51057885eda7a7b0d1d169ec77b418b9353d9f6e824f43c7a2ee917e64c4f6193208d8909ec7c6411b13e3d840085f942eca08c51cee4e8f62b4a1fd8951ec2574160e3eed0b5d82c4c54f1343d8b7e830f2487b095d0afd82fec3ff616bb0edd821ec12ce16a70573880b257bb08010bf287f94168a0825053785d9473bb1f3105c287b242c420d189f6ec79742bba09030f4d825cc10b52add864e8562265bb1ded062e859743c3a091d068e85eb46c3a2e4d10208dd747a592f5d84a3835126ebb3c5d127687f94124a255d0eeb85cdc3fae1eb71f124957642ba1eaf0ad785ebc7f39215d84ae8334c3d6e345d041e8568c2dae0c8f19e68dbb278bb1fe50abc830da68bb3f9d0bab8343c3d5e16bf147685fba7f3b0c010ff28257419a6349d065485aa4139e1e2f1df68336412260b070b838221c2d7609bb0bdd87d9c2b0e0b6706198a2841aca1f530459878e2693b371d04cb85bdc2dbe28ed0ef7482762d760c2704938c1526e3b0c370b9b82f9c66392b1d84b387d4a663b0c010af88a3b41aa20b510fa885fdc650a310d19e6855da7c3b08e3170ec244c1865361d84f887ffc14861f230bad825cc19161fdb04448f56414222c68940ec329c7d6a16bb0b398259c2ea537ed8573821ec3ff53bed860087f9412ba0ca90554878bc3d5e15af0bd7821bc2eb209251f76c2c1c61aa08869b76c257419a609a3128285c7c16a6089905b38d20411b124ed9726881043b6d28ed8400827c43cba08d3193285eb464da09730f398322c3fb60bd30ff6831747ab20d1d16348222410920c111506826042bba0bc10fde8901264db1e5d0fff8216c2eb61f230b1e8210c2bba1fbd053e8e2341a3a099d19e6876dc146e3cf505b483364160e08870b5d85eec3ece0b67069b85adc51421f5304718ded2755b17e5046987ffc6a1a1e9b0acd825cc2ee616eb0f8d878ec18762b2d172682b0c11860a2316164acb63ffe1d7f0b0185dba7a5b1fff102682b0c11860a23045b85f9411a637750f4d8566c12e617730b7587c6c3c760c3b1616c2f4c3fda0c5d1d748597450b225289016c30f451422e3497e6c234c3fb632e905e987fb46c3133cd84f885f943cba08d3161c87874123a2a391c66825cc19161f4b05e587f6c11120ad91eac82f4c10ca09b91506859f42bb938cd8f2e8234c3ffe16eb0bad8db542c7a08430aee82f4c2cfa083b051d875cc3ee617cb0bf582b2c491a0ad90ac6826e25c9b1fff0f4d8266c2b3609730eb985dcc2eb61f8b04b585fac2d160c3b1f4687c8a409b1fff1bba87a6c1336159b04b9875cc2ee61f1b0bad87e2c12d617eb0b45830ec3e4608b71f46c20043cba08d30fff8210c17a6091d1b548317473320a7d187a492367d8a28549c46c27c411a60c5d161c829747faa1df5066485e347db217eb1af282f4a7a1b1f1b1c06859726a1b204111a887bba721b31891486cec246ee1310d864c82c4c156a08d90f5682c1c2d7609269506c79743ffe163d0f1e87c8c3e662cd50fad4e0363cba08d30fff8596c2eb61f230b1e8bdd24feb0b13061e4efd6156a0c3c95fac257419a61f6704f3830cc51420913063985d4c3b860d67061e826ec15d22780937ac5fb418b93af585c485cb255eb0c3314508784c2ea53cf584ae830f450ca313506534e3d6189a178d187ac7884166920f5840182ff42bb92f7586998590a6eeb2351041b49dd6692a0b069dbacfa243ee92b75860087f9412ba0c3d14328329c2d4e16bb0edd82c1c130e08c70b338259c2d0e0ce7066c8236413b228a104b4832843ea61f75047a83434161a09e306b2834e26f6b095d0669859742f5a3eb5061e82da419b20b07044385aec2f761f6705b38fcd27d6b0cd3065385a9c2d761dbb04b38339c7e6922b5860085d4c63420b670bdd8221c19b208d906b48d6827e6b28a1179ac30cc12261752939ac25742bf60bfb138a85aec3b760b070b538336411b20b6916604c4d62d7608991be04f8d612ca161c971ac2c4c2ea536358fff87b0c1146175b04b987d2c17961e6b047582fac15b216f51daa4c0d6572a0c3c901ac2f941865))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x285b1dc0831742cba1e1d048e834742f5a2abb060185ff4166e2d7a9bbdc231c12ce0ae70fba8a2842d5a17529ebdc95cc10012d7b8400827c42fca08d311a88ba2c55221e9b04cd8566c566609730eb985dcc3b56175b0f1d87b6c18763fb31d698204c4c76347d05e985f3418a216510f2887f9c10ee0cf704fb8783c161e088f05db82a3c3e663425040a8f1c42b0a3a6b0bbb4aaee3cba1fff1d9d894ec7f660bab0fd5875cc3ee61eeb066d87c8c75a608c3049e8fb7276771e5d0bae8337458e609030f75875cc18b5253b931d8a8ec5c763833040b823841a2d2e3b85db823842ced263b8fcb82fdc68f92a3b8400827c43cba1fff126d8314414a216510f28825443c1209f70f078223c176e0a8f1d3585ddc63b608c3063e859f43e461d851ce085d6a63b717e50f2e8fb74127a1e3d1ae585cb4102a161b04b9834ac2db608130ac24936e10021e5d04698e0cc2fce1d9706ab82b5c1a020817159987b5c2dd61eeb0af58ba2c12e61d730fb983574127a3a6b0f05834ac2db61fdb0fad82cec10260897055882f4c54663f991a8a4a16e2fca1e5d046987ffc3e36089b054d85a6c12e61d730fb9833cc3c160c8b0bc58592c10560d2b0b6d87f6c17e61eeb049d8336c10d62b33163987c8c7f663eab0f6182b0c11860c03049e87fd42c1a0af50ec68263417a63515040a82194174a1fa50b088200413e20a010b008346411121d791e0d87b22743726630f63821ec190d221b8470820da7837081304c285ac2683717e505a2830543c2a201a980dc85443eb5201b8bf287974126e20eb0b2a82e5c2bee0d2f056f832fc3d7e1dbf0bae833741a7e0c4f163987bac3ae6089b062d831742cba1e1d0bd687e4c2f7e09031a1287d1478e23a6b062f483ae13e21e5d046987ffc6cd61709066b8accc2dd61eeb0af58ba2c12e61d730fb9878f43fb61f5b059d8992a6cd709b71535499ae14620c409d35c894c3fc92a6b8400827c4464a2a4b0bd68d72c5d163eab1dc08e0cc18a20a510b288794412a21fe7043b833dc13ee1e0f05878223c176e0bf705478d09478e23caa9f55c79743ffe1f1b054d825cc3ee61e9b066d8b22a795717e50fff831743c3a091d1715833542f9a3593169587c8c11863edd056287d143aee3e8b0bbb4b4ae11a6175b0fad825cc3ae61fdb049d87ccc17a52e2b8f2e8234c2c1a1ff51d698eba46f4a158d0fad8236c12e62b690eb985dcc1a561e9b05e98786c115623510aee85cb418fa167d05b1887ca6b97080104f8879743ffe0c03049e878f47e960a5104a8834242e5a161b0f0d8246c12e61d730bb987f6c11361f5b04f58cd4a7e97334b0ffa87bac3ae6089b1dc08aaf2669708d30fff82bd46f4a347d04b98226c15361fdb0eb987dcc12760cdb1325c7ccc74972d7d0f914a92e13e21e5d046987ffc2cba1f1b044d82a6c12e61d730fb987a6c3fb61e1b049d8336c46a21f2305618230c7dba093d0f1e8d4543c5a0aed05e94862e444220409f45c28c449152e8b8f2e87ffc2dd61eeb04b9875cc3d361f5b1645c577411861f229245c7ec45b25388b84f885f943cba08d30fff8328c2eb61f5b066d825cc3ae61f7306458206c3d361fdb05f98582c3b161ecb0f758786c2f361fab054d8ee0418ba165d048e8347456662cb313d98b1cc6ae61e151f798329411ee0c3f0ff885774139a1dd50b068a7cc2e5a16bd0f7c87f4253e71e5d065e8ecca43e7178505e24fbce3cba3cf30b06877543f9a15dd0b2487c3c7b013cf38400827c43cba08d3143989dcc14a209510f8785cb45ffa0bd293b9c27c43cba08d31a318222415461ea31d7a4d5ce7f66297292b9c5f041842084c94b9c200413e21e5d0469826dc17a638330aee8294412a21dd504b185cb258e708010f2e879541aaa1ff49439c79743baa09b70aee4fece13e217e51ad98234a4f67080104f885f9411a616011f598e6cc6b6717250f9282252736709f104448304417aa160c9f59c200413e217e50f0a824dc11120c110b24833042c192cb38f2e8237419ba30b3049b8d3f2616708d30b698575c68c52f338bf282d8c174a1df89d99c7f642c212b338400827c415c209e105064b4ce12ba0ca705d3830f4156a09fc9899c20642fd216e49f19c5f94174a09f89b19c300c3ae61f5b06514a8ce3ffe1f231d6987b0c2dd60d1904b98592a706708010f2e8f3f42f5a34630afe8d1f41a520b290b9487ca411521e17063b828bc125e0aaf04d782ebc3c0217010fae82b7477122ad29d69ce54c3ffd2ad38f47821b43fca1faf06928fd4a69a71fff061187a74118e1fc70f66823d27ea71fff1a128fb8c3c060b2f1e388a54a66a708d30fff83174123a0bd304218e54e75d21f2294a9c5f943fca1ded062e87874123a0d1d17c987d143f9e22538fd887c4c60a616bb057d8259c4a4a2ee09829c309c124e15cd0ad64be4e11a6259305e987f6c12e61ef304a58218410b12d939a0882bc26b27311306004964e180209f10bf287f943ffe0a3304218fad45fc62213043282e943f4a088905e787b3c19160a8b04b9875cc2dd637a50be58f48c3fea0a0d1d6087f3c19aa1fe10ae787ec43dca261305188c44e188223f10b5a85aec118e1f749309c2bc415f616bb15fa88fc2442717e50fff8225417561fab0eb987dcc3dd6093b066d8b58a5fc717e5040a8d78c12e616eb0f1d8de947bc71f330be687fd26bc71fff05e587f6c52c61ec31eac826e27dc709f10bf28234c3ffe1ded0fd6831741206091d068e8216c18b60a5b04b9875cc2ee60c8b0fed87bac127608db044482f4c1086086516b1c7c8c3e6617cd1d744e58e3e263eec94b1c782c1a561eab0b6d82ac462a216e49331c7f9412f2213c9531c300416c21e6106204f18e1ace09bb0b234d18e70863a23183185f5c7f8530638400827c42fca1e5d046987ffc3c2a17d717c88be0c5d8215c50fa285d6c3eb609730eb987e6c2db61fdb0ec587bac12763afd05e98210c3fda0c5d0f998347414260889137e826046e460c1917fe4dc8e3cba) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcdb043587f643e463fb30af785d0c2d8a089f04b48299416b20b070f8385aec3b760abb0ec38791c194e1f670fa38d35c3f720c3d1450829542e2615c906a28228469a932ef8bf287ffc3b8a08951d5b87eac12e61f730f4d8336c40820ca297b7c200413e217e50f2e87ffc4f5e23471c1987c6c11360c9b1f558d944552e09730eb985dcc127a1e3d0afe8300c3fda1e73064582fcc3dd6170b1fa5822242c1a1e150fd2858442c822cf093d7c200413e20ae104f0886bc55ad3daf846987ffc17d61fdb05e982b0c123a0c4c90d7c79747d562a9706ae87fb469493aaf8400827c43fca1fff05a28b8bc11020c810b70827841612170915978345c124a1ed716cb8c4ba565f1fff129787fb456661eeb1b198ba2a4a5f1fff17cb88d44732d312f8f36859743fda29569717c7f946c9e354f1d5b825cc1916178b0b25834ac3d3616db1be78cf3c185e1f9f1f5b85f142cdd37cf8ff2832bc1abe08251ac74cf3e13e21fe50fff822241a3a3833044d82a6c3ae61f73049d8336c19461f230f6182b0c11862a970ff68a33c3f9e08250be28991a519f17e50ff28faac408223511a8a8304c174a234f04928af72469f1fe51a86830942f3d354f8ff28237c117e0c5f193b8f3f4104a1e6d0bdf4d93e4c1e2c4f046f822fc2f7e32770f368f3f2589f1fff1d5b825cc3ce60c8b0bc58592c10560d2b0f4d8f43c636e358f1f47878fc7f66204112d04d63e13e208d30476827fc770227c51b284fa3e13e217e50444834742eca1f310f6485a441922388f052e879b4460d388f8bf2879742d363eab06798357410d60d19154b822543d0a0ba50ebc4f43e100209f10bf2879742e5208a90617832bc111217650f9887a124c1f080104f885f943fca09250b128f7dc3d020c2f065782f3c756e383304b985a6c552e0c8b067982e941112086b18834f7de6dee3ab7123b825cc2bfa1e730f4d8c6dc11de166f1ca34dbde100217e50f2e8234c3ffe1e5504aa8355411be08bf048087c04153e32771e7e8b9dc3fda099d18ab82b0c54720bd30bb287f6c12e61df30ed585bac112a0c0d0ad2858425cef2c73062e85bac1a3a09731a004c9de11362a970eb987fb43dd62c72923bc5f943cba3ab704b9879cc3d3631b70477859bc18de383311a38aa5c7d5636510ff682e941ac6093d1fa54c6de761226b71f5bc7ffc7f66235112d049ade6ee222b69d5bc76ac3e363fb3115bcee0470653cb78f2e8234c2dba1edd055185a8c3d4615d30ee98335c3e1e0b5d046e8a35c526e166d0ef68ab5c15aa089b1feb878b2526f2fd7040e890da426f1fe50f898279410e20d44931bc30043fca095d04bc8336411b20c99044c8b012486f0c6d0b688d6c41a5a089b1febc75cc3c352fd78bf287ffc55ae1f1b064d82a6c12e617730fb9879cc1916170b052d8336c7b020ca30481827144daf3b0916784eb5e2bf61588956bc77b4566132d78f988561245af17870f2385de42c8934d7860087d841ac20c40946bc27c42fca1e6d0ee28314c13b61ddb04b985dcc19160c9b052e859741a3a081d04444e55e3bda281694abcbe5c5cad31578fff87c8c5052178c972bc200413e21fff044085b8413c220411ccb4f15e157615bb0b5d876ec15f60bfb17708815e2be230090ff24be5e11a61fff0f4d8566c12e617730bad830ec74952d979f5587ff46ca125979c4a8234a732f2e1706514a65e19a6176705738abd27d2f3c710fdd8d0944d2f087b04d388602552f08d3128b87ffa452f0beb0fed8b5f42f1934978ed485ea418c938978ba285694112930978ff287ec43e261ee50f8c835143c8e09470b5d826ec160e0aa716e38998a4a2f1f1b054d825cc3ee61fdb066d8e92a5c2f175b1a7e825cc1586091d05f583132442f2a630fdd8d09410f609a716e34e05e18ca0894940bcc51c464e27e71cd382b7c197e29e693f3c7f946a0e29a7069287ebc2f7e1ed70f1f82a3c13fe234694f3c7974564e36e70b6e87b74724d36e784f885f943fca1e5d046987ffc534e39a70b2a827742b2e0b970f7b857dc1a5e08df045f87afc3b7e2c730b7587bac2bd61deb04b9875cc3ee60cf3064587d2c3fb6089b0fad82cec3b960c5d0b2e8328c3e46091d068e85eb43c061fb50f6182f4c1112096f135385b643c3e0a3304328881c12f21f3305f785e8c444d39a78beb8e49a534f1e8f05db8205c3f1e0d4f062788d1a4d4f08010f2e859543caa095505cb857dc1a5e2c730f75875cc16d60c751540829d42f5a096f0afe8c31a564f1faf0bdf8e49a464f1fff05368280c2cba225106514e49e136e3a270f2e87ffc19463015136382ff464413a27866d87dcc15362b469113c257419a635c716e389f1c2d761f671450830cc12263eed115a8c0d24f8f095d05838259c19b20b5305b489fd25b8f3c8104ae4d71e19a60ca70b5385aec3b76096706738a284668e0c329363c5bac3e363ad30bda85972458f09f10bad8336c12e61f73064582a6c56a130c79a128a98a418f1fe905f485b925e8f1fad056a85974424a160c95a3c7eb42cb9334784898354a468f35471f558e0ca5a8f301b05064d51e3ffe08031ca3cd9447065294798208ec92628f17d715234851e605217e49f23c27341a592e4784f8877c42c2126478fd78580c159d2a478ff287ffc711615fd1a0d8a41c5f0e0c4f0692878942f7e160304b74be1e3fca248711c38d61c3e9e1e25057748e1e3fca08170f128345a6b0f1fe51743834943c4a08ef0b37859dc75592e878ff287ffc176e158f0fc78353c124a347d066787ff47d5524878ff287ffc2c060c031a838faac77022307069282edc102e1f8f1a3e48c1e3c7e1ed705478e0ca6a0f1fe50fa78349417fd290784db8d01a620f1765044a4841e15f609fb0b5d821ec3ece176715504a81e2fca15a91d1e4881e2fca17a50508830e2680f1fff157d877f42c061ffd17fd8faac77e12ffb8400879743ffe1e550acb87bdc11be08bf163985bac3dd609730eb98226c3eb60c5d0b2e87c8c123a0b9317e64abee3ffe) (ReplayFast.packedGroup 6 0x94b0655876ac3f16168b047985964112a08891a4b826042c4209210f645e44610021e5d0bad8236c12e617730f4d82d2c2bba0b290f2c5b84613e217e50f2e87ffc2f060ca30bad87d6c11b60cdb04b9875cc2ee61f73047582aac3dd60b4b0fd587bd43cb20895055e87ea4181a084906325c04613e217e50f2e82cdce6c21f5d1bb89a7842eb61f5b046d8336c12e61d730bb987dcc103631b105558786c16961fab0f2c82254157a1fa9065e83194149217891baa5a786100209f10bf28797411a61fff06518228c3e7a1f83059e85cf42d6609b30f2c8317414ba094b06a582d2c12e61d730bb9879cc1916082b069582bcc17e61e2b0bd5822541492088927a082f3417f20b7935b0826041a2216c0a7b0c295c3cae16cd064687cd42b8e2f7105a65ad863fd20cb105c25cd86100209f10bf28797411a61fff32d09348416521729045485c0412e61e590ff98782c1916178b06958352c16961d730bb98796c2f5608db044a8328c114616430b59826cc2d8617a504c2822242b2216b10f645b1862fca1e5d046987ffc2bba0b83043482af43f520cbd06518336c3ee61fab044a85ccc10ca1fd11baa5de862fca08d30fff85eac11b6089505998328a97431e5d046987a6c3fb60bd31fd98fadc2f561f3d0bb99568616961e58b2d0c797464424d20bcd0c25cc3fb559a18f2e8234c3ffe37711dc09b2842bba178306518fadc2eb61f5b046d825cc3ae61773047587f6c3dd60b4b0f7a82f4c3cb21fed055e87fd2d94308d30fff87a6c2b3609730bb9876ac2eb60c3b1fd98e0a4194550a18fff879642fb20b4b0b6c85dcc117208db045155c862fca15a90ad2857e2f64316c9052e56c8612ba0afb26108a48c2d761ebd06138249c194e5521061e534862fca45210fff55486136a65218ae6876b28a43094b0ed58596c2eb61e59044a8328c17b21642a090c5f942eca1584af10c30042be20ca70b538269c2d761dbb043d82bec17f61fbb3910c7bc42de21db10bd89f0869b821588ae10c3004722215f0a610c257415f609fb0b5d821ec194e1f670bb38a2842ea63d910b89830f28043095d057d87bec13f616bb0bdd821ec194e1f670b6385d9c11ea3d91045a830f2a7831e2d0ee887f5287831ef10b7885ec483824dc1841883102eb830c8b0545825cc3ae61f1b058d85c7414b949c18fd887c4c632151c18b63823d2c3830ae3061e50706180215f10ed885ec42b125ac1062055b063ffe08a305c6859d2f58317790f2256b062bf61ffb121e85aec10f60a351bbd50b06532e0c3cbe60c2fa413015cc18b1082602d98309730f39533062b760c40ba60c56846af954c1840082b043cd144c18eb9855caf1830bfb0edd856ec2d4e2a6316e389cd2c183080104a0859a2fe8315f90efc823042cd14f418bf28352c16961d730bb982aac2f563816b5a0c20042cb20941062c54d06130a15850ff482ac2fa8321370ac4575063ffe0bab0fd59d5063ae61f730f2d8336c2c860ca2aca0c2a9c2d4e09bb0edd82e1c2d0e41418f6c85ee2fc830d6b0f8d821d42fea165cbb20c2484130156418eb982c2acc8334510400519062fca62010614828a41a2a093704008797411a61fff3ec082ca43e520a170fdb832bc3b5e1e0112188322c131609730679877cc2d9616eb0f8d85d6c3c76163b0fec87c8c2c220ac305e98a8e43e660a0d0b06826342f9a1f9cbec0c20043ffe7e810acb87bdc117e15bf048087c04680209730b7585d6c58e61f2305618a8e2fd0309b7274057a0674ca2430b740c25cc19154e81849b9a2043b3a0ab70fff9320419461f5b0eb987bac56667100b140cd71c430142818f7885bc4146217b1062053206c9027100ba40c7a6ca90309730f1d59206100209f10b708278496016881b780827c43cba08d30476833b42dda327f0fce5bc06100209f10fff9c4042dc209e12a808328c3bda4b018f2e8accc2dd615eb1745825cc3ee61e3d1ed782cec3e6555018bad87d6c12e61d731ed787bac3fda2b32b880c575c13e20889064585a2c13163a2304b985dcc19e6175b0f1d8566c2c7623a4b500c786c1a594a018f6d8204ae4031e5d107a87ffac403080104f88e55c796e39ff054085a0414a216510484834242fca23ff0f0a831b43bda1e5d0b2e8226c7d562a971b28875cc3c7a093b0f9948ffe3bda0c6d16ffc75c42cba25ff962885c2a73ff09f116bf85fc43fe20809040e85f5c45fd26ff863085dc275ff0cd30fb38b87460a522ff94bf8e0cc49fe15fd1b28493fe2fca1e5d0fff8e0cc468e3eab154b8d944127a1e3d0601821947e95237f8ac48dfb418652d7f9d578c5fc11be08bf14bfcc9dc55ad317f84f88797411a6387f047685bb4195e3b81193fcd94411363eab0eb9824f43dd61ff49c3fc200413e217e50f2e8234c3ffe3edf059485ca43e520a170617878043eba0add1c1987c6c11360c9b054d85a6c552e09730eb985dcc3ee60cf3056987fb41916178b06958206c2db60bf30f6587bac3c36093b0b8582d2c14b61ddb066d821ac5272088910a38328c1a3a383f161f8c8fc3f5e1e6d0ee28218c2c260c52991fc7a4c12062e4717a34b0fe2fca08c51e87490fe2c22160c9c1fc5f9411a609c5042c858442c1a0a0d0ec6831b46bbe0815049987b243ce23e469aefc27c42fca1f33044a858b43e921d709f6fc27c42fca08d317b782c942e4a1f25045283294152e1e97057b858bc19be0bdf0fef828fc13a632ef0f1f8b57c2cde09c51f5b88884756d2d5f8bf287ffc2f32305f046282254756e1fab04b987dcc2c960d2b0b6d8336c3e461ec304618204c2b0a098504588346260bf1f9f1dcf8ce7c3d3609730f8d8ab5a773f15fd1b288ab5a673f1fff1acf8287c3d86269e9acfc7f943ffe1ee504bc87c64763e1edf0b3688a7c4d3f1f23066d87dcc15362ad6914fc79743ffe08c30aee8200c602a16d51b288236c14ba177305c685dac10e93b1f8600857c42fca1fe50f2e825743ffe2ad7044d82a6c2d363eab1b28875cc3ee60cf3051e834f43d96)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d8b0f65829ac3c360adb066d82734bf925c292ae48577410fa1f23062182f4c3ec64dc90572822242fda53c134c4570a6100217e50f2e8234c102a1fa50bd282f4c9b923edd0b1e878f41a7a093d041c8bf0416595fc98f8d8226c12e61d730fa587f6c2e76093b27a485b62d793170f05bb85a3c4e7a0afb04fd85aec10f60ca72b04537263cba087d1734557263cba163d069e87f62f39308010f2e87ffc16521f290f008c082c3930c430f9950726100209f10f2e82a042d020a510b28857743ae226650f4d56b263bf617fb04dd85eec170e1e8720a050b262d7617bb055d8221c6ce14cc996958328ae9931fff06218851ac9931fbf0bb68293af193158f0bb687bbad19308170bb687b5ae1930c350659831043c1a0b91199857d26176e176d054753d262fca1e5d046996d243ffd474984c785db410dd5b49bea487c8c1886163d05e98577419ca2e68bea4c5f943cba08d30fff8288c10fa16c30aee82f4c3c7a0bed0fd287ccae2931e9b0acd825cc2ee61f1b1e869b92618765cf0a724cc4f479e976498f2e8234c3ffe0ca30451834cc170616330b2e8577419361e7d0bb994e22b893175b066d8979412e61f73040e923c2889308d30fff82b4c1086221506515c1261ada0bd6a824c79741aba0b3d3fc4c584c10a55f898f2e8234c3d361fdb2e788f74417a60c9b205885acc2ee60b3d29c4c776c10a563898f3f835b4199d7d898bf2877143b6d6d898bad8ce2419b575898f2e8234c3ffe66f1052e9ea245b116989840087cb42c921f410fea586263cba08d30fff9322417da17ed2e4499bc414ba35093d44c25cc1ad6175b0f3a859d411461ed504be826cc98a15c8985b6825b42c9d4c898fff859744bca1f1b044d8326c194608a304b9875cc2ee6081b0f4d87f6c14d61e1b0bb582734ae1308010f2e8234c3ffe2a412084857743e860bd30421858ccfa131e2d0696833043fa94d0984f88234c13660ac90b8e5142612e60d6b0bad859d43cea08a304be87b54f6e141098f2e85cf4167a1e2cb704cd48419cd4e098f3a85cf41945560984ae8841c8c130ce3057190b02b4131fdb3b185a82613e208d30fff8342c2eb60b71045182324136631891dc49d704bde164098f2e87ffcc46209730bad8276c194608a30b298294c167a1e7d3db85bfc612fa1674a7f8c5c2cbde177f184b995fc62ee60c9b16c451fc62fca08d30fed8da9419ca0bd2b9f8c25a43c0953f190ca87f92c7e308d3056998cc2fbe3095d057d85bec13f621070b5d826ec10f60ca70fb38561c2ece28a10b9c85d4c177a27f4bf78c5eeca3815ef184f88b3c457e14ef18b6882222ede30c3d2b78c338c7d6966f18fff87c6c19360a9b04b985dcc3ee61e9b0bb58336c4c817cf185de8d0f2b9e308d30b2e8dfc414b974f18bad8336c4bca09730fb982fb4d1e317ed2478c2a6c531170f18f2e8234c3ffe0ca304518c05410867b710fa1825f417a679a13f205edc63cba08d30aee931443d3609b3153258dc62f06084310e85f5c63ffe2d4706515b5c6111217330b6482252aae31e5d069f8e604f2e32b090aee565c611a60bd30b2187f6c12e6165ab0b8c22742b1141718bc887f22fce30943061e579c63e6a16cd05ba539c63cba1fff04a585d6c8ce316590abe8228ab4e31e5d12188a5941916157d3568589c62fca08d30fff82b4c2da66bb1065185d6c3eb608db04b9875cc2ee61e73064587aac10361e9b0fed8582c3b161e1b05a5890c43cb21659363082054b3216bb18bf28797411a61fff05c182ccc1a6615dd0f4d8266c2b360b9b04b9875cc2ee60cf30ac58252c3b5609ab0b45823cc3cb21659121893ac6d3220894bb58c797411a61fff06518228c85620d5d36688274c2b660ac3380850ac611a61fff2ea09e2c42c863fb30fa18596c896379a105e95e2c63cba1fff0aee9e4443d360ca304b99074281631fff044d9d50415356f318fff859744bca089b065191cc63ae61e5b0b2156cc6430216a72f10876ec17f62056b198c27c42fca08d30fff834cc2e660ca3066d88a543ee61fab054d9ec8411294931ac48827c2e2631df10ed2875e4a68141318f3a859d416420ac104c0538c6e9820800bb18c27c42fca08d30fff82f4c6a1209b30ed982924694208a2b118c7f6c13e208d30b2e82974bfa20bd328188ad22c8631e5d0fff8596c2eb609db154a8328ae0630ac10f3a540c62d921e333bd09ff4664a21652afe8c234c3ffe09b30f598228c5ea20a52a3e8c7ffc3c0616030f3f5af4615d24bd18ff287a742e2209430b1a9b7442e715dd184ed8594adba30a8d06b28f8d2eba325b10444557461916168b04c5825cc2ee60cf30bad8276c2b36163b10f8507462cb61642bf68c26ec154d5ed186b585dac12e6177315a48326c2cb946d18bf282b143e8a1f1eb568c25cc12961658b968c30042de21ec1067850b461a0e1d870ecc87ee2d9a31e5d0fff87cf417061e5925d0825cc129558d184008797411a60d3327a882ca43b5e1e5905e99e68412954f5184699ad442cb2094b04b987f6c136e0bd2b5a8c200413e217e50f2e8234c2afa0cb931288796412960d4b04b9875cc1916164b0fa5823ac17d6095b0fed87b2c3cb609c305e982d74d4a23d810bb285b2419921719059097142d4a309f1040e83124a1421642b128c79743e7a09b72628571463f1a1df50b7a531463cba22310469551462ee6159ab228c2dc44bfe0a5cbc28c20043cba175b0fad8236c19b609730eb985dcc3ee61e73064587aac3d361fdb0ec582d2c15361e590b2c8ee04165252912748827c43cba08d304db9664418120bd3189992a44f2215991988c9a646100209f1062e85b24111220c704c0823042e821648a748c27c43cba08d3066b8282417a631330aee92a463e7a0cbd3c4854a462fca08d30ed982b9418ba6c918ef399242992316f11bf082ec4188164918aeb8b72413e1789185f68b4aab12316c90b8e5a246100209f10bf287974165237710aee831743d36099b0acd82e6c103a09730eb985dcc19e6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7a051ad850c1613e217e504699a41414ba165d3204876cc149220411da882252d20b08d30fff87c6c19360a9b04b985dcc3ee61e9b0eed8336c40820a530b598228af40b1f1b064d825cc2ee61e0b04f985c2c3d620c6105b857016ec920bd2b602c797411a673790f2e8234c2fae7004bc02c23642d320a99160252016503a1fe4b802c31b42fda16d11ad89b6243e36089b04b9875cc10361e9b0fed8786c139a0bd306968258c2c667b790aee50fe612ce42c905b3577e62bf61e473ea0537e62be21fe504ae8334c134615a305d185b5c191e52f90baf547e611a61fff05e987f6c187609730bb985d6c2b36235127388328cd9a24c50b57cce4346b614af984b883214112952f985a98259c2d7615fb0f238562413ca3664ba7cd72a43e4554f984ae82b8cede144f986008257419520aa904178e58c3eb150f98bb5879d2c1f3095d058385c1c2d7609bb06538769ca8720c3cb3bcc241478c60b52bdbcc79743ffe1f23043e8328ae6f30aa30f5198ee2c6f30b070b8385aec137617870b2387de4b47155799c7a82002caf30b790efc515e611a6165d052e830744fe149798f3688104ec926408b0bcc29247fe22b48bf3cc234c1366171cb73cc8d443d36159b05cd825cc2ee60cf3068585a2c11e64fb90bf282714f0f1427984f885f9411a61fff0bb88dd243f12178904669c6e2f0f31de7063697bc2d0f316771a128d35ae0f334251a6b8f1c42b1d4079910d97ee2ff733e25041b57ee67a72158eb7dccd35c106d4fb99a129dee678e20bd6abdcc7ffce6724bb90f0187cdab77316d1063685dc2977343b93c5c5cee61a663508a9dcc7a348c8163b98bf6890da877309b70ef385f5ca3721f36a6dcc7a6c2b360b9b04b985dcc19e60d0b0b45823ccbde171b9b59c82172a3731fff0566859b4ce7215d7049b820043cba4ab90f2a8255418ea0d6b3bf885daa957372010f4d8566cce5209730bb987c6c2d160c3b0b2e827c411a635b114045e2e6106e1fff1e9c8280c17ae0c010ff282d843cc21e250feb876dc3d6e0d37161259ce6117e087f1dc08b944e4016b39844a876cc2e3973398bf2830a4145216293f1c85f5c136e1de70aeb924e42b3617730b4582adc126e2430a49cd84e47a720b373900584e616de096f39005f8e63ffe0c030bfe8780c14fe1f97059782fdcaae17a3985f69d622b4731fe50532825a41209723985b88dd2411920888a11cc798c2ba216530bb885f6c19e6088aaa1cc2b8c19d209430bde5e0e640ae4168ac1cc5b343e6a08f4a41cc2574194e1f6714509d3a416ce17bb0b63833d411ea08351dfa59f663fca4e9904ae5ef663fca445906678263c119e174f052782d3c2c9e158f0bdb8213c182e1e4f05c782494b91249d934ecd826469ad49d98600857c43fca095d06698d094f4b208550aca825e4ffd2096706b382d9c2d7609bb0bdd833ec2bf6178706138249c194e0a670fb3829ec2c8e1da7044385b1c2b9a45590fac98d64187a08350571833d43eea09050bde832843ef21f850b868790c18821f130ad6885c4a6b32add061958d662be2095d058987a643dfa16990f56876b42f920a70a2acc300412ba0cd30fff8308c12b217690fb483104187a15b50589823d43d5a2d330b66821cc10457a59860087f9412ba4c593ff48a2842ce61f671f5a85aec160e56a8a62cc300412ba096735d482d9a88b31fe5242c961661a4a1e250f77521661802095d3f8c832a415521e2f0f57856bc2f5e16cf0b97821bc2f9e4749047087d64160e6819044354e6679ea4e49045a8321c571208f4b6ccc7f9412ba0c550fca8815c2bf60bfb0b5d876ec160e09670b538336411b217533e7887d4add330bbd061e53a66c5320c55102b857ec17f61ffb0b5d876ec10f609670b539c9a2c5336d691450959a492d2095d057d8259c82d21f5305fd87fec15c60ce30edd821ec2d4e42c0b04cc56ec56225668bf8cd0064c35215b7268c9a3a41a6e0be70b5b87f94fd521f953f74820dc3d6e1fe52874831543f2a6fe90b1b53466180215f104ae85d543eaa17970efb85b7c167e16bf04df87efc3b0217dd06b785a7cc9921f75046385b1c3d8e16bb0bdd821ec2bf60d070fb387bec16ce0c87102b8a2842de21ef10fa9830c42c0a15890ad88d542d03316bb0bdd87d9c16ce60199450953a280335c8931c45ffa63ea656f13a745bfa61802095d3434927a43cde63e90b5d82aec194e74e905b385eeca75163e9860082c1c12ce0cd90fa99d3a42ed2160504d382bc410f617b10fdd8310293d32057121e857ec15c616bb158e5fba61802095d0f77877fc13ae15ff049f85e7c40ae15fb05fd85aec3b760b070add85a9cad517ce98b7887bc43b6217b12e105d3a6bf52095caa74c334c2ea61f5304898338c186568e98af882a242d126bc8a874c257419a65269313487a7c193e4f69af108d094bad20afb04fd8841c2d76087b0fb385d9c514263698ba98244c162631c4aeb4d0f0418016d698fb38339c15ce16bb0edd821ec15f615bb0ffd905a292d316bb0afd8329ce55241698600857c42de21ef10518830c44211566984ae82aec3f7616bb043d8259c134e7269a30487d4aa4d3159f3134c7f9412ba77a9042a9a1a4c7520abb0fdd85aec10f6096704d397ea2d0d3095d057d827ec2d76087b065385d9cbf5317530fa982c4cc38177a9860082574875263a9057d87becd75316bb0bdd8329ca75308872b5458ea685020c00a1d4c257415761fbb0b5d821ec15f60b0704b38269c3de20cd90fb485814187a0b1305a9586a67a72221b05b75faa62b6e6bc905f3876dc8d521f36ab54c3364474208d8a354c7adc2c6e5e211a1298aa4e55309fb043d95822c55316f10f78830c483815ca98f2e8234c3ffe0c430fc182f4c7dba0a7d26e487cec19761d730fb9833ac3fd62918bf94c7ffc3d861691142a53ca63d6e0a37184b878dace531e9b0acd825cc2ee61f1b0b458a052e65309f10bf28797411a61fff052e87c6c11360a9b04b9875cc3ee60c8b040d85cec17e6) (ReplayFast.packedGroup 6 0x3771241a859c44dea09f10bf28797411a61fff04ce984d415a609b30ed98228c2eb61f5b046d8336c12e61d730bb987dcc103631b105258786c15b60b4b0fd5827343cb208950ed285e2410da7135055e832f42e597135aa6087d8c2e5961358f2e87ffca3f262712738825cc3ce60c8b0f558346c3fb67c350451855f42cb20b4b0bb985eaca7a97c358fad8236c19b61d730bb987dcc3b160b4b0fd587964e06a1658a41acd6c417ad70358bf28234c17a6086527585ff563cba08d304a5939c43cb21f3d25ea82b4c2b6609b3344890ac297ab08d335d882f4aa7ab1e9b116497754fcf20c5caeeac27c42fca617904695d75610021e5d0fff834a41652172904548785c18ee0a2f0497832bc155e09af05d78296412960d4b05a5825cc3ae61773064587f6c3c560c9b046d8228c10da1faf2a6a831b43d1d74d58ef89a512a9ab09f10ff2834948eaa08890bf287eb4165e452505e782b14eeaa0c5d05e68773417f1775584f88d4242d9277a0a3aac5f9411a61fad0bf682cbc18ba452504d982f3c17a60ac505e88f8ca9aab08010f2e9c554165217290617832bc14b2412534725c5562fca08d3292a9e954acaa16d304e9878fc2b8a4464ab2ac5f94e4aa15c50edb5e9562fca3b8104ff857146ee17255b21291692a4ab1fe52d929d154168a0d252b929c1548b4974558bf28775cef2a0b6d2b929c1548b4a09c530c45c1562fca08d30b698274c3f1e09c522325be56770266f1043f5de56c52a4b950fb685abc2fbe0abf0b7f99792972b09370bf291694158a1f450b5b8300412ba1fff06119ca5410820aa90f54878bc2b5e17af05ee87f742f9e082f3f8a87c4c3f6209450f238251c2d7609bb04338259c11ce1e83300c5ca562b6e0d372af258a562fca5725384a96254c92a55e5051f90254119d64958bf2858bc812a098eac4ac5f94164a409504275c2562fca0bdf05a790256138a45a4bf8ac57c42fca1fe50669954543eda1eed04f685d5c3d5e0bdf067f87bfc8b4a1f4505af87c4c3f6215ad04939cf941a4d55158adb830042fca095d2c0a82aa43d5209170b17878bc2d5e15af22d282b143e8a17cf041787c4c3f6209450f238251c168e16bb04dd821ec15f609672e0ac77ec144e08e705938815cc03216f10aba99482b02b15f10bf287f9419a665e5059285a943d4a09970bef820fc8b4a1f45042f87c4c3f6271250f238251ce7cb16bb04dd82bec12ce1ebb05538f1c4430225250b78557962e6e65e58bf287ffcb74a1671367282d5c11fe3b810f8d8326c1536377104b985dcc3ee60ac50fa287a6c1696176b066d8267c1abe08a33532821fc3cea73650b3a5b3962fca093722d282b14aeca0be70f5b963968a4a1636b472c234c3ffe094b05a5825cc2ee60c9b046d8597414ba73b9065155d969aca175b066d8979412e61f73054d8e622e6cb08010f2e8a30412fa0b210aee82af414b14d65846987ffc11460ca33f3287a6c2b36672904b985dcc13661f1b061d8f862fccb08d32644877b41a6641a5052e8d42412e60d6b152087cdad4cb54651e3899f6443020ca70b5385aec3b760afb05fd9d19640ae4744aa32c7eec4d2e6098a232c79743ffe3fb30ed585eac3f5609730bb987dcc3d364ba105a58336c8ce215dcabd2d5b04df0a2a40a3d2c786c16597ba584618228ab74b17e52b929d6943f1e09c51fd9876ac2f5609730bb9879cc878975a58bf291694138a0bd6a2d2cddc42cba0a5d046987ffcc7e251f930128d422834b08010bf28797411a61fff0f8d8226c19360a9b1bb88a2c412e61d730bb987dcc158a1f4520588592c10361fdb0b058786c16960cdb06ae8273417a608a3065185b0c167a1f3d0b9e82964165a1719050087f42ae4b17e506a78ee04138a3770ad92c27c43fe208092c925cc96194e1f6710c08aa82864b1fe506a982d4c2ce66280a692c7f9418aa205712b28354a8a4b3e972d9899f62b24b17ed26445a4962d761e473892c7c4c3f621e44b092d12c43e3541258fff8252c169609730bb987f6c193608db22bc8228af44b1e5d0fff8326c153617730fb985dac19b64e08be12c79743ffe7b710aee8228c5bc21e9ab212c234c3ffe37710b2e82974183a5a0928fc9809612e609b31d205ff162bf61f6729ac8c14a9f8b17e50fff82054f0a208a32c688328ab78b20572f105af16b64216f0a5e2d7884430173c58f2c8596482620800a1e2c20042e160b4b0bb882dc43cb2165904609d9028b8b09f1068587c6c52e169c5b4a282222938b1f530ba98244c438a243ca0e2d788469817ec5af108b71abd8b0afb1d1094b129d8b5e211a1294b14bad166c584f8879cc16e609730bb987c6c2d1675d0a962c257415f61efb04fd8841c2d7617bb043d87d9c110e176714508336411b27cf10ba95c316180223a104ae5831613e20d2b0595825cc3ae61f1b05459d742ae8b0801061085cd28e8b4c9106005ed1612da60993d2c5ad161506096d34ec5cd163e360c9b04b985dcc3ce60c8b27f85b51645420800a6a2c7c741865754584ae87adc18796545aefc857c28a8b1fe5041b824943b6d69458bf28797411a6778504629cde4dc897e4585b4835a45b416e45a4229b114ec8b35b118c487c6c11360c9b04b9875cc2ee60c8b040d8786c13e6170b04e690a12d88b08010f0085c046b620c9b0bb9827cc2e160c612ddc521162fae6af8b822ce0cc3e5d5045840c85772c08b09730eb9820ac3c566578b7c2cdc84fcf14f8584b6876daef0b17e504699b0143da60ad3284285f5cfd0a16c529c2c797418da17ed0b688d6c43e36089b04b9875cc10361e1b056d82734c772092d045e87d8aa30b1f1b04e6825cc10357e859ad887c6c11360c9b04b9875cc2ee61e7306458206c3c3609f30b8582734521a42858400831b42fda16d12f788b7fc125a648586a087f0418c178858eeb8f892b10b1f353442d20e440a208f4b842c7bd410195085840085f943cba1fff0f3687714860a0b290b94878042e0263050b0183164bfa20b4b162882972c60b))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xac5354e5017619a61f6726a28e492df3b0a930b4997b32ef3b3c7104b087aec17765c2104dd85eec113a0d270f138c152c73b3651360e50e76772a2ee0becec797411a633090fff536763f621f350ed68249c1a4e16bb04dd82bec3d763c713e7454676180215f10bf093d8410ad5e9d8638826641a894e9d8f238251c2d7609bb04b390132f53b08c30f1a85e32d53b0bd70eeb834dc913a0be70b9b876dc3d6e15b72c725327613e237712f969b8b411120b493f969a474913b1fad0f9b5c27611b64c1d0bb987ea4ab417f1d8bf28797411a615f5360e9ec74b3420ad32cd65ec7610021e5d0fff835749ce209730f39823ac3dea7e1d0bf287ffc133a55ed28fc82b94983a591d8fa18228ad23b1db50b9b834dca43a411cb08ec5ec41541411d8436876dafc3b0c5d1a849dd54108617733eb882d2c3cb216590ba08306413014a1d8fa18778c1765521db1f687adc17ce1dd70adb90072d83b1e8d1c19530763cba1fff0bad8236cf22209730bb987d0c2e760b4b05d982df42cb1401d8bf287f943ffe0c6d0ef682f5c18ba0d25058e91494a3f21637042182e9416c64cc8b1f6c56dc3d6e69ed0eeb82f9cf3da6cecbaf6c2b0c114555ed8bf28234ca5da1ffebcf6c7f941a4a3e96b4f6c775ccdda1f35063682f9c3fca6eed05ca93bb2dddb4ced05eb53bb63fca1f952c7682f5acddb1fe53976879e4196e0a370b488d8d2e5db4ced367654bb615a60d330b9993f1469420ca2b676c31b417ad4ced8ff2834949cda736d0f9a82f9cb1db095d2f1088604684a5d69057d87bec13f621070b5d85eec10f61f670b6385d9c51421f750ba9876f44fe9736d8af887f9412ba0be720d697884430234252eb482bec13f616bb043d857ec3ece17670ac48a2842ea609650f8882c4cfce27df0a736c30042be21fe504ae87ffc18461e9d062a824a4cf5a0be70ac4857ec17f617fb35d685aec3b7617bb0b5a82ad4130e08c70ae387f1c2e4e15bb0b538271c18820c3d10c0827d4146a6bd11f2859eb62be21f3535d682f9c2b116bad84ae857ec17f616bb0edd8231c12ce16a710c087dd43ea61dbd121e596b610da17fea2d6c3004520215f0acd6c2b94163a6e110aee9a2444da21e9aa0d6c5f943ffe097f068e831748a4a5e2105f688604a3f249c1057282b0c1146175b046d825cc2ee61e730bc5879ac11d60beb05a5895f455fa0b35148c5a2b610da0c6d06675c2b63cb250ad8b2c87ea42f523890bf96d0cb4c6595f2d846987ffc9aea31b10f2c825cc1752175b27388228c194636810621944b2c65b0c6d0ec750cb62ce20c37046987ffc9aea31b10f2c825cc1752175b27388228c6d0262712896d31442b6665a0a096c25cc8fe17e2d8ad4935d43cb16e2d8fff8322c13160973067985d6c2c7608a33fea8328a945b09f1313882fb410324e71062e8596412e60b4b064585dcceeaa0888a216c300413e217e504ae877c43b1254b505a285714138a0ac50fa287eb42fda5cf520e68210415521ea9048b829dc3c5e15af0bd78263c10de17cf041785cbcca8a1fb10f8985aec128a0afb04b38251c168e09bb043d97052839b1dd72366876dabd9b095d06698329c3ece0c3d0b71830ca8d9b0c010af887f9412ba6b4d0faa823542f2e16df04df82efc2d3e0a5f052787ec43e261dad04938349c164e16bb04dd821ec15f609670efd8239c168e1589102b8a28413ca0cf106a9828143c896b4d8af898634109e08cf0ba78305c171e178f0b2787c4c8a9a158904389f9328a9b15fb05fd87fec2d761dbb043d8259c2d4e0ae72fc65f9362be20cd337c682b8c19c6480d0b5d8259c809a09bb06939e134430216a70f53876ec2f760bfb06738789c2b120c330ae6832742b59784db00c953e419ce0ab50edd876b42c4e15cca026c2a9c11ce5f8d90c098062df1b15f121928259c1ace16bb04dd857ec184e092706538c14cbf6a480d0ed3856242b9a1dad10c087874113a0a33192483174129e2a970b74828d43b0617bcb0c6c57c43fca095d06699c234134615a30ed182e8c3fa616d705cf85d7c2cfe4df9269287ec4f11a09bb0f5d877ec78e2158920b482794d24a0afabc46c5bec1a4e7ce90aba876b2e11b7d0d23688327c3b3e1f170f4f8fa5c3e261fb1238692f149381470d8ff285a5440ae1dfb05fd826ec3b76094704239eb02fa1b15f10ff28334c8c1a16a50f528265c107e085f04ef9c4943f621e4704a385aec13760afb04b387aec154e3c7110c090dd42de1460daffa82b8c19c61eb705f3914942cbe7e750f8987ec4bf6a16bb0abd82bec10ce71750ff2825743ffe0c2324ba5203612ba0c2704938329c2b9a3bf50ed657fd6180215f104ae8334c3d3a72f50af085f8411ae0c89064b8215c3e261fb121928259c1ace16bb04dd8309c124e08a706538c14c3b8e1f270ae6876b43c3a0ab50f9a83174187a1e570b4e8a2c46ca217d3058b8295c2c3a0943041a82a32e5eb1eb70ff2914942cbe1f13333a573d62be21fe5066987bb413da1757068787abc2d7e0cff0f7f857fc169e159f05af831fc3e261fb10ad68249c1a4e16bb04dd82bec12ce1ebb05538f1c4c752218121bac3154e9d17d75865a82a82baeb0981366085d6a9aeb094b05a5955d612e617730f4d87f6c11b63dd0b4bac26ec128d4975862a921d2e2eb16f106789cb44140a4fb4bf3ac57c43fca0cd304f28579446fd5675852383412cceb4d251491989d42d76096706a9876543f627db4b13ac30042be21fe5055d857ec3c8e47450ac4827942b620d45396895ad2d0eb1693061e521d640ae49e90efd87a0c13760cfd17ae57ed62be27fc5066953ed612ba712504a382d1c1376087b051382a9c164e0ce10ae6830f42b6a1dacbedac30043fca2923269285bc4e5a26eb50b5d8259c1aa61e95042a8a284a7e20ce706a2876ec3e424cc0b75ac3004157665452b5ac7c84188166b5867382b9c3b76087b0add87fece8c972b586a982d4c51426e0910c05f2d612221648ae5ac79742c8615dd11108596aa96b) (ReplayFast.packedGroup 6 0x3d0d25c19e724957154638600857c43fca5da30fc08354416a217510fa885a242bee0c8f0b4787ddc16ee5aa30bfb825b43e264e9d0ad6825143c8a09270b4c832542d7654f92b3a5768e8d466da38b9b856dc2d6e1db70f1b858dc3fca6b4504b687c4cf68a4805042a9d3a412ce16bb1dc48e4943e6a0cb6ab51ce86c11e966a384b69fee28d470b370f9b96a8e3ffe17d7255c9ca8edb1208a2a951c79743ffe1f1b064d82a6c12e617730fb987a6c3fb6176b052d8336c11461f230afe858f4be460cdd25c18240abe4717d7255c87cdc3fae1dd70b9b87adc2b6e083705f3834dc2d6e432327c29fee286471fff0edb858dcf68a3c5d05218310ca70a350939945e48ed2066e433fa187cdc166e17d721a19b88a8247080105109ee0abc470ce5044a5b88ea58666230feb834dcb44566238f2e8234cc3861ffead11c7f943ffe67c3043c82e5411461f230afe85adc3ffe17370f5b856dc3b6e0837065b825b478ba1f353c428290c116e16cd39a2823d4f38608c70b1b85aec907167c38b9b85adc3bae73c3041b5af0e2c4a45c306375cf0ec78653c38541876dac7871eb70adb915143b6e0be704b69e214f68a163722e1dcd14f3872d890ae8825cc1a161770b8e1c58dcf77a1e36b0e1d0b0c3e3609730f4d87f6c4082494305918594c167a16332d61c57743bc60bd2a561c30cc19c60952a961dc50cfa866728a161c597414ba5e4304699a30cd87a0d0b04b987a6c56921eb324a15a30e11a6168b3ae085dcc3d66159b24a15fd0e13b66e8127815bd0e11a61f1b064d825cc2ee61fdb0eed82f4c3d660a52a5a1c234c3ffe3cfd042198492868773451dc45f50e2fca1fff0b3c9c50c6ee21e9b0acd825cc2ee60d0b0b459b0f29287204105295c50e2fca1fff0bcc859e446a2743caf21d3e0c13e16e4384009fe0c19160a8b0b45825cc3ae617730685835ac3e36096b05b985dc416e24b830b2e9610c95721e750b3a833041a420980ac21c20043cba1701056e8ee242e6a0a2d063a5fe0ea1064b830beb9ae0a9f0745c50464825cc16e257f10b855ee0e13e217490f485ae0e87064182a5c1c20043cba1e5504aa831d2870717e50f2e8234c3ffe4ab90f3a8228c16460a790b9e9cd142cba6c3d0bfa834cc8e620b0aa0c1dcd1414b97e838f2e92ae43cea16752341825f4171a4c82a341c797411a61e750b3a825f4990609b304e18256c12e60d0b0f8d9b0f2990708010f2e82974ce5264510f8d857741a4209730aea88e42a107176b0fb585dcc3ee60c9b0f859380a9e071ddb0bed85dcc19e60c9b04459380ab6070bfb139a876ec2d4e34c0a981c292c3c564002a181c25cc8b897d038616821d2ba074e3122815b40e160e15bb0b538d3044c6d65038ebc87a128a071fff05668780c987969038bad8236c19b609730bb987dcc1916170b054d9380ed87a0a5cbb01db514d8795603846c9c31419b146038f8d9cd1412e61e731d845280e2d961ecb04b9875cc3ce60c8b05859600ad807175b046d825cc2ee61e73064585c2cb0073b092f785a00e3ffe17230bad955f411b56003ba6a827c2800760c10ffc5fff6db324ec4affec7cd4b1da0c5535d68815aaffb08010b3498304e0617bfd86008f15c9dfa2ee0a5fec7974117e3b8117288577287fb0b7905fc5f7f611a61fff15a482f4c18c661c921be597f63cba08d30aee87a6c2b3609730bb987c6c1876165d060e90c1417a56efdb394857729dfb1fb10f7d85eec110e08d9066c82a642d32617d06205cbf6100209f10bf287ffc2bae1de704db85f5c106e0ab70b1b82cdc3b6e20410f628280c3d36159b05cd8f4e412e6177306798342c2d1608f30b14879b416e217710f6882b4413021731044458df62cda4ab8a1bedfd0410017d7d84f887fb4103a4d7da6289d5f6163a0888aabec25cc2ee61e733cbecec248789597d857d8bb82d2fb34c11b108d35ae2fb097306b595e92c2fb0c0104ae823a42b820c3d14e0823c2ecfb23113e3e559f61802095d0afd82fec2d761dbb0583856ec2d4e7805066c509f62eda7c7da61091d12b8fb095d066c823646ce21f690b4c8b88288fb0c010af8856c417621589062082c4442e1607d8600857c414621f710618831042b120a990ec89f5d28f7b176d33ec5eef6a8ca34d71b3890fe4160e3eed0b5d8344c2e265ecd39925b6f69a7a74bd2cde5d6f611a6523d05699d924c66225e4acdec7ffcb24a4c8905f69e8f43bda7cbd200c9b6245c1208a3335e98af4e68966bd96c4973c412e6163b0685833cc13165ef1315ec7cdc12da7d88be5ec5f94a47a1dc505eb532f6bc7a1ffeba5ec27c42fca1e5d046987ffc11da0aed1dc08353c3e36089b064d82a6c12e61d730bb987dcc3d361e1b0eed8336c11460ca320849be542bba096d0f3e827fcba7b1dc505295b4f63b8a1652a69edc4f41ada6f94aa9ec234c3ffe76492fc482f4c2f061f433e125c4f61ada5925264482fb4f47a1f36af1ec7c6c153609730fb98336c11465f8906515e8f63cba1fff3378829748a123508a91ec234cc8122e8932189a41489616c3db91c827c2987b17993a1ec27c42fca08d326aa85eb487ba1f09059287a5c15ee0c2f0b178337c17be1fdf051f85b4c13a67055223282d142b8a0ac50f1f8227c8a4a1fad0f6f50f762fca1fe53aea9db743eda0b57048785abc2fbe0abf047f85bfc770257253d2a8ddc41a4a0ac504cf914943f5a087ebb6ec57c43fca0cd322169e1743dda09ed041985d5c1a1e1eaf0b5f87bfc18da0b4f326e8349410da15feb26ec27c42fca515d0acf82b14fc5a3771371682224fe3a1fad0436831fc2bfe4b5d05af85d94945a51f9058e9c274ed614b5d8ff287ec43e2615ad04938349c164e16bb04dd821ec15f61ebb0fc382d1c78e21779389285a542de1515d847c9f97410da645cbf2ec27c42fca1f451bb897cb4dc5a08890bb29fc74945a08010f2e87ffc9e821e590b2c820643fd278b10f9e821a4baea0ca2b22ec7eb418da5cf4bc2ec5f943fae4c9d05a285714138a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ded2d455db2e3ffe165d12f287c6c194608a304b987a6c3fb6553ca965de304c5977ec52f6285bc43de20c010af8876c42f6234253e105132e100217e50ff2879743ffe1fad28259212cc0961f1b044d82a6ccde209730eb987dcc2c960d2b0f4d87f6c3c560cdb06518228cfb3a553d041b8789478ba15b7051b87adc3b6e78c1102b9fb14cfb25ec514a3858dc2de21ef105838221c7dda0b31046885aec2f7615e3055d87d9c16ce4745145087d4c3c6e17a30ba29912c7f3208210abe83462c8971e5d0ffc87cf4a605584b8f8885c441a61484b8ef689794e1e1504b8bcc9162ac0971e5d0fff829742cba0bed0bf69e8f46a12097306b58596c2eb60ca304518590cb9e20d5d0b9e820ec10ea1d7305c6825acae89558b8b5d820c475ad458bba1e87eb4ba061e7305b99cc4c12e617730f8d9b922fd1734252eb457a2e3e360a9b04b987dcc3d361fdb066d88b22f51715c10f7456a2e2fca15c52b7952a2e2bfa57b8b945c5f943ffe08290b0a834542e2a2431064582a2c2d16098b04b9875cc2ee60cf30f798252c2c560c6b0b0d8596c2eb609db059582dcc1836159b0b1d9082c2bfa08a3065190c2c2d4271f3041b50c2e3fca1e5d0adb87adc106e71f3271887cdc43e21db7069288604194e16a704d385aec3b76087b057d82fec3f7647450b78905a43c6e0b310b1b957cc2bba1e7d0abe82e12c4177c0b04695082ed8160836be05d90c42c661652b605c7ffc46a208a306518f744e3e616a1271887adc10021fe50f2e8234c43e215b70edb83494c53216372af9857742c861e7d0abe82fb42c666b41043087f543f82375505c2823443c6e4c210f78557ce10021e5d059e87cf4cc821ff90be882602e3e71e5d0f2c969c45b6141f38b459fbcea8a22350af79c5aec2f760b6739925dbce3b6245acab79d48f4eb7a63f115e25ebce2fca08d30fff8276c2bb609730eb987f6c12760bd33679c7e94c3914cf3866d8f14446a954f38f3987a6c46a26ab2bc79cab5c77122d89045b832dc12e616cd0685825b4f68a1f350b1b96cccaee715d10598875c28ee71fff0f36881043bfa1ffd052e8566c98a217730b4597a4abae74d730f9b5b5ce2f5a6dbca6b9c31b43cba08d30fff829743c3a5e9305e987f6c10760c3b051d825cc3ae617730fb98342c19561dab0b0d85d6c2f960b2b058d87b6c18360acb04518328c15b20cc30f618d8c42e7a0b3d2d5985e6478ba1eb705f3834dcdf6616a10eeb87f5cd87a454530995bece100209f10bf285c749a124931040985adcc00609cd0adb82f9c119216b90596857a411a209d10ae88260418ca4ab3044a82d143bae08d90b83826ec2c8e5eb33159876dabd6715f1066982a943d4a1def39f88327a8d671f3729e196ace106e6ab39d849d0f2956717e5046282864170962b3b6d1825b489f17cb38eb98226ab96717c104c85b2ce2fca1dc506295d2cef6663c5d051b82cdcdb123930ac59c234c1916098b04b9833cc2eb6163b23995fcce11a61f1b054d825cc3ee61fdb066d91cce91260bd2bd99c2cdc96655b33847a88274118d4b33a55c978cc1916168b04b985dcc3e36159b0b2e881042fca08d31e2e828dc3e6e6133246987e941a6643d2b099c5f942d8a08c53219578ce2fca08d30fff9ef4c182a1dc50b6282314f0663c5d051b87cdcc8661f1b04b987f6c2e760bd30b6197a4c9b925692b219c29743c3a6da2bc19c7ffc78ba0a370621892543e36089b054d825cc3ae61f730f4d87f6c12760cdb3ea487c8af7a717e50fff8f174146e7953062187e9487a76ad33ae99a74c492a22513dbc5d74e4f8a20410f4d99ca412e61dab2a495a74e2fca1fff1f6e8925411360a9b0b4d875cc3ee60cf30f658336c10d655c90f91822e411296ad38bf287ffc1916168b04b985dcc2d961dab0f8d85d6c2b36089524bc87c8cf6f208b92ae48fb7291a717e50f2e8234c3ffe7953064582a2c2d16098b04b9875cc2ee60cf30ed587c6c2eb617cb0acd858ec92f2720105e985b0c19ca1f232b49822543bb2167d2c495e54e13e21e5d046987ffc9b260bd30fed820ec187609730eb985dcc1a1616cb0ed587c6c2eb617cb059582c6c3db60b7306158566c2cba0a5d361e925e4da8a1e1d0f9b9ae4cad263edd051187b0c1a7a7f9306248292414717f9384f885f9411120813249882324112a15a50ebc90484db456b9384f8879743ffe167d06619800c11120ac90b64876e29b2717e50f2e87ffc2d860ce52e0998a4c9d265693063e97a4c14ba0bb3107e87c6abd2709f1058e9a7129d2772011b889b512ad271fff1f6e87e0c3e46175b066d825cc3ee66003247858a4e13e21fff1020877f43ffa65fd3abe99ca2a92709f10bf28234c183a6d70ac49c5f9419ca1eb8a449c5f943ffe0c790b618228a812717e50fff829e4e9916f138bf28234c3ffe0ad30b598228c16460a790b215ac4eba7a17e4a589c2b5410e9731384f88797411a61fff0f39855cc16e609730eb985dcc1ad61f1b0b2d85d6c12d6168b061d8597414ba0b23069982f4c163a091d0444820742c860d5d0b9e9684eae8a0874b509c20043cba1e5504aa821d2c4271db7054187cdaf82763f12d045704e2fca1fff3c9182d14162a1e1504e2877142d8a08c529518597414ba15ed0f0e93f8c2bfa72a2b7f1c7fb456c94fe38f5b9178c3cde16cf0b77835bc3cee0cef0f77831bcf4c60b6f04b68ee2455ae1f6f0bb79fee43e6a16cd34425178e3fae0c010af89338c170217810af085f843d1216d704eb8325c3ffe1f133d318215c12da6d891dc48ab5c3e461e57052b8760c3e6a16cd1c928f82419194ce38af88334ca8c60989055285a943d4a16f70b6f858fc127e085f064f9e98c3cba095d0fff8277c3e26096d3f3182b8cdb123b8916c48ab5c11461f230eef825cc2bbe163d0f9a8216c2d9a09031c9287ef42d760c3d04638269c11ea087b0fdd8d35afcc7677905a98259c2d760abb0f238329ce18a1644bd31c7ffcdb122d89156b8d6c4114609730ef985b2c1ad6) (ReplayFast.packedGroup 6 0xbd3056182ecc2f1a1d7d2abc57dee2fca5d7b0fff53dee3fca0b450692828943f8a737b29bd56dee2fca1e373ebd858dae6f7086d285554dee2fca179f0faf9f5ee2b4a3106aebdda0ec148636810ef694aac2eb61f5b383d83172b2f71fd7253d5a5ee3fca1e25069285b3cbd96086ea0bdc7ffc19461f830fff8328c11460c4305618230c98a17a7bb53d827c2b4f715b105225a9ee98f62894a53dc2f9c3bae527b8b5b971eac4f70bb10ad8916b2f8f73dc10451571ee1a6e7bbab63dc76c413594c7b8f2e87ffc2cba4cf3060e8328c11463f7d0fc189b02e0f709730eb98d42411d61eeb049d87e943dea3de2bbddc5bd47af557bb84008260470420860bdddc7f942e6e1f370f5b856dce5760c550bca8815c2bf60bfb0ffd85aec3b76087b05838259c2b7616a705739aaecbd761db7275d9faee10da52aaaf5dd271419a56ebb9f0e87d4a9d775ecb0436820dca23674f1131b96aee72620a36b55dcd3044302663ab95ddbcecc57552bb85b2828dac5774cbb341d94aacbc766cbb8436903aa99771fff2f1d97884ea8a1fbd055a963b43b6e086d3b659446ce9e20bed065187e0cf8496f3b8bf29d8ecbc76453b0edb97b2c10da083729559446c8c3656f33a78822dc196e0cc51c9887cd42d9a1e372b51828da8a7758ed3f458d09483822107057d8238c2d763aff065697ed2bc771fe50f1283494cc75763ba11d87c0ccc7708372f65876daf4770c01057d87bec2d7617bb055d85b1c76e9423ba21d87f92f8771e5d046987ffc2bba4c51301287a6ac87717c10f64510ee3c4a41c4bc1dc5ec4ede5583b86369df6ad07715f531ce520ee174a0bd2b81dc329ca0770c87301dc300412ba08d93f2283362dfb71dab1eb887eaaefb752ab205592b6c66e2165d052e8787444926adb0f5b96b6c2f321dd70feb82f9c2e6e5edb0f9b915141a6e16b70adb876dc150661333e09825ccd41216a13c7957b6e3fca0b9504bc8775c3e6e0d370edb82a0ce9655adbbc6d820dad5b76d453d1c52b6e186e1fd70eeb90b6ac5b74b1b0ec750b6e2e6e7cdb85f387f94b1b61579041b85f5cf1b644dba58d82f5af1b7318935595636e3cba1fff384d85f5cc3360d5d051e82f5c815674f117048328c11467b2b0ec182e0c2e861eb734cd96acc2f326d5b069b9d66c2d6e615ab6adc234c14ba5cf104d9820ec2c761d7306798356c131609c32359975cac2b71f1b3f99825cc12b609c305599884cf73615b72d2d87cdaf4b73e3d04445696e18021fe50669832dc116e1db722a2828dc2d9a3cf5272483264116a0b070b838321c2d7609bb043d82aec178e0ba70fb387b9c3d8e09fd1450830cc2eea1e5306b29c322f7374dab21cd832dc116e4545051b85b34a731439b84ae8334c2b4617ff22a28dbb2eb3716a136de85adc9b5653c322a29fee2d3375e8b1e445266e3e36175b20cd85972c337769b304d5066e11a61fff06518228c1a66771abb4dc797411a61fff0f8d8326c153640b104b985dcc3ee61e73040d87a6c2ed60cdb0aee8328c1146097d069982f5cfbd66d450b3a5226eda7a17e4b84dc5f5c9635509bbc6096c6ac1371fff0b2e9d3c417da0ca304519dc6eb2e208d30569826cc81620a5cad8dc2db4c5956b1b8bb69a9929637511b0fff9d3c4194608a33af59346aba3708010be0856429a370b6d0edb5d46e2be21fe506698325412ca0d650ac4830cc153a0c72a88dc775c17ce7e1aa08dc7e143c097e1b869b85adc2e6e1fd72df55d86e188209d90b88858e28c3708d30fff97a2c99e635550b2e8328c1a663f7ca10dc7f941a4a0a250bcf5b06e40ae78c1061b5d06e2fca1ec52b795906e160e08870b5d85eec157615fb0f7d9d192a0370c0104ae82aec194e0ba70620830f469821eb50f4c827f28fd71d7910f95efae2e8a0b78adf5c7ffce1561db53a788328c114675eb36f55f7ae139a776b3c355b7ae3d6e5aeb27755d7ae11a650ab3b6582fb4997a5f89052e973c412e609b3041d8276cb2e21d730f6d905aa9dd746eb33759f5acf0d566ebbeb59ddaa8dd70bed0bf692baab5d71fe50692876da95d709f1327587f6c2c760973067987c6c13160a5d04448347481d564eb84699c3ac17a578eb8bad8336c12e61f7324785c3ae3ffe08a30561903ae3fca1db70adb832dc7d2e5ffcbbb5c7ffc2cba25e50f8d8226c194609730eb987f6c3c365e6b20849bcc2fad7516b28c287ffc2cba0a5d0bf68d424139a0973060d85d6c2ee66e490451545ae17da51850b2e505ae2fca0cc52824579ae100208d30fff82fb42cba25e50f8d8226c19360ca30451825cc3ae6177305c1858cc3d360a6b0f0d85dacae121e2d0f2087f52f0d708d30fff9d6ac12e61fdb2bd582fb42cba25e5044d8328c3ae61633350055eaeb7560cdb12f287dccd1e15bab8f2e87ffc194608a32e788226c81621d730b9e82cf48f494dab8aeb9c2aaeb5708d30fff8586c2eb641ab065182fb42c660d2cb8d5c7ffc114622c93f3c506ae3cba1fff0b0d8596c2eb60ca325558590acd57089b265e875cc17da0863350052aae167a173d059654aae3bda55cb0b2e50aae2fca1dc50eb88342c2e16088b04b985dcc19e61e9b0fed8236c2fb621f0b855d6cacbe5550abbb65877b4ade540ab8bf287714ade55f2b8bf29dcac9e57162905eb5dcae17ae1f370b368b824f6576d452de556cae2fca1fe50fff859c4af9608290b8a890c452ca0c8b0b458262c12e617730679835ac2eb609db0acd858ec194621f11164876dc1a4a522b39458f174b45615b70f5b9c8ac186d5a2b8b508f4e43f5a2a40b915df0ac3e6d522b8f2e8234cc6e21ffebe15c7eb4ff9652cb3945530ae2be21fe5066987794179217c9052a87ee41aca15e9061982e142bc60c72bfe5c234c3ffe1ded04218fb446dc957cbb9e585a84987a61a92de5c7eb4909666f130255cf2e186e44cb0f9b58f2e3fca0cd30b1c85ce414aa09d906a1880d2ab971e5d046987ffc3e360a9b04b987dcc3d361fdb066d8328cc6e208a2af65c21b4ed96))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8c30f1a87c6c2cea087504b98275411d60beb3bdd82602c1af1fdb0b1d825cc19e61f1b04c592c1aeeaf1e5d05f6859743e36089b04b9875cc10361e9b0f0d824ec139a15dd208489722daaf417b258d5355e2fae5a56baabc234c15a608633fc45155e2f960b1b06ad9342492af16b904e15c55e11a66f4305e985974c462083b04b9875cc1ad609db04b58594c2e6a7d02ad2bc27c411a661972a2b9c8043d36159b04b985dcc3e364c578b45830ecfc0d54578edb85f943cba08d30fff9d3c4a72e0b15258d9db2c11460ca305f6826cc3f064c512fc4879f412fa097306b58276c972f087506168214aa72f5d970b2e8326cd2ce6f42aecbc797411a60bed0bf68d42412e60d6b04ed8594c14a60a63061687accf12d61978bf282974ce521f1b044d8326c1536720104b9875cc2ee61f730fed8796c3bb60cdb2e4b82c54d92e1db6ae4bcf74496356c9784699250c2ca6086305319bc4c17a57897a628875f410e968978519830ca912f08010ef682b542cba1f1b044d8326c12e61d730bb9879cc10361e1b0bb582734125a08750f3a8790418420980a18bc57ecec2d7d17bbd3877b415aa1f1b044d825cc3ae608eb0f759c212b22f7fd1064d5a45e13b61ddb04b985dcc19160c9b25835f85e2fca0c29051485c54e8cd76178af8985c42be215fb04939b1ec2b116a178fff8230c3c6a084ca90bc7eb4c09674f11ee85f05e3e3a09130f565b05e3aee15a538835d05e3f5a52aaaa0bc24a4d80d6417849494fea882f0d410b5e5e05e3ffe16432e5a965c43cb61f433e3d5805e2fca6cf30fff5ff9e3cba08d30fff9e79c2cba0a5d2fe89b79c12e6175b04ed8328c11460a530b29858cc3cfa0b3d3e125b79e11a61e9b0fed82f4c3c663f513b245e79e11a61f1b054d9a41412e61f730f4d87f6c19b65c04af73c5f943cba1fff28b39d39c770208ef064d82a6c2b8a17730fb98776c19b60a530b298228c3cfa0a6325fe5d39e100209f10bf28234c3ffe52ab2fb38294412a20c090b3b99aac2b8a6b66afb3c27c42fca08d30fff820dc2b8a5ecb05049e59cd6cf165d052e82fb4bfa20bd30fed820ec12e61d730bad990c4163608a320bd9f9e2f2cf0c9b265e9a59e2ee608630eed8594aa2cf09f10fff8580c6a1a1ffd0efe8345c11de16770f4d8566cce5209730bb987c6c2d16165d0bf682fb49af97c67840087ae42b721621058c5d19e13e255d104445919e18021ef11fc482bec3df60c350b5d85eec157616c70620832d411e96fa78fd887cd4b66577a7843689482af4f165d3ebe829728f4f73a712185ee9e17da17ed05e982b94111173a7864585a2c131609730bb9833cc2eb6159b0b1d99b1aab4f1ded11925969e116a08f4a2d3c7ffc199a7ebaacd3d069c196d69a78ff2971f42b2a76a6a8d3c30047a42095ca0d3dc1243de21f35211d9fbc43df576a7a08d87d62ad4f1e5d0fff835743f0616130b6185c8a954f1fff056687cdaa54f16c30fc185c8a854f0d130ba1831cab94f09f10bf2822543b4a0ba504448d4243d9178a78bf28234c2b527387330385b643eca409305e95fc9e2fca15a52e239981a9e4f17c321685dc9e180215f10ff28334c3bca0be50ac4830cc143a0d4306598352411c67a8aae93c590412216d27ae8d9109a9a4f09f10bf28222415a21da523139409c2f521fa91c488596475c2094b06a587d9412e61d7315a482fcc3b167cb4a313c5f9411a63b090ed0879cc16e609730bb9877cc2b161dab061d824442c920895060e9ac1a884f17e5046985d94db8e0895058e920eaa04f17e50f2c8352c1696174b0eb985dcc3ee61e2b0bd587c2c95f209f8ade3c5d2c3cb16bc7864585a2c12e6177304a582dcc58fa3b0928565b71e2fca17650f9887b22ab8f26650f395971e100217e50469859643cb20b710685825cc3ce6178b0fed82f4c15ca08950f648d25cb98166c78fff83334fb0e2964ad63c31b4d80671472da382004998e3b09163e859643b527cc0a663c5f943cba08d30fff879cc16e608f304b985dcc19e61dab0f1d830ec17360895067282f4c17da0c430b9187ccc19862ffcada3c5f943cba08d30fff87e949c8e0c59163e85fa416e608f30bb9833cc18760b9b05e9857742d861f8334015c51e1296174b04b987dcc3ce60c8b0f859600a9c8f1fff05d482f646c621722a323c59648c0e16b8ad23c20ac1a566502a523c20042cb26b410f42938c43f8257baae23c76ac175617ab04b9875cc2ee61e730fa5820ac3d961e2b05a59411e100215a9062c999043cb209810f2085904e20e17d905bc877a42db15b878fff82b3444925d02b9c3d8e1c2fc95387866882222c70f0b650ef48ab42fb0f522b06515761e2fca235104e294b0c1736658793888ec228b0f17e50ef482d9475c16987a50e87ffa930f17e5046985eac193608950b9982172bd0f08d3114b87ffa9d0f09793a595da1e12ba0cd33f45963b415f609fb108382ad42d76087b061e87d9c2ece08e3179a5b21e910e0c55102b857ec3ff616bb043d8259c15ce5ebaa443c25749ed20cd2a843c334c7dda6ebb151e5fc1e2fda3508af83c5f9411a60c8b04c5825cc19e61dab0b1d9981cd60f1f6505e952c1eb20e09f0b983c27c411a61fff3a788328c11464e07062182b0c17a61fdb04b987c6cb20f165d052e85fb466a171078ad4827e2a20f165d052e82fb44b2d7e078b2e82fb4dc0f17ed18845381e3ffe0ca306218888acc0f38970bf25181eb9660800bd03c3004194e09a70b5d821ec118e1fbb1e9882dd2f80f17e50bd2891c2d80f1fd70b9b87cdc3d6e15b7061b978ec12ba4bfb045b92c6c3e22086d0edb963b4bc424cbb055a88604106a7e8b10839e8ec177a08311d8052feed0767ebb207554fee13e23371101882224dfb61fd727bd85cdc3e6e1eb70adb85f94bef66afb045b832dc81d64cbb0f9a85b34e6f615c50662821b4ec7608370f1b9d3c4ad465abab57dc27c43cba08d30fff905ec458e0d1d0bad82fb412e633950f35823ac17d61fdb0b9d833242dea) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17e70b0b85a5c3b2e0d570fab82b5c1a020a090f6b92bbccbde588f30d794d3c114616570bad8336c12e61f730f4d87f6c153615dd05e9875f43d661fe30b3a82974112e16a10414858a4104a71af040b597be3cba08d30fff82b4c83de08a30f3e8577481de099aa0f7c79742eb60cdb04b987dcc17d60d1b0f4d82a6c2bba6a1705f693a3a95df1e5d0fff83574f1de0b83065187d6c19b61d730fb9824ec1536730f23675e3be11a61fff3fb78228c2d660bd3041d903be3ae64a00bfb7c336c3ee60a9b0f6a96b3aeedf080104f885f943fca08d320978314414a216510f28825443fce0877067b827dc3c1e0b0f04478580416020bf105479fcbc105216290b0a83454176e0d25335795ebce4de55cb180a85d6c12e61fdb05e987acc3bda1f9cb937d09bc11b62a213237509be11a61fff06518228c3f0616b32258906aac8df1e5d0fad8236c3ae6177305f987b2c3c3609f30f0887b54165a0b3d215782db49b5557af8f2e8234c3ffe588f30d78228c2eb67eaf04b9823ac3d361fdb0b7a8577417a61d7d0ff187acc2cea5e870bbb85a84181e71af85b687ec4d78961af8f2e9e43c11a57eaf8f2e85d6c12e61e9b0aee875f4962566af846982b4cc95e175b04b9834ac3d3616db2b879b2ba855f1e5d051c82ea4ca1d6caf8f2e8577416fa1e850509592be3cba1fff06518228c10860b830f3e857743d3609733b475fcbe3cba08d30fff954bc194608a3387885acc3cfa632f05c18310c2bba222124cd58cbe11a61fff05e9931443fb61f8304b9906aaaa5f08d30bad8336c12e61f730fed82a6c2cba0a5d0f5988462825f4c2f3d1785d6c19b625e504b987dccc7e25a0914285e8be3cba1fff06518228ce1e21e7d3ec78cdc43f060c433e1d82972985f17e50f2e8234c3ffe0c2912188a5942d16098b0b59879f42ee60cf3114a8566c2c763d0906515df3e3cba1fff0aeb9633c1aba1ed50ef39213c839e65cf065182e0c3f064dcf3ce79f63a9b9f5e8b1111890c4960d65cf8bad97e3ce9e179cf92188322c151609730eb9835ac12d65a12a0e7d9bc43cea0d6b04b98322c3d361fdb12189485a8d9f1fff05f68d722b59f08d30fff85d6c11b609730bb9879ac2ed608750b9a8f6bc15a60bed39878258c17062d2aac67c200413e21e5d0fff9be3cb11e734f0ef69572c96260ad5242787e7415c209e13e1d8203412fa7c7b0f755cd3e3bce754ea9a7c79743ffe3daf1fbe825cc2bba175b3dd25d53e13e21e5d0fff9c13c66e2203126ba889244862690f0b2e82974b0767c253a7885fb41146393104449e8f4b9e2157d0b64823242d42083b0eb982cac170a544f04c785b3cd2f65bb6aa27c5cdc3b6e15b705eb820dcbc764f28a427d1e9ce82d704f8fff9e05c81620ca32f409812abf1f6e8112185be3e17da778ea7c7c58742d19778fa3c785f9c2c2e7e8ea3c7c7ffc4bca444906518310cbb1e09730645890c4fb1f583b226d5763e2fca1f1b24cd87e7418522431054585a2c13161d730bb9833cc1636159b0b1d9c6aafd1f17e52647830a4f51d4e8f8b8e87e72ed1f1fff0bad9d6ac18860ca2bd47c779c486225e5064582a2c2d16098b04b9875cc2ee60cf32e875323e2cba741719b88779cb07642db316d5623e3cba08d30fff835ac2ed609730bb987a6c3fb608db0aee9647417a5570f8fff82fb412c60b8306968328c7b821e1ab987c5f9411a60d150b9985972fa1f1e350b8e5743e3e360b1b0acd858ece3561f9cb287c2af4afed450f8f499603af21f16b30f3e93142d21f4e3139e25243e3cba08d306318598cb585410fa8419fa0cb8255e0f8400822c416e208210f425583e11a61fff0569834cc13860b22b507c234c3ffe0ad304d98f302c41f080104f8829442ca21d7105db5303e2bf60bfb2d8185aec3b766d0304f75603e156e17e527fb87c543bce09370aeb9f85affef0973053197742dfef3669040053fde126e15d73efb55fde3f421e74b3fbc23842d9a0d6d0f9a96ccc97ef423b1a608bc8440ad63f78bb98236c16457df78ef3977de2fca1e5d0469978dce86e74f1225b9abdc8b4e77a7050a82c543e360c9b37a1825cc2ee667290fed85cec3bb60bd30b299a61c14c615dcb57bc5f94a9ee1f1b044d8326c997a09730eb985dcc162a1e9b269b553de2fca1fff0b2e829742bda17ed0f0e918dc6a120c3b04b985dcc2cb609db0acd994dc11460ca33a0d97b9ce6f617430ec19d7ac168a0cc50aec8e4c4f97a45770f9b82384b76e49773e3b515de180215f10af087784a33949778af887f9419a616a504d285b7c107e163f0aef8777c10be161f06b685b343e6a09790f8c95a8c2f7234c13f6882e1af8ef17370ff2835b490ee65b70b878323c101e0a0f0abb9bedc3eed48778ff2833fc3dfe157f05bf82c7c16be6fb78b6687cd412f21ee50f8c95a8cb28234c0addbc30043fca095d065482aa43d52082f0ee787ec412f21ee5052289dd41ab165b78ff2835b43d6e6eb70fca825e42e3e091f068f8307c2d9a423b37d35bade146e1fe504ae8334cf96e15a30ed185dfc173e175f26ce87b943e325ac9102b5f2de3c6e1fe50f7287c64c83659411a608998a896f17e50f2e87ffc912e6b37058a8228c19464cbd3b6597e24c09609730fc1835ac13b67b710f3e825f4972d6b37a9cb82974ce521f1b044d8326c12e61d730bb9934de3fb61e5b0eed9b25aca6f17e50f2e87ffc14f20b150b299250c14c615dd0b21879f416455e378bf28218c17da76cb0b2e82c54b22d46378bf28234c3ffe0bd30f59826cc11460b1505299bd0c13b6165d04b99fc1ae86f17e50f2e8234cd22e60d7230d82c5414a6165304318298c17a6091d0ef19bbf2dfaf09732ee853f5e100217e50f2e8234c3ffe6d57048a96b5c14ba67290f8d8226c193609730eb985dcc3ce608eb05f58206c3c36176b0b7a82734f5ae77570aee82f4cbd0e1ed50561824d43cea0b2304c082cf43c820b2cbd6bdea743ffd5ad784008234c3ffe091d068e82f4ccd8a5ed105f69dd5c2cba) (ReplayFast.packedGroup 6 0x95f0b63960e3e28391411744bd903a2830bed59206450613e208d3052e859742fda0bed05e982c741112168b0bb98566d1c8320417b20d006481d5b6418ebf87dfc3ebe1fb133fb6990768820bd6e320c566ce29267290bb98ba2498ad9a418bf28234c3ffe0bd3056182b94e9f1b24185b19805ba4831fe504ae8334c118e16c766c085aec2f760855065387d9c16ce63690fa9631062fda0bd162206d106db120c6d69c0ace05d082b840e220c7974127a1e3d1baa6e106c00608b75820876dbd083204113e29c52417da2e8923b96c10613e217e50f49825b4684a788568c0b3604f4b216370ae8960e4196e3c890f8d8326c12e617730ff98322c11d60beb0f4d85c2c111216f50eb89fca43e924123044a82e947b5db381a74387f93a7031dab0435825cc19e6169b16c460e06118e1ec70b5d821ec1576703af6c0c27c4611208d2e6c0c2574118e16c70f6385aec2f76087b067d8309c124e0ca70fb382d9c190e15cd145087d4c19b208d931ac9ba63a30317e50b6282314e385a18184f885f9410520c290514858a42e2a393966408575c11120c8b054585a2c131609730eb985dcc19e6175b0f1d87cec2b36163b102082f5c80321fe5046987ffdd90209791e2e828dcfa924f490f918310c712a40eaf640dfff43b6dac818bb187fe3990315d704f887ffc11122965064585a2c1316203104b985dcc19e63c5d0bad8566c2c760ca33ece9303c17ae74672d8d876dbc10315fd05419a5f52e028f0134569603bbe0309690532835643e320a993b0d63c062fca0ccf0547858a4b07597018b38b1c0480324bf6e380d2fdc2f5a580efd80c7ffc14da9300ed80c274418c19b018ff287c643dca0b5904b49469c3db20bc30bdc64c061406c100f180c76ac2f5609730bb987a6c3bb64942ee80c5b356a0208b50b8985a651a0308f5102888b5b6a030c0111889d9f4188215fb061a8c1430a0309f10bf2aa40418520a290ef3a84035203165d052e85fb417da4c51058e8779c13e2a1018aeb82223820317e523df82d14162a1715060a878543bce15d73a7f82adcdffe16a1049b820042fca1e5d046987ffcb07690012dc38892466e2165d052e9d3c4194608a33d178e4c41a6609b33db8825f42afa588f05e9821d43fb6083b061d8350412e61d730bb9826043e560b2b061587f04896e47eb0ba2b20042e6e8800e400dc27c131d88018adb820dc3b6e4f2905eb64006fb1e70f12ae585d6c4bca0a5d04b9961fadfff47ff2de5827c43cba4bff046951ffe13e21e5d04699cbfc97ff160904e9927fc2eb608db066d825cc2ee61f73068d87a6c2ed60a9b0aee859d4fa1e0a5ca4ffc79743ffe08a3237f829743e360c9b04b985dcc3d36176b37f8857728dff717d0f2e87ffc1a361e9b17685cbfe11a61fff19b885974e9e20ca3069996494f47974ff84f88797411a61fff06ae90dfcf44a3b810b2e82974c6fe1f8335df8328c194a175b0fad8236c12e61d730bb99bf8c17e61ecb0bb5929fc3ce9637f849b96f2a86ff1fff213f87e0c1946175b0fad8236c19b609730eb985dcc3ee60c8b0f3582fcc3d96176b054d8ee042cba0a5d049b827c43cba7a7b37f195d1410ea4a7f855e8575414720c490f08509fed0fe175b066d825cc3ee60a9b1dc08597414ba09372c3fdbf8cfb1d687f8fff8328c602a407f049b9f63a80ff09f10469823b415da3b81044d875cc3c364108a3dfd143c156e093736df5aefe3cba1fff0fc18328c778208db055e85dcca1f16dbf8bf2879743ffe561f043c831e414f216790f8a82854122a673f06ae834dc106e7cbf222f87f5cad7d76bf8f7a87fd2ad7f1dd705f385cdc2d6e1db70f5b856dc186e0b6d360d8885ca1357cbf8aeb8779c17ae78df279f825cc3e36175b0b2e942fc7fca5c1339899b512a17f08d305699583c8bbe0d5b22609b5129e7f78df3b9fc25cc3e363b88b39fc234ce8be0ad305199237c3bce43df3d1f9f8fc88be6d3f067b9d4fada7f553f0b3b9d4fe99e6413eaa9fc775c17ce17370b5b876dc3fae1eb70adb830dcd836509aa09fd835c9fad7e3f85eb8200413e208d30fff928fcf87e318936a25e8fe2d420d37381f820da947f080104f88234c3ffe783f3e1fc29442ca2620f20e48b7fc2e1608c3069998fdaf07f1e5d0fff9043cc7be5c12b81fc775c17ce17370b5b876dc3fae1eb70adb8575c8a8a4cf32def82db4442d5bdf8f2e87ffc17ae6e43208798f7e11867970a1efddb7c2d4208370eeb82f9c1a6e15d72f6f91d7a8bbf080104f897b7c2ca20c093107991442e3a0d0b3f6fc25cc1a355edfa0879e37c860675c0bb6fc20dc17ce1dd7069b85cdc2d6e1db70feb87adc2b6e15d7061b9151499be509b3a6f5337ed83674df85eb9e37c12e61f1b124a5e37e3ce60c8b36a29043a91bf1e5d0ff68cd942cba1f1b064d825cc2ee61e9b0bb58577412fa4b12a3afc57c43fca0cd30b9b85adc3b6e1fd70f5b856dc2bae0c37051b9151417ae0cb73c609b06c54c60abb0f5d856ec2d7609bb0edd85d1c2c0e0b870af38339c51420c3305f285f0c14aa09653a8d856243f660d1305a485e443f921e370598983149855745fbc2f8779c2bae4896a22fd61643fc9785f84699747ccf3e175b066d825cc3ee60c8b0fed82a6c17a6165d052e82c74d921679f84008797411a61fff284f9314417a659710fed820ec1876163b0591825cc3ae617730679825f43de60d0b0625858ac1ad61f1b059582dcc1856098b0ef3821d42cea57fd0b2e829742d420d410516830b43ff20801244f859c484361fa10b9b876dc3fae15b70aeb820dc3f821d790ac293ca2913f620f3e8f5c27eb76e16cea84fdbc7c12e61f1b0b2d9a83c14b96f1f8f2e87ffc19161e9b0b9d857743e860bb3350782c743cb61d73044d9b2442cb97d1fbb0182f5aba3f08d30fff986bce23e0b230b21965c43cb61eb30eb98226c14b9711f846985d6c19b609730fb987f6c15360bd30f5982972ac3f080104f885f943fca1e5d046987ffcef9e15e33bb785b8413c2))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e370b1b91d159e23607d4788d11f411e1f71184f885f943cba095d0f4eab84417aeee11788882c1c2e0e08870b5d826ec2f760ca70ee387c9c3cce0b674c88876dc2ca609db0eed825cc2ee60c8b0f4d85eac193615dd044a821743f7a16c9061e82224106a1d8962f0858742e22168ccc88c5db4e64a67d9067a820d413c5f1118bf28336411b2294705b4857a4146ec4610f1b82d94112a34650ed57b8462f5aee20d708c59c5ec2217ad2c1c7d8475822b760db08c257419a60b070b8385aec13760ca70fb3829ec11f615870619a4844186a0835061e8570c3c26501ac908c7f942eeac5e1045a835a42e2260f90b9c8770412ca0930d608c5f95fbc217730bd585c6c193608957208d24c410b9a4118bf2bed842ce2f0e10f49879b43b8a89e1065ba9f84116e17e50431a5385fbc23c5d061b85dcd07020d3b653082e942c6e0969066c85c1cc6f21f3504dd85dd43cce08350f7169f862fca08634a70bf78478ba1773069db2984174a08b70b1b830dcb8fa1f3541c082c1c2eea16bb041aa3783fbc3159b0eed8810491359de1bd799805c9136218b0f1d6378612ba0cd3065382e9c3ece0c3d5570830cb8bc30c0105838321c2d76087b055d87b1c18820cb50bba627862d4234d70fb08358415761ebb0add82eec3f7608b7065b85aec13761dbb0bdd821ec3ef60b0704c38291c2cce0b870b438311c134eb2e0fd70c200413e21e73064594e1c1301aae1845a8570c2d320c9304fe6cb862be21fe505f6a03842c6e94e11e2e830dd49c20969053287de4b47273f10f71878c412861e490b9c653862fcae4e18fd2ae58349c31fe504ae8f174186e9b0104b48299413b20b590f1c85a64fce1f0e1c7b085a843b6e0c6d05f6a0384d68a1636c070c5f94174a15d10b6282d8c2ee287610f9973d869f0a3e24c7b0c22dc196eb761e3b0876dbaec3161d054e822343c9a0c72e3b0d3e15c8418761ab20824ebf6c339397cb082f5c100217e50f2e82fb4116e0cb70edb85db4cfb26d993233858dc11a20ba505b187ccc3c760d3b04b985dcc1056081b0495859ac123637554da082b050ac30abd0fea7e586e0928960dcb0c218c17daca613d79878ec43161652c4b0c22dd0cc209730f4d85b6c40820cb704368218c17daee611e2ea7884186dee618bf2879743ffe1fa53d798b4ac10a616530b91879f4198a7556c330c5f942c361e3b05eb832dd14c21fa56530c218c5c618a619e2e830dc4e6a8381102b833d4c8ceee21066a8234410c60bed0f9667187c102a1816550b01842f5a886136766d18613e20c8b0bc58592c1a567a5ae230c2a642d322864fc30c2574528e3cf505838221c3b7a5ef2e430c31b4176d88618470bca848239b0618bad82acc896190618ff2825e4146da0619db48572b80c352ab7750aee843bda165d0f8d825cc3d362041200c82f5c11c2f2a10edb65e863ffe20410ffe877f42b362e012bd36ee86e9e21ded156b8c6243e36089b04b9875cc1916178b04758206c3d361fdb0b9d82fcc3dd61e1b049da368413a20bd5137063686100209f10bf28797411a6098168d082f4cbd266003044482b942e62db410f64857741922163d049e9dafba34317e50f2e87ffc10867b790aee91b3c127a08650fd2890fbdd43080104f8829442ca216010580a8a85b5422ad7064d85dcc13e6170b0630855c3b5430bb755509569d1541aaa18bb6b4a83954315d77a5062a86151ef2a1b6ccbd8843fc9d2a1854790aac1ada0bb6d150c5a845c76dca10547825b4d0f1dca18bf2877143cda17713ff3a328643160d0afa50e9084b076e9210f46b64842f5ab8a104709c1e4d159b8a1c8908f175ee421e4f0ec79a2b4684aff2105838221c2d7617bb0fb382d9c51425086ff90c257419b208d914a3980ec16d22b750b7e92013ee43e721102b9b664b606b920f390c57c43fca7ffd2f10ae4844e6a83814a9082aec2b7616bb0edd82bec160e09870b4385bc419b229470ed885ec4724209d90ac482ad412ca30c9047a87dd469a60d0d069c65486180215f1301d8221c2f761efb39106e4871842081eec90df63c99e6417af490e04847272912136b99bfdc3de6557504f9644863fca0bd7293d87624c82d8121bec785eb5844208e177106788707029620f710c7f9410dafa2136ccbd886fffa5e21042a9da1b2c430cf5047a820d4116a0cb514327e8863fca081f0ebf87dfc2af227352c1c8815c118e1ec72f1085aec10f60abb281d70886d15a086d383cad083784308c70f6385aec10f60abb0653bd0831843086d3efb7d086190e2636da10c793c129e0ccf7210f4904b071a421d320859c411c2e020fc10c7f94c8364c21335a85bc451420bb1581082a55ba01b021ab3e823642d32767cf010e1d05bf82bfc11020821b4e291bfc19e2e95afbbf8309f10bf28234c3ffee7413dec856955582bac17b608317414ba17ed0ee682f35638209730b1585d6d3b8208890b458262cbe0e17730679830ac2c760b7905e9877e415860c153a7c6770610021e5d4d20820ec18760a3b0eb985dcc3ee617eb05b9830ac2b360aeb4da085bd414d20c691f6e8260410fa0c9119e46c70613e208d30645879ac11d61fdb0b9d8ce54111216f505e98332419225e8726e482cd3ed831e5d0fff87c6c552e09730511858f411d616f51dac6eb0617dad141062e9f2cc1275aac18fff824748032f4c105f682d8da2820c430f1d82cec5a567b790f91825cc3ee63edd0f6187d2c2b96bb40fa60c20043fca1e5d0469bb60417a60bd10fed820ec18760a3b04b9875cc2ee61f730ac58586c2eb617eb05b98306c2b360aeb3e03a31042bba16f50408821f4130233c90548876dc146e6d9904bc93b13ce83086d17449835ca20d8741c5a085eb4d975bb418b6c95723b683cb410bf266d062fca17f93df587fe396830ae526e462d076682714947206cd0613e2f1410fed830ec2c7609730bb9833cc3b561f1b0acd8262c14ba165d1020900643c3a17ed3dec822242d9266075b209b664fd161efb261085eec3cbe) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17737ef0777c7cbe2097304ed9250c13361d9b0eb987dcc16560a2b62f8797c610560d2b62f8c75e4130985f18f82bc9c5dee28af1054cb06c4a34ea9b10600857c43fca5c7d0aca87cd42eea08c7066385aec13760abb0afd8309c124e16470620857354de269a70438858c42b11a6f1dd789be74bd9a1f1d05d66ebc62be209050b82821142c62617105d662bc63fca095d0669ac3c43ed251a74fb8830f4196a0ca7055385a9c2d7609bb0edd8201c160e08c70b73879ec128e0bfb0673823642eea1f95042a82a542b2a0d45052282a4c180acf5106196c3c612ba1f5905838321c2d76087b065387b1c187a083550d867dc618e251a6f7b8c30043fca095d0eee822d42d32b3710bba8231c3d8e16bb043d82aec3c8e0c87046c87d64152a17690620831c5a3a1b3718600830d51ae216bb055d859ec184e092706208573418e20aa10b49a29c45a658d71860087f94100e0b0704638998c11b21f59047a87e54152a15950b49ab9c418e208710456831048b5a1ebb04dd85dec128e17c70fc8859141a9a08050f06824341a91ae71860085a4c1a8a094706a382d1c137617bb043d87aec144e097b0fd382c9c188215cd0550827f514e3094d05d67c9c62c6efeb105ebb71c56ec1e2718400826043ce609730f798342c4dfddc7184ae879b51f62f8710eee85a64aee6d8714e5885aec2f0e1e470bbc85a4c1289f871abb9a61c5b0e30c355dd8661c612ba9071041ab06c4187a0a99065385aed396190718ff2b1785e3620cb5054c85dd411b208c7054a85aec2f0e1e47579863ec61a16088b04b9833cc3d361fdb0bed881049136490f05296eec723621fe50bc38791c194e1f670bbcaa6c547621699046c82a541489a3b18bf287f9412ba0cd3061e823a419b20a951e2e879142b4a15e30f9a82a4c2eea0c3306638790c13761da70bde85e8cd96615d16a986a6c6190e087b0f63a86c3e3630c01062082aed236316bb0463a86c63e6a1774e0d8c300585a2095cff58c7f942ce2aeb10fca959f440adaeb1fe98876dc834e1fe50468b9ac4152a7bfcf358c257551621ddd045a85a6565621775046385aec157617870f23bdcc55e61b2b18600830d43cc6086d4e5885aec15761e47062082ec569619cb18ff28781c160e08d90fac855e413d1b4b18bf2829141a8a17790af185e1c18a616bb6a9882c1c2b4a3c5d046c6a2c61802095d1e2bb3cc4186a08350620830f415320bb1055387a9c137617bb04a38311d5e631779052273cc7ee62439d7d987dcc6180215f10fb8856c417620cf506209562c118dfb31901185f942f0e17790f22829142bc615e90f8c828dc3cc6086d5e988314c2b4a412d04ed7f4c62edaf820de98c798c10da597d0b5d85e1c2ef21e450af18314daa6309db30228576bca6317e56fa882f5d126216370f6285d143b6e1e370bb69b665f04189318bf2b84c43c6e0cc523de876dbc2631fe504ae8334c3d3a91d12e3ebdb443f2a0855054a856542af2c031055d87aec2b761fbb0b5d826ec3b76087b0ebd82bec100e0a4704638571c2e4e15a70b738251c2f4e15e706738269df0620c3d041a87da42eea1f590b82824142f7a0cb50422828c418621e432e1082245aec20c32fc18c334c116a1699557085dd411ea1f590619830d5c06208f173a8989ebc0631f7104028291380630c016ae885aec15f60a470463b2f44116a16990bba823d43eb20c35062082ec411e2080505228251c1a8e09bb0bdd877ec12f6607ce5e8c257527a286d104788ca84ed4d93d186008257414620c310620989ec196a0a990bba87d64106a0805061e82914d2ea0aa6eae8c300412ba1e470653ba744187a1f690fac9669c1532266af4e8c30042d321f590bb4831041762d1d18b498351323a30b070b838221cc83616bb04dd85eec1576167b0afd829ec3df6205767887db463fca5c7d0fca855e565a21f590b029069b0da30ca70b538269c2d761dbb043d831ec15f60bfb0fdda3c4365a30c0104ae85a641532fcd16168c30d4106a3e20fe68c300412ba1e9d5c68830f42dc615bd2cd3828c418620c41055d85aec3af615c70b93822449f1db8d1865382a9c2d4e09a70b5d826ec3b76087b063d82bec118e1e7b05fd87eec88fa0cf5303e823c3bea317e50b389f6243b8ac760e7a8c57c4100a0c450550876442b12e751850e835243e1a0cb2c3a8c5f9412ba0cd30b508238469ae1f6106b08e4e415761ebb0add82eec3f7616bb04dd876ec2f76087b0fbd82c1c130e0a470ad38259c170e17a70b438339c188e09a740a8aa5442d8a08c50ee2858dde0a21e36d4a8e594520c23c5d48a8936e51f22cf60c8a8c5f942c6ebe510ad2b794302a317ad0f368f8937ca315d10bb8779462fca08d3068585c2c12e617730fed85eadaca35e2305e96594613e217e50469a4e44186e0c6d39a2936e5d8a216370ad2857442ee20d0b0b85825cc2ee60c8b0fed85eac17a608950ed982b9538a32dc9042e7b1462be21e5d4c2887de59ec220414d4885e8c14c615dd0fde9469c120a0b0504a4878c330a3095d0669a6c04146e8f917828c76dc514260990ebabfe44187aaae10b8992b0bff230cd3057187da412a617bd06898790c18658f918f2e8257411a60cd30fff88105352217a305318d8c42bba1fbd061e9469c106a17bd0ec18790c2e46b061061964e462bb20c6d67b087a4dbb221637397e908e3bb231fe552708299412d21f7904829cfc42f4608d14d48a32842ee1a591846987ffc15a60a3352088760c12461633062182e0c1666162306998f174116e0cb7061bb72442d4234d706b08e4e415761ebb0add87eec2d7609bb0edd821ec160e098705c385a1c134ea2910636b3d853523489b7ef08276c2fb6177304b9833cc2d161e73044597bc3452317e50b62823142c6ea4e10f1b772464e6a83817b88b12442fca0cd9046c825a416d21637623085d143c6dc491858385c1c110e16bb04dd85eec1576167b053d8799c3df60b67504882f5d6c227d88d048c5f9440ae99110edb833143d8a) (ReplayFast.packedGroup 6 0x1701056e9973c194608a30ec1bf1a414521629068a85c5448620c8b04b987bcc3be616cb06b58276c3f4279c90f3a82b54c415fc698469a51a5d8d20b3361d47b1a72752caa93983be6a491267f3338ab8297328d317e505a2878543b8a0cc50f62b0ea43d1e1fcf05e79355c3fca15f53bd38da057d527f33159c87b3cfa2e15cf04b4829943fc21f191aa485ce35f5308010f2e8234c3ffeaca90f2a8255412021f0135098c4541ad6176b04b985dcc3fb60c9b046d8597414ba0ca30699918db27531fff0afaafaa54b51c3a98fff9112595520c431de0776a63ffe1e7f0566b9aa35b530caf045f821fd595209fedad4c20041502f6a8cad4c20041102aea8d2d4ee6a5f3525c4904517e6a78d5208d2dcd4c27c42fca08d30fff962ccfe66165d052e82074bfa278eb044482f4c114608e51af29155b7d531fff0f46933cd155208a2d754c32043f2eaca90f6b7daa61002168105fbab2a4151de6a98bdfa12a43cfdc6a9ed54826cc2d663a51052e76aa647ca08d2cd54c5f943eca0be311f072aa6f9b61ecec554c7ffc115e0ac325a19880325531ef304f9857cc12e617730fb987a6c3fb608db7654c2f6dfa51aca98fff82b35f6018ca9864c827f3e9531fe50ef2905c3a9534aa70f9bb92a63f5a84a8d254c5eb4803284a98fffb040417fa0803390087a6c2b3609730bb987c6c2d168500e854c5f943ffe1db54e3087d34119a0ccd0aeba64a42c521715121885e741916168b04c5825cc2ee60cf30bad8276c2b36163b7e94b0ca3b6531db7051b830dc1506176d1f768a51be65308010fff85b0c412a58930b108264386534019207582f5bfa531e5d046987ffc928620410b29b94a417a61de30b5985774167a1722f294c797411a61fff0fd1858cc2bba1e7d0b91664a62fcace490afe82a0c190617031a609a5f4194e0aa70b5387a9c134e16bb04dd876ec2f76087b057d82c1c130e0a470b33879ec170e094705fd85a1c19ce0c470fdd822dc196e1db74fa4a88a4198a1dc50f62878dc17aeb8c90b1b688a63fca1e5d046987ffdc19216377664bb925f7920bd30fed820ec1876163b04b9875cc2ee60cf30ed587c6c2eb609db0be582c6dfbc2098b05298298c2bc6d3f130d7931443c6e172305bea9325ef920a37483087b943e325e9d28d383563ef9309f10bf2a9f2411cae7c9a498a71434f9317e5044a877643d71fbc98bf287f943cba0cd30fff82acc18661e656f6487ce419ca16c304ecb072553920be30ef1b172412e61dab0bad822542e461f830eec8577413361d730f2585f2cf8cdc5c98f2e87a6c2db615dd2b538298d7be208dad4e4c5f95c6020a53044a8276c2f4a09730b9d8d4241765c1c99e2e830dc12d20d430f1c77b262fca0a374830b1b24186ea4c904b4878dc1ab20be30fb2857a5bbe1c6c98ff2857643db2f2c90f1b87b943e320bb906ac82e44a34df2c98bf282f8c3ecae30105298225413b617a504b985cec6a1269875a307b3262fca08d30fff82b4c1466e8c90f1ba93241886e4e0d264cf174186e84c98600b7c043fc9b8c9902b91d14c0fa86d0f464c7c143ef2ee490f7182fb410c65a394ef0830dbc19308d30fffbbd25aa923c5d05698310d29c19f498f36bb923de9317e50469b552415a60ba506318594c13b615db0eed825cc3ae6177304158346c3fb60a4b0f15824ec2f560c9b044aa8d242eca2b49720868d262fca1e5d0f1b82de4784209a906ac87c64146e08e53efe8ad243e7a1f32eaa4c20042fca08d37724a3ec51c921e630ae8a6a442ca6fde16a98875c43f8209db0bb9820543b4ae27104b9830ec1176350906a082f4cd30e8ff0f724c2f5ce0924bf6e724e96456c918e498ae8b4fc58091b649845b832dd0ea2e53142f8878dd271216374d24821b540919a49e1248234c3ffea0490f3185f8c17c60bd3262887f6c3ffa6fd6e124c27c42fca08d30fffa8125c6021e6306298276c12e60c8b0bc58592c1a561fdb0b9d82f4c3eca6607044a8f174186e1da541c0822246a12583905d99a61ce09216c31f1e6812787121db6e024c200413e217e50f31a3ec418a6fde10eb885dc413b615db0bb987f043e6209730eb985a2dc4e208890415878ac12821da54da06ae2612ba08b5065a830f583623051065364e2611f2fd890f49b0e278ec28389a7c2903abfb131db70f9aa24243f7a086d0bf287ffdd212ae890b5d82c1c118ec5090bba823d412d20cd53824830dde3120a534e4487ff43eca4c50f8c4c200413b617db47f8825cc19e608b10415834ac11160b710ebc820843b09ae89860085f943cba08d30fff82aec2f0e0ca70fbcb2c242ed209690620830dc178288892b01a418416ca9c8904ed8776c12e617730f4d87f6c11b615dd102094a9c17a59c8984f885f943ffe0a5324a187ff43c461e9b04cd8566c98a209730eb985dcc3b561f3b0b4582254176617a53abe622262fca1fff0643b178410f60cd50f63823d4e0928ff105299250c3ffa1e230f4d8266c3b364db92628825cc3ae61f730fb287bcc2c361f3b050d83184176609cd04e8b3fc396130c010ff2b14242e0e0c8704dd821ec11f616470f6385dd411ea0cd5061a9c1241ada0c4105e0a3fc418a617a3048282c142cca1e30e284c5f9419b21f594830857a416caddf0f484c234c3ffe0be340846242610da08d30fffba8253c12960905f185f8d02130bd3262887f6c3ffa7ff6cf04f06c42eea08c70f6385aec10f60d0706438d5432c130c0104ae8560597e21f590583b17842d760835153c7a8262fca1fe504ae87ffc3ed251a7061e82f04194e1ea70b5d85eec160e0a4704638311c2eea08f50fbc83354e092d3f165f8823642b2a906105b2b77c42c328ff124a18294c18a61e9b04cd8766c3ffa1e230bd1825cc3ae61f732628834142c361f3b050d82344176609cd67f8c567412598ff184008797413b615db04b9875cc3ce6081b0f4d8786c130209cd0aee8274414c60b2ce5f8c5f942bd20899295db77c3a7e308d305f185f8c17a64c51061d8298d7be3)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xacb9061a979c3597315cd3c1dae0e31973ee390f9aa4ce5517217b10b7882bec3df616bb0bdd8309c124e16c70ae6ae0e351730c0104f885f9418820abb1e2b85aec3c6e0afb0463b90e42de27ce905ba822541662163760d887694174a1e630fde822242ca6b16904ed82f8c163a09730ff985e2c1a56173b2e5382e14d6c20bb3055c856432673080104f885f943fca1e5d0fff87f14144a1e370b1bb90e43cc608950b2987694174a09db0aed82f6c111209730eb987dcc3ce60d2b0f4d87f6c2e7635090bcd85d2df07270ad34c382f8c176615dd35b08588c3f52441704c07b8e618021581061a827c43fca095d066987cd4bce27a0704638331c2d8e16bb04dd85eec184e1f67053d8301c3df615cd218b87624162208310444877043de209950fe2828941a925b7b050e830dc1866405d05748224c1879e4398bf287d942ecaac99748c7e0e7807208d2dc1cc25743e6a5e710ed6960e4137a08fd12307c0e62fca1fff0b3c820db2073086d401c780e62f321dd777ec700e759320bd2c01cc5f942e2a1f15598c890c33fb390197d0c7bf66180217e50ff287ffd88b20879063c829e43e2a0915058aa65643e9a08cd066682b341a4617370edb85f5c166e1eb7055b824dc2bae15b704db830dc146e1f370ef3822dc196e086d6c6c82f5c3c4a4c0f102ba1b6469820ca705538269c2d7609bb043d831ec3cf61fbb626c827c42be20a4106b4830d42e221dc10468828c4106216370ac48798c1692165304ed8576c12e61d73064582fcc3b1608890488891c30db315f104ae8a51d07020b070b8385aec13760abb0b3d8281c194e0a7b0ac38771c3e4ea4d906b4830d42e221dc10bba833d43ee20831045a85624187af4a90b2692f4349b30c01626cc310411320b91065a98473b1b30c010ff2a55642c6e0c2504b4829954eb2294741c082c1c2d760abb0b3d82f1d43620c35041a8310479ea089905c8832d415420bc30ba682ab4a035a75986008334c69820c830b818329c2d4e1ea704d385aec3b7617bb043d82c1c130e0a470b3385a1c188e1fbb06aca1324113236010fbc8310413825a390b9c822cc3dc595598ae88798d1f623ee10b29875c5aa620a85602466566136e411d4d2c876db92b31f1b044d8326c12e61d730bb98322c2f16081b0f0d827cc2e1609f10ef690d0c139a7645044483475d032a659049682f55c4e1a6598400827c43f8217c10eb887b249de19a59859ba2964195ea7991dc0629663bce15d70beb824dd24b309f10fff93fdc3bfa1ffd102087a6c2b36672904b985dcceeae1f1b0b45931442cba0b1d16e4791662faeaca90f9b711676ad21db504db876dc156e97995fcca01643bce08010bf287f94126ebb990b408223d3f32d0a8c02cc285c3f6ebb98dfccc765c13eebb98cfccc2d143c4a0c2505db875dc2c521e6d47d89883b2f331f570587aee634f331f1b04b987a6c4082580eddccc20042fca1e5d049bb1664145216290b8a890c41916097305058586d6b32179d05cebd6643caa0b550480878b4125a1e630fe87d6662faeb318daccc2cdc2faeb3190b9bbe664d159c599e94cbc6630b33e999654c7e6663fca1e2532d687add38c1e999bf5d82cdd933320411728a5e83e333086d754c9de9c3bda1f1b044d825cc3ae61e9b05f987bac3c368e990beb88104fd758e998400827c43cba1fff0f2a8355416aa09011639824b4101a0a4305c485843d5330b370bebb2a6613e208d32efbb19044081d2998fff87d34119a0ccd059b87addd63217d70ff2b18643c4a0bd6d64cc5f9417da0863042ea626410ca0895424c8594dead209dac24cc7ffc124620413a40b29833133080104f885f943ffe08890b6482254174a8f1904b9831ac2c3609db0b2987ff440821d9b0fb98286c139a7d08c78cc200410361e9b04e6881042ca615db0eb98582c3c361e2d0696833043fa1eb198bf2879b43b8a17d74954b346366330c8b0b458262c12e61773067985d6c13b6159b0b1dbf4a33a331dab0bd5a94643f55cd19ecf4a4065f432a119530c754663e360c9b054da946612e617730fb987a6c3fb61ddb066dbf4a3d23309f1046982f4c1076163b0eb9833cc1636098b73e46846610021e6347d885744847216530eb88276c2bb61fc104b9875cc18c2082b0f158250487f9a619f80cb18662e6e15b74c947e86613e217e50fff8788c3bfa1ffd1020931443d36099b0acd8766c9b7209730eb985dcc3ee60c6b0b0d87e2c3e76168b050db6065283208890572a9063283317ed0b6889b8348330b1d05d9ba064132609cd05967606610020d410fea7a066100209d10f38990ec18c1f0198ff2830942f8a1f1ec80cc234c3ffe0ad305f68218d3bc2fde10bb98332c3f9617ab0b8d8326c16b608db056c8217597d21dfd102087a6c133609730eb98276c3db61613365972fa6100209f10bf28797411a61fff0b29a6a4413b615db04b9875cc10360a6b0f0d827342e3a49310f1682b24112a0d41059987f5418c2172306ae8208492add9e984008234db1d2fae9056982fb410c6fde10b29a6a442ee609db0aed85c6c193609730eb98217410361e1b04e685c7492621e2d069687cc41a8215d12d238208418c1fae98400827c42fca08d369f8a3924d62609db0aed85f6c12e61d730679879cc1916082b06958206c3fb61e1b0445875e417a65ef14d5487d94139a0821196b83185f5c2088906a085fb41259d8e98bf28234c3ffe09230efe881043d36099b0acd8766c9b7209730eb985dcc3ee60d0b0b158586c13b61e3b04058792c2f960b2b0665830ec14560a1b6eb4875e5a6d20bd369f887d95bbe232d74e449783c1a320ad9799474da62fca0bed0431b2984102a09cd2f07b6c041a59dd698f318574418a61d7105428bccda7e1f569bf6f924c36ad309b74ad4ad6a55b5209375cb487ebc2f7ed4a8dcb4c7ffc10daa969050187cdb52d3a1690597834fc954e580ed8b4c234c17a64c513ffb87f6b42d308010bf2879743ffe0acd57d487a04165217290f94824bc3c02) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f0310c08329c154e16a70f5385aec13761dbb0bdd85d1c2b8e172706338259c128e17c706938579c17f60ce706238789c514217d7724282cdc126e15d705eb85f942c5209c57da2823e42ef20c6d603c85dcc2fe60c0b0b4582e2c10960ccb04e587f2c2d5615ab0bd58326c1876c8c52d63a6b16100209f10bf28234c15b28cc5044a8239419ca088905e982b44183a87790b2487c2c12221f730ed085d04b78d8cc584f885f9411a60ba50ed282f4c11122095058e85d24e28e15d132e3b35e4ab8e3b08e462c27c42fca1fe50469b9d156e8a089505d28769417a60889058e9c51d128a0b310f98828dc3c6e1ee51c286dd171f0ad7458bf285d949a4de7458bf285694f14e8f85044a7ed162fca08d30669858dc196e08b70636b01e42ee617f3060585a2c1716084b066587f2c2d5615ab0bd58326c11b60c3b38a3857354f0a0a37552285765e28a08950fd2a061417a61e370559830cc19c64f850f899cad3128bb6850f647c51613e215f10bf28234c19a61fff061187a752ef28f850bb287d9410ba088905e9878743b1216d13e03828cc2b121fe1061985874168617910be185a3412ea174cd522c200413e217e50ff2830dc14ca1e796c22878dde88a08154bbc85d94111216d12313859243cb2174104887d1162be217e50ff282255708a1d897fc2856243bca0a54dc22e411419a5d8458bf287f9419a61f050f72829551f0a08957fc2a411618ca0a33061993e143e6a7c16ffc2c57c43b12158904e4877249f0a1f3504d663e1613e208d34bbc821743b6616c90b7269e16100209f10bf296b1c15b2ad850f1bb0e14102a08e54bbc822242da216490488876842e821e58e1c2c5f943fca0cd3044ab1615a30a15e5344b6b61613e217e522c382d943bd2d18524c385ae415924646e2c2c5f9411a60cd30fff82255a30a0a3305999261c186617230f0e90a9ba30b09f1046982f4c18ca1df179946061613e217e5046987e942f4a0bd3044482c743e626dc75b42d746ccb8dd6858fb2b6a1412e61f4b0fed82f4cf14ea06168a076a163de6094b0b15b43e4e159ca858bf2858541a2a0b9d12188322c1516168b04b9875cc2ee61ef304a5858ac18d6161b059582dcc1836159b3856a83e55ef1e4858bb696f13490bf4f9042e8b94446a1f8858ff285e64124a0a830b5bb94142bea0ab75f82a421410f2d904c842c779dc80a093704db85f5c166e9c60df82c5f9419a61fff0fa682334136e1de74a82821e418f20a79065b828dc186ecaf95e108a51c2eda0b070b8385aec13760ba70fb3829ec11f615874e8285f4c1a869211041a8f3d417865a5ace82c334c1866b6110be18250c79ea1e13045aa32a32a0b0937697c794163ffe8905043c82addb20a0ccd045b76416136e17d7059b8779c126e9c60c482c27c42fca08d3480287d35c80a096d04dbbd0142c52ca05047682bb58df23b81044d8326c3ae617730f0d827cc2e160c6d04008d094f4b2099f0ae8b35e4125a64850bb8728163bce093706368d094f4b2a2050beba7183440b08010f2e8795416aa173f054f877b455ae15d1044d8ff5c1259f405d97cad016102e0d4f0fc7bf3e3c80b17e50fff831e414f20a37061b8a51c160e08870b5d85eec3ece0b67145093e14a10d9005849b85f943ffea6f9055badbe4136ecef945fc831e414f20a15058a8779c166e15d7045b85f5c196e0a375e10b6fe5b9f20bd6edfcc25742edadb29047a82bf5c5f18bf9fafcbbbe57df21fff29dc8210c3bce9c615efcacbe4189dbdf984008797538c2095506aa87bdcee7eeb78fafcc20043cba08d30fff87a04142e1fb70fae82b74115e1f2f382294ee43e360c9b054d8210c12e617730fb987f6c14b60cdb05e98240cebd9bef98b9f8315c3feef4a0f77cc7cfc2cae9c60e77cc7ffc119a0ccd04bf6dbe62fca1f150ef3826dda5f1a6f9d97ca6be38df317e5046285b141abe7bbd04cf66be612da1f3566c0823d395f30a37717caf084cb4db2f98bb6bca83a5f30b370bebb42a3c5f30c37051ba0e05f0c20cf4fe7cc313c3d1ed0a8ee7ccee2418dac958f67cc7d949261acf98b5bb80e4156e90f8fa7cc5f942c52c079162882173c9f31e9b0acd8766c173609730bb987dcc19e6094b0b65858ac19960a2b04799411ba1f3a0f9062c643e6126edb790edb683e610021e5d0fcc82084103208610aee879055901af79a52383164d68216f9057cacde46ea9977984f885f94f74e08d2e3bcc55f413858779840085924ba4e1770edbcc26dc166e8b78f5bcc234c3fb638952f4362de62faef3798ef3b4de366f385610f2e74de62baef578c9bcc797411b6177305a58776c3cb216590b298294c197a0b7d3c88735e62fca16290eb87d5e62fca90396fdc879b43b8a91790bf287ffd59520b6f23e8859e580f2b3195a3c85dcc11b60c3b443c9600b22f3080104f887ffc3b6af0392f73b54653a3292a9598c82334199ab479403caf1e43be2d2796cf485b442ee21d710fe087ac43c16090b04b9875cc2eb609db04cd820edfa51d279e03c85dcc2e3608db061daa1e510f23b08de3cc27c411120837603c85dcc11b60c3b443c89b5b68f30d0b0b858222c12e61773067987a6c3fb608db503c761e63ce609730bada21e350f309f10ef8909e310f31e730479825cc19e609db05cdbf4a340f317db7e94701e616e6797cc03cc7ffc2c06d8e94fec77ee63ffe086d47dc833359332580ec7dce86e5e0725ee7382492a9b2f7309f10bf28234dc87208955cdc8276c2bb609730eb9879cc3c16082b069587a6c3fb6173b055585e6df0720ad305f19c4c4100209f10f2e87ffc1112350935b082eccd30e09810b1185774692e0a630bea85af37373165305298298c10c60be30bf1931431373094b0ba5825cc3ee61e9b0fedbb2a3437317e55f5c97b9c122a9258df5cc7ffc3e9a08cd0566820dc2fca1fff0b3c8580c2b8ad5194e8cacc643d6e1dd70b9b87f943e6e08b70adb82f5c196e8cb904948815c2bf61dfb05fd85aec13761dbb04638349c2c4e) (ReplayFast.packedGroup 6 0xd4a8fa2ac7eb5fd29b4558b36bfa53a8abd0a96a5465157f0aa17bf567c829b411c20d3efc2ac7a4c3f5a0d3f0470ad453d0ab17e50b1485c54166edb950bcc85adc1a6e1fff0aeb890c41916168b04b985dcc1296175b05b98566c46a247a706519c7cc2d424e3105f3ab3e43bae0bd72e449ca2bb72b15d7069b85add932ae59530d4b4e5417ceacf8e9cac7f943d260d250adb8775c17ce8d950afa91e9c2bfad4a90f5bb941560298d958f5bb56542edaa4a8eacadca2d6a2ad4a8f2cac7f94182e17b7046785d3c2b1e164f2fdcad014124aacf8e4cac7eb58e298995df4a87ffbe32b1fd7069b85cdc17ce1dd70b5b87adc2b6e9e94ff4ac76d58201be958eda8780d82019e95e78a82cdded29ae958ff2834942eda3e96fb4af1c55e072e6950f4997b9bcd2b1db7554a87cdd0d2b1fe5580a82d142c4a0d250412af853552b16a1564a82dbdc52a583b36b99e7b42b1de2958ff2857f5792a66a305a29af0b792b1fe50ac79e3241a4a7fb8d64ac7f943ffe743d11a8a97942ffa0c030afe87a6c2b36672904b985dcc2d961dab0f8d85a2c19960c3b0b2e97224af4e4a8b373c82d142c4a0d2504129524c171e178f3db89e29c7019cf158bccbcc550e2a0b37638aa1665bb5245454e3071c563b6a84a8c38ac7f943d260925458a82a0d6a2a34d704b68d093162b0b376a547cc562fca1fe50fff821e414f20915058aa04543d2609256a8aad454166e1f3723df98df4ad7e0bd6da8ac76d5f109d515859b827c411a61fff508a876d48f7e0bfd390087a6c2b36672904b985dcc3e36168b061d85974eeae6e06d08ac7cdcd2facf60c08ac2cdd24b21db6df0ac2f5c13e217e5046987ffdf42ab2150476833b412ae160f045f82bfc11de167952427e8562fca1fff054b823dc11be0c3f0b37859e58aca3fb2d90ac26dc3bcef0390aeb915143ffe0b3752f282334199ab3c538a39280c46a2c0790b1b878dc2ee670ad35e385fcc18160b8b04258332c3f9616ab0bd5830ecf14e4d274d629b49b602b0ab7041b85f943ffe167904dba00562fca8d655ef285f5db7ca162947f2afb943f1d8fe5ddf2b5f95bdca0816ebf2c2cdd0fcaebe51218907cc8f4d87e585eb8575ce515bbe58bb682f5bb7cb09370aebaaf93d7cbdee505db6af963bce0b3770f282f5c2edaeee50ff29505cb2f5a3e58bf28234c15a60ae51c0b6f7962fae17e573b2b07942ce2162962f282a5c11ee08df1fd98dd44a9e5a5e5aec3960eb8bcb080168f285a0533cac8613107667961a16170b04b985dcc3d361fdb046d8ecc3a3cb1de7059bb8796b0760c6d2ec370796126ecee50627afb962edadee5ad989b21c3fc9eee58ff2857f4d90dcee59458b5d953eca98e5637282edcbe92d0e5547271b9755ca5c894d728205da1ca1716cd72c90c57aca9120d572c5f942b4a15a94272890c4b91217e5489088d443d36159b0ecd825cc2ee61f730ed58332c18760a2b044a9e29c16f271072b90a5de4105a165cc272c200413e20ae10f7085f6331cb16cb57b287b2b51cb080104f885f9414a21e51360b74396cfb2546510c08329c2d4e16bb0edd82bec17f67838cfb2c58ac3c56af6584b9875cc3d361fdb0fad8ecc3aecb168b3f79880c3cecb17e50b8a827143e8a0ac576b2b8d95e6cafd650fcf87e3cd636089ef9b2da324102e0897353285c5bc6cb0bb70ebb85ddcbe926a64feb2f75957acb15fd46127759617ae176d48907b596189e0a9f358d8317b1acb1fff0fa682334199a1de771e2824ddd2c9c5658ed585eac12e617730f4d88d4580f1e9658bf2a92942fae0cb7045b8575c166e0c374332820a42c521715121882f5d184a168b0bb685dcd474a159b046388d442d76ca85055d857ec84fa1e36c332c5f9411a61fff7ed282f5d184a176d33ec82b15474a08c7066382b1c2d8e1ec70b5d826ec3b7617bb043d82aec2bf60a870fb3823ec180e09070ac387b9c3e8e1efb05b38815c514216f13233909f42ea60b312c25878dc2bc697a5051b82d943bd20b85069582cac2e5609730eb985dcc3b5608cb041d87f2c112a0ad905d28f2932f4b1fe50f3cbee94192a772731e57ee96180215f10ff28334c14aa096506b28e5242b1229970619856042f224f26d1d2c33d411ea083555c47f6962fca09c57152827c42fca08d3065b822dc166e0c6d38a39180d678a2351603c85dcc1816168b042585aac2b5617ab061d834ed8d4a08955d9293e143e6a58390b1b8231c174a1da50b5d82f4c11120c27049382c75128a15cd059887cc43b5a1f130f1b71a9613e217e50f2e8234c102a8f850bb287d9411120bd30b689189c8d9e50450b2c78a96196e08b7059b831b5678a2351603c85dcc2fe6168b05c58332c3f9616ab0bd5830ed358afb24d252c5f95684af6256d92827142bae80a4cc52c5f9418da4603603c85dcc2d1615ab0b8d830ed2ef28f85767cbd3e3014b0cb7045b85f5c166e0c6d25019180d678a2351603c85dcc2d160ccb0ad585eac1876e7457d92c58dd764b4f852c4276c962fca1fe50aeb832dc116e17d7059b828dc17ae8c250bb699f64158a15a50ad4a14943c6e1ee5201099ad451428125102b857ec2d7608c704b3823d47b22ab88c292c5f95324a089513a89fc9b324b17e50fff87d95424a17fd060188d4498a21e9b2a40b4503424b5c47727cb3893024b40210b7882ec56a0208b50b89856651a01ce258bf2b5a1411a5f6258bf2828a42c520d150b8a8575c2fae08010fff890c41916168b0f45825cc2ee61f730ef98252c2d96162b05b9830ac159616d94612856a4540e17d904918784412025046c612c2f5c8f7a1636da12c5f942faec8250aeb82cdd704a162941c482f5b704be82505eb85db481d5e8258bf282714b58dc8258fff85ff41806fbc50bf28797411a60bd70aeb82cdc2eda67d90aee858dc3d36159b05628569412e617730ed5878ec2d160c3b68a0890c5aca1fbc58bf2879742ce2162904e2a4f14166e15dd79e2c31b5678b0b9b32c3936e3278bc86120e478f162bfa))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x8db061d834ec11764f850bf28797411a6f3c538a3859643cb215e96d9aaaad43c6e1de9040cb1a942bba08955e5a87cf42fda0865340189fc410b9aab58af885f943d6ee8b5635282255796a1d890ed2858dc9d3a454d3ea06f2d613e217e50f2e8234c1112c4b50fd482e942bba0bd30abe82df4163a0bb2e25ac797411a60c6551f282ccd8ef26802f45ac200413e215f10f2e8234c3ffe1eb74d6282fa42fd216370aee93a748a9a1f3d0434884dc2b12680304c0876242d860cb90f398222417a6097324c38342c11920b70ed9ac5f943cba1fff741282ea5314a15dd044a855f417b21722f19ac7f943ffe0d250b12820942e6e15b70eeb878dc17ae16377f2a833356c6a16a14aaa820042fca6bc738568252c1a960b4b0ba5825cc3ae617730fb9879cc3e960d2b0fed87b2c2f561f0b3c539349dae8a1f31044a825c43da20cf904c087fa43d09b6358f5baf553ac6b1fe50fff87a4de6f216030b50930f4119a0ccd045b832dc2e6e15b70eebbb0d417ae98350fe2828943c6e1637385682d2c2ee608db0436a26e3d86b08010f36b01e568f2937944dc85dcc2ee20b710b2c87964187608c10490a21e41301983585eb9dee412c21761055d87aec2b760bbb0fdd85aec13761dbb0bdd821ec15f6098705c38251c17f6168706238269c40ae704945ea821b526f289b90b2c879642b521da905d4858dc7122c9d50f1b62f563d6e0c375aea8276410da9d1974eaacc65aa32937944dc859642bd21fe54bdc878dc3dca1fb105226d75610dab3196a8ca746526f289b90b2c879642bd209a958eaba7562ef21f7964eac7cd43f62779d06786c7563fca095d0f5ba3b548b5a1f1104b2858e444e297b9054a8250c3c6e68750b2263b5613e20b49044487f9565aa1e376d6a828dc3cf21de50bc882ee3b5ab17e50ef482d942cb2089504a5821948259b2d58ff282794b4f592d58bf287ffc10f20a790b3c82454162a1fd70eeb824dc2fae0b3705f38779dbaaa16a1781c830dc2e6e15b70aebb2354954ee4590f9bbc9548a8a56bee46ac7ffc3d6e1db5203c9bee41ac2697d055d87aec2b760bbb0fdd85aec13761dbb0bdd821ec160e0987052382e1c2d0e0c4704d3b4d555caaf1950466833341a460cb7045bb3d843d6e42396ec8858dba6ab1fe50492830948a8a72fd0b1b879b52ab1bd558636a1a53baab15b70b9ba3553daab1eb70edaad45560298d55d2aabc0e3eaab4aa70f9b9227564a995558636acf1446a1a555869b87add59f21e935a8a87ffc3e6e0acd632ab4554195e08bf339cbd153a2ab09370f5b85f5dc95215974a2abd953fcabe1e50b2a834bc18daf654f72ac31b51ca9ae558f5ba054480f18e558ef3a7153ecab1eb705cb87bdc2bee0cbf0edfa7a538cab1db5792a619562fca16290f8a8205c149e1e8f0fc78353c131ee854f92ae495504a9b255859b85f5d132992558657822fcce72b45506a760956126eec55059b85f5d09519c558aebbc653d8ab166d0f478313c3f1e) (ReplayFast.packedGroup 3 0xca75c32a85f5c156e0937772a82f5b24eb16710eebb41d559f2bfb50beb82cdc3b6e0ab70fffbe1d4159a4aa71e9c986a4126e15d70ef385add0f6ae3b551da7e1d6126e15d70ef385add0f6ae459742a876d411c2a3b5110d741d63fca1e930692856dd7f6a17d70b5bb7ed37f6b0ab74bda77ed6166e0ab70ef3a3ed54f6a0836c7dafd5543d6e176d3cf6bb5532f6b17e50f8aa4b534f6b1eb7049bb51530f6b17e50f49857143b8aacf965da876d55951cbb5b0d4b9653176bb479598c97bc416e634316c3c78ed62f3a8038d1daf58d43b6ee3357edac7adc2e6e15b70eeba00542d42ae950fff82f5dfcaa08cd0666a555418dac0790bb985fcc2d160b8b066587f2c2d5615ab0bd58326c16b6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9b7493aafed43ffeca75056685f5c3bce0ab7049b85f942bae4f2b773aab3e42d4216b70edbb45d4168a0b3705eb879b51769d1758edb82cdd0f6a81750bccb79d302eb1dd70adbba9d43e6dde758f9bb58d43b6dee758bf287a4c166e15b70eeb82f5c2d6e1f377d3aba9d42f3209c57eda7e9d63fca0b450492a8ed48a89ea758f5bb42a4106d) (ReplayFast.packedGroup 0 0xd370feb82f9c2e6e))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| neg 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| pos 64 ||| pos 72 ||| pos 106 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| pos 64 ||| pos 72 ||| pos 106 ||| neg 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 23] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [27, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [27, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 36 0 [37, 38, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 45, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [43, 45, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [43, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 0 [45, 43, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [45, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [51, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 0 [51, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 1 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 27 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 27 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), (sz.lift (by decide) (m.bitC 62 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 2 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 39 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 7 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU0⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| pos 64 ||| pos 72 ||| pos 106 ||| neg 107)) (b8 : f 8 = false) (b42 : f 42 = true) (b43 : f 43 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b64 : f 64 = false) (b72 : f 72 = false) (b106 : f 106 = false) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 85, 86, 97, 106, 128, 144, 212, 215] := by
    by_contra hno
    have : (pos 8 ||| neg 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| pos 64 ||| pos 72 ||| pos 106 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 85 ||| 2 ^ 86 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 128 ||| 2 ^ 144 ||| 2 ^ 212 ||| 2 ^ 215).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h144 : (2 ^ 144 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h85, h86, h97, h106, h128, h144, h212, h215]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have result := C5Leaf.last (CertH5.Sinz.extAssign p w) (C5Leaf.link m sz extraU0 extraU1)
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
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
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b42 b43 b48 b53 b64 b72 b106 b107
