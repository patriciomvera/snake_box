import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))) (.fork (leaf 9866092675) (.fork (leaf 13087318147) (leaf 9329238147)))))) (.fork (.fork (.fork (.fork (leaf 13087334531) (leaf 9866141827)) (.fork (leaf 10939883651) (.fork (leaf 10939949187) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387))) (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 37934023614467))))) (.fork (.fork (.fork (leaf 20342374440963) (leaf 37934560485379)) (.fork (leaf 37935634227203) (.fork (leaf 37935634358277) (leaf 78582687194285503361908741)))) (.fork (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555))) (.fork (leaf 108311090339971) (.fork (leaf 108311895646339) (leaf 108312969388163))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1105927) (leaf 8246941245443)) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 12645390409731)))) (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791))))) (.fork (.fork (.fork (leaf 78624276406403) (leaf 83022322917507)) (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 83022725570691)))) (.fork (.fork (leaf 1122313) (.fork (leaf 13745036271623) (leaf 40133315338247))) (.fork (leaf 40133852209159) (.fork (leaf 13745036271621) (leaf 40133315338245)))))) (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 40133852274697)) (.fork (leaf 79791760605869319544422404) (.fork (leaf 84122371432583) (leaf 92918464454791)))) (.fork (.fork (leaf 110510650499207) (.fork (leaf 92919001325703) (leaf 110511187370119))) (.fork (leaf 110512261111943) (.fork (leaf 84122371432581) (leaf 92918464454789))))) (.fork (.fork (.fork (leaf 110510650499205) (leaf 92919001325701)) (.fork (leaf 110511187370117) (.fork (leaf 110512261111941) (leaf 92919001391241)))) (.fork (.fork (leaf 110512261177481) (.fork (leaf 110512261243017) (leaf 118482109704489460334379140))) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587)))) (.fork (.fork (leaf 1155085) (leaf 15944059559941)) (.fork (leaf 24740152582149) (.fork (leaf 42332338626565) (leaf 24740957921293))))) (.fork (.fork (.fork (leaf 42333143965709) (leaf 42334217707533)) (.fork (leaf 42333143932933) (.fork (leaf 42334217674757) (leaf 42334217805837)))) (.fork (.fork (leaf 119690002524450360552145028) (.fork (leaf 119691183116071077963448452) (leaf 119691183188128672001376388))) (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25839664226311)))))) (.fork (.fork (.fork (.fork (leaf 43431850270727) (leaf 25840603766799)) (.fork (leaf 43432789811215) (.fork (leaf 43433863553039) (leaf 43432789794823)))) (.fork (.fork (leaf 120295719821861886777966726) (.fork (leaf 1187857) (leaf 9346855575561))) (.fork (leaf 26939175854093) (.fork (leaf 26939175854089) (leaf 26939175837705))))) (.fork (.fork (.fork (leaf 82208726765350394861289480) (leaf 82209907356971112272592904)) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)))) (.fork (.fork (leaf 114908697059465) (.fork (leaf 114908697043081) (leaf 114909770817673))) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499))))))) (.fork (.fork (.fork (.fork (.fork (leaf 28039358603267) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643)))) (.fork (.fork (leaf 1220629) (leaf 15944596496389)) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701))))) (.fork (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 29139004465157) (.fork (leaf 46731190509573) (leaf 83417800140907063963435012)))) (.fork (.fork (leaf 83418980732527781374738436) (.fork (leaf 83418980840616371656237074) (leaf 83418980840614172431630340))) (.fork (leaf 83418980840616371454885892) (.fork (leaf 117108525703317) (leaf 117108257235077)))))) (.fork (.fork (.fork (.fork (leaf 117110136316053) (leaf 117110136348821)) (.fork (leaf 117110136283269) (.fork (leaf 122108149311589196837830788) (leaf 1237015)))) (.fork (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863))) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599))))) (.fork (.fork (.fork (leaf 30238650327047) (leaf 47830836371463)) (.fork (leaf 84022336846697872777953286) (.fork (leaf 84023517546404981246148614) (leaf 84023517546408279781031942)))) (.fork (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 118209782161559))) (.fork (leaf 118209782210711) (.fork (leaf 122712686017380005652349062) (leaf 1253401))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 48929945346069) (leaf 48929945346057)) (.fork (leaf 48932092846103) (.fork (leaf 48929945329673) (leaf 48932092846101)))) (.fork (.fork (leaf 48932092846089) (leaf 84626873552489231146975240)) (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760))))) (.fork (.fork (.fork (leaf 84628054252200188107194376) (leaf 84122774184073)) (.fork (leaf 123318403422882320981606548) (.fork (leaf 26) (leaf 154)))) (.fork (.fork (leaf 2080612379) (.fork (leaf 3959660571) (leaf 3959676955))) (.fork (leaf 1812094987) (.fork (leaf 3959644179) (leaf 6107127827)))))) (.fork (.fork (.fork (.fork (leaf 3959644171) (leaf 6107127819)) (.fork (leaf 6107389979) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)))) (.fork (.fork (leaf 10537361555) (.fork (leaf 10537361547) (leaf 12550643867))) (.fork (leaf 10671579283) (.fork (leaf 10671579275) (leaf 12550660251))))) (.fork (.fork (.fork (leaf 12550627475) (leaf 14698111123)) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410)))) (.fork (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 51129237069845))) (.fork (leaf 51129237069837) (.fork (leaf 85837127663781805736230924) (leaf 88521223397525))))))) (.fork (.fork (.fork (.fork (.fork (leaf 88521223397517) (leaf 121506840682651)) (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 121508719730843)))) (.fork (.fork (leaf 124527476834463938610626700) (leaf 1302559)) (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351))))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 52231030431771)) (.fork (leaf 86441664369572614550765582) (.fork (leaf 88521357615255) (leaf 88521357615247)))) (.fork (.fork (leaf 122606352326811) (.fork (leaf 105014032031895) (leaf 122608365592731))) (.fork (leaf 125132013540254747425161358) (.fork (leaf 53330676293663) (leaf 53330676293661)))))) (.fork (.fork (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 106113677910169) (.fork (leaf 106113677893785) (leaf 125736550106432867944038544)))) (.fork (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291))))) (.fork (.fork (.fork (leaf 124806583574659) (leaf 1351717)) (.fork (leaf 29140078338053) (.fork (leaf 55528357404677) (leaf 55528894275589)))) (.fork (.fork (leaf 88253503491431971867082756) (.fork (leaf 88255274414894044227608610) (leaf 88255274378863047984037892))) (.fork (leaf 88255274414891845003001860) (.fork (leaf 99517413531813) (leaf 95119098552453)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 125905692598437) (leaf 99517145063557)) (.fork (leaf 125906229469349) (.fork (leaf 125906229502117) (leaf 126945623585576176900653188)))) (.fork (.fork (leaf 1368103) (leaf 56628003266567)) (.fork (leaf 56628540137479) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134))))) (.fork (.fork (.fork (leaf 100617059377319) (leaf 96218610196615)) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855)))) (.fork (.fork (leaf 127004935774343) (.fork (leaf 92919941079177) (leaf 101716168335497))) (.fork (leaf 128104984289417) (.fork (leaf 128154696997159993552978084) (leaf 90068884532266470469812234)))))) (.fork (.fork (.fork (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 90671650296583557193433100)))) (.fork (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596))) (.fork (leaf 90673421238059478307602444) (.fork (leaf 130303739125925) (leaf 130304812884139))))) (.fork (.fork (.fork (leaf 130304812884133) (leaf 129361999467265690067828876)) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)))) (.fork (.fork (leaf 1433647) (.fork (leaf 34637770743847) (leaf 91276186993368266130636814))) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870))))))) (.fork (.fork (.fork (.fork (.fork (leaf 91277957943850287122137102) (leaf 131403384971431)) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)))) (.fork (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)) (.fork (leaf 1450033) (.fork (leaf 35737416622097) (leaf 35737416605713))))) (.fork (.fork (.fork (leaf 106114751783081) (leaf 132504104607919)) (.fork (leaf 106114751766697) (.fork (leaf 132504104607917) (leaf 106114751733905)))) (.fork (.fork (leaf 132504104607913) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805)))))) (.fork (.fork (.fork (.fork (leaf 29140480991253) (leaf 64324987412501)) (.fork (leaf 64325255864341) (.fork (leaf 64324987297813) (leaf 93089501971846011145191444)))) (.fork (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))) (.fork (leaf 93091568025196665124454420) (.fork (leaf 93091568025198314593222676) (leaf 103915996995749))))) (.fork (.fork (.fork (leaf 99517816152213) (leaf 134702322573477)) (.fork (leaf 134702859460757) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)))) (.fork (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195878797998850196))) (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 65424767508519)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 34638307680279) (leaf 30239992635415)) (.fork (leaf 65424633258007) (.fork (leaf 65425170161687) (leaf 65424633159703)))) (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104730989123407757334) (leaf 135802505322675))))) (.fork (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)))) (.fork (.fork (leaf 132386453901670706190794902) (.fork (leaf 1515577) (leaf 35737953558581))) (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 35737953542169)))))) (.fork (.fork (.fork (.fork (leaf 66524816023605) (leaf 66524816023577)) (.fork (leaf 106115288719541) (.fork (leaf 106115288719529) (leaf 136902151184567)))) (.fork (.fork (leaf 106115288703145) (.fork (leaf 106115288703129) (leaf 136902151184565))) (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537))))) (.fork (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483)))) (.fork (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260044443))) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68723839311925) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861))))) (.fork (.fork (.fork (leaf 134200063987519584241811612) (leaf 1564735)) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087)))) (.fork (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063))) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047)))))) (.fork (.fork (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 64)))) (.fork (.fork (leaf 192) (.fork (leaf 4362592317) (leaf 4362592313))) (.fork (leaf 4362592305) (.fork (leaf 8657575999) (leaf 4362575929))))) (.fork (.fork (.fork (leaf 4362575921) (leaf 4362575905)) (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137)))) (.fork (.fork (leaf 8657575993) (.fork (leaf 8657575985) (leaf 792320313167227029817276104736))) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575585)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17248559295) (leaf 12953559201)) (.fork (leaf 17248559293) (.fork (leaf 17248559289) (leaf 17248559281)))) (.fork (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123))))) (.fork (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808731320451)))) (.fork (.fork (leaf 1613893) (.fork (leaf 46734412161093) (leaf 55530505183301))) (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 46734143692805)))))) (.fork (.fork (.fork (.fork (leaf 55530236715013) (leaf 55531042086981)) (.fork (leaf 46734412128261) (.fork (leaf 55530505150469) (leaf 97926681115941660810297348)))) (.fork (.fork (leaf 117111747322053) (.fork (leaf 125908377215173) (leaf 125908377247941))) (.fork (leaf 136617030250594996665729156) (.fork (leaf 1630279) (leaf 47834058006599))))) (.fork (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175)))) (.fork (.fork (leaf 56630687948871) (.fork (leaf 56630151012359) (leaf 98531217821732469624815622))) (.fork (leaf 118210990497927) (.fork (leaf 137220976660575446774595718) (leaf 137221566956385805480247430))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1646665) (leaf 57729259987013)) (.fork (leaf 57730333745221) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)))) (.fork (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768)) (.fork (leaf 99135754527527676485861384) (.fork (leaf 114912455614661) (leaf 110514274869385))))) (.fork (.fork (.fork (leaf 114912455614601) (leaf 114912455598217)) (.fork (leaf 119311039013001) (.fork (leaf 137826103698209809360273604) (leaf 138430640403999518663131274)))) (.fork (.fork (leaf 1679437) (.fork (leaf 51132458688581) (leaf 59928551710789))) (.fork (leaf 42336231399437) (.fork (leaf 59929625469003) (leaf 51132458688525)))))) (.fork (.fork (.fork (.fork (leaf 59928551710733) (leaf 51132458639373)) (.fork (leaf 59928551661581) (.fork (leaf 59929625468941) (leaf 100344827939109294114947140)))) (.fork (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084))) (.fork (leaf 100344827939109294114897932) (.fork (leaf 130306155323589) (leaf 130306960662733))))) (.fork (.fork (.fork (leaf 130306155323533) (leaf 139035177109791426989342916)) (.fork (leaf 139035177109789777520525452) (.fork (leaf 52232104534087) (leaf 61028197556295)))) (.fork (.fork (leaf 43435743043599) (.fork (leaf 61029271330891) (leaf 52232104534031))) (.fork (leaf 52232104501263) (.fork (leaf 61029271330831) (leaf 100949364644900102929465414))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)) (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 1712209)))) (.fork (.fork (leaf 53331750412365) (leaf 53331750412361)) (.fork (leaf 53331750412305) (.fork (leaf 53331750395977) (leaf 53331750395921))))) (.fork (.fork (.fork (leaf 53331750363153) (leaf 132505178579145)) (.fork (leaf 132505178579089) (.fork (leaf 132505178546321) (leaf 140243660158007591654981776)))) (.fork (.fork (leaf 102158438020455122562727954) (.fork (leaf 102158438020456222074355730) (leaf 140848787191138354948751506))) (.fork (leaf 1744981) (.fork (leaf 64327135158341) (leaf 64327135158293)))))) (.fork (.fork (.fork (.fork (leaf 64327403610181) (leaf 48933972254741)) (.fork (leaf 64327403610133) (.fork (leaf 51132995510293) (leaf 64327135043605)))) (.fork (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726248130400518164) (leaf 134704738771155))))) (.fork (.fork (.fork (leaf 121510330785941) (leaf 141453323896930263275028676)) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)))) (.fork (.fork (leaf 141453323896930263274913940) (.fork (leaf 1761367) (leaf 65426915254295))) (.fork (leaf 47834326425623) (.fork (leaf 52232641372183) (leaf 65426780905495))))))) (.fork (.fork (.fork (.fork (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)) (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)))) (.fork (.fork (leaf 122609976631447) (leaf 122609976533143)) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902))))) (.fork (.fork (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)) (.fork (leaf 142057860602720521998090390) (.fork (leaf 1777753) (leaf 53332287348821)))) (.fork (.fork (leaf 53332287348809) (.fork (leaf 66526963769431) (leaf 53332287348761))) (.fork (leaf 53332287332425) (.fork (leaf 66526963769429) (leaf 53332287332377)))))) (.fork (.fork (.fork (.fork (leaf 66526963769417) (leaf 53332287234073)) (.fork (leaf 66526963769369) (.fork (leaf 103972048106303450790821912) (leaf 136903762043093)))) (.fork (.fork (leaf 119311441764505) (.fork (leaf 136903762043081) (leaf 136903762043033))) (.fork (leaf 136903762026697) (.fork (leaf 119311307448473) (leaf 136903762026649))))) (.fork (.fork (.fork (leaf 136903761928345) (leaf 142662397308512430458470552)) (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 67626341195803)))) (.fork (.fork (leaf 67626072694811) (.fork (leaf 67626072629275) (leaf 138003542139035))) (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 1810525)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53332555767885) (leaf 68725987057749)) (.fork (leaf 53332555767837) (.fork (leaf 68725987057741) (leaf 53332555702301)))) (.fork (.fork (leaf 68725987057693) (leaf 139103053717709)) (.fork (leaf 121510330736797) (.fork (leaf 139103053717661) (leaf 139103053652125))))) (.fork (.fork (.fork (leaf 143871470702081848601313436) (leaf 1826911)) (.fork (leaf 53332690001999) (.fork (leaf 69825498701911) (leaf 53332690001951)))) (.fork (.fork (leaf 69825498701903) (.fork (leaf 53332689936415) (leaf 69825498701855))) (.fork (leaf 140202699579551) (.fork (leaf 144474900589715786290544798) (leaf 144476007398866557538517150)))))) (.fork (.fork (.fork (.fork (leaf 1843297) (leaf 53332690051161)) (.fork (leaf 106390194929471084095537232) (.fork (leaf 106389051217826615441096736) (leaf 106390194929471084095537184)))) (.fork (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416))) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483))))) (.fork (.fork (.fork (leaf 7181475939) (leaf 7718346851)) (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7181492323)))) (.fork (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035))) (.fork (leaf 7718396003) (.fork (leaf 7181459523) (leaf 7181459491))))))) (.fork (.fork (.fork (.fork (.fork (leaf 7718330435) (leaf 7718330403)) (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)))) (.fork (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731))) (.fork (leaf 16309313699) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069))))) (.fork (.fork (.fork (leaf 59930430972003) (leaf 64328477483107)) (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 64328745918563)))) (.fork (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031237))) (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 64328208785445)))))) (.fork (.fork (.fork (.fork (leaf 107598678076773038304034852) (leaf 134706081079523)) (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 146289027247455171178430628)))) (.fork (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267))) (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 65428391780451))))) (.fork (.fork (.fork (leaf 61029808365639) (leaf 61029808365607)) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671)))) (.fork (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 135805726941411))) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037671))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 146893563953245979992965286) (leaf 1908841)) (.fork (leaf 66527500755017) (.fork (leaf 66527500738633) (leaf 108807751488355205487820840)))) (.fork (.fork (leaf 108807456308923179341512744) (leaf 108807751488355205487591464)) (.fork (leaf 108807751488355205353373736) (.fork (leaf 136905372803303) (leaf 132506789404873))))) (.fork (.fork (.fork (leaf 132506789404841) (leaf 136904835915945)) (.fork (leaf 128108608430249) (.fork (leaf 136905372803301) (leaf 132506789388489)))) (.fork (.fork (leaf 132506789388457) (.fork (leaf 136904835899561) (leaf 128108474212521))) (.fork (leaf 136905372803273) (.fork (leaf 136905372803241) (leaf 132506789159081)))))) (.fork (.fork (.fork (.fork (leaf 136904835670185) (leaf 1925227)) (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567755)))) (.fork (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731))) (.fork (leaf 1941613) (.fork (leaf 68726792429645) (leaf 59930162339885))))) (.fork (.fork (.fork (leaf 68726792233005) (leaf 110016824881924623630630956)) (.fork (leaf 139104396091621) (.fork (leaf 132507057823949) (leaf 132507057823917)))) (.fork (.fork (leaf 139104396091597) (.fork (leaf 139104396091565) (leaf 132507057627309))) (.fork (leaf 148707174039094307952623788) (.fork (leaf 1957999) (leaf 69826438291535))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826438291503) (leaf 61029808201775)) (.fork (leaf 69826438094895) (.fork (leaf 110621361578709332567834670) (leaf 140203907735783)))) (.fork (.fork (leaf 132507192058031) (leaf 140203907735727)) (.fork (leaf 149311710744885116767158446) (.fork (leaf 141303419363565) (leaf 132507192107217))))) (.fork (.fork (.fork (leaf 149916247450678124873580720) (leaf 149916247450678124873384112)) (.fork (leaf 149916247450678124604948656) (.fork (leaf 149916247450677025093320880) (leaf 1990771)))) (.fork (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675))) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 2007157)))))) (.fork (.fork (.fork (.fork (leaf 68727597867109) (leaf 68727597867093)) (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981)))) (.fork (.fork (leaf 68727329300565) (.fork (leaf 68727329300533) (leaf 112434676557187077582389332))) (.fork (leaf 112434676557187077582389300) (.fork (leaf 112434676557187077582258228) (leaf 112434528969722038816768052))))) (.fork (.fork (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973)))) (.fork (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461525))) (.fork (leaf 139104664330421) (.fork (leaf 134705544077493) (leaf 151125025727869210456785076)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2023543) (leaf 69827109511271)) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127)))) (.fork (.fork (leaf 66528440279095) (leaf 66528440148023)) (.fork (leaf 69826975162455) (.fork (leaf 69826975162423) (leaf 113039213253971786519593046))))) (.fork (.fork (.fork (leaf 113039213253971786519593014) (leaf 113039213253971786519461942)) (.fork (leaf 113038991888536552793096246) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231)))) (.fork (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087))) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310323415)))))) (.fork (.fork (.fork (.fork (leaf 140204310323383) (leaf 140204310192311)) (.fork (leaf 135805189939383) (.fork (leaf 151729562424653919393988790) (leaf 2039929)))) (.fork (.fork (leaf 66528440393833) (.fork (leaf 66528440393785) (leaf 113643749955258445950943320))) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848))))) (.fork (.fork (.fork (leaf 113643749955257345633878072) (leaf 152334099125940578825339096)) (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)))) (.fork (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250))) (.fork (leaf 8523849851) (.fork (leaf 8389615723) (leaf 8389615707))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8389615675) (leaf 8523833451)) (.fork (leaf 8523833435) (.fork (leaf 8523833403) (leaf 8255332459)))) (.fork (.fork (leaf 8255332443) (leaf 8255332411)) (.fork (leaf 8255266907) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818))))) (.fork (.fork (.fork (leaf 17114833147) (leaf 16980599003)) (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 16846119099)))) (.fork (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845))) (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727732019261)))))) (.fork (.fork (.fork (.fork (leaf 68727731888189) (leaf 114852675792886373586534460)) (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067180253)))) (.fork (.fork (leaf 139105067180221) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236))) (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991))))) (.fork (.fork (.fork (leaf 69827243728959) (leaf 115457138711701987074490430)) (.fork (leaf 140204578889967) (.fork (leaf 140204578824415) (leaf 140204578824383)))) (.fork (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023611969))) (.fork (leaf 70926889394241) (.fork (leaf 70926620958785) (leaf 141304358969537))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 141304224751809)) (.fork (leaf 141304224686273) (.fork (leaf 141303956250817) (leaf 4210947)))) (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))))) (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4227333) (leaf 4243717)))) (.fork (.fork (leaf 4210951) (.fork (leaf 4260103) (leaf 4227337))) (.fork (leaf 4276489) (.fork (leaf 4227345) (leaf 4260113)))))) (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4276501)))) (.fork (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4276503))) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505))))) (.fork (.fork (.fork (leaf 4325657) (leaf 4342041)) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891)))) (.fork (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4227357))) (.fork (leaf 4243741) (.fork (leaf 4292893) (leaf 4325661))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342045) (leaf 4210975)) (.fork (leaf 4260127) (.fork (leaf 4292895) (leaf 4325663)))) (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4276517) (.fork (leaf 4210983) (leaf 4260135))))) (.fork (.fork (.fork (leaf 4210987) (leaf 4243755)) (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757)))) (.fork (.fork (leaf 4309293) (.fork (leaf 4358445) (leaf 4210991))) (.fork (leaf 4260143) (.fork (leaf 4309295) (leaf 4210995)))))) (.fork (.fork (.fork (.fork (leaf 4276531) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4210999)))) (.fork (.fork (leaf 4260151) (.fork (leaf 4276535) (leaf 4227393))) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697))))) (.fork (.fork (.fork (leaf 4358465) (leaf 4227397)) (.fork (leaf 4243781) (.fork (leaf 4276549) (leaf 4211015)))) (.fork (.fork (leaf 4260167) (.fork (leaf 4227401) (leaf 4260169))) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4227405)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243789) (leaf 4292941)) (.fork (leaf 4309325) (.fork (leaf 4342093) (leaf 4211023)))) (.fork (.fork (leaf 4260175) (leaf 4309327)) (.fork (leaf 4211027) (.fork (leaf 4276563) (leaf 4243797))))) (.fork (.fork (.fork (leaf 4276565) (leaf 4211031)) (.fork (leaf 4276567) (.fork (leaf 4227417) (leaf 4260185)))) (.fork (.fork (leaf 4276569) (.fork (leaf 4227425) (leaf 4260193))) (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4342113)))))) (.fork (.fork (.fork (.fork (leaf 4211043) (leaf 4276579)) (.fork (leaf 4358499) (.fork (leaf 4227429) (leaf 4211047)))) (.fork (.fork (leaf 4260199) (.fork (leaf 4227433) (leaf 4260201))) (.fork (leaf 4276585) (.fork (leaf 4309353) (leaf 4227437))))) (.fork (.fork (.fork (leaf 4243821) (leaf 4211055)) (.fork (leaf 4260207) (.fork (leaf 4227445) (leaf 4243829)))) (.fork (.fork (leaf 4276597) (.fork (leaf 4211063) (leaf 4260215))) (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987)))) (.fork (.fork (leaf 4325755) (leaf 4358523)) (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4292989))))) (.fork (.fork (.fork (leaf 4325757) (leaf 4358525)) (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4325759)))) (.fork (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955)))))) (.fork (.fork (.fork (.fork (leaf 4505987) (leaf 4530727)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424073)))) (.fork (.fork (leaf 4505993) (.fork (leaf 4424077) (leaf 4440461))) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4424085))))) (.fork (.fork (.fork (leaf 4440469) (leaf 4407703)) (.fork (leaf 4456855) (.fork (leaf 4424089) (leaf 4538777)))) (.fork (.fork (leaf 4407707) (.fork (leaf 4489627) (leaf 4538779))) (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4456863)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424097) (leaf 4489633)) (.fork (leaf 4424101) (.fork (leaf 4424105) (leaf 4456873)))) (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4407723) (.fork (leaf 4440491) (leaf 4489643))))) (.fork (.fork (.fork (leaf 4506027) (leaf 4424109)) (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4407727)))) (.fork (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4407731))) (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117)))))) (.fork (.fork (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4522421) (.fork (leaf 4555189) (leaf 4407735)))) (.fork (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4522423))) (.fork (leaf 4424125) (.fork (leaf 4440509) (leaf 4407743))))) (.fork (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (.fork (leaf 4424133) (leaf 4440517)))) (.fork (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4424137))) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4407755))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489675) (leaf 4424141)) (.fork (leaf 4440525) (.fork (leaf 4424145) (leaf 4456913)))) (.fork (.fork (leaf 4489681) (leaf 4407763)) (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4424149))))) (.fork (.fork (.fork (leaf 4440533) (leaf 4538837)) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4424153)))) (.fork (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4489693))) (.fork (leaf 4407775) (.fork (leaf 4456927) (leaf 4489695)))))) (.fork (.fork (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235)))) (.fork (.fork (leaf 4424165) (.fork (leaf 4440549) (leaf 4506085))) (.fork (leaf 4407783) (.fork (leaf 4456935) (leaf 4473319))))) (.fork (.fork (.fork (leaf 4506087) (leaf 4424173)) (.fork (leaf 4456943) (.fork (leaf 4424177) (leaf 4456945)))) (.fork (.fork (leaf 4489713) (.fork (leaf 4424181) (leaf 4456951))) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723)))) (.fork (.fork (leaf 4522491) (leaf 4555259)) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4407807))))) (.fork (.fork (.fork (leaf 4456959) (leaf 1204235)) (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040)))) (.fork (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723))) (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11678081070)))))) (.fork (.fork (.fork (.fork (leaf 12080734260) (leaf 12214951990)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))) (.fork (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451))) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635))))) (.fork (.fork (.fork (leaf 13422911560) (leaf 14362001419)) (.fork (leaf 14362435670) (.fork (leaf 745483) (leaf 1794059)))) (.fork (.fork (leaf 1138779) (.fork (leaf 1794187) (leaf 876555))) (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803)))) (.fork (.fork (leaf 1990795) (leaf 16643981323)) (.fork (leaf 16644137080) (.fork (leaf 10200743955) (leaf 10201751576))))) (.fork (.fork (.fork (leaf 286739) (leaf 1335315)) (.fork (leaf 1204259) (.fork (leaf 11543085075) (leaf 11543928876)))) (.fork (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12215017526))) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283)))))) (.fork (.fork (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587)))) (.fork (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 14362001427))) (.fork (leaf 14362501206) (.fork (leaf 745491) (leaf 1794067))))) (.fork (.fork (.fork (leaf 1204315) (leaf 1794195)) (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331)))) (.fork (.fork (leaf 1925267) (.fork (leaf 16107044883) (leaf 16107331696))) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1990803) (leaf 16643981331)) (.fork (leaf 16644202616) (.fork (leaf 10200834072) (leaf 10939990040)))) (.fork (.fork (leaf 94568200896536) (leaf 95667712540696)) (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680))))) (.fork (.fork (.fork (leaf 12550602776) (leaf 10201096216)) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 117657945423896)))) (.fork (.fork (leaf 10201292824) (.fork (leaf 14698086424) (leaf 10201423896))) (.fork (leaf 15771828248) (.fork (leaf 131951596797976) (leaf 10201489432)))))) (.fork (.fork (.fork (.fork (leaf 16308699160) (leaf 136349643374616)) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203)))) (.fork (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651))) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939))))) (.fork (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659)))) (.fork (.fork (leaf 13423108168) (.fork (leaf 14362001443) (leaf 14362632278))) (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794211) (leaf 876579)) (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283)))) (.fork (.fork (leaf 16107044899) (leaf 16107462768)) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411))))) (.fork (.fork (.fork (leaf 1990819) (leaf 16643981347)) (.fork (leaf 16644333688) (.fork (leaf 95669054717996) (leaf 100067101294636)))) (.fork (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516))) (.fork (leaf 13087637548) (.fork (leaf 109962706092076) (leaf 117659287601196)))))) (.fork (.fork (.fork (.fork (leaf 11543470124) (leaf 11543601196)) (.fork (leaf 131952938975276) (.fork (leaf 11543666732) (leaf 136350985551916)))) (.fork (.fork (leaf 11677425710) (.fork (leaf 11677491246) (leaf 109962840309806))) (.fork (leaf 11677687854) (.fork (leaf 11677818926) (leaf 131953073193006))))) (.fork (.fork (.fork (leaf 11677884462) (leaf 136351119769646)) (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180)))) (.fork (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 14698315828))) (.fork (leaf 131953475846196) (.fork (leaf 136351522422836) (leaf 12214296630)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12214362166) (leaf 13087719478)) (.fork (leaf 109963377180726) (.fork (leaf 12214558774) (leaf 131953610063926)))) (.fork (.fork (leaf 136351656640566) (leaf 548923)) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627))))) (.fork (.fork (.fork (leaf 13422362683) (leaf 13423304776)) (.fork (leaf 14362001467) (.fork (leaf 14362828886) (leaf 1794107)))) (.fork (.fork (leaf 1531995) (.fork (leaf 876603) (leaf 1925179))) (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 16107044923)))))) (.fork (.fork (.fork (.fork (leaf 16107659376) (leaf 942139)) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843)))) (.fork (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 13422362691))) (.fork (leaf 13423370312) (.fork (leaf 14362001475) (leaf 14362894422))))) (.fork (.fork (.fork (leaf 745539) (leaf 1794115)) (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 876611)))) (.fork (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315))) (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 942147))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990723) (leaf 1597555)) (.fork (leaf 1990851) (.fork (leaf 16643981379) (leaf 16644595832)))) (.fork (.fork (leaf 117661166649416) (.fork (leaf 13422518344) (leaf 14698479688))) (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 131954818023496))))) (.fork (.fork (.fork (leaf 13422714952) (leaf 16309092424)) (.fork (leaf 136352864600136) (.fork (leaf 14362042454) (leaf 14698594390)))) (.fork (.fork (leaf 14362173526) (.fork (leaf 131955757547606) (leaf 14362239062))) (.fork (leaf 136353804124246) (.fork (leaf 876635) (leaf 1925211)))))) (.fork (.fork (.fork (.fork (leaf 1794155) (leaf 1925339)) (.fork (leaf 16107044955) (.fork (leaf 16107921520) (leaf 942171)))) (.fork (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875))) (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 16107044971))))) (.fork (.fork (.fork (leaf 16108052592) (leaf 1990763)) (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512)))) (.fork (.fork (leaf 16107069552) (.fork (leaf 16309420144) (leaf 136355548954736))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 113))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3be9860085d7467d30ce10f20829ec2cf6088304c18799c2e7929e986008e3a419c21e4104dd85eec2b761fbb0b738785c780235c91474825b4153a175e9c74c2d1412c928e985c68300419c21e4104dd876ec2f7615bb05dd87eec2df61ffb0afd885445cd22a309cb4c314452d31f110b244c5a62b3a164890b4c22a47cd3099d1be44b9a62d121e890f32825943c6a15eb0ef582fac12160b0b0f8582b2c2e561fab0f358326c1476164b0695829ac10960b9b0eae85574193a26290b9c87ce416ca08e50b72855bc2e321de9145482a242f621ec90694821942c920ba905e482e4419a128a98ae9879c45702081f048285c142b721f730f9982474176633489e94c57ac17d63529848587c2c1596084b05cd884a63aba26290aae4b8a614f629011914498a62d1216d11c1487b42645309bb0bdd856ec3f760be70f0b89bc2705308a91414c2f242c9130298add82f9c3da53fc98f4e85a746f9316890ae9878742c3a33c98b2487ccc2b960a8b069d4d72612ca1dd30fff855742b36090b0f0d8336c3fea080d0be1859442ade1623065c82dcc114609b305a189942519309c916444c32618d21e649064c58743e653f498b7d87bec2b76167b050b8305c4de1334984d885de246931dd3042e8c4c25a930bb31aa4c7dcc3e6525498ed98330a72930a9d19248ba042ab921498b738279c2b761fbb04338285c3fce3c109924c2a743fe9224984dd85eec14f615bb0fdd859ec17ce1e170f338f0427f1316890ae9857ac17d6090b0f8582b2c14760b9b1f44875742aba3989850e830746313164910c4c76743e653e898b44879942f521fa90b244ea262ba61e1b051d87fd47913099d0f994b2262be21ec89a44c20743aba1e7515208766a6113090b051d482263ba60af30b7987cb26e131e8904b2821741a2a2d090b96876a43f392d098bae82ff43fa925098f8d82c2c3b3529098fba824a262131f0b05cd484262eba3bf10ee94b8262d5a26089b04c56ec142d26098f328259441e20c69059c832e42d72156f0ed785944192235f105684802615c61d729ff8c5d7413a61ed30f718a70277e309d30f698264c3b2609b3067185cf26be3178b0fc58242c16161e1b040d8203418ba09749b78c7c2c109526f18bae8774c13a61ed3057187b8c4a8209b29a78c774c15c61e7304e64a3c663c21dd29878c75844ae120f1860082594512239710b058f0042c7e1e17043687eec3abe17bb12b8c2b843c81397186008774c78e2086705338799c2b761fbb0b3d82f9c3c2e0a7b15d84f1c618021dd3171882684736208a30b738279c2b761fbb04dd8285c3fce2bb18f2082b843abe09ad043685d7c75c2163e9cd8c30043cca175d0ee985f0c7a6215bb04dd8285c3c820ae10ee082f043abe086d06348c9042c7e156f1e088348c124617e704d985cf417761de31198c559c3cf93d3185f3898c46a63175d04e987b4c3dc637409898c2b343d9a1673044e4b8c6168628311318c58fc10da2a318af08757a64631ec90f20857ec58631fbb0bdd4d0c62f8626811920855ba50630c010f448799412ca1dd3042e8ec844b220be70bf387f9c182e15bb05dd87eec2cf609bb04fd8285c3e2e17fb04538249c3df61e411328826cc42a209a10bb082b84138215c105e08757c15120c6904d685d7c132615f1165087b2415461e8d0fba824a4159a0be50496827ca42a31e8904b2829a42cd21ec89328c56cc2b861daf0b44879942ba60c690f9c832442aea1feb040d8242c16160acb051d87e2c3b361f330568877cc133a0a511ca0825724b230c010bae8774c13a61ed311a0829cc18fa09b30b9e8785c3b261fbb0baf85eec135a1e4105708757a51230c010f44825943ba61d811608829a42cd209150f64827ec2bf61dfb0add87eec2cf616e705f38299c1a2e2611190889d024c2308a31e08858fc6423086d0eb08757a782324c10ee94b0463cca0c690600825943ba609a10b3087584154216a106508757c135a086d0baf858fc2c1635a1183088b84114631e18b738279c2b761fbb050b87f9c75c309d30f6982b8c684122e184b285d743ba6085d0be18c9042ade0d23049185cf43dc609d305f385f9c3fce0c170add82eec3f76167b0fe38285c3af60a270b8b8249c13ce1efb0f5a826cc2d460a890f4685ec41a3a1d550eb982bd42e4a09909830c774c10ce0a670add87eec2dce0be70f0b8228c13a61ed305718a3026b431dd31d908f2842f862ca119208219c14ce156f0add87eec1a460be70f0b8e4827943292105514b2862eba17c31920855bc124626810b9e8285c3dc615bb05f38274a76431dd30b738279c2b761fbb04338285c3fce3b409c90ccd0413a529218ee982174484208670533856ec3f76162705f38785c3d1a1ed304e18d086132609b29210c5d743ba631c119e0856ec16ce0a1704d982b0c2e7a1d9304014cf062eba085d0b1382f9c3d1a1ed30b618a7063b26173c98e0c5d7410ba099311a082f9c3fce15bb0fdd82d9c124e08030f4685b0c2e7924c18f698c30451830af304d94c3062eba09d30f698338c6e831dfd0b9e49d062c7e3b4184e98ad06468233418539826ca4683175d04e987b4c18fa25418f4985cf272831e1d0b244a5062ba60c9b051d820b45c83169d0f994d9061006173c9320c7b0c2e793a4184488592254830b0b040d4c9063cca16510b9c85b44181a36810bc54e1061216178a9420c7b4410360b0b0fc54fe0618fa15f897c0c5d743ba616c304e188c02570316890f44879c413e21df10f6485d7c13920c2d18c0c7a742c9121818b518fa064d020aa29740c566c6d03090b0f0d49a062eba1dd304918348c2e7a0ac304d94b2062eba16a3055187b0c510309230b9e4c2062eba1e830f8185cf25e03175d0ee985a8c15461ec30ae188c062e7a3d018f11826ca5a030c010bae87fa4103238009480c59ec3ccd31018ac0859242e162e018f8587b2a6c030c030bc187e0c2c7e1d5f0436824d2780309650ee98202c141609b29c00c5cf43c8230018f33859ec14f5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd2b0f5585cec16b20c7305de82fa271eb0b5d0ae985674642a095d0b0e87ccc14460cf3041c8583446eb1e050f7e82a4a5aeb08010b448799416ba15d305368bf54656a1711044889ad412161d8b0bc582cec2da20a610b10828847d6a16490b6587b2c139615cb058587c2c11160a8b05d58316c15560d3b0fcc877642fb215650ad288c9461493eb58f3285674134a2a64935ac782c15960c2b12aa4cad6100216890f3282d742ba60ad10bc587e2c1096090b058587c2c3c160acb0455876ac10b60a3b05e58206c2e761fdb0fcc88354134a15650eb285694464a16490be487ccc6c0a163d061185f641a3216fd0bbe8560416a60cc11feac76cc16e92fd5840085a2416ba15d3064882b442f161f8b048582c2c15960c2b0ed587bac3c360a3b055d82f2c1a561eab040d85cec7a8a095d0b0e87874464a1f330b248288c6e8920d585ae8574c442a1fd9067e8288c2c7a1f330ba18587412ba15f50eba49556100216890f32832442e2208910ac0859242b3a09a505548348444292255840085a243cca178b0b4d85b4415a2166d060485c44112215a10ac08342c2e160b0b0f85828ac3d963a150b244965610021e650bb28efe41476163b0f1d824ec12160b0b0f858222c2f160bab0b8582aac2da20ad1064885c443f3215810b10877626e2b08010b44879942b36179b04858222c3c160acb06158312c2da20ad10b88822442b02164905108e8562b3a09a505544c8562b3a0aa8910ac22ac3b563064960ac25042b01341584b28570c2e4a16d8940ac7c2458b216d0900acab642ab93fe58ee98219c14ce30610add87eec17ce1e170f698274c1326334092f2c7eec13cd39e58eae8f9a42ab931e58ae98e39441923ae49772c774c11660ac319524eb9616ba38e51dfc825742b36090b0f0d8216c4ec938e585ae858ec3c760b0b0f858246c18b627659fa28583276cb08010b44831443f2215810f0585c2c12161f0b0bc587b2c74821ed09f32c5d743da6326504e9499964c8208a29d32cd4c415452a659e3282aa264cb1ee31132c2e4c2e793c658515878ac1616088b065585eac60cb1f990eec481962c5216709fd2c7a2410ba09a90bce49e962dce09e70add87eec474b0a170ff389bc25b4b39a50f47829b4177d39a58ed6856b4189d31a585bb876b43e6d3ea584fd877ec2b76167b05f38345c421132a585918228a454b09b904b24f2962bc6087104e9827e4714b17e705dd8211a614b0c230f998d8142c792f258b44879942ba60c2505128cf22664b0be30eb948c963cca09a50ad28df226a4b2d050f2c8e4963f160b0b0f554c49610b21d589092c799416ba15d305218590c12860c6f064882b442f161f8b048582c2c3b561eab0fec855943ab13fc58b44879942ba60cc5056287792578b1e650ae983174133a1f3305128230c6c0a1e5505ba4c7161642080c90e2c293418e53ec584d98778c6d8b0d1d0eb949b1614e60c7104e64ab162e3a1d729962c7c2c3e9522c58ec8824a2798b0c250f8887562698b0b5d0ae98590c3c860a0c9862c312c1116179a9fa2c308c2c792f458626879526e8b08390b06833cc15520d210b7e877527a8b16890f328574c18ba159d04ce859243e6616250be48230c6c0a0b5905ba831cc2d82167905f44b116132609f29a22c300411c209610f204a1162f16084b048587c2c15961f4b1ecc49e1661e20c009dc2c5a242ba61f290ece87c243e66308905a549616100216890acd82e6c2f36090b0f858222c3c160acb0fa58312c3e1208890f94859241a6215c914dc4a2162b3a39409842c7ffc16b61fdb04818754a6e0b0c7b068349c16114e15a711a44ac163ffa173c9982c5a24480a15d29e82c2eec150d2d058f32832443e721ed09c82c5e142d25290584de8330a620b089106688f8163bea09749702c22443da136058ba18218c18e53a0597fc8279a540b1f930f11827ca440b162506394f01610020b5d064a85632480b0c1d050e8cf22500b0a8b0ae54c01612160b4a9002c7c247ff317710ac04bfe63f7609069bfcc5a8c5f020aa29dfcc79942ba61df305f987cca7bf3173d04cc879026bf3178b06258242c11160a3b0bcd8a6643ab92ef9860085b8416c21e409d7cc7a2412ca1dd3042e827142b8a1d490fa4879a41a2928f98ee98274c44922b4104514bde616da2e289bbcc20043da216d10ba0878842b0123798600825942ba62a790f998310c2fae1ef70b1782e7c2bbe087f067f8fee42dfd2a798600825943d461e370ffb87cbc2cbe0c3f0abf82bfc17fe3fb98ba285b8416c20b6d100c4eee62f160b4b178c4cee616ba1fff05f582d6c1a6a1e35055e8780a537315810f108334243731783055f4fae610021e6505ae87ffc162a1715044a83254147a155705ab831dc2cee16cf0b8f8337c3dbe09df05ef87f7c107e0d010f8082b742bba3d190647821a44d3220391c1c875742aba2c391b00857ac2fd6090b044582b2c11963d98961cc7994188a17830b1f4e0e617361f0b05f58d80240730c01176c8557417361f0b05f5878d43abe16e105b0899643c8209bb0bdd856ec3f7616e70f0b8d7225db32cd905658242c2b362ad99e6c8757265b309bb0add879ea79b3159d1f344b3663cca20d9048585e2c1696159b15cc4836612960a3b0b448a6643aba1d9b05cd82c2c3e16081b0fa585674153a164910ac8572412e921598f3282c2411120b850f784996618023c010f0b87eec2f7616e10f204b1666de21f4a9a2cc79942bd60beb0bf58242c3e16088b05658212c173608cb15ccc75747b3216e513144f6662d1208890f848772473331f290b244a6662d1215d30ace826745d331649048e87cca4d331e650ae9877cc17e609e50af287ccc69330a3b069d8242c1516178b05a58572c5e3308890f8489c662d1216d10f6882ca42b9216489e8cc30043cca09650ae987fc461923fe90af9877cc17e617f30f99858fc14761f450485857ac3c6a1d5f0eb082b84170608ed100ccb8a43c813fe98ab08efa453d137e98b4185c0c2e79) (ReplayFast.packedGroup 6 0x90b05858222c13160acb0615828ec1a560a6b0fb587c844e461de90b2487f1412f208050ef24f18e3cca17c5168287e2c733a0b0b0b0e8230c2e760c7297d1c5e442c9137a396d18242c7747178b15d1c21442da133a38fff85a3c3f06178e96d1c2d7415960c2b0fd58786c10b60a3b0b1e821442da21f8b04258312c16161f0b04458592c14d6081b0b9d87f6c2f3635229051cdc8c2f313f238fff8bc8e2bc21f3e9b91c56ec2c0d27238f328574c2d4a08f10ef282aa4104a21889a91c5a242ba6282305a98888c2c92159d04ae858743e6617730b09876e4698522238f328574c3c3a1fc504ae8d8147911282385ae85af4117a0abd1e618df0e2d121e650b24826c42b3a1d790bbc876e42aca08f105544e70e117e15e10fc74c70e3ffe155b05ed8240c16a536c384008560414c21e0b04858762a45870a510b064f30e3c3a089105ba4d30e100216890f32859241362159d0abc858342aca0b21190a4ed0e2c922b43848582b2a66871fff0f2a8f50e1986157496a1c2d742b7a365c92a1c56044a7a3ffc94a1c799411860a250eac4f90e1002178b1d818242c15d23abc9521c59444b2a22551e21c242c76392c438657829b42c1d244385bf829b4131d28438b1f829b4191d2043860085f043f820bf89bc1c5944650527838ee98274c3da616e31a1048e0e2c921e1d0be48772c3f96090b0445822ac135639029f41c2b2c1396090b044585aac155639029941cdc545ae9228394818774a79070d2304d94b20e3ba609d30f698338c68412883862c828e261070c010f44830c43c620949138249c0e2e3a1ec89d81c5e2c3f16090b0585822ac3d5639029a81c26bc4a070c911a924e40e10b21e589481c2bcc2de60b2c9081c78ec77f13e038b5885f225c070b5d0bae8574c3ba60b430ae187b0c1366173d05b9825f43e66163d0b0e8595416e93ffd840085a243da216d10b888224414a2310091fec300411420aa1069c4d7f63cca0b5d0ae9826743bea1f3304ba875d42c4a09bd17a285f2255fb1d5d14cc8557245fb0b2905844f3f63cca09e51a4c8efe249fb08010b448566c2f36090b04458782c15960c4b0ac0859241a221ed091bec557416122d7d996282e6a6afb08010f05828ec2b023bf90b8887574618a1ed09b3ecd82417cd267d8b128e9f6112217c8953ec5a242ba60acb051d8c62450f9347d8f6885b442e223b64943ec5a242ba60acb061585cac11561dab051d859243f321f33062882aa4442a1fd90ab88208c3e3131bd8ac0859243e62157106844daf6121626bd851d8efe2757b1e0b0ac04aaf618962845044585e6c2ab92cbd8ed287cca697b178b06258242c11160a3b0bcd8efe440292f3d84b2875cc2d9a1f250692859c2667b1e8904b285aa42b520d149a9ece1043b55253d952e85e2a727b175d0ee987b8c15c623009f1ec7a2412ca323d04e6828a43f920d14991ec7a2412ca0c290f1483452687b1d6304bc490f63ba609d30f698d4c415c60af30533826cc4fbb1fbb0f0b4ef763cca1f390b9c85aba47bb1dd30b7982bcc195935dd8f4487b3440ca0ccc94eec5e6c3ab931dd8fd085e842d1d3edd8b8882e543f421ed11d6ec7b043f160b0b0f4548b762d120acb06158c8542c9124dd85dd8781a71bb0c4b1cce8222c17e61f6b0ef24bd763cca1e0b0b858242c3e161d6b0f1d88a727abb1e9905c9832126abb085d0b51879f42aaa1e8c98aec7b8c3d8609d3178e8228a6cbb17bd0aba499763b7209789d2ec560454bb090b0f054c97618ca0938912ec285c3c2e15bb0fdd82f9c14ce3e64942ecbb942e79305d85ae82c6c10b6098d0b1e82b5452813b9d8f998c2242b35339d8bae8228c3c46173d0f71875543cf9399d8f328574c2f160c4b04858222c14761f6b1dfc87ccc3d4a1de4914ecefe43bc93c9d843388e92593b1fff0bc1877da493b1fff0bc18210c3e7d309d8fdd8299a413b0b4f0bc98773a5e3b25e50ff34dc763cc21e40938ec28642e793b1d840085a243cca0b5d0ae98782c12960acb061585cac3b561e1b042d8796c2bb60a3b055d8e1b43b361f9b058582a2c17961eab040d87b6c2e7608eb14b68b3b42c920c250be48bbb43e66099d0ad28288c19e61de50b06820e415fa17210ffc87c625ddb0b5d046182d6416ea0c730b3c85ef43c9a1f629676c20043cca0b5d0ae985674134a32151ab687ccc144a08c305ac82dd4158217bd0ac082c8463c9356d85ae8288c58da0cf294b6c5a2416ba15d30b0e87874464a29990f998592414460cf3190a8b1b62c1a08390fe688dd270db16890ae9880544b5a372d054e825742c3a1e1d119287ccc2c920a23067987734642925ad8b448574c103a095d0ace826742c921f3317928230c415a088b050d82dd4189a084d0be4831cc10560a8b065d482b63f9608bb10e285f226e5b08010b44879942ba6304d04d2855943aca0aa50ad288c942c920c930f99825741186294d05ba875d42dea15f515a68dd346f9a0a01069882d043de217c9068482f2c5f9b0b0b0ba54df3610020b5d0fff85604599a3ecd0639876f42c7a1e5504fe82bac16060b0b0ead4fb3616ba1f3b045d87c2c111616eb04d5879542f7a0b589666c2d742bb20d190eac858f413561dbd0445822ec18e5374d9486859b416161e9a95a6c200416ba0a350eca82e542c7a1581068c827f2529b080105ae8306c1436161b0f858222c15160b2b0fe5822ec2b5617c9063982d64177a16791b864c136100216890f3282d742ba638f50b2487874184a095d04ce87ccc11863c0d148682c2c16d61e9b0ef2859b44e1a0c1b050d8586c3e16088b054582cac3f9608bb0ad585f2418e60b5905de829e46e1b08c105f449c3610020b5d05ba875d43b2a0b950afa858f42b020d19041c4a4362c960bcb0f558206c2e7617c905ac82dd418e616c10b3c876c2781b1e6518fa85f24179617cb0fe5820ac16161f0b044582a2c16d609db04d58286c19761de505ac82dd418e61f850fde87d8a63eb1e6505ae878241a620b310ef282dac1616))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1dc10ae08259410ba1d450af18274c2fce0bbb04238229c2b4e0bf91a7882734124a089c93bdc5a242f161f8b048582c2c1596081b0b24855d417921e7494bdc5c841819317b85988e9f242f716890f328574c15ca1565041287f142c921791103d87ccc3b3a155d0554825c419e2166c903dc7e3c12e2321497ddc5a243cca15d30f3a855d4179223bb8b0e8b2f42c912dbb84b285d145ef22ef89cddc20042d1215d30f998bd7414760d3b0ac08242c1516178b0ae58be8c2da12cbb8f328d4ec2fe615e504af832bc1a6e16ff05bf858fc181e0bff0f868efe41476090b0bc58dfca6a7716890f3282d742ba636db0b7687bb42bda08df05bf8263c48861e5d0f86831143b360b9b058587c2c15d6081b0fed875d43cea171116ed49f6e2d120b5d05d8878742b920b7516edc79543b7a0abd04694e76e100216890f9882cc47db71581176dc25c42c9136db8f868ab2c2b9a3e2b0551822d46e363a5a966dc2edc1a3e1f0f1fe2875ac2ed61f6b048587c2c11161e0b0fa58312c66b708891bbc87c227ab716970536834da6ab716890f328574c53321e1d0b0e859243e661da504b882aa274b71dd305b08bbe413761dbb0bdd829ec2b760bbb0fdd859ec168e08c70bbd8261c2ece1f070f0b8799c6b3615c31a298b44a6b371e8904b285d7418b22c9b049c858e412a21ea9054c876643c92173d068a82b0c11492c9b84b285d743ba60c650432826cc12a20ac31589878e26e371e8904b28774c3f722ef904a2826ec3b7617bb043d829ec2b760bbb0fdd831ec2cf616070fc38231c3e4e09870afd87c1c3c2e17870f338dfac18ca086504d987b243ce626c49bf5c20042d121e890f3282d742eba15d31d9582a642b3208990b9e8b44c2f721f3d063e831642bf23e3d0f7c824e412621ec905e282e441a52316b16218bb2c3e7216d10bc587e2c12160b0b0455834ac3d56256b0f62820446395256b8eac825642e220be898b5c799478d61f3913d585b44132e08b70ba7830bc165e34bc9e35c79943d5e09af0637859bc172e16b7048782e1473ca2d7d044449eae100216890f3282d742ba61f390b6885e2c3f16084b048582c2c3e16094b0455834ac3d561f4b125582fa416b209590bf087b14639524ab8400828042c021e010b88885643ab21f0f0ec782162765717990b1c8ccae2fd20c589195c33442b920bb09695c7ccc6a57161d0639494ae18021dd305508c0cc47f9212b8448833427c570923069187c8c78561f270add8219c44570a1713404f0ae1802175d0ee98d72c15861e73053985cf4139a08670f33857042b76167b0ee3829ec2d6a16a10f204d72e4e961dd292e5c77e417f20a450bdc4c72e1286085890e5c222c18962d049765c79bc14da090e9365c2c3c14da17ee9565cbd2c5df209bb1c65821ea59971ec90bdc831c413f138cb8add831ec3e4e17270ec68f02a5e971dd31ca589d2e13663b4b8f0b87eec2f762ef891a5c30042eba288b0ae08d82c3d99394b84b28348c18ca3a4b177c4f92e10a215809725cd2f46fe5364b85d8822224c971f0b0fed4e92e18021e890bae8217413761dbb0bdd821ec14f615bb05dd87eec18f6167b0fbd8231c3e4e09a70af385dec130e17a7044b857ec2e4e1e6711fe87634661615c11445831c441161ec9044e8fe943d520ccd04f9834e418fa2b049445c5d746c1635dc9045c259410ba0945063883454113a0af906664cc2e3d12175d042e88d243d9a1e49063e85e7412a2173d04f987ff41a71360b863e87f8a4c17175d066682b3418fa08710ff14f02e3ba61e7305398333248171e6505318209418e5300b8f99858746c093ff38fcd82a2c11d537f38b68821447ff93bf38f44825942a8a0871068a82a24124a2c8892f9c5e4473e717110ac04a7ce10a224fc98f9cc2743c2d21f38f5a82bd27de70c0104b28774c154208a111fe828e41a460c590b92826ca69e70c010bae82f043aaa1e410b9e8248c47f92f738550822841471277384b2834743bc61f250b928b5ca7ae715610f204b5ce139a0af50fd88264272e71dd30ee185b0c12e61775045287f8c7c7926738bae826ec2f7615bb0fdd85b9c162e1e1704518e1ce51021dd30b618228c1a463ec497d9c7994136a33b304228e70c7b6533b38587857842bdd3db384008f94c140209410b888a54c5d6621b38ac78face2bc21d3e9759ce94c18020965042e898cc11ae157705af8273c2e7e0cbf064f85a3c137209a10ab087b443c8209bb0bdd829ec2b761fbb0b3d8589c2dce1e170f338f0045c6617af0f468bc025c671e650be28f90a4c6709650af087a5c3e6e0d0f04478783c151e0b8f0427826e457a5303384c38561c17761fbb0b0b87d9c48a53bd385dd85c5a57a709a105b08bbe43da2375304dd85eec14f6178b0fc58243c2b761fbb0b3d8242c1616162704b385b9c3c2e1e67042d828ec10363c0117018228c12462d0114494dd4e100216890f3285f147c860ae91ffe82b447d061d41052888e0a52a733a31f918854e3f0626529f29c200454a636c312a14994e2ac225929d29c7ffc78a52a5399498798c14c62c529e29cbc8c2f1d2c5384d08a14a68a70a991229c200c3f2609b29429c2d742ba608510b6885e2c12161e1b042d828ec2c7a1f330aea826743f86160c92c9c30042eba08d70abb82d7c139e173f065f8cfa24d2708010f688308415a1329384d08cc4a452708a3061c82b62592708a31a49c570c1365249386918228a71270b9d15024a24e2eba1dd30b9e8b44c3d86355d0ef18f20a76270d23192e4ac4e1532173c9989c2d746f461f5d11094b44e2eba09bb0bdd829ec2b761fbb0b3d85b9c3c2e1e671e008999274271d870f238c84e177208849109c21442baa3813058c8f18c5ec538138f32821442baa16d10bc587e2c1896090b05858222c15960c2b045587eac3c360a3b0b25834ac3d560a6b05758206c2e76179b042c876e461c61de9064885f14578a1d5904ae85ed4101930e38f328df0c3f8a097897b1c5a243cca16d10bc587e2c1896) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x179b048582c2c3e16088b04a582b2c16360c9b051d85cec3fb60c4b16828293c2d722b6f054e8bbbc103a098d11578edba5ddf3b6f0aca830d4131a16890f328574c105a0c2d06898284c12a60af1059487ccc2da20cd10472829d418e53b6f8faa878d256df16890f328574c166a159504c688abc68de16e50fb287b442da20891053a859243d3a0b2905168284c2aa60c730f994d1be12ca15d30ee987d4c11a60d13050987e8c3a9e1f3305a2856cc14c6094f0438878942fd20bf90fc38211c2b760bbb04fd8285c198e21511e00826cc3f4a0d149157c5a242ba61e1d0b0e831d47f9216490f998334416520a1305164dcbe10020b5d181787a043aee3a2f1aa78a4bc2c7a0a03056a834d2525f15d3042d8316c12161f0b0acd878ec485d3a2f8ae9857ac17d6222f848587c2c14760b9b1217c75742aba161d17204c0be7d1e25cf1fe7c200416ba17150f8a85d7c3c6a0beb0f8582e6c5b9f1d5d1fe4855724b9f1e6505ae8833c2dca3f8f0b1e8280c659e0d35059a82e54459d32cf92db8574a459f080105ae87b5415fa15810fa98782c12160bda9067c200416ba2c4f1e9489d3e6a9e163d05018cd3e1a6a0b350f6a82e542b01354f8eca8580c1669394f85ae858f414060ad50f09834d42bd60beb048587c2c60ba0b9b0b0e87572589f1e0b0b858913e12161f0b0bc58566c3d9621289fc7c7654676d2f8f968283244492d278f90a883452771f0c010ee98570c2fd209b306918843c154220a31d534a63e3cca17ef062282c3a7d1f16890ae98216c18b6090b0f858566c3d961e3b1647c75742aba1e1d0b0e8c622511f175d11fe8fd5c130e173d05dd8319a4e1f085d1a4b4ec3e2eba16070fc385e642df20a99044c85cf42f721667063d85e1a421f0c0104b28774c3c8209bb0edd85eec4aee15bb05dd87eec3d860ac30f3d85b9c130e1f0704d98778415460c59063282744127133f7860085d74142e16170f0b8245c2b760bbb0fdd831ec2c0e1f8704c385eec170e0a6704438a3dc3c820aa119bb85e641246271c947bc30042eba1dc10ae085e64153208990b9e85ee47f013377860082a84114217991995878e24aef09bb0add879ec2c0e16e71b3b82a8a5cef159b100a4d9de1802175d0edd85eec14f60bbb0fdd859ec130e1f070f338c91c2e7a0a990bcc85fa43b820c590ef0827443c7133b78f328574c2fe61603059a896de2bd60beb0bf58242c3e16088b051d82e6c10761d5d0aae87d4c2c3a35489e5bc92dc18da086d0627492de157e0a6d0b474a2de18020965191b85a3c3b5a093f0ba28ff947fe20be70add82c1c3d0e0a1713408c91c7d2e1f610f20484de178236fa9f1bc25943c8a0c851ff28ffc4540e1e46991bc25942eba0c6d04d687a3c65ae0d230f918cf5c142e32a70add831f417ce174504e94af5e5ee60c0099ebc30043ba6268104d98219c3ce60a730add87c9c4dae1e4105508228460cd26d7860085704178209cc996bc25946eae1e8704c3856ec17760be706338585c2e8a26f09fabc30042d42252a9babc300412ca1dd314cb8ae5c51e23fe51ff882a8c7d4a0be70bf387f9c13a21dd10add82eec3f760b0706938285c3e2e08a70ad382b1c648e1e410ae082f0469e209b306328345412723b17062c4ae5e2e8a096499cbc5a243d121fed0f0e824a42c920d290f644a65e12ca17451f4b4865e3d1a2c809f4bc217451e23fe5194b8ffc2752f0c0106708f5ca652f0aa3114bc7f9c3f762716964bc56ec692f16270f464925e2f161f8b048582c2c11561eab18924bc5e12ca1f4504e949c5e124e1e8c9d8bc25942eba1ec305928d91c2e792d1794a38300412ca175d05e0832d414fa1f351c0b8585c3c2e32a705dd87eec102a172304c385eec47fa1e409c0bc300478022be70f20826ec14f615bb0b3d85b9c584d2be7860082a84194208a110f389a0460ce0a6716d287eec7dcd21e79b5382a8a7dcf09650ee9821743e0e15870fd38c91c12460d231340826cc18ce15c305dd831642d4e1de7051c82e9410ca16530fce832b266cf1d5d0aae8f59e2c3a3c8896b3cc29c5df209bb0bdd829ec2b761fbb0b3d85b9c3c2e1e67134082a8c196a29469133c79942fe615e506278257c17fe16ff1e7e4c19e12ca1dd3069189a041366086706338299c14e615c30add82eec3f760be704c387c1c13a60c590bf2828e25d4f24c7100a4da9e2dce15bb1d53c2c1c3d0e32469953c5d74142e1e170add87eec2dce0a67144082a8a614f0c0104b282054780217230b0b8785c17761fbb04c385eec47fa1e4105e08a51a724f17bb1493c9f74780131278bb282b942bca3bf917ae828ec1a76090b054582d2c2b9633c69613c799c7d0134278fc58a9043ae938278acd8bf1c1735302785f38785c3cce29c697e3c242c3e161e0b056587d2c678f08010b44822243e12173104588fb6a738f0a5114f94a71e12ca1745147c4871e12be0bff17254bb1e3da2171104488e6ea758f08670533856ec3f760be70f0b89e0a698f0c7d0b9e4931e100216890acd85e6c1216088b0f0582b2c18961ed10b6885c4411220a510428859242e9e0d1f0ac04a51e171a2b870b738f91e2b7609bb177c4d91e3d121ec911a48e24c3b1932478600825943ba60aa1045088ff43c720c651a4983162408f0c4b155e8222c53b937878b2489e1e14a2159d1a624ae1e2bc23e870b468d1142f760a7b0fdd859ec3c2e1e671e008fa027d0f30c913438da1e76963c009343cb6ec59753a878b448821c2c920acb048585e2c3fd6159b0668875d43bea095c9043c567414a2095d1862833424e0f1ee90b2a87b02560f168905658bb6c45b93d078b448574c2b360b3b04ae826742b3a16490ae582a2c1a761f330ab1831ca540f15bb05f34c81e3ca20971116e4f01e2d121ecb0b15878ec2c921e511aad4c01e173a0d2316224ffee10b6090b0aad4dfee2e960b0b05354efee2d120b5d0fae859543baa1ec10548859242b3a0b2904ae87ed410193efb8ed2877925df717110f684dbee1802) (ReplayFast.packedGroup 6 0x8cb0f858222c109617eb0b6887b441a6a0b353848c2484f8215091844487c246ef2084b0f8582faca6214f118f44825943ba60be50432831943d9209b3058e88022e62343112988c34d494220b34a188c57ac17d6090b0f8582b2c173645e0aa88c219c14ce15bb0fdd85b9c3c2e3c0106515c44612ca1d870f2387a14130a0a4505dc5b84616ba163d042d8316c12161f0b0f6585c34abc16a118eb88592294230801044487c2419824211859085602f8231f410ac05704612ca175d0b7387b9c2b760bbb0ec38219c108e173d0b0c85f8c4b9550118b8696f84b3c27fe18af582fac2fd6090b0f858222c15960b9b046591782b7c31e0b0b8592f8612161f0b0f6595782c7c30beb1a2c87c2c1736155cb6f0c232c111617eb2470557861696159b22f0d03843ab979e1869885922b3c308010b868cd3a93c31dc1066c5c78616e21580a8f0c56ecc3c30b070f438a20afdc31d870f2382ee419094ee18f3287f143c3a0a910be451b862b6a080cbd70c7b241366099305ce827cae5c3086d125b54b862b367ac12170c242c10b57ce18b44831249ac16ce185ed830ec12160a8b0f0582b2c199658e184448e76c3e1148e1868696482e1c309650492831c417f140e19ecc85572fec30bdb2de087f6adec315d3040e875742b360b9b048587c2c14761fdb0fa98234c18260c630f9950d86153a09d50416575863dc209e10b47535861002168905ae83204150217e10608969842aba159b05cd8242c3e16085b05f587f6c6a9e163d0501834d415fa41a10fa95698616ba15d32c308280c2c066060b130c30043ec2371cbe30c26ec2f760a7b0add87eec2cf616e70f0b8799c5e01586185ae8574ca34267a11aa7981862c7a085b062d8242c3e16159b0f1d8f59c3ab967a185ae8574c2bd61deb05f585fac12160b0b0f858222c10b60a3b040d82e6c1076163d0eae876542c3a15750f9987af43ee61d52a8d0d6484659e41a18f32831143dc21696b750c20042d121e6505ae8574c76be15cd339083204150217e10ff0833442f161f8b04258312c12160b0b0f858222c10b60a3b0f6d82fac3fb6179b1aa7875742aba163d040e8587414061f330fb992882ce43080105ae9ff042d021e8129909f4842ab9532185ae9a4843aba7d218acd82e6c12161f0b042d82fac6a9e163d05019648611aa0d34b490c2d742ba6161d36108765418ea6e2105019c082dc430b5d3910834d411aa163d042d8242c2f166a2185fa83342944366c10fa95c8863cca0beb196787c2c2dca084b0f685b0862ba67821059a857ac12160a3b1e445e08616ba15d305018580ce043163d062d87c2c3c763c88bfe0c200416ba3e8f3ee085c543e2a1e350af582facb783090b0f8582e6ce7831d5d0aae98f063c3a161d3ec05f7063cca0b5d3e609eb043aba155d040e878742c3a7d810485857ac2db60bdb1aa7858f414060b35069a82e5415fa22cf3360c754c8d83084504715eb0610020b5d0acd82e6c12161f0b0f0582fac4e9d7cc1840085a243cca0b5d0ae987ffc12d215690eb482da43b2e0ab70fa782b3c2f9e0a2f049785cbc120217010b6e87774cf0262410aae8566c3b360b9b0bcd8242c16161f0b044582b2c3c360cdb040d8236c17d61fdb062582cd41a6a2d05126385b942e721f53046992904b4820cd104fa829442c921e1d12a4875d2b4830bb505a882832948315d30fff85dcc2c4562418b44981043aba159b05cd85e6c12161f0b044582b2c17d60c4b069a8567417ea212b0b24581063c3a161d3ec08242c2f1615eb3ac0831d41669678184b28300c13727901040e878742c3a65813ec08242c5ced7d818b448574c15960a3b18c45d6062d1221690668596062d121e650ae9855742b361d9b05cd85e6c12160b0b0f858222c12960acb0615879ac3c360a3b0f6d87f6c189616490f998b4143b4a0a4f06008799412ca15d3042e8931c14a232150b7285ce419a21e710f2787ed4141a17c30bb9834142ea61d4f0b788238c2c8a089905d287fc43f723a130add879ec2c0e16270b7385e643d1a1dc1040c82a8c3bc20a0b14475e4063cca15d30fff875742b361d9b05cd85e6c12160b0b0f858222c12960acb0f358786c16360cdb051d82aec2c960bcb05358206c3e3608db0b9d87d2c17d61fdb06258f0145a0a0a4f1abf878d4498e0b65047285b942e723d7f19bf8224416a222dd18ff8253418c609530f998330c19e61ef51a444c7fe2ba61fff1a7f87ccc19861e750f7a833cc12a6161304bc8d92c2de134ff8ae987ffc17a616230506821d418e6240b04a982ec41a0a08890b784cdfe19a209f504ba4f5fe2d12310518b44d5fe2d121e890f32825942ba61dd30aca830d4647e0c9d171f82d9411ca16e50b9c8793c497e0cd1045485924139217c904ce877d412621f330eba856cc3b66175304bc8204c129e09450f1285fa4797e15bb04fd8285c3e2e1ec91e00826cc10ca0d2304f94f2fe3f0e3b0f1a5fc5f8c17f124bf8b44825942ba60891053a859243b3a1f290f9987c24120a0c7305318583c3a9e094f05a2822642fd23a970bcc8dc8c13752e3f8b4487b442da20891045485922647f1e65161f8f0fe2dca24c6961fc931c3cca085d05b2823942e721e4f18ef8583c752e09bb0bdd829ec2b761fbb0b3d8589c2dce1e170f338f004432d31df8b44822243e1222df068287bc416520cd105da8203245bf16890ae987ffc12a6097905d8826243de216130f998588c18e61db50ffa4ed7e100216890f3282d742ba61fff1a4f8dcbc130208b70eee8573c5b9e3a2f0acd8766c1736179b048582c2c3e16088b056582c6c19360cdb051d85cec3e960c4b054e8b27c188a08890f8489c643ae208e50b9c859243c3a173104c687d543c6a0d3504168284c12a61f330b11831cc3b6a3948964fc8c7c2c1d349f840082d7411020c8105408335c745e292f1aa7858f4729e0a030aca82cd2463f080104b287ffc6e5e09810ecb822dc156e1f4f0be7828bc125e172f0b808573c745e2dcf0acd8766c1736)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d710f845a6a63d3a0a2ca4d4d32a42f9e177f05b69eaa415464b2904338799c2b76167b05f3829ecc5517aa98b738279c2b761fbb04dd87f9cc55309d30af1877bcb1c227850ac7532a6a6520b6d16dd87d3cc15216e704f3856ec3f7609bb0ff399ca2c1530aa325948219c3cce15bb0b3d82f9c14f6672984e98578c3dde58e113c28223a965335313994cf91c17cd532986579b4a2c6530c010bae8306414323df8b694c2434438d4d299d9089e9442925510b294c7e445829452985b688972f25308010b4485f8410221d58b894c34c47ff1512984ce833cac25316890f328574c19521da51dce87972ec5309c30eb9558a6118e0d14b314c7694c791462985ae8574c3ea608d30b318318c2c7a085b062d8242c3e16159b0f1d8d5243cb954298aca8d222c853088d3264510a6684e78298f868b412b053081d0b86875729053088d16275c0a613760a7b0add859ec2dce1e67184085a8a9f93168905ae8574c2dda1eed0bdf879fc3cba163d21708566aa7933d29264458f262ba60a3b055d833cc3e656dc98ad287cca9b930b1b064d82634145965c9926e8211a8b93093104445e72610b64be1062d5a7262c320ad8a4e4c59442da171c98bd287b22a39309650ee98331c3dce0d150f798228a9d935be13b64dcc442e961f4b04658332c16161f0b044582a2c3db60b9b0bf5830ec3aba0b35046982ecc3b7a08e2b264cf4a41a6a6031059a563263ba609bb0bdd856ec3f7616e70f0b8f40411455f49bec4856ec2dce175d0b038321c2f320a990bfe98984154617bb0ae887eec19b21f07052c5752610e23a9704dd821ec2b760c7b0b0387e1c2f0e17990b7c87a642f7151498bc58312c1216088b056585e6c6bf2155cbb24c5b9cac9315bb04dd8ea5a8c930c010f44825943ba61e250bf49a12417761707054387b6415b20a110ee28296412460a9904518e8142f3168498bae8781c3dce17990bfe8228a809309a131309b622bf1334bf0b9e5be261a3a3324a7c4c26ec2f7615bb0fdd8321c797e1f07052c82b6297131e670b3d829ecc4c163898fc390e262b767d8984dd98982bb130c6136c4c22349b1363e126445d6262eba1dd31e5f856ec10ce0a170b9e826cc3d862492a8c4c2d742ba60a430f21855d2bd130b5d0fff8340cf51176898b4482a742b3a79e110ac5ea2610fa163cad44c2d742ba61da30ac65ca2611a61d7d0ba958a263cda3fe4a144c200411124a090ba08334299131e6505ae87ffc106a4d3134b8878d416fa50093e0498c242f16084b06258811c12161f0b04458311414760b5b0bcd8780c3aba155d046e8337453316309840085a243cca69090b7285b443da21741068885924165208a911be5a426e212660906685c426100216890ba083444111216490fa587c2c1736159d0aae5982694121f4b0f8582e6c17ea155ca504c5a2411121f09069882ca42c917c098400879941596090b0bc582d2c2b36155d380485b941112174135105c02617ea16d0a804c799416ba1fff04da977c42f16084b06258811c12161f0b04458311416b6179b0f01875742aba08dd066e98f02bbe316893e7882d2c3e96090b0f8582b2c173659f18eae9a7c6510a155ca4f8c3004178251f18ef08cb643c8141f184b299bc42b760c870b7387b64142a08a2b378c7a2412ca09fb050b87b2478020b25045187b647a0a1ee6be78c20043cca0b5d287885b74d1e216e5162785b4412421580b478c2004b7c242110f84543c610025b712df087c2416421581061782cbc402a0b9b0f8582d6ce0e15b718400879943ffe16e506228b13c2da21ed10f01824841122155b0ac0916c412160c2f05979cf02d2e308010f3282d74157a0c352f98826d42b2a0b9537d88566c3b360b9b048582c2c3e161e0b05658592c3e960b5b383885604c8e216e50b6887b44112245b0b238c20042d1208890f84963843c42232ab838c2d743ffe0c2f059787774dd421e02b7d8c20042d121e650eae8557418ea1e1d0f68833442dca08a92df0859241596090b05a587c243c421581061782cbc402945b1840085a243cca0b5d0fff8566c1736090b0f8582b2c3e960b5b0b2485e44165215810f8487774188a1e02b558c7574ba62155cb958c30042eba09bb05538219c3c820aad065685cf419321f4d0f3e85e6449ba1566b458c581c190e22930bcc542c616ba15d304d18568c2ea55f318f3282d742f16084b06258811c12161f0b0445831142f3633b90eae855743dba09dd31e0574c6143a0c1d3ec0534c61a6a0b350baa82654dfa25930bc98c7724176159318400879942b2a0b952d18980c42dca5be13988856043e9609210f858334417367a31863a87572b46308010f3285e2c3f16084b06258811c12160b0b0f858222c3f0a1e0b0b2587d2c2f3615810eae82c843c3a0bb10584580c610022c4f0b689c2443da16fd184008799416ba1fff04b4875a416d21d97055b87d3c159e17cf0617828bc125e0b2f0b9782404d2a25ad10b7287e142d1215953d488566c3b36179b048582c2c11160acb0b258312c2da21ed1044885924176222fcad68c2594408e08890f848b414149e16b930a8830043cca09650b5c826d4dd427a9106578566c2c161703048582b2c3cd6271905b285ce42e8a1e4f049182a64f2a2080305b385d9c3ece15bb05dd87eec2c0e16e70edd85c1c2c2e15870bcc8228c3fd232470f205e54610260b9323485a5463e961f0b05cd9ea42a2a30a1d18c05854611121f092828826d412ca085d3750832bc2c1617830ba2931442d461e8d0faa8589c124e15cf0add87eec3cda3c9ca628c5d742dce1ee70add82eec10ce15670b9e820643dc61e7ca828c799412ca175d0ae98774c16861ec30ee18570c2e7a086705339ba842b761fbb065782f9c3c2e160b04d982dccf522159b0ecd8242c16160acb0f35828ec2e7627190f9982d9411ca161d0bc185d1418e61fa305698204c2b26469186828753af52362410aae56a46111a7c912548c782c2e16090b0f8587b2c77717c918400942443e96) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3bdd290291814b80a160f2ffc87b3a8c0b16890ae985bb42bda086f0648910a2a40b080105ae87c54112a3430ae02d6014bff217af0eb783244f05234bd0ed68a90ab00b090f068783244f05216510bc58965478857ff98b288ec72bff30c6d1e7e94f229ff3086b0b3589972aff32137060059fe6a1b267990eae85574121663c0a5fcc26ec14f615bb0b3d85b9c17ce1e671d325b7e613760a7b0add859ec17ce1e671ff85e7e62b761fbb043387f9c7fe171f986369bbe4c3f3201526ac9fbe62b365e7905cd5bbe63cca176505728efe45eba0a3b069d8242c15160b4b0ae596382a5f31f310ac058be63d121dd30ef682fb43bde15e322ec5d3e612ca16b93ecc593e6154628f10faf934a2b1f315e304e98e2942bf170f98f868d1f2a1f31d5d0aae8587477097f798b44822243e1217311ccc5dde62f364758abbcc5fc42e5967798bdd8a49cf8c17b7986008c8c43d116b798f328289411860c72a9bcc2d742ba6085b051d9b6e2baf3080105ae85c2c18b615810b74858f28af3080105ae82d2c125616ab044482d64118216bd05f45f9e6f9326260af3cc242c3e160acb0fa596382acf315d33ddc9b38414061f530469951e418260a630f99828ec3c76090b0f8582d2c2e1658e0aa3cc2d742ba60acb0f658572c12161f0b054582f6c18b60d3b0fa98234cdf730a632edc53ee612ca09c3355c55ee612ca0d250b71827e2f7730b5d2c5c9b384eb72163d0f318234ac77309650b0585e0c15a55db98f319b6e63e660c130b1e5d6e616ba16030501858f28b73175d0441946e2b373175d065185a8c2bfa51b984c185cf2c3730965295c8774afd7316e30f7c57ae65686159ab75cc5a24f57215d2bb5cc5a2415960c2b055485922f573169d0f4e8cf22d5730d2537c452ae6a9721ec8b95cc76f48e7152b9860587fcc136542b984b28345413f21f050bdc532e614960b4b1b25552e6136609c30b7187c743ae558b9842d8316c14b6090b0f8582a2c16961ecb064596382de731689044496384678e7930b39cc769415514739910287992f673178b0acd9e8c43da14b398aa89ba82e6731e350af58242c14763bf91e94574e62ba61db305b1534e612161f0b0565828ec17364758bc9cc7d2c3e160b9b0f0e87572e27376390b44544e6d1e21e34b09cd60a44a1251d8bf1cc75742f36088b06258b812ec730acb064d910e42c91463985b882c12f4733ff10fdd87f9ad4730cd50ace878d48dc2165cb11cc7d54153a082cbe1cd5c6411115c3984008782c193615810bb885b542c5944398eb89a6a2f07308010bc582d2c3da217410444540e6143a17310ea6500e61002178b05a585b443c421f08bbecc782c2e16090b0f858566c3c761d5d29ac85572e7b30a3b05cd90f62c7b31e3b21ecc75742aba16890ae985a743d3a2e98aaeccc0a4e22165d985dd85f9a8bb309d30b6685f9c177608a6a4ecda16411222840a8ecc5654873161d997e68206a83b3080105a587fac111217410aba5db662d121e0b0b858242c3e16178b0f6587b4472d216d0a96cc5b9c13ce15bb0fdd8285c3fce1d6d10845d3662d121ed10b6883444833178d99a3e8849476ca0c5105ca89deaa1b30b5d0acd82e6c12161f0b0f0582faceeb359e12bacc2cd43b2a163ca3acc5a242ba63bf916475ad6618b63e8f39acc7c2c420553598b448e6242ba543599dfc8abf2fab30855059a575662c7a08550ac0535662d121e0b0b858242c3e16159b0f65967c2d2b31e210606525662d12159b0ecd8242c16160acb0f0d8206c181a1d750f288e502ccb31db90abc519662d120d3505fa829445052165cb92cc5a242ba616ed0f7685972f8b32efb0fc582c2c10366458ba2cd2824ed1234c4b22cc5c44172a5188bc2cc5e2c6d7a5148b42cc22443c3a1d74b82cc7df411255059840085e2c2bd616d10490834d2df330a7b14809f262ef331f910ac055e6691c2163cb3ccc2d2c2bd65310bdccdfba416b95b998acd9566417354b998f32877947fe61d5cb1ccc8a5c7fe14399840e82532fb335899269482a8c5e02367d121e5566612161f0b0f0587d2cf53159998b4482a74161a165d1a628287483330a510b245fa66704e6498af4cc5a243c16170b048587c2c16961ecb394c5ea66100208890f84822c47ff17299844487c243ae217310b245f266137617bb0add87eec2dce1e171bfc59266103a4499848682a742cb95899a68c8774ad1331ed1058887c44737550998b448574c3d8a09af04b78b4142ca2353d0fec55c666ff61578b38cc5d7413760a7b3814856ec2cf616e705f38799c154609d30f69877f4698d4d1984338299c2b761fbb0b7382f9c3c2e6919855185a8c13a61ed3308cc29cc5181411984b287ffcbfd209ff041b830dc2bee1df7049787e7c10be0bdf0b3f87dfc3bfe3bf917ae828ec1a76090b054582d2c2b9609a1380c87d143a8a178f2c7082fbae0331fff17bc89e142f1e0b0d1ddc57fa68fd20b570b3b85c7c19be2dbb0b1f51fa62d1209650ae999ba4118a1ec50f4f8257c16da09a10ba2934a4154616a3121e82d0c17ce15bb04338285c5e0209af06489e0a483d339250eac5fba63afa177d06825bba6100208890f8487cc4e3c166e9b97485f5c3dee0b9f043f8b6ec2dfd72e9840085a2412ca40e905e885f443fa20a970bdb87ddc17ee0c0f1dfc828ec12160b4b0b8485cdc3e8a5c68a074c26849ed17f698400856842f421580a7b4c30043d1209653e34830c43c6208c906648325c156e1ff704a48283c77f22f5d05b6828ec1a76090b054582d2c2b9661690fa2875143e6e58e10adb585a63ba6085d269482a8c2d46243d05f385f9c2b760bbb04338285c114e15a71bfc8e4f42d9a1e73044e5f1a654f26c68ae34cbde44f096c698f448efe45eba0a3b069d8242c1516178b05a58572cdb520be1056485b243b2e0b3705b694ea49a520aa3121e82f9c2b760867050b8bc04f0521796a9d4c25943e8a1d450f4b9638410ad6da9840085a248b5217e10ff0823428b5349a915cb94ca2b353) (ReplayFast.packedGroup 6 0x95d0498858f47a8a097d1bc185ebc3ade2fb30f1285fa4b8227588bf9ac259410ba168f219a8b814408e16ad125b829b43f5a1dad0ba2824fcde8a628931cc50cd612ca0b5d0ae99d0d4fec23e8f0eae935642b361d9b05cd8e09c12160b0b0f8582b2c2c960aeb040d85cec3e9608892c7087c24c3aa0d310af7824fc128a6c35055f89f6c6c0a1db33944858f2d86b1e6d3c1a530d6b06a37f2ba1ac25942d5a24b70ba29e0d65c526260ac1ac5a242f160c4b24ca8242c11160acb0bcd859241952095ca7eac2c447c9577d58b569f852afab08010b44879943bca2f5d0eb585dac12161f0b056587d2c2c920b290bc8834242e821580aaeac2d743ffe0d030fae82c0ab3ab1ead324c5a7563cca1e91061285f22a3ab0b9b21ac58756100216892cd49c4a42c916ed585a587d2cedab090b0f8582b2ce7b146d59dfc90f62f5ab0d0927709c782d5ab1e6d0b8e884243ae63bd30bf350b562d121e890f328574c3ba617c50512830942bde1f330b2482dcc1a524ab8b86ac279c114550d59ff28ffc2c1ab085d2c1287a32feab085d36aa57d563ba6085d26aa826cc1a466d54b3aac5d743ba6085d0eb782964caaa17af2aaa85cf49aaa09b30f119b556998a1e8ca6aac21749f721e8caaaac7b0cd39165558b4487a243cca15d30ee99db64892a178b0625926541216088b057282894184a0acb051d85e6cfb0216490f99825741a520b730ff687b24136633252112826d47c7a0ac305aa591563cca6261338a85ebc18b27a9538ca82ee4ab2a4f950eb782a94912a0a1ea7cac30042eba3ef32152922543bc249f105c88287c3b8216d11cce85e642b660a99045285cf43dc63e3caacacbd74932a16d1224a82e44854a1d6ea4cad2e943cc9719584b285d743ba6085d06929709413661f230f1185cf43d1a0a1919ce5ea563cca09650ee982174170a1f85050f857bc1a4a5c2504d987c8c912a1e8d0fbc8ce72892b08010f6885b4416227798a44ac7a242eba17931eae8f8dc150a173d0b4c82fc43dc649f1221259c563d1209650bae8774c10ba0b250b9287b241366099305ce8a81413e61e8d0b9e8be041032339ca28ac76cc3e6579158ac983212b22b096505f387f9c2b761fbb04fd82b1c4f1d7e15924e9c852bc2b175d04e987b4c13c629c0ab0ac5bec3df615bb0b3d8219c142e0c1710845c856752e09bb0bdd829ec2b761fbb0b3d85b9c604d741586008770413821ed8a20ac321c150e15bb05dd8285c2fce2108a80ac30043d120bad0636826b4e04a0a110b08878443b2e0b5704eb87e042e921e97056b94f96b14a63e58f328574c2f063fe51ff894b647e920be70bf387f9c3dc215bb05dd87eec3d0e1d870f2387d1c138e0aa705d382d9c142e1f1704238559c2e2e0ac70493906943f2e6e652fb28315c2f72736505529039410ae49c90bc597494121617c50412828ec2f2e1f3305b991c9281cb3ca505e29f492becb09650bc9877c4150a55d905dc856642bc6087105fc83054151173658f32825942eba1dd3062b85ee43b0a085704388f294b1f257b9060a85664143209b3054485cf413261e231502834b410056e658f3282594194a0be50ff290194a4ca0c570bdc87614794a0856a932c25942eba1dd30bc9877c43f4a0a8904d9821c415c60bb90b4287a642e7a0ac30451875cc119a3708a032c799412ca5da50ef887e9415124725043885e5c10ae17c5387c92e962f160c4b04858222c14761f6b114e576963ba6085d062b859942f721ef31e528228c154608572a92879942f2e17c53e92506963cca096521528329417ca0c6505d291c9418ae17b90bcb8f29410ae78290ec285f14ba4942a58bae824e41472393d049189a042b32173d2252c79f43aaa355cac52c799412ca17831ff28ffc417ce15bb0f9c85ce43d0e17970fcb8ec4c8e4967259bf485d728e4b1dd305f385f9c2b760bbb050b82a1c682a09b2a192c5e0cad897d25a4e49749671ba1e64b692c578c10e242b90b69554963b861e8cb292c347415c67628bc92c7a2412ca0a650fd28b32ae24b1e8904b28774c8c4a0be506328219413661ec905718570c558946258f44825943ba60d15059285c943d92300704d95089640860a7104e6570963d1209650ee983454124a0d253d70510967c7a1ec8bc12c7cf42c7958259c3985d72d04b0ca50f1283452e04b178332e29809610ba6f4517148ff947fe21fe70fdd8249cc4c247c584da87a32f78b0c0121e28228c648e1dc31acd8a3dc3c8143c58ee987c8c1a464f1104d98d3cc1a3a21f2b2e2d5b143d1d45c5840085a2417c217e10ff0831243aae1dd70fab85e0ccd8a16ad063685a5cad8b2e291d4b59b1619a2178b06258242c11160a3b0bcd9d312a58b0a8d25c49f9e2858b0a9d0faa855745d02080ca662c770c114574c59dfc9531666ce15d2b262c5a243cca15d30ad987ccc133a095d0ff6878743ae6164905e28fbeade8b4bf90aa894d12ee8b0c0104e092782ce8b080704638ebe2f68b0bd50f2056d162dce79f904f352d1617720ba5044254d163cca4145057687b5c3eee1e9f066f821fc2afe0c6904d08ea5c5df2158f0e9f831b4111a269920245051613423a97177c8c324ff0a16890f328574ce88a71850462833143d8a7d992694826bc2d461f3906489e0a4168641e8ba22c20042d1217d10fe885edc12ee17373ecc831b42d6e0b09162c9e0a2ff0b08010b4487994190217e10ff082044182216570b0087d5cfb324d29044682e5c2d460cd10f9c82d0c3f160b0b069587aac103679290aac85f145a860be8b8c2c799416ba15d32a4294c142fba1fdd05218790c16660b9f059f9f664b1324d290446831bc2d460aa30f9c890f4f1b20be70bb7856ec445554858f3282d742ba61fff041e830f41266165f066e827743f1e08bf3ecc8223418da77058b3787ce4f05253c90425827943e165a9105ad8780aa60b55050b8f8267c193e088f0446831b4ea0b269926c455416fb325899269485a8c15460b43121e82f9c2b760a17134087c34bc0b))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6f9d2a8e8287ce2ba799d390e85ebc3ade411d044c822842f321dc10ef05c576cef20aa32cdc8860416865e04af2ed9674161a665ca72ec259411320ba50b1c5997684ba7f690f0585c2c12161f0b0acd87b2c3c7646d4a12ec799412ca2699376a95474143e5b9d0bd787ce4589e6f9d224a85b443ade0b9110c082264174a51e10b735be762f160c4b04858222c15960a3b0bcd90f62b73b0c010bae8bc0413ce1fbb04839ac742f320aa10f4c927c42e7a1ec32628596763c1a7859274e5e6763cca1f392f4e5a6763c16170b38cec242c3e16159b0f65878ec86b15e9d840089a64b9394e9d84008799413422699376a9c8743ade551d050f82264fe3a749d0bd787ce4b93b1ed10b688b13c9fa9749db58e85e642c0e1e070483856ec17761fbb0f4385c5c124e09e7208e5fc7610020c010f3282e44114216d10f2085b9412825be110025ac7610020c010f3285fa43b8215ef0f2087e1410425be1297c82222aa3b1e6505c287dc43e11791d8bae93874854a0923061c85cf410321798a08ec25943ba6461d2a76938762eba08a3069c87b0c5625461d84b28774c17ca0c65306a8b24ae43b1e650b9c92722c43b1e6517149bd144f4a26f131308783417ce17e70ff38205c2b760bbb0fdd831ec13f60b070f438761c3c8e0aa70f8b875ec150e08470ba38229c2ace171705638249c12f60d0738f6824fc134279ed168285ebcef5a6ced0b9c875baf3db178b3c2c8242c4d7a5d6cb8f6c76b481da78590f32825941342269924e487b442da21d6f05c89b3b418b217af2152934b43e220ca505d295f54170a0a1eb676c25943ba664ed2a76dd7d4c1a964ed860085d741146315d192385cf43c820a990ee085e6281db1e6504b2857942dca1f390b9c9bb542f5e1d6f04d087c243ce21f71050f82264174a3a130bf485e62badb1e6504b298a247fe25b45220a8fa9417ce17e70ff38205c2b760bbb0fdd831ec16f60b070f438761c3c8e1fc705538285c3e2e1d7b0bfd8211c2e8e1ec705138229c2ace171705638249c12f60d073f9685964134250150f678757c2d1e77ad0b9c875bcba5a7125045183054c1a977ad86008799412ca49ad05e287d942aca52ad3dba87f94e24a0a590eb79dd1493921de10bc5820841542090b153e85e643f8a72aca4d6c30043cca0965205694ab4194a1fe53892829643ade774524e487784932a0aa10fc285e64e55b17e90af754ab618021e8904b28774c1a2a7f550f9198354e82a0a590ef085b642d420ca1041488f742b22652504d9502b6865a0964bf96c799412ca09a1280a87b3c3abe17af0b4787ce4925a1d6f2696974b4114660d52196c305417ca6454ae96ca2dc11ea7bc4a696c7994178a17c5306a857bc11463377147b8843a925b16890f448799412ca49c90bc587e2c1896090b05858222c15960a3b05e587aac3ed6402d05e287d942aca0a250be28309485aa15ef37ba859242bc61fed0694995544dae1ec90ff28764418e20928a016c799412ca15d30ee991b343aca1f8505c2828243c1215ef050f8578cf39a56cd060a92534ca4a09b30b2882dcc45ba1f33048e87c442f9179cd8f44825943ba60be50fd285e9413661ec9356a9c38416860ce9064882d62ad9b09653d4a834528d9b1e650ae987794f6ea6dc8a566df834135a086d32fa9c534f99b721505df8799412ca1ee11d4b8558419c209bb0edd85eec14f61f390b9c856ec17761fbb0b3d879bc19de157b0b7d82fec168e08c706138589c3e4e16e70af382c5c2bf608270f0b8799ccef2215124a696fd43b8626730f5a82f949a19494d842e87a32e29b09b5390a82efcc51a764d2f26c799c2cf64e4d853d8ea5aec9b085d04d087b84752e15610670826ec3b7617bb043d856ec17761fbb063d85bec3f0e08c70b138339c2dce09470573857ec3c2e178710a89ea342fde0bb9307a879943cde0c91168287e2c16160bcb0f558206c3db6173b30c695634123e1d851cce858745dda17c92c1a556362eba1dd30ef882a14110a0c5305298226450ba09b2b0c6c799412ca0ca524ca87614123e1df10bd282a242f627b78bd46c25942eba08711df982a2417ca570cb146c5d74178a1ee11d4b826ec2f76087b053d856ec3f760c7b0b3d85bec3f0e16270673857ec2f0e1e6710a898c3410e20a892b86c77c42f7216f904fc85fa414320be30b9e82f0cb191630d8f32821742fde17c5307a879ba9a1b09650bae8774c1a2a397304518348c124609b30b9e875544ee5610d8fd0876842b017e0d8f67997d42d1209650ae98774c3dc23a970ab083384137617bb0add87eec2af60bfb0b13857ec3c2e21512afa826d4ddea161d0f0e943d42f5e1d91207a85e2c12160acb051d859243e660d2905b99ede4136617b10f928ce5ab7eb09650ee993ee410e23bf304d982f9414ca51c93dbc823d4521175f58b928f20aabeb09b522fa597d6feea3c00a2fac799410ba1ee11d4b826ec3e7215bb0bd78589cc1e97ef58f998267412b96ef58f708ea5ce42a09bb055f856ec2c4e50f50bd7903d41922178b0fc58312c12160b0b044582b2c14760bcb069587aac1036173b0bcd8f51412b970f5866085f22a1eb085d307ac7a34cef140f584d08b412feeb3a9716188785adeeb178b06258242c11167d810bcd82572f6eb1e6504b28774c2b660bf304d9826d42c3a7db505e2855942c4a08250512857bc2f5e09450bf497ed42d5a4e752ea4821c4752e2d1333bc87c8c9f114e758b47892dce86a0a6d0fd6876b4127e15e3314496d14de8a27831f529105417ce17e70ff3856ec17761fbb05838761c108e1ec7045385c5c158e09273c9297d54cea95fb58b44875742b36179b04858222c15960c4b0b248d5f42f2216d0b9dac5d74be924b8931c497e22fb6b0965261a9fcd43fe20b4534da9f8e2cb6b0a911f01516d62e8609630639566d63c264360b4dac259416ba77d5055f856b42f5a5d611702822442f161f8b06258242c1616088b05658216c14760bcb069587aac1036173b0bcd85f246c0a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1dc10bf48778411420ca13e0987eec3e0e15871f79828e41a721759069185a8c136636c50f465f04e170e154719095b04e18021e6504b28285c2c2e1e170add82eec3f76160704a385eec170e1799177c8ea5c3b82089f0f878790410da0c4506508b36c3e72173904d7825bc2fd24b44a1f1c300412ca175d0f299f50ceac66ae32ac18285c2c2e1e170add82eec3f7616070b7382f9c128e0ae70bdd82e1c14ce17990ee09b8f43c820bb93a615ab8e2d120b5d0ae999d8cc0064b8338c19de8c3e7a1eed04f682f3c11be17bf0f3f9c9645b76159b05cd854fc12161f0b064d8216c17d6163d3b9e9830c2d7d67638b448574c44ba45290b56879b4ef461eed04f6857b43cfe0a330a9f9ecf42d7d7563bcb19558e3c2e1fbb0bdd98982f2c7175d30019c60c3c7a7e63040c85e6487121606bf31d0e2412ca175d0b0385b9c17ce17990569989842cfa15930edd85eec114616a305dd87eec13a20987057387c1c16460c59203e5118e100216890be887f4415ee173705849818e16961f4b048587c2c14760b9b3a625de8e10021689265185f443fa20831057b82fdc2e6e0b0905a585d2c3e96090b058587c2c14760a6b05cd8efe42aba1d5d38d18b6ec854571a38ae98285c3c2e225d0add87eec3cda160705f38299c3aee17990b4e833a4dc7a1f3304db821cc17660b78a151d800ce3061f3d2e919c30a9947080105ae9470cc00671830f9e9748c5b765c230add8219cc87a7b230b8a87c542aae1edf0fef8323c3c6a269931f05ec8eff8645c52e11856ec10ce643d3a118763c2c1e4922ae91c20643d8617990f038241c17761fbb0ab38249c13ce44a4a491c7994121e1f3937119688cfc471e8f0f3698092dc471e650ef982fcc2eca0ae504f292654d1315a2384b28b13cdf3a44950b688343c17220ba530f05708e2c0e1799040c9c30ae84708010f3282d743ffe4d8904f2857944d324a910fee87b74c7865a90bfe1c20043cca0b5d0fff830f4146e09dd0fc7822fc9b1209e50af296a44952263c38f018556c3ab60b5b0bad8242c16161f0b044582b2c2c96084b04659270e851264710ac05470e180209650bae8285c2c2e1e172294856ec17761fbb0f3d8581c2dce0be704a382b9c170e0a670bcc9b8f417721dc10ef09d30e19421685044282e4c2b260ba50b9e9230e2cfa32a4b861df00cfa865d42b061c30043cda2c830bc98b8a417ce08170add831ec3b0e1e47068385e643b820a190f2082ee419421684bea1c7db4e4295d43840085a24d28617d10fe885adc2e6e0b09162c8b412d2871e6505ae87ffcff064e43061e828dc13ba7705045f5390e3cca45c52c21936242bca7a438f3282d742ba65ff905218250c18de2d05064887e2c10960b0b0f8587aac17d61d59057293222b0870b3f321e85ebc4d3262893021cb414df3a093ebfc1c763c3f1e090f0b4b8b414af07178b06258242c11160acb051d9dde2970716ad390a8274c17ce15bb04338b6ecc87a4d838636826b4e0495583bd7e85ab4e42a2e290f87831b45df2089eb8c1cb6ec830615bb2d815060e18021e8904b285d743ba609bb04fd8761c3c8e086705b3989842e7a0b9331dc85f9c102e0bbb063d875ec2ff61717068385e643b821e410b5083284100671110b428788c17ca1fe50bd282ee411f209b3329287b242fd2171d116256c0e1802175d0ee98281c2c0e16270b7382f9c162e1799056987704172615930b9e826cc18ce0a670b338799c17761fbb063d859ec130e09470573857ec3e0e1787053d989843c820ca13cbe85fa49f720c5938019600af807080105ae87c5411be3eb8ba01c7a2412ca08f906389c72411095803842e87a3416460aa2b801c2594174a2bd6b001c300412ca1dd30af182b8c3dc609b30ac987e94fdc215bb0f3d8281c2c0e08c705f385e643da62dbb0ee087db43c3271fd0f20877845a0267790ee89632411b20d14b8fec30042eba16a1065087a14128e1d4705dd831ec18ce08e71c9e8d902f5fb08010b448799412ca15d30ee982924198a0ac50b6287b1414ae0bb70ba78347c18be557d0fd18578c15c616ef04d98564c3f4a7ee10add8581c17ce17990f69833a43cda1f6d054f87c3c3f0a7c392f9e87cc418d60a6b048582c2c3c16174b1002555f65b76089f235e979f2f2fb1e8904b282ee43c3208850ae185c942f4a27030eb9579f62eba1dd32c3e85e642c0e1e0704838341c2b760bbb0fdd831ec137608670ab38249c13ce0817313085cf415a6159304d982b0c8949587d8600833a43b826fbd040c9fef4135d407d85d2828e2ff7b1e650f9c8940adf7b0c010f32825942eba1dd30b9e8219c18ce16670f3398a242b760bbb063d859ec153e0a070b7382f9c128e0ae70bc3829eccc7a0ad30f20857942b260ca104d999af417721e1904428570c174a32a4b35ec5fa46a0546bd860087994172663b905f38205c2b760c7b04dd8761c3c8e0b67068385e643b821e410b5083284100616850be18248c1772096f0bf485ce4a1315f3d8fd18578c12f216eebb9ec2d7415aa0d350ebe820b2f67b0b5d068687d54e4b2159b04858786c193615db0ffa9c16410594d3d856182272ea7b08012df090c443e12088922ee85dc4159615810485833042b361e350be685572dc7b175d0af18286444ca0ad2b31ec2d74153a1f550aae8566c1736090b0f8582c6c19360beb19dc82634c4721d7d069a550f697ba1e64b21ec79943d9e1d5f0b4787d5c113e08bf059f854fc12ee0869310e85ab43cda093f306e82a74121a6b5904d09677497bb17650572827942bca3bf917ae828ec1a76090b054582d2c2b9645dd8f8498754111159dd8bae9bb542aba551d0acd8287c12160b1b064d8263499ba62610f30826ec3b7615bb05dd82f9c2b8e17673c6e85f542e7a0b9331dc8e4f410054cdd8bae87a642e7a78dd226ed0e2417cd78dd85ae87cf43dc6163d05698204c86c160ddaf2e826ec3b7615bb05dd879ec2c0e16270b7382c5c130e090d39ae9a674fed1735d860089a64ddaa) (ReplayFast.packedGroup 6 0x17890fc493ccac95778ab0f879c4caf1571e650fc282e149e560c97055b87edc2cee08f70f7b974ac3d6d4f2baa95914ac96560b15056782c7c2bbe5d2b05d752caed2561d970f2b82d5c2fae17972e95dad64f7664d2b840097c2c16b9552b8b44821248b89452b84379c9644396179ab495c20042d1215d32be585e0c80565d890f6285d3c135e1fef21f18b414123208990b4c85e2c12de090b0f05876acb86665290eec570ae1802175d0f3685e4cc51216d3171498ca42e7a17e70f2082eec93e257f91198500ae10020b5d0b8a87c541a3e63e10f1a55f2eb7960d1f0f6f9a52c7f9d5bcbbb2594f2cd296663d04df54f2ed6b27bb334a59972afb97080105ae85604b87216d50ebe8cee2cb97080105ae998f4402a1faf0ae79bc2ae397080105ae8574c2fba1fdd0b998775cc6954ecb840085a24859617d10fe885e243f120af70b9b825dc2e12170d2ab950b2e2d1215d3386585bb43dda16d704c7854fc10de1e5d0b8685e6cbce621cab865c200416ba15d321a585f743fba0a430b218790c2e661dd7059f8763c18de170d26c59cd2e10c20ba131a5d35642b01434b8b4482594a2960849064b8565c2cae1f570b86971cc2e8a45c4b4a5c25942f061745361a5452e3cca5a4b0ba7826bc113e170d21d9946caec9709650bc185d14d86a663d054f5692e84965c4ab525c2dd43c3a161d0b24905cc3e65424b8486951caf897170d2a395712ea896160f0f679f62c149d544bbc2585a3c2e1a4932bc25c200416ba7f8b0b8a87c543abe170d3ff0878d2ff17096531c587adc175e15af0bd78593c2f2e170d216987ebc2f061745361a93622c717090d2ec550e2e493a6c34bec5c5c34bb17204716825b62e2aa26a72a6c5d6f8410025e8b32c5c242c169655e10f8485b2c1616091b3f4585604d1e26958bf45c2e5483b15e8b84008252c15961e1b254585604172a16913a2c98764a3114a8b8b4483354181a1ff50454859243d221e1d24ac87572e91708010f3282d74d6b26b730f379442c2dca09e50eb287d943f0a4d592f85c8054de17159b0ecd82e6ca1b2090b058587c2c14761eab0f6d85cec9a161f5d0fa185af467724bf305ac5342e16ba163d0fb1875f42afa690b0b0e9ade2d21715d30f9982674c791510b84008799416ba53f30bb282b942bca3bf9377c8bd741476163b0f1d824ec12160b0b0f858222c1696092b0b55857accf320bab055587c24afe6163d046a85df42afa1e3505ca932e42b020be90f48878843cb20839042c55fce10020b5d0fae87d0c6772457925f9c33542d221580a9f9c5a2416ba15d32df090b4c402a159b0ecd82e6ca1b2090b058587c2c12960acb0f0d8576c14760abb0b258206c3db6173b0fa582fac11121f092c709c3cc3eba1d950fa18cee4d1e20cd50b48834c4ed125d7305ba859243dea161d0b94855c43e660a9306795c3ce10020b5d0ae9858f43ec608d50abe878d4172a1581379c87884d6f23c890b065adce3cca17f306229d6e47f1e501137085f5ceb3c2163caeb9c76543e861574a6b9c798c14c65378aab9c2d2c3e964573848587c2c14760b9b2a62525ce1002158113ed828842e1141738bb982ca42c195e73840085ddc179e08df392c854fc2b36086105d08e972d4e75db321d9931ccb8e6547304c7831842a7d5c738fab831842d2d4c738b9b8318412ed54738400981cc3b1e1f8f0b078323c2d1e31dd0ed091ecac0e77fb306308757aff67080106308c7742b421ecf045f82cfc8f6715813dd9c782c2e16090b0f858566c3d961e3b23ac50ece113e0c610f87576ce2d121e6530d98292414ae0bb70ba78257c135e1f0f113383114a3671f39166d586ce3cca493323999bccc8d6622673959932cc188a7632a359c799415ee0bf706079f4cc12ed72b391338811c9966773326c487b44192217aea659c7b7c3fbe1d5f3750858fa89670bdb0fed830ec12161f0b054582b2c17360ccb20998f664a2656f33846f9a8ca9e670bf722315dcce3cca4d890f9c85eba8e671dd735995ecce3cca1f8514c75acce2d121e650624828dc1a6e1f573e99c5fccdd415d338ee9826ec2f7615bb0fdd82c5c3c2e09b304b283494664949338b9b9c4ce131e7f82a899c7994bc66155ca099c79943aba5e33b92c85fcc181e2266bb19dad4c157d563385ae87d4c2ea650b1065e8238ad467177705e785efc3cfe0b7f392c94b842a7d5c33a8f883002d8670c010bae8774c10ba0a170b0b8785c122e0d170add82eec3f760c7b0b3d879ec2af61f7b05fd8281c2c0e16c70b1387c9c3d4e0ce70b738579c130e0947057385eec170e0b2705338221c3bf61799177c877043bc20ca1226983164e0067cd33e09822143d0a0a193a01833e42e7a0a530efe8763419da08a3055185b343ce61f7505e150b4eddaa753cbe69c7a2412ca0be50ff287e942f4a67530f645134e2eba085d040c85fa42e7a0bb90b428294c3bfa1d8d06768228c3b8615c305aa88d2acea76d53050c9d00c136a5352b5a9c303c189e7353913393622a6a7085d0ec8824a42e3a0bc32aa95b54e2eba1e190f1e9230aaaa71e8d2cdc5954e6a9e163ca2a9c799412ca1f0f05368311459b61f390b9c826bc12de0ba52ac99614c2f32465320c98227a8ca72ef905b0826ec3b7667791680856ec17760c8d055a822d4196a09230b7385d9c100608a305298ab2ab0a70c010f44825942eba1dd30b038241c2b761fbb05bd87a1c3c8e086705638279c2e7a09230451939741a7215c30fac826cc1a2a08530f5487a143d420950aac9c774c10321ec32e918778c2f3209b304838348c3f7670d4a0c9da24c3f4662930bcc833a42fd216ef04bc831ac14d6090b05858216c2fb675b9046958a4e2eba085d0b038241c2b761fbb04338249c13ce173d17808248cdaa968938bae9944c2b7609bb0f438219c2e7a0923272e830043ba623fd0f20877042b8217990f038241c17761fbb04238279c114615c30fac826cc17f208533f705944e18021dd3042e879ec2c0e16270b7382c5c2f32))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7839059a932e45a0a1d950ef48d0f2f88f0b5d2dc38782c1916090b054585e2c12560c6b0af585b6c14b67839265c9de1c3c6a0b7d0b1e832f42d7a0978bbc3c2d74157a1d631682877a412f15b8784da8200416ba15513b839aa1c2b020b953c1c85c443c6a090b0f6882df412961dab042d87e2c1096163d058587c2c117a081b0fa5855d43e1209f50f7a87d543fb21ef13d9d825bad50f0b5d201c9481c12161e350ed5879ac10b60abd0b1e9ee642efa157d349d82f6412dd5887b5838782c1216178b0af58566c2da2081d0aca8597417ea1e34bb83c2fac2fd61f0b04458212c1196335ab583c20742b2a7c9105ae9f81c3c6a15eb0ef585fac12160b0b044582c6c3e361edb046582224f5320cb10ac694764197a0b62bf03c20043eaa0cd50ac0822c411120b4b0ba58242c16160b1b0f8d856342a99520784008248416422814be03c799412ca0b5d0fff94bec2b0a16e50fc282e14188a16ef0ff78257c2c16178328fd8566c3b360b9b048582c2c3e160b1b042d87c6c17d60b5b286c9b7ec103a15950f1a82df4a7d61e02b6fddd92c87c6692b0af193beacbf708012b7d82cd410b61f950485941642b0151fb84da960a4ec9643e30af194eac9df7693b0b4c92baaadf7080105ae82cd41a6a1f950bca856043daa163ca97dc799412ca0b5d04da97f6c2aa22cdb0b9c87ce412de09af375d975ec3ca6160b0bc185d14d27654bb0bfc943643aba155d35bd9aeec1196088b0bf59b784aeb16b7b8f058242c2f1615eb059a834d418ea6a20aebdc257ceb727ac10eae9776c12ca57bb0f84822243ce20931283d9feec8b72086706338599c2b760bbb063d87e1c128e1787323d87fbc174a08990f428204c3ea61fdb041d87c2c1116084b0bf5980ec1669647b84b285fe4ddd217b90b77878942fd216f8a83dc25942c8a094521ed5feeeef76089936098f004fd7577bbb5dd87fbaaf770b5d04658222c2fd66de132a95aeee10020c0104b287c2411126ee905b8824c42dde15810f1285fa412823cbf0add826ec3b0e1e410bdc832642df265c90bcc5faee11326c1322a95baee1002085b052d8242c1516178b05a5857ac2b360c8b0f84875742aba603b0f1a82c8417ea15810b8883342a97709650fff8257c2c161745349d9ecec12160b4b0aad978ecaa3a0d0b054f82c2ce276096b0f9e9ee643c057b3b85ae85cac3cd6085b3dcc858f43e7a1d95389d82a7caa3a1f71046582414111617190bf585b543c69693b8ff78226487c5713b8bae879b4c512173d04918fa5abc77080105ae85d743ffe178b05a5857ac2b36155b0f84822243aba155d301d878d4164217cd05be85604153e1e0304a087cc4c5121f3d0b7785cf48c9233f71dc7580ee10020b95063a8a6e2bfb708010aca960a42b360b9b048587c2c3c161f4b05f587c2411121e3504589084287b71fef377485bbabbb70b5d0f058322c12160a8b0af58296c6a9e5798acedc2594f9b615f30b058f0043c2e1fbb0bdd95b6c8db617d70aef90b6aadb71e6506229ab6a8db779c9296d9adccd5b71e3f059b98984ec6552db8ecb82b3c85b7626126c45f36e3cca5feb3a8d9136c195e17f30aa89362289b71e6505ae8574cdcb60a430b218790c2dfe17f3062296f848eb6731104658222c2fd66a1aa3adc2004cb16094b05658786cf2b6755b0f8587d2c17d61e35066a9d164d1e1755b8b448306c173669f10f3a5e56e10021689061a82e54181a15810f28878842c9279390f845b96e3cca0b5d218d9a26c2b0a09e50eb287d94170a0c453d99878fc166e763326ac9ad64402a159b0ecd82e6c12160b0b0f8582b2c2bb60a3b040d85cec17d60b5b23cd85654103a1e35046a87d549336163ca3cdc5d743ffe748b331e85fa4971255632b4d9266c3c06097d046a85cf43c6a17e30f61826543cfa7d890add8259a93370b5d0fae822f4197a0abd19dc82a4c3cea0c730f7a9a42aad3708010b4482d742eba15d30ee9878742c3a1649190387ccc2b020b7305ca826cc3c6a15c3046a919242c7a1f3d0b9e5a26e44ce5be13ce49d6e43c7e0b3704b29d8cca58a6d8b100a82e6cfdf21f0b0bf787d2c128a1e250bf482224126273b4a18dde86c3cca09e5368dc8054d6b250d8ba8dc799416ba15d306019446c84361d970beb9386c166d511b8f3282d742ba60acf0aef878fc9c3717f3062296f84acf26feb3b645e86ea836781aad0dd34e43e956a1b869a82cd410020b95066a856028437641b39a95f06ea8365c1badf09cc44cf32676b0fa55506e88361e64b20dd2e248b71441b8bb29c06af0375be133cc8242c10b667f8b80dc79943be60bf305728579481d55feb8f299ebaadfd743eb33f553fae3c6a7eeb0acd55fae2b3a3304b3f5ce09c8dd608891fc4875741162164d289c54fae197a66eb04a650fae16961f4b048587c2c14760b9b1dfc9aac2cbd70acb0ae58242c1516159b069d8efe42ab951eb8f3287e14170a0aeebf75c242c16fa0b1b0b1e832f4c27266eb8faa96a228dd731270f325ebae171a15513c759d41295d709650f1285fa4b8660a7105fc87e1c188e15bb0fdd82c1c2d0e0a593ba25e3ae16ba08dd3a115a3aea87a42d2a475c774c154e0a171141826ca81d715d30f998bd741476090b33cc5ddae3c3a159d1da159dae12161f0b0565828eca3a96b6b85ae8574cacd6083d061e824cc1a660a370f1b82fdc3fee1f2f0b2f830fc13ba1f8f045f85c34ecd64d8934a5876fc153a1f550aae8c4246771766bb9a582002acd708010f3293b2c2b0a16e50eb287d94c0d608c50b2b85edc3e9e171f04cf82e7c193e088f0ad785c343f0a6b593dd9934ace0d7086105d085602c0d71e6529d5825a42b2e0cb7046785b3c3f9e162f04e78783c2c9e1f853e2585c34ba5553ab8f3282684121a6cab0f678757c2d1e15770fab8227c167e153f04bb85ebc16be08d70fc282e14d6b215ef050f892742bc643e30b4c87a64b5565c2b302156aae8716093f100a8566c12160b1b064d8263497124cdcb655c5a24c956) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e170add87eec3cf616070bdd8299c8b72757705ae933dc13ba1ddd0fae987dc752e7632b0fbc799416ba15d30501990a41a6a65fb0fc58212c18960afd058587c2c11161edb0fed85e6c3aa61f530eae82ecc8d814cf786008799416ba175d1d4b9ad4c9b121f8f0b07858f486ee75b90f9e82084c8520b350b9e8778410961dbd0ee087c2c2f321fdb0f4c8234c2f0a170eb1bbc7dcc72094377840082d742b02163d3adc9f562eaef085b12278316acaef096505ae8574c3ffe0bdd0fee8310c14861e4304a185f5c3dee162f05cf8577c10fe1f7f067f823743dba5dd72c1b8763c168a62b732fa8200480ee64770bc58242c3c166076b23bc5b4493b2168920cc820043d961f0b0b85981def8b21580a03bc20043cca0821050096edc2fe62ba3042587c2c19aa33b8addbd20a47a5269b706378ee8c12160acb0f0d916dc3f160b0b0f559dcdc798a1e64a2dbc5a243da2743714b45a6dedd6e0acb048585e2c2b3616d10f68914dc3ab96eb78b448259493b2164906948ea5c19c209bb3dbc856ec2cd20b252b1458ade100216890f3282594102a7637259b85e2c10960c4b048587c2c11160acb0f0d85e6cf8b215812b9b85fcc3aba1e1d1bc35dcde6f0e1688ab9bc5bfc677217830b6a826fc3ada7214a59bc79942da21ed1249b82b2c121615eb0acd944dc2fe61d5d3e2c914de100215810490831d43c69493784009c4dee9b23e4aa89bc20043ffe15eb0aad8780c166a50593e085d8de3cca1fff0f0585c2c589e090b0f8585fcc2f1615eb0acd8556c3d9616d10f688780c8cb17437840085b443da21791058885602b06f09650fff82ce4806e09b90fbf580de13720d2ea01bc2594137257d6afebc200416ba17150f8a9cce2afaf09650fff824bc3f3e0bdf053f822e415721f6f05379db64af064494aeebc7ffc3fe266570aff830dc3bee092f069787e7c10be0bdf0bef829fc2cfe1f7f047f95a5c3bfe75050f32825942eba174533ab8300c2b060c830b9e8219c14ce15bb0fdd82f9c3c2e61b92cb3879943ffe41670adf879b4beae0bef0af185b4c2f261e1f05c29e06abeaf1e650fc296f84fdf2799733cc59d5ef6ae556330dc5ed5e3cca1fff24ab827943f0a0bef0fff9a55c2b7e6ed53b9397a9c82ce1f0b0b858226c16b643a7331e5a55e3cda7656a4abc79943ffe68eb0adf879b4ecae0bef30fc85794ddf176579d6391374bc29665791529265c98ae7c57312b9915c13be083f20cb5895e18860cff20cb5f15e118a1d9f052f9aa5a98af0ccf0f17822bcd52d6457ba829215c3e9e0a2f0b979885a90af09650bae8774cad2e4b9720cb874f4174617a3049b8203c2ffe160b0bc185d1489ba0ad2a5cbc25942eba1dd3049e8550c3a861fd704fb87bfc2c161783045190e242dcd799784859665e15960a3b21ac5265e3f9e099f0fdf825fcc42d4197b54b823142e3e099f05cf85544ea0956978f3285fcc188a6f2737f59a59ad52f0c010bae9885c12d217690fb4823a4119e16cf0fe7820bc2c5e0b8d0f3282594a62e15f30bf985d9413ca15e51dfc950f4ddf2701b0557828ec3b9e154f06018242c3cda094505a591724b1f1531784b29045c18066f27055785d142f32160b0b038341c2b760c7b050b8205ca22e663d0ee75445e3ba61e6d1d705045e82ce696705579706c3cca15850fc282e142a9e209d0af198ee42f0608171b8285e62c42f16890ae994d9c15da1eed04f6857b413ae08f705e78237c15be17bf392c8566c3b360b9b0bcd8242c16161f0b04458782c1936085b0f8d87b6c3e960beb06259ad9cdece50d904008799412ca0c033adc82dfc2e8a160b327385afcd2961e6d147898a245c526f451ff882f9c2fce1fe7040b856ec17761fbb063d82c1c3d0e0a170b8b8249c1a0e09b535b59b3b416de17390f6885b442e227798b273c30042eba551d3ee59dcf42c3e43e304a093f242d321e990f9e8e002decf56fb3adc8799416ba5fdb28ec950a43f0a4ea6b5b3c799413ca15e519ad54d9e3cca67270aeb833dc2f9e1e9f066f85b7c10fe750535339b46cb2cf09e52a0d5a59e3cca0b5d0ae983114acf24ec8a0b3c200416ba77272f5382cd41a6a1f0b056a85b542e160c5b2eac5a99e3cca096505ae87ffc18066f270bbf8582c2e8a64a73b539bfac87d63f893a13875943eca0b852e138566c3b360b9b048582c2c3e1615db051d8206c3e36173b05ad90e9c103a159524cd878d416fa1e02a1d3d769c2b2a1e34aed3c200416ba1fff061a82df42daa1e030ac0832f411620b0905e682d32a34f1d5d0aae83074143a6eb8af53c7b2c173663d8a753c22f4ba7176a78f32825942e8a64a7331e87afc3cda7bb3100a82e6c3e161f4b2a5387e143bde15e3226e8274aa94f7ef92f935929e3cca09e50af28efe4a87a6ef9051d87afc12161e6d05a597c9e8b9262f8b793c7994188a7dc6bb93c57acedaa0beab393c200416ba7d270b8a87c541a3e1edf0f1a857acced60beabe93c30043d121e6504b29ed1c18621631055b87edc3dee44270ac285b9413ca1d650fb287e14188a15b705078582c593a6d1b39139b2ac2fd258f90f369909ae44f0b5d1fc49ad642b2a4feb2c145709e3aba155d04ce95faae84f170b17009df62c84f663d05bb5109ed1d60b773e0d8799412ca0c033ee38283c2c161e6d3de385794b7c21745276588054fdf26746bde3d631c12160b4b0af58566cf7661f0926e382222fb8f1e650bf99e724eb714dc7840082594136a6b593adc8283c2e8a46c70ac082dc42ee20b210edb82ddc3c6a17930f36826543da665d9184151b1e10021e6505ae833042e821f310f1a856dc16fa163d100a822f415ca543d22bc82ddc3d6e1e6d23a35631e12ca085b051d9d6e477f20a0f21698582c2e8a0b770f369692ce3f267478adb91d1e2fd258f8bda3c5a243cca09650ae99676c198a0ac50b6287b143cae174f058f8567c2b121d8904199f01c2be617f304f28579412be17830ba29621cf88e7c910f058242c2f16092b0635857ac2db6) (ReplayFast.packedGroup 6 0x46532c2985e62ec7f080106948294419a209110b8887ed42b023c0704b887c2c642a156b0f158222c1a367d5f040685f0c2e421705048f82264ba9e465320f8540fe100216890f3282d7415960c2b042d828ec2c920a510ed28d56cdc5e690b0ac08e76c3f8617110b1e833442caa1ee91d6e5377e3cca15d30f0e87f1462f61dcb05e58242c16160a3b0ecd9fbd2c3bf16890f328574c88be6c5f272f8242c2f160b4b06358dfcc16ca08e5226f8342c2e160b0b0f858246c3d961e3b0b2487ccc14a217733eaf5137e1002168905ae8574cdabe37c90b2485dcc2d961ecb058587c2c2a96091b062d9f57c10a215810f98834243de217130502858f43dd21e78beafc33443f6a0a0cb6afc20042ba60a51066885c443f6a158104b88c85414561e2b05858222c2c760d1b0f9985dcc14194e5f8b4482d742ba60acb061587bac3c360a3b0b2487ccc14a217731aad8583415fa1dd4b62fc25742b36090b0f0582b2c813d445f8b448574c2b3a099d19e45217e100216890f3282d742ba60bd30b0e82094ed3e090b05a58772c18d6159b358f8c5ec12ba159d0b2485b2c3d960b0b0f858562c3bb6170b0f898324c2dfa0afd28cf8560410a20b710f905467e2ba61f310b8883424750e0a050ed9855e2ed3f08010ae98782c1596409f05988224462f60bcb0be587f2c16161f0b044587e2c3b36166b050d8334412ba1df504288f5fc3aea15810560876cc2ef1409f840085a243cca16490ace8821c12ba171112638560416ca3206b58fc5a243cca0b5d0bc58772c12560c6b067587fac2b36155b3c148dfcc12ba55d5176582d942e72159d06778c5ec2c9216cb0f6582c2c3e16096b04ad85c2c18b64a1f0b1e85d0c7a0d4a1f840082d742ba6097d0fae9007c3b66781f0f9885c442ef20cd105608f812f03f08010ac0877a42ef24ff9040482c642e09401f8400825942eba3a870b88856043caa08210aea879d45a0215f504fe824641632091f0b2285e642c0e6def8add8219c142e55930b9e597be2d121e650ae99a3bc3e1a160906049fda43c160d0b0b858242c16161f0b0ee58566c14561ecb0f1d90bbc3e66161d04ae856744cfa1648a177c5a243cca099d04ae878742c920a51339c593be100249730aa082d0416e968efbfb4923be3e1a7bb2b877c20043cca0b5d04cb822dc2e9e0bcf061782cbc120217010b6e87774195e2c43062287c34fec2612f2ad79f5be2d1215d30fff880542b361d9b05cd8242c16161f0b04a582b2c3dd61e1b066d8576c1476164b05758206c3db60b5b0f2a8240c11a61f533a378284c3e660a630b0e876cc4fb60b750b8482244d421746f8ae987754975e5faf053187ccc2ee61f730b09992bc2c1a1709052887bc2bf5f15d3047182f4c2c3a1db30bd985a4c973227db0b0285c22975f1e650ae985d443ea217392520858345332099d228a82dd2ab5f1e650ae987ffc11122ea7100a85ce42b361d9b05cd8242c16161f0b056587bac3c360cdb051d8592c15d6081b0f6d82d6c3caa0903046987d4c948248af0eea992bc4fb61db30471592be2d120b31053185924fb0222c2a457c5a242ba659a905098df242c921f3304488ff529e5f0b5d0ae98284c3c261f330431858f2b65f085d0aaa85f8c17f2084706238291c2c8e0bbb0fdd831ec2cf60cc70f1387b9c3b4e1d6706538d5747c7a4d3d04e6584beb4360b4aa097c2d74df7215d2af17c7d2cc05d6e2f8b4482b2c833222dcab17c79943ffe178f0622877fab45f175d05418760c2e79722f8ae9875745a92155ca117c7ffc2f1e0a6d0eff5b0be181e0a6d0b9b5d0beb7c220472ee7590be2ba608730fd9879d2b05f16fb2b0a856ec10ce6724a817dc4dc2da1602f8ed691772805f15d30f869eeccaf067f6136e7855743aba50f90fa987dcc6f916bcf9d098b404414573cf858689a64f0b271cf2df09773e402a6dcf84008766c173625851c1382c2c3e1665eb0b2587d2c938571cf8f3285b945d4d61cf860190b3c43717ecf920591ce416ea17410f585db3ef766414eab67c57ac17d6090b0f8582e6c8e9d6acfa470834d419aa4376a967c216ce33a0c5aa167c2d74d6b27bb3286c875742aba63c10485857aceeb178cfb7b0918a2b19f0b5d0aca878d43eaa08d52d44858f4197a6138afa7deeccab1e5a4ea7a7c200416ba1f15046f9ed3a8e9f0d0d2ccb5ed3e161a3eb8ada7c7c34af0616d0a5a7c318cdd71734f85869709aa69f155f05368223a869f158f053685dfaba9f0b43168b5b53e3d2e0a6d059b5d53e4c160cf4aaa7c5a242f160c4b04858222c1596179b0eae945442ab9614fa64782002829f080122c785a22bc9f39c72e135b93e2d1237f3126385e2c3aba776b0aae5e93e16da6f44ad27d1e3cc89e424f2a27855fc5d4d624f8fb69bd12849f165f17535f13e2f160c4b04858222c2f366ab0aa27d413c889d644f8fef90e3a889f2ea7045f95a3c17fe7d4326c487e3aa09f080104b28582c78021e170fdd85eecd71e098133fb87b3a8f1f0b5d0bee995dc167d6b8f85ae98e3c107a67f7045f58e3efb1e438fafeb8757afb1f67f71d4b85a3cadb6204719ad5563e169635290fa55163eaf062e050b6887b442e2215810bc885924159665eb04858566c7cd21d5cbb47c214473e5568f8f3285fcc90523d293abb94a3c165e09b5375054a3e1002530f20479823c2cde548f2647c5b449faa1ed0aa47c5e2c1896090b044582b2c2f36488f8eae85574510a1688b047c5964f21d408fbadc90ddcc8520b35282c8212c1896090b0f858222c2bb61fdb0bcd9f43c2ab9530f85ae827743eba61f6be87c799416ba15d30b1e9059c3b7a1d5331bb8234af21f08010b4482d744b9e0cdd3d0785b443da21711170285604124217910f1a8592456867b38bd07c20043cca178b0fc58212c1896090b058587c2c11160acb0f0d8592c1a561fdb0bcd942c43aba0c450422857a4dfee15811f6e87874b05215b0b7fbc5a243c3a16490bc89a8e2cfef09650af9858542c163c0124148f4a4142e))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xeaa1fe508b6ec17c21d97056b876b5bf022dcf3dd99b73b454309650af18751413a5fca1840085a242ba617d10fe8875dc1a121dad05a5888bc3e95d4a18f328574c18ba099d0f99820942ac6b8a18ba1831cbb14308010f3282d743f068d210b8a87c54112a1557063b8347c11be1edf0fef82b742bba163f1421831143e1a7f6127a787ffc402a159b0ecd82e6c3f36090b058587c2c15160acb0f0d8336c1476081b05ad823ac12061f530469bb4843cca15d325d787794c85e1f330bb98ea23da4315d30479914545f758d218b44879942ba670ef6ce083314158a16c5052b8795c176e159f062f856241066163304af87c3414da0c4504d08799459b61f390b9c826bc12deabc10ff7b98842aba159b05cd8242c3e161e0b0fa5ae703cc43080105ae82a75d0421e0b06858322c12160b0b054585e2c16960c6b0ff58566c17b6096b04f58246c15b60a5b044487c243aba0b715c10858f508420cd10efa8b50d88424cb90660a370388431e6304bc6108616a21fb54c106e08612267b990fa9660863ffed840f410c20043ffeb9c105a585d2c3e960ccb048582c2c3e160a8b0f358786c10b60cdb05358206c11b61edb042582e6c18768bc10eae82d442e221fb50ac0918e416e2091304828588c52f5abc184b285914fd758bc184008259416ba0cd10428877d42b02d5c10b77958cc128a7ebb0ff78244c2c7a165546e0c55d4117a1ebd04697570610021fff0f98855e43cf21e6305608f50b7383507b3fdd767062d121e6505ae8574d05820bdd05998775c15ee08dd0f6e85f4c186616ff0536831143e1a4d593fb4912cd0d82090b05658786c4f0e16490f0ead0044b0a1d5cc360c7ffc1696159b0aad85b6cabc2155d048185b2c153a1f53046982c2c11c61ddb377485a4b058308010b44879942ba6b7410b7687bb42bda16d70bbb87f4c16fe1f0d12219c964188a159b0ecd82e6c2f36090b058587c2c11161e0b0f0d8206c11b61f4b06259fda581831f0919ad9e0a55e820b510b888c7142b01af4185ae87ffc3aea290504ba6dd063ccabd410b72875943eca0c45060782ffc1a6e1f0d4da0e0d0412121e0905048dfcc2f161f8b048582c2cdc5e0bcb0f0e8e9f3068348ef3fb48ba9b7a830b5d0ae9b6504134615a3051b82fdc19ba09dd05ff8c70c3e1a0a6d0485942c43c167f692259765061002168968a085f443fa26c2f0b8487c34aae5d141840085a2416ba15d35bc085f843fc20c110b0082c041a6e3d5b0f86ac9042aba159b05cd8242c3e161e1b042d828ec3fb6ba41840682835d08208fd0bb9858f5148317537920c32f43ea5b2418f3282d743ffe0a9d04ceba1041476163b048582c2c2f160ceb0ff58566c3eb609eb048d82b6c15a21d5d0f9c85ce42c3a33430faeb61062c461dd506067a1062ba61f333a62858743b360b0b05758206c3aea09750ba1879530083155d0acd8242c9b91df818ae985e2c1896090b0445828ec2f36242edbc0d97bdcf021f0d3a1779e06100216890f32825942d5a39a516d2829b43e1a6d4f2e3f89b2c128ae0015a00832742b3a099d60c08592415961ecb048587c2c2f160a4b05a585c2cf05237f3176585ce43c4a17e90677b460419a217110ac082ec41a120b71048f9c4fc11326c332ac97460616a23a8705a18f91de801c1818400879941122fa810f0585c2c12161f0b0bc58772c19d61feb0f1d8dfcc19a231051afe82394e1e9fa8184008799412ca175d5680ac204f05237f306688bb2c16ca08e50b9c821443bea1e250bf4833bc2b020d310be48772c17961fcb048582c2c1116094b0fd5879ac2e960a1b0adc834243aea1ef105a1834148c92f401048c9b7bb610308010f3282d742ba6178b0fc58242c1616098b042d828ec17960aeb040d87b6c2e761f330b1285f24126208090698856046bfaab010b1e85d0ce5720b74d580c259416ba1f5d0aea87d8c3e426b79068c82c645d960cef048f9c4fc3c4a17e905d296cbb5a0308010f3282d742ba60813408085e2c3f16090b05858262c2bb60a3b05e582bac10361f130f9985bf415fa16250be4820241a6215811afe87c830203080106008799412ca78291bf9833445d9608e50b9c821443bea1e250bf4833bc2b020941069885f243b960bcb0fe58242c1616088b05658576c2e960a1b1ebf87c4c1a121d7504ca825f43ce20b437a00856ec13767b4539587d0062dce68b0da00c20043cca6c5f04ae822442b361d9b0bcd8931c12160b0b0445823943c160bcb062585f2419a20d311f25780063cca1fed0b0e8787418ba527f05b994ffc9cbe090b0bc58dfcc2e720cef177c9753cba6573ffa0cc9f57aa7ff16893d7f8592414a2777f0f058342c1916090b058582a2c2f16092b0b2d8556c2db6091b052d9e0a419a217633eaf859d42e220c750fe1827a4bd117aff8f3282d74159616cb0f658242c16161f0b0bc587cac12d616bb04358316cf05237f30adc8bb2c16ca17390679833bc3f86163d0f9e9c4fc1a0a46390b8c5ddfe10021e6505ae829443b4a467f0bc587e2c10960c4b048582c2c3e16088b056587bac3c36085b051d9b8bc560e690b0f4585e6c101215710ac08288c3f860cef0b1e87cf477f6713f2ebc8bb2a8cff1e653c148dfcc5d9617393b1f833baa4ff08010f328574c3ffe487eae3fc20043cca15d30fff9217c9bbe445f362f9877cbb7e487f8f998df241476163b0f1d8294412160b0b0f8585e2c12360adb0b858dfcc19a27d5f0b9c85c443f6a16230ac08575410195dbf8b448799416ba42bf0f058342c2e160c8b048582c2c3e160a8b0bc58566c145616bb0f658296cf05237f30b2490bbc5d960b650b9c855c419e60cef0fe19e094e27d42bf840085a243cca0b5d281f8242c2d16178b05a58596c2ab678291bf9957545d960b650b9c833bcec7e16490b6587b2c16161f0b04b585aec18b60cf30fe1858f43e7a713f269f856043e6217111383534fe10a20b71231c833441a120c79043c859d418ea087cb89fc2594123e164505d282264d866) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9490ba2bc743d3a31fad3dd99fda505a2eed0f8e8c5d74c9f228f157b08228c17ce17e70add82eec4e0a1735053eadd83dda3081d0fd687574f766578336e76db465b761f0d04d0a0b843fe2c6d18aa8a0b44e85e1fad443076b462d120ad113498294599c236c2c568c20042d121d51044885c442c9236c3051082aa305a31e650ef982fcc2eca0ae50af2926545d8dccd1860087a2412ca1dd305c6a01442d5a22a55428a2d4418620a310f18823241992080f04a4855dc135a0c6d05bb87cdc3e8a582f622882a242aa20c150bc194354b68a616905f385f9c3fce15bb05dd87eec154e08a70b8b8249c929a652504d988224114617750fba82b3316a32b974ca87cd462b02a4e10b2474d462b36090b0f0582b2c10021d9b05cd82c2c3e160bcb0fa5a354416627ad4c6a8c200586c21688daa8c200414761e3b74708242c3e160b3105a58772c2e167ad4cca8e454412ae1e5f064f826b418da169f53288223b22a3175d0ee9b3944174617a3049b832fc2da60c6d05f395924109dce51c3288575c3a7e09ad063687afc2b1ea6518bc19b7e4752d8651f92885e0ce42a4d830b47876b4127ec4511ff2990f3e4a30c010f4482f84142216110f088765c3cae0b5704eb85f5c3c6e1f810ba48235c135a0c6d056b87a5cb14a088d04d098f9388a30a170f0b856ec3f760be7053399c955ec1a85184b282f44152e17b70fbb85fdc12ee0c6d0b9b87d148649805184d0b3e43ff231e3b4ff06fe46172a15410b1a875f554226a4ae7c8c2595e722155705ab831dc2cee171f046f8337c3dbe1fdf041f8757c2f0609b93ea18223577c20c8ef9c8c25956b220c9f10dc832fc2aee08d70e9f87b3c167e089f0a9f87d5c12ee08bf04dc9f50d8c21b5918b448259513220bd10bc487e24152e17b70fbb85fdc2f0609b904469f50c9e65899184b282d742ba6f6910f51824cc1a661e370ffb8597c2afe0cdd0bc1826e4111a7d430aa89ff0bed2309655548a4a44118a1e570fdb87a7c14be178304dc82234fa86bee10f876aa4612ca0c970f6b858dc2e8a088d63f064a462aa2088d5f70960dc572ed1110bc1a3245f12209d7047b8267d9c218c918bae8774c174617a3049b8203c109e0ad32b2482f9bf1230c010f44afc4506220a110b088784415921d970beb87e042e921e970fb694f9415aeff11bc2cbe4437e230c010f44830c43c6208c9055b87bdc170209490f9b87db4c2d209b52bc19e0a43d6ed31104338c1842b761ec30b6387c9c134e0b5511a474c4610ba1e8d7c888249cf4720b76c188e74455a220b9f3ea18763b3a231f4f3ea18583b5a2309b5528882174111e1f6d1d4b9bd14592e09bad288df50cf0b27e237c88c7994cc7a0a9d0bb282b9413ca15e532f58bd750c21b111ff0887993a22315d7067b875fc2b1e17835f089893bfc231739387c6f84610ba3a9704dd856ec2c4e47c4e708df50d6fc18e118446855dbec23088d201b6d846f89e5e4f0b68658463eaaba110f1a698462ca20ad0e308dcf3c2d1d8611a81782003f423706b04006e846103a159569086684612161e0b46f06a84616ba1fff045e858f47ff61e02e908c20043cca0b5d0ae987ffc89320a9d0faa8566c3b3665eb0b1a8242c16161e1b064d8336c2bb60a3b05e58206c3e361edb0b9d8efe557c215810510830843c5a160d0bb9875f42c461f330b1e8224c12c608bd055291ce4ed719fe19dfc97a9bdfc3080105ae85c543e2a1e34fbf0c30842b01b7e18b6b85ddc3cfe098f2f399065b8fc3168904248595c8b89bbe1a0cb8757c3d9e089f39e76af86100216890f3282d742ba61d410aa085d3416ea1db3065e974e43e66163d527087f0c162666290b2463786c21a0800faf0c5c2ce6b27426eaf0c5b452bc31ed1040e8b8142e221d5d2f5ca758373c352cf2b679e1643cca15951bf982cd42bca58292c67a3d842b35e1e18f99916d42c79c1e1854e87d54ee7a33b8df70c31b4bbaddee18fff892743f061dfed770dcca419a5cee1ec508313b1dc31e650be28be3c7c861f4304618a14b4dc386e10f3271b86769661b8c370c5d9415ca09e5208c76b863ba616b50ee382f1c2f8e8ae18add87eec18f60a1704f38205cd231a2e1977cb0b862bc21f36c170c57843d2dfce18ba282db4c2d1dce184b285d15d9c36719177c6b3868dd6f760e670d96d42c918ce184b287ffc1a5e160b055765386191a6f98f270c2e0c139da4e1855893b8389c31e650ae9855943f8a08250f99ba3861476300553b07238610021689051d878ec1a76090b0f8582a2c2f16170b0ae585b445c0a1ed112f9859235ec33ff118f99445b1ec3090b058d7dd86704e734edbb0c5d74154e086714e0822b34ec308010b44858ec3c760d3b058587c2c15160a2b0b858572c2c92157106848c8543e621e510ac070d862c921571190394be41a11dd61862e949fb3ac308010b448b8fc2c92095d0bc88e9742b35d561840085a2416ba15d30b0e8257462f6159d0b2485b2c3d9615cb058587c2c1516158b04ad85c2c18b60d3b6a50858f54cc2158128cf85c443e620cd11d438342417ea17f50ed9827f4180a1578d330c214416e215d5058c87c8374c31e0b0565828ed94c2161d3b4f729862ba61f3326ef9877ca07e409ec930cdfcc100216890f3285e2c3f16084b06258242c16161f0b04458782c15960c2b051d82f2c3e96099b0bcda6184733a1fc510bd8c6f330c31e650b0e8209462f65834c430c30043d120a110b08878443b2e15490ba49d0bc2d1209650ae98774c10ba1745147898a247fe20be70bf387f9c102e15bb05dd87eec18f61e87050b8559c2e2e0c0705638249c1a0e1e6973508dfcc498e178b0fc58312c12160b0b04458782c15960c2b0455828ec17961eab0fb5bfa842f2e0c91152187e5c10b2218114a187ccc16e6099d2177826cd68020ae30f0e993142c921f230ab89397418adfea18f32825942ba6472505b987ccc2c3a409f0b128c5ec3bca6825042b79a863cca09650f9c85ce42f2e1f97239283194f239) (ReplayFast.packedGroup 6 0x1f3f46f0bd84317130c0104b285d742c168d71058a82a542d2a1e950eab85d5c14ee1e77056782c7c3e3e0adf0b6f8577c3bbe0c3f051f85e0410820b0d04dcb04242f0609b554c47a627ab621e64d4c4e46242d5aa77105b687db52ee20a8ec8c4eba243ebeb10905afafa25fd1315e105476fa263b5aa070ef44f07843c6a159504c66ba262b9a09650aa8aaa243e8a085d634487a34106aea88e344c589c124e15bb0fdd8285c3fce5116f544c578416bdaa8984b282a3df8e2a071063682d7c1342c9090ba287a2410babf095a0087fb42c3a527f05b9bc2243da6a2a1288b85e4c142e16170add82eec3ef61f27057d85a9c2f4e0acd0b38879243f3a5778f844c774c17ce17e70add82eec142e08a704d982b8c1999bf098ee983274133ae30905f385f9c3fce15bb05dd87eec19f60aa7050b823ec114e1717056385cb4165a09930bc9826cc2fe23c0b05718bcf42ae6333cf184c79943da6a2a10bc9827bc183e51eb5f38b138416caba615aa8b4d44121623790bc582d2c3b960c6b0aad82cecabaad560ec84c56ec18f60a17040b9445b92131e6504f2857951c61b10984d6bfe443e16170b46f0be3c3821309650bc185d157ee28b7105af87db571e21e6504d0b13c42b9ac6f11478993e42d4617c305a1b67c43b86f3710ae1827bc91d615bb0f938269c17ce1ed304e99445c102617930fd18585c1a2e0c1f05dd859ec3b0a16a70efda0b453be20b650472a80241476163b048582c2c2b360b3b0b5d8d4aca252dd6104ae8327488be172d04e4832244691a0098b448574d07e2fbf104858566c1676fef10b5d87aec1616088b0b658346c6a561f3304ce825743c3a73fefdf8c5a243d120acb055d9a42dfde2161d0b9d82c2c3b36095d064e856742e5a28c90b2460fc62f161f8b048582c2dc9e19df18f32b23846fe6178b0fc58242c16160acb0b9da17c42aca08253485617c6932a399d7f18831cbb3e31e6505d787ce4dc467829064885e2c12167ff947708be3c13de0bc50af1a4dc3fde31e650ae98570c91d615bb05f387b4c13a637f3040987e8c16ca08e528948b4ab8de348ef1478993e42d4617c305a187994f0b2b2f105d787ce4c29db2f18f328570c5c9648eb0af282d9411ca15bb100a82f9c2b361d9b0f698274c12160b0b040987e8c1476e4f1b48585cec6a55c4f18faf826b5f1e3b9e17f886e3c612ca1dd30ff28305442a2591504fd877ec3da609d30add859ec2dce0d170b51984641545bf718547bddc5b5c20b5f5f70831b51ee3699d7d087ddc62d5aa77105b6a5dc616befa113e9369dc63c16170b048587c2c2b361ecb0f1d879b477f243d90faf62dc611dadae0f9b8c25942bc61e2549b8c21c43d9a1f2704538329c2b760bbb0b3d8761c198e17e70b239b4931ae3175d0ee9ab9c42a861d4305eb87f5c2dee09f7057f85e0d32e1d9718acaa584332e309656f3882e3c137208a30b73856ec1376e170c8b8efb842e7de171977c85cfc18da0c6104469995b7ce382d14930779c612ca09b93b248228b5ce3ccd1041a82e0da8e20aed0f6b8575c3eee0cf70be787a7c19be087f0abf875fd14e215e10ac7729c6d3aa1648c538cae5c454a9c710f0682db540e21dad0f5f9b7e45df1fc718fd6bd784f0b2efb0ce38de93c3f5a09a13253bdd843cca16e556d8751c62eba1dd34bd887a8c174617a30b1b824dc2fee080f0b978297c107e097f067fb5ec500e2084f7038c2c3540e357833dd9bbec300e308ed178b82f9dbf6315bb04dd89e13df631e653fb489a646fe620150b729b73baf6316ad577065ec7ea62fbb105e882a5c2f6e2dbafdd8faec417c20c970b2b8b6ebd763f3b104eb823dc133e2dbaf9d8e4ec4118a1e57761864ec707621d97055b87d3c5b7583b184d0a56c585c2edb14ed8c5784111dedb1c1708b6eb5b631f0d647096d3caf063bf94af0756c613ca82d0cad8c7fc5da62b4b16cd882d5c2cee171f16dd766c618021e890f3282595b5620b390af285b943e729ab157588310415921e370bcb82db42e8a74f90f06baa835d63c6b15b58821dc572e7a4edb58c30043d120965665882db5b9c1c6b18f0696f84408e2a792ee776ac795629ab18beb87bdc173e2dbae558c2d742ba6acb10f06bb2c42b461da30edf8dfcc498e178b224c8242c3c3a7138f658c9a645d4dacb19152ae2c399630c310f1882525f9c1b4b184b282d75e162083d0edfba2c5316209b95c58e9b84161a6e4ecc58e02c43cc9e8b18f3287834b3aa3c3f1c137c2c616ba97310bee826fdbe621e657f98a02c62dca7e98ff98c7c34aa9ed5e0ef98c799413ca38272f4c9ea641696090b05658786cb3319731f59893d3c3cca543d6d9885b943e1a76ceed98ce09c3e1a51a6f598c5d7d59c21e650b7282794161ab610e998d50f43cba159b05cd8242c3e161e0b0565978bbba6308010aa0a94c3da6331a50ed682b5c2d3e2dbafa98c57342ada863104ab821dd1261a53185a0825d38a63159b0ecd85e6c12160b0b044582b2c17960c4b6d68624c62bc209650ba2826e542623e4733a2684c62d1aece0e098c556cced60b5aff18c5a243cca15d30f0e88eebdc6308010b689da3c3da18e318f3285d9415ca3bf917ae926541a7628054308618c7c462d231551882a5c16ae09d77e186a8c76462c23105e88b6ebe46360630b846c8c62cee2dbae918c78dc3fee2dbaf118c765c156e2dbae118f30c5b862fc318f2b85f5de861dc31d618bd0c5d8631fb716dd6b0c63dee2dbae618c275c11ee2dbafa18c79958fa215850b72827943aca1f654c1882f843e1a9b414170660c75062c2e116dd6a0c618021e890f328259410ba0b850fc28b6ec146216310f1882d242b6e1db71d6385e4cbc2a0be70add8791c154e0ba7054287cb43f4a1f9ce3e8e37456ba209b5115287c3517a22b971124a0b8545c18bd18ff88268412cac6d10ba2830043d122dbb57b0830c43c6209490bf3985a417760cb513826374617c20c9716dd6d74618021e8904b2826d4454ab6d10618828c43c62)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fff0ff8821a56fd2cfe98417859fdefd38b890bbf6dfa612ca1fff71f482ce43c2a60370fff88a9410be08ff0fff857fc186e1dff0adfa51242d5a156d2477bae23c7d309650fffb9ba503d215ff061b8217c2fbe08ff0eff856fc2e8a91e90486a97a5ae929ba973c4697a6106adee10ab68bbe4137617bb053d856ec3f76167b05f38785c3cce61b91084647a62d5a0c6d6ba4b07a78dc29448c0f4fbd2517129f490f7f878fc2abe15510f86a81c418da1fad1e5b8da1d9dc1e6e984b287ffc199e1e2f0697822bc3b9e0aaf467085d150491cae98f328794d9752d6697e74831a43e1a99c904e785785ac91fce98f32a33a418d21f0d4ce4855dd40e2c2e0c674c259413721e655c7485b943dca1f0d247795e0c1342ee30dc74e39a461921f0d4ce4923bcaf063e8f3fb0a56a44366a0e94ed88327b41d309a158889e0a5bed282e1046b77da7595233a306878243c2d1ec9690f3282d742ba6201560988dfcc2b361d9b05cd82d9411ca090b058587c2c15961fab0f358786c14760bcb0695829ac2e76e5690adc8cecc2fd2b5690b87ae0842c7ae3290b098c02b6ad308990bcc8f91c2c0de569840082d755e524d737064a9d249ff208d3046085af43bd1c96984b285914128a170f0587880558262159b0ecd8242c16160acb0f0d828ec1796173b53a4abca31cd31e650434b81c36cd31f0d74e8759a63cca096505ae8574c3ffe15ff061b877dc1a5e085f0bef859fc11feb7a9063487c35339248ef309795e0c7d1e7f616bd487fc5d3a27f6919adac4443e126dcf3c14900bc16721f6f0f38904cc2aba50f905378300c2c3a37c931e08f6643ee6090b0b6585d4dc65216db0585858f411c6154b04be87ee4ddd21ef10f0f820842c8a0ba5044c9af3b6f53aca92b1775ea63ffed6c90bc779ea62e7ebba976d471ea63cca0c4576d47eea63cce3080ddd4c5c35b3929ba98f32821a4f766fa10e5d4c5ab410da0a6d0bd687c342eba1dd356d4824f42a7a0ab30b5987f5c13eeeda9d65482e3b5b531e650634b56a43c1e15e104e7756a7cb5295a9f54482a3bcb531fff4cd4830dc3bee085f0b3fab2a42f1d99a9e8d48578411ae1577064f874fc197ea0a8e8d4c563ca69e1e970f9b8f2dc109e22a50aa8826853d531e650fc18bbe4137617bb053d856ec3f76167b0b138259c2dce1e170f338f00555520d0f0b9c8de0b55531e650bae8774c13b25d4f04518248c1a46173d04d98778c6aba0819050c8243c3e72f0c8d654f1724121ab4a90436a92a3695399c95254752a62dca1d650fb2b22a3495315e10b9f712a7a6520b5cc254c20757151f8a98b31b9d23715320150acd8242c15960c2b6454c5a255b62c53104488c5a515a190a98b5687c350151a0a984b287ffd3e5180a984b287ffd619215e14f94c7cfc1372ff48d794c20042d121e6505ae8574c3ffe1f530ba9b8ca414c609030f9982df42afa099d3485a0b242c1a1da5175383085e6a1d3298f09a8ca42c79e329c52082d73465315d3050993cbc3e6617431a95774a63cca0b5d06348fa3cfec25ea716e787c2c2b361d9b0b8d82a6c12160b0b04c682b2c1856081b0b9d966d4153a163d689493cbde481d1298f3282d742ba6175304698284c117a0abd0f998d4ac2c3a08e50ab282dd515a22ea6db14c5a2416ba15d30fffa30a598523e8f3fb097a9c5b9ec0c90f858566c3b360a9b048582c2c15960abb040d8236d38524f2f065e8318d0f92163cce14c5d4c14261e136214730a7b0521e64c614c28ec1a76090b05458566c2b963e8916e7710a63cca15d30f99a80a5b0531fa906728fa2415961ecb048587c2c2b360bdb059d8316da791a029840082d747d1e7f612f538b73d8192163d0f858766c117a0abd0f258226c1616174d040d85cecfd9d87c98f99855f416fa169d14a0a772419e6178d0661984a474820b74e9e4c207547924b4f052e68f2616ba15d30ba98234c3afa0a1370f0677262d121e5d04168566c3b361f8d048582c2cc7920bcb3094b29c38b93c4c974e4826856192d9c98b86a27233393083557647a727ad92a9c9841a85c355d9189c9c8e48fa24859e3e8f3adc6472616ba0acb0f658242c3e1615eb0b858316c6a9e75b93eb96bb263cca15510634923bd1bc26ea0eb64fcb2416721e6504b287ffc13720ab9045c829bc3ede0c690f8683244af06a610f964c57843ffe1f3f0aa88799418d21f0d5e6460b263cca0b6534856f327599209a10ab08964cbe9dacc98f3287ce42f5e3a970ab0826ec4b26e4c98add89c3ccef1c4c98f3287ffc2d5a086d6864ac3242bc21f3f063487c35fe91f0c99bc18becb619315e1065f7432612ca09b91f91783274e924d73332c70326103a78cec064c992c1735ff4984368994cfc19df49c5c487bfb3e938b89059b7bd27171217fed7a4c2abd19c22b9746a4ba525c9c1d7498fffb8d243e7de749862a825334e931e6505ae8574c825e09130b09858f43e66161d0412ae28316931fff51a4820db669315d305ed888bc3fb5e349c5c482afb46938b89069b70d26e45e1f52c1a4c762c8ae60b8adea4c5e2c1896090b0445828ec2f3654c4c6a4c794d9292f9490f32b09241802175d0bb487da42f31f9498ee98581c120e8ae106837a526135abc490ee7725263cca1e0d4b24a052418d28b890f07a85263b5a82490ee7605263cca0c6945c4825a42b2e0cb7046785b3c3f9e162f0f97b592740e21e0ecb24e09242bc21e6561248799412d21597065b8233c2d9e1fcf0b1787cbc3b9e09cf0634ac42324930c010f328590584930c6945c4609277892fc499864a2e2378930c010bae85da43ed2178304b2ad12413721798da24c581db2120d06ca24c25943ffe8b89041b857dc125e0bdf0befbfe242e8a904957c487ffc2f1e0c6d16dd87cfb2093096577c487ffc2f1e0c6d124e7fe2612ca1fff47c485e3ddf131f4557c4d7935771256c4c7c4da3bc161ae789041a892745b75e7898fffafb843e7dc7898f32832c43f0a0888ddc4c5d74190615830b9e7ae263ffe) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f57045fa42a354f3e1194b5ca6ee51692a11945c48303c2c7e0a0f570c826b50771fc79840085a243ffec4790b4087a042f121f89065b857dc17eea479723ce2e24181da4798486bb8e388f31fff483c85b5c179e1fcf046f829fdc232098f0f29857842a7e170d52cc641e63e1ab7b8f03cc2bfd8f51a0798fff827fc106e0c370efb824bc1a5e1f9f042f82f7c2fbe167f5bd46dee7037285b96f2ca6ee43ffefbb904ffbaee3f77309655edca8465d7719bb98fffa0563d7731fff41dc857fc3bee0d2f042f85f7c2cfe08ff0effb21642f1d83b984b2b96e57b730ccf0417878bc115e0aaf04e78783d19c217830476826e51a91e5b9c5c4b5d258b7315e10627616e7b372174f0597b94e3b373a1b954dc8e70ddc71a9b98eaf85784191d89b985ae8574c134615a3066e827746109a1b9844f857843e1d81b9841aa72e55d7286b90ba78347d72b1aeb98fffa5ae572b216cf05efb5ae71712163ecb5cc7ffc12d2092f45c4832bb0d7309a1515c7eae610020b5d0fff826043ad209970517824bc2e5e09010b8085b743bbac2b8d15cfd2e50571c2b9fe9cb12e30573155d0eae858743c3accb8ce5cc2d74107a0c3d5cac732e6dd427ce1222f7d2e617361f0b05f5bbf8572b20b2f259c712e63cca081d0eae8566c3b360b9b048582c2c3e160acb0f3587bac3c360b1b0aed828ec3e360b5b1e02a7ce4188ae538cf9cf94e42d121e650ae9bece417a60c630ba9940e42d2616490b52855c41209fb398ae987ccc2aa209a10b448574c3ffe08890f849fde4ea0a17310eea8240c2c9241730fa97f4e65b9e8c297fc88766c3e160b0b0f2585bac16b6081b05c6ae4e5ca73160f0aa8826842bc26ea10f676e4e63cca1ff10622825941372b139041a951cc832db1398ae987ffc120608d30fa98284c3e660a630ed989f6cfade0888f71cc799572b2ea390acb832dc139e7bb33097b2ba45b9e159b048582b2d34720c457aac668e62bc21e0ef51cc7995e4720be1054ba40e3e473a3590f32a30e4192e15773dd9984bd95d22dcf46148566c12160acb55ec8311585c18c398f32bc0e43aae0b5f3dd9984bd95d22dcf46148566c12160acb0615bd765dbb21e650622bfa23e0731e6565ec87b5d20733e8f3dd9984bcaf06cae916e7a30a5ff22159b0ecd87c2c12160b0b0ea582b2c1856173b55ec85b943aca1f65062285e158952a6d9040eb22a357b3acd976ec72f674bb21657064f9eeccc25ecae916e7a30a42b36090b0565830ad1bb2add976ecfd565ba51add98f32831153b618dd98f32bd766103a95d96a54ad8a32bb31e650622ad9a34bb308010b44a6765023217e10ff0ad56333b31e6559a48a4bdbf029b59556c85b943aca1f65062285e142d2e2dcf4614bfe442b361d9b0f858242c16161d4b0565830ac2e76c4a94254a9b6610020a9d1bf9a2b4500820a2105688294415e1aad9c46c9eeccc25e2dcf4614bfe443b361f0b05858792c2dd6171b054d8206c2e768cd9566cc20756cd2b628c66cc26343cca0b5d0ae982a74b36a163d7194b12a414261f330b0e820943f66dd293277b4cc311b308010b4485f843fc20c110b00b3d6416ba15d3054e855742b36090b0f0d828ed7481cf5985ae820758ab21d5d0acd8766c12160b0b0f0d8206c12ea0c556aac858f336b308010b4487fc5595217e10ff08580416020cd141a48298346b308010b44879942fa21fd104bbb3564188aad598af085cdb9ab315e1791885cdbeab368ef30176d5677a92a558eaacc2d742afa0b7d06066956613420cd0e2acc2075819280c90eae6e5662d12083548ac8212418921597051ba2d2413424d613750645663ffeab996f2cb396502b308cf0fcfa2e2412bdde59860087ffc14829f49061b73966180209650bae87ffd38b217690fb4832dc199e1fcf0417878bc1a5e1f2f045782abd19c2be191f479eecc2f0609b90ba28e8bd1a92d9710fb68783df4225316ce2cc7ffd18b217df45c4878fb18b31fff782c827fc2bfe15f70efb8217c14fe167f047f877fcf766c8590bc7be845cf11c8598fb6ab0652891f059f08ca2e2542320c0f5f0c8fa3cf7668c297fc88b73c745e1f0b0acd8766c2e360a9b048582c2c15961e1b040da1e643eaade88c3ccc20042d120b5d0ae982a743eaaed18d5ccc20042d121e5376cc85f443fa217890fc482fdd7b3209a10f7091acb7b331e650b9b83115e461ed99facc8233c3f9e1f2f54e47d6663ffea59904ff87e7c14fe99c8d2ccf6a642b9ad5194f4c82d74153a1f550aae8566c1736090b0f8582c6c1936085b05f59d6e42c6a15950eca82634b36a163ccf4cc20042d1215d30b76857b4e4b26a330acd8766c12160b0b0f058206c858add317bf076a6612ca15d3644c87a8c12660d330f1b87fdc2cbe0c3f0abf82bfc137215510f32ba264bc9a45b904d08ea5c137617bb0add87eec2c4e16e70f0b8f004ad1e17390f9c823bc2cde494d16407a2663f1e547326c4722662eba1dd37f8c824f4156616b30feb827dc3b3e1fbf73d47fc6612ca15515e8cb0c65023208c50f2b87edc3d3e0a5f04dcb1c643e1e43b33e9371c66bc9a45b9718c826bc134278290bc58212c12161f0b0f058216c17d675b9356778c66752ee4c904dd70c66e4b26a334d088566b7a331e77058f82b7d19d1ed19dd0882634105a0c2d0510afe442b01d51985ae8574c134615a30ed18337413ba1dbf0486856b4153a155d0acd82e6c12161f0b064d988e46109e119c5c482dfb42338b8905ff70467171216fec08cc79942fe6cae8df0cc7ffd5c321df749248283b5c3309650fffaffa594320ccf0417878bc1a5e08af0ee782abd19c21e0f0bc1826e4572e1d6d46a4728663cca1fff660c857fc186e085f0bef859fc11fe1dff0adf85e3c3adaac190634a512358337f7530dc7306612ca80191864a2e25de929f49115287bfc3c7e0bbf0aaf8313c121a0b4504b685784157ed019780cd2b3560335e4d22dc74066f7668de130e78b92ccbea7cccc00cc7995ffd3c2490bbf6ffa63cca) (ReplayFast.packedGroup 6 0x85258acba2d23f24b0a7b7682859edf75199258b86ae563d24b8b8905076a4962eba0b3d77a462496111ae124f892c2005a70a16814892c26d5dc71e12584d0825942ba61fff6b1287a8c12660d33051b878dc3fee0aff04ff826e52089d6258fffbb71418060b997ee2a889414ae1e570fdb8767c3f3e0a5f0fc1916e4113e1e675f70859ec9c9a1f0ed112c7ffcf806a4250aff820dc186e1df70497829fc3efe08ff4a128bbe460025a2eca12c7ffdf70a1f3ed212c7e0d304a0be10ecb8275c2faed844cc12c20042d121e6543e285f843fc20c49064b8775c17ae163722dc8799c19a2167b0bc58212c18960a7b048587c2c11163a97051d87f6c2f3616970622b88130f8bebc5055b823dc3dee09f74c227af17e78a172f04bf833fd9089f3c5d1e287efc2a7e45b92f26adf83478b90450621828bde089fdc58436829b5708a215319d17b71612ca1fff04daa5115b58ac5c50fdb87e7c14be09b9796271717d38a0c97055b859dc11ee1ef777c27a71612ca81c50af087b85388a473337999f00de48a09b94f62bcb13038bd2c53e01bbb15858a9ec5867fb1b13dd8b09650fff82ce413721eb9055c820dc14fe178f3d21b79138d8b16370b97825fdb392ea38ed62c23142cae1f4f0b8f8267c173eef84f962e5915858ad2c58536856b450861d8f7b3c70b162d121e6504b28574c3ffeb34505248295c2e9e0d1f0f4f8567c3b3e1f9f041987c3dc48a97055cac827845df209bb0bdd8b36c2b761fbb0f9c85ce42dce1e1704d7825bc78026779055aa3484103a1d5d0acd8766c17365b99048582c2c3e161e0b058d87c6c11b61f4b1e02941ed8f12f8a90b778330c3c4a17e916b39a2c3668b08010b449f00dfa8a0c8106248775ddc71fd45e722820d5bc8a8d450621828bc3f7eea38c6a2c20042d1215d3482285bb43dda15ed05e785efc3fa6725904c7a5c142b361d9b05cd85e6c12160b0b0f858222c3c161e1b040d8236c3e960c4b6060779163ffe092f053f87dfdd471ce458fff9bccd108aaf8573c485e3b2c8b1dd30af087b85388ae2453e0191cccde66f2455e228310c15660a2f73d47c9163ffe092f0b3f87dfd5951e245852b85d3c1a3e159f55cc8227b788b47333799abe13388b086d0ad68757c2a7e1f57044f82cfc3d9e8118ca22c2f843b2e1e5705ab8275c2faeef84dc22cfc8c845dd845fdc28235b308bc8454822bee142aedc845fdc2832fb108b917105c77c1163f06173f0436bee13208b1e6557c287d3c2e3e0b9f0b2fb5de42fe609b577c2eade5dc71af858f32b4e142f9e0cdf043f855fdefd217f345c2b2e15b70a1d3efdc2d4b3ceb72b204edc2d4b3cd33a75b946f0ac813970b08356e8262e163ca6086d1f5990d3ba70b080104b282d75b30a17150f8a822543dbe1fdf6b5c8794dab0a1f8362c28a10c168a2e08eac2c757c3cca17f30436a16138b0b09a11f5c61616136a155104d09ba83b30bac850b56aba15fd0ab1856d028794c796db1858f3282594168aa2050bf9a5ae560328e84ff42c7e0d1d0a96b90f29857845885ae8585ae82f750a098e858f32bca143ca617f30536856b410da17ad6d42822fdfe9272e0ed42c26845df215e104f0bb4143f1e9ea8f942e2e2417fe09a15e428bbe42bc2ed050627ba62503d1bc8584b2b6814168ae98951026b2163ccae5055682b42142fe617650572827942bcac1194b5ca2e25ae92499517ae8efe41a760a8b0ae5a1844fed2c5b8e842f1c15823296b945c4b5d24136a7bb33097ab8645b9e159b048582b2d2e0a09a10af0980bc189d97058f32856142dcabdf8e382c200416ba1e53498282da4185e1ecf04da984bcfec2fab90af09c3bc2c1d930585ae8574dba0a0a430f21bf41611ba1edd4e0277416136aea38ce82cbbe5da0b39274a706b4163ccaa1190bf9a26e43e161ecb05cd9223bca0b08356b02b44150a0b1e6505ae8574c3fba0a430f21823743dbac1190f2985fcd3809d1058f32826d5ec0a1df305f985fcc2eca0ae504f2857952d72499517aea37845d8df605c35ca5ae5e0b1d6058f3282d742ba60c3d0f19a84642fe609b555cc768172d728b8905ffb5d24796e0c4f47b89995b640b52cf34ce95b3cd59de205e1a48234b440bfc0545c482ffde031fc0584368994c117e7e0cce02c26d43cca0c694a02829b410da1d8f0af082cfb280b1e6504b2826e5b7f21ff10622a60143f06f004cc02c2cfc2e1a7d2705d082184e395f005841a82435800a09e1177c8e49db381c005840087ffc103a34890eae829542b360b9b1c138242c3e161e0b0fa582d6c3fb6158104818234c14421e4d0b8476fe63b1e15510f86ac06567f215e104d091e3b67f31e650f9c831bc10ba3a970af0826ec592e6778defcc79943ffe94f90ff883114170a1f856f2ca5ae53772c5f90fe7b846414fdc5f9f8fc8303c17fe0d370b1f8283c2efe090d5bf4876b50681f1f98fffb1be413fe15ff041b857dc3bee0d2f042f82f7c2fbe167f047fadfa43b5a96f9041aadbe62e1a9ba95f7065be63ffe1f3f05b6b07a38df30c0104b285d743ba68b890bb487da411d20ccf0417878bc115e0b4f0aa7826e42f0617990b038781c2b760bbb0f238285c108eb4f904d987e94f229b4f984b283494fd7194f984b287ffdf8f216ad607c825a42b2e0cb704678333c2d9e1fcf0417878bc1a5e1f2f0457aade41372af48e07cc7ffd2ef28b7904628595c2f6e1f4f0b8f8267c10be165f55bcb5de71712155ecbbcc7ffc17c20a970ecb8795c16ae09d7061b878dd3e92ab798f29b2de62b5acba8c5bcc7ffd9af209ff0aff857dc3bee1f9f0bef829fc2cfe08ff0bc7ab5e590b21dfed6bcc794d40f1cd79d53c8794c2b5a086d54dcbd9e5c2f2f979057682b7dbcf1f979c4bcb79e43dae1f770be787a7c2afe8118c4bcc755c14ee0acf058f830fd0231e17985e88325c156e1fb7047b87fdd0231de79e33c82f5c2dee0a2f0ecf87efdc0f1f67992218b10c7ab66c2f0f8787e3d0231c679fd3c857842a7dfa798af0825dc113e))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x1f9f052fa77943cca0c696a726779731caaf65044f6b7963ffed5e504ff829fc3efef4e4eaf2c2d742ba6806548f282f7418860b330eeb85f5c15ee1ef70b1782e7c19fe1e654c72831a50a0991e58ae9b2b943d460933051b878dc17ee1ff70f978597c15feb4e5045f87995e34a17f35d72942c417b6090b05658fa25a9c9bae58f32bc6943ca617f34c72bf39395cbf4e504eb85ddc11ee1fcf04cf87efc12feb4e55e72854fbf9cb1ee544926f3963cca0c690f32bc6943ca617f34c72a2493e9cb30c954d26d39731cac764ea72c7995e34a17f304daa649389cbf1a50af0855dc10da8e116dc266396162a0acf058f82b7c2bbe0c3f186487995e34a17f36fb282d7c10da09b50b86bb8e3becbf1a50af0ba694151daf658f32b1d94176e0c690f32bc6943ca617f30f86b84938ecb096505ae8578596ca1fdd0eeb82bdc1372ea64e5b2c259526ca16d70bbb82f3d92c9936584b282d757aca0c3d051b82fdd92c9bd6584008799512cab56554b287a042e6e086950b26d59610021e6504b2bc6943ca60a810b4b8f56c10d209b90fc1a7415c0c9a96584b2b25961372bc64c4b2c7994132e08b70b07821a5aa4a0964d0b2c5a243ffe0bd105c482a5c196e17b7053b87ddc2dee15f70bfb82595e34a09b97d32821b414daad5904bb7e9963ccaf1a50bf982c35e249ea658f3282d742ba6f1a50f2985fcd78ca0bdd0bee8290c3c860b3305cfbf41378cbac650b8f8237c61929524d632c7995e34a1e530bf9b2194133e1e7f1864aa1943fe20a6d7432826843e1a1f8361627a197f24a2ef8d432c5784131dc8658f32b41942cbe0c694a9274196136a30c952d2781963ccaf1a50bf9a91e300cb1e890f328774c15da1ded05f685fb43d661ed70aeb87ddc19ee17cf041787a7c19be16df043f831fc2afe1d7f0659831a412ca99a50ac7826e43ccaf1a50f2985fcd734a08350bb6ab6943c1a0c8d65bcba8e35b4ba5a504aab7ec5e34a1e53061387c9c2bce754ed2d2c7995e34a17f355bca91e3734b1d3f0b86abe13334bf1a574d2c29b5534b1e6578d285fcd6a49f1a58f3287ffd614a08694ddcb79652d72852567f487ffd5d4ab2a57492877db5d4b09650fff832dc199e16cf0fe7858bc3c5e0d2f0f97822bc155e8ce10bc1826e42e8a8d4950a482db56df209ced952c7ffd1a4aa8a504ff857fc2bee085f05ef85f7c14fe1f7f0eff85545094a944930dc8785c3f7617bb62528bbe5ae91c4a58636a6293094b1fff0b5682db43e7e98a5863082234ea09a8a5c5c4aa495c8f2e11972926c2963ccaad250fffb9c9413fe15ff061b877dc1a5e1f9f042f85f7c14fe167f0fbf823fc3bfe178f1864b2163ce4b8b2504af85ffc16fe0c0f0f7f878fc141e0aaf059b8c3254a498b2584b28582d3a4afc490667878bc115e1e0f0fa287db41372178346a4674963cca082f7ff46b4962b2e0c6945a4634963ffedf49047f6d496161a9124ea92c26e52a4b1f0d57c2794963c7ea525858688a952089) (ReplayFast.packedGroup 3 0xf1a54c72b305410dab2157f0a8595c10ee0ccf0bcf8797d92ca0c9eff0afc69531cacc150436ac8552c2a0c970acb82f5c2c6eaf650fab658574c2a1fcf683269857f42aba1504bfb4193f42b30c9490a6e857a0caf1a54c72b305410dab2150fdfabd942a7db2158fffa01942cfd9215f8d2b305414da08f7627287cdbf82bf1a50f29b305410da2c430af087b3b982b08010fffaff941302096904cb8765c156e174f0fa782f3c2f9e0c2f0517824bc165e172f5a7287b3c3cca096578d285fcd31ca09b9186485c35e249bfe58f3287ffde34aabe505ab859dc2d9e0d1f0b8f8237c19be1edf04ef82f7c3fbe083f5a728757c111a0c696ac26af963ffeade504628795c3f6e08cf0f4f8567c3b3e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb71504ff820dc2bee0bdf053f87dfda0c9b715fe8ab1c54152e0b570f1bb94538e2bf1a50f29b305410dad315658aa645454622842e58afc695982a086d05368e70ba62bf1a50f29b305410da6c2f0af0825dbfa2bf1a54c72b305410dab215062185f5c3dee162f05cf833fd5eca0b3ef28afc6943ca6cc150436a6454da9e15e1046b6645612ca) (ReplayFast.packedGroup 1 0x3ffef1a5660a821b5642aff1504628795c3f6e08cf0ecf87e7c14be9de4ff8ac7ffdf82a))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| pos 20 ||| neg 38 ||| neg 39 ||| neg 48 ||| neg 68 ||| neg 84 ||| pos 103 ||| neg 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| pos 20 ||| neg 38 ||| neg 39 ||| neg 48 ||| neg 68 ||| neg 84 ||| pos 103 ||| neg 106) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [9, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 23] (by decide))), (sz.lift (by decide) (m.upC 7 0 [5, 3, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [3, 15, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 27, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [27, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [27, 18, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 39] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 39, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 45, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 47] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 47, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 43, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [57, 33, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 9 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), (sz.lift (by decide) (m.bitC 13 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 4 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), (sz.lift (by decide) (m.bitC 14 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 3 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 3 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), (sz.lift (by decide) (m.bitC 61 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 15 1 0 (by decide))), (sz.lift (by decide) (m.bitC 15 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 4 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), (sz.lift (by decide) (m.bitC 39 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 43 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 49 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 50 1 3 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), (sz.lift (by decide) (m.bitC 55 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 55 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU0⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| pos 20 ||| neg 38 ||| neg 39 ||| neg 48 ||| neg 68 ||| neg 84 ||| pos 103 ||| neg 106)) (b8 : f 8 = true) (b20 : f 20 = false) (b38 : f 38 = true) (b39 : f 39 = true) (b48 : f 48 = true) (b68 : f 68 = true) (b84 : f 84 = true) (b103 : f 103 = false) (b106 : f 106 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 40, 77, 79, 97, 137, 169, 206, 213] := by
    by_contra hno
    have : (neg 8 ||| pos 20 ||| neg 38 ||| neg 39 ||| neg 48 ||| neg 68 ||| neg 84 ||| pos 103 ||| neg 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 40 ||| 2 ^ 77 ||| 2 ^ 79 ||| 2 ^ 97 ||| 2 ^ 137 ||| 2 ^ 169 ||| 2 ^ 206 ||| 2 ^ 213).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h40 : (2 ^ 40 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h137 : (2 ^ 137 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h40, h77, h79, h97, h137, h169, h206, h213]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 40/2=20 by decide, show 40%2=0 by decide] at ek; simp [b20] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 137/2=68 by decide, show 137%2=1 by decide] at ek; simp [b68] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b20 : CertH5.Sinz.extAssign p w 20 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, true, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b68 : CertH5.Sinz.extAssign p w 68 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (3, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 3 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b20 b38 b39 b48 b68 b84 b103 b106
